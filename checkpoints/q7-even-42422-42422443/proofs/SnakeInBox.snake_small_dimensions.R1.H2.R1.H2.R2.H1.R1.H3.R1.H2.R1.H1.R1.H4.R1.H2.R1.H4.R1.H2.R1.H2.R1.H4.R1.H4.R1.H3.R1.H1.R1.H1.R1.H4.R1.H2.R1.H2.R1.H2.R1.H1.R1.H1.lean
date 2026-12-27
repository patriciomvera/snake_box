import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s44177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615707) (lf 990876586591518746) (lf 57349)) (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 131952670801960) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441861148) (lf 9371981940512506298464) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 110511187435657) (lf 140204578824415) (lf 9445723865418042146884) (lf 110511187435657)) (node (lf 4094042157) (lf 1008913529116033048) (lf 4094042157) (lf 4094042157)) (node (lf 581699) (lf 1135039057694261272) (lf 581699) (lf 581699)) (node (lf 15101321377) (lf 15973376110) (lf 15101321377) (lf 15101321377))) (node (node (lf 10671546503) (lf 3391763) (lf 10671546503) (lf 10671546503)) (node (lf 106114751733905) (lf 1026927929101942830) (lf 106114751733905) (lf 106114751733905)) (node (lf 1695939) (lf 9297996775047603634216) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 8707655911099364409352) (lf 8255283307) (lf 8255283307))) (node (node (lf 34636831121435) (lf 3260741) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 1144031966183538774) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1135039059170656302) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837104) (lf 13153992772) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1335429) (lf 68727732019293) (lf 9445615759235775758368) (lf 1335429)) (node (lf 10773132750418941853700) (lf 3391869) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 12819325087) (lf 1035923581471342638) (lf 12819325087) (lf 12819325087)) (node (lf 9298167940976408625308) (lf 1144046262183510118) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 96216999387271) (lf 70926889394241) (lf 1062970465587003472) (lf 96216999387271)) (node (lf 61027123585039) (lf 1008913529384468508) (lf 61027123585039) (lf 61027123585039)) (node (lf 8412670172896167502018) (lf 1080958479038251036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806341) (lf 882808893070671932) (lf 6778806341) (lf 6778806341))) (node (node (lf 10805780631) (lf 3326241) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 1144021519816441908) (lf 1466515) (lf 1466515)) (node (lf 6375989319) (lf 1080980470076440616) (lf 6375989319) (lf 6375989319)) (node (lf 1639370194860933164) (lf 103363622961166) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 105014166282383) (lf 3178833) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 131956831969382) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711950551) (lf 1080987068756918336) (lf 16711950551) (lf 16711950551)) (node (lf 2056419) (lf 17180917840) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1105927) (lf 139105067180221) (lf 7305793455477668479024) (lf 1105927)) (node (lf 15503581351) (lf 107212585435160) (lf 15503581351) (lf 15503581351)) (node (lf 70922862534689) (lf 131954818285640) (lf 70922862534689) (lf 70922862534689)) (node (lf 123710025162911) (lf 16577200160) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 96767761850504) (lf 141304224751809) (lf 96767761850504) (lf 96767761850504)) (node (lf 12819226767) (lf 131954482855966) (lf 12819226767) (lf 12819226767)) (node (lf 7896134315035445444742) (lf 1080987066340999196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134156258156740) (lf 129754385449040) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 85232590957989897477251082) (lf 3309873) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 1026927930309902400) (lf 1564851) (lf 1564851)) (node (lf 184723389923400) (lf 9298275998224501112872) (lf 184723389923400) (lf 184723389923400)) (node (lf 9298240007368015970476) (lf 122056126218266) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1318945) (lf 3539287) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 711654512695427100) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008923978503880856) (lf 8486511190180933402696) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7852433461) (lf 8191075022739054264334) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13355835527) (lf 9335178535360133824700) (lf 8781532987974186729532) (lf 13355835527)) (node (lf 101716705222793) (lf 125357412974692) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 131956697333860) (lf 141300197728441) (lf 141300197728441)) (node (lf 53332690051105) (lf 655411) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14295670937) (lf 3318163) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 878300894926897196) (lf 97318524526761) (lf 97318524526761)) (node (lf 13490512069) (lf 1080980469405351966) (lf 13490512069) (lf 13490512069)) (node (lf 6913040457) (lf 129751499767816) (lf 6913040457) (lf 6913040457))) (node (node (lf 51131384602653) (lf 3506491) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 1144024264971190339) (lf 4362543129) (lf 4362543129)) (node (lf 14832804051) (lf 9150611975841031946284) (lf 14832804051) (lf 14832804051)) (node (lf 140203907735727) (lf 108863462883376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357631633) (lf 3514795) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557138605) (lf 864777999537930270) (lf 106115557138605) (lf 106115557138605)) (node (lf 14967070931) (lf 9372062992111659581512) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 9445624756539425865742) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 548869) (lf 17114833147) (lf 792721500716531744) (lf 548869)) (node (lf 8265006124671624773784) (lf 3473779) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 810742500590780460) (lf 8523358271) (lf 8523358271)) (node (lf 139103053766869) (lf 9298276029010826690656) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 7379382255801213173892) (lf 9445881521099733975230) (lf 990900775847329862) (lf 7379382255801213173892)) (node (lf 1351139265865973805) (lf 1116999920173121560) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1630403) (lf 7084306414808068325404) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 17181892736) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1253401) (lf 3490073) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 1135014320159031342) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1925315) (lf 9150449844055423057960) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 8117450172732132589576) (lf 15906726115) (lf 15906726115))) (node (node (lf 52229017165839) (lf 3211591) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 131956428505155) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12618104422856248573974) (lf 1080969476167958586) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 958547) (lf 130855037943876) (lf 958547) (lf 958547)))) (node (node (node (lf 1597575) (lf 68727329366109) (lf 990879885126402080) (lf 1597575)) (node (lf 10773348927599370633220) (lf 3359103) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 17114325151) (lf 131953476108340) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 9127223304) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927828394321764486) (lf 141304359002361) (lf 1153043558988234832) (lf 927828394321764486)) (node (lf 11142328850567594819598) (lf 1116999920441557020) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8412670172895966150788) (lf 1080959578549895196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893029) (lf 1112497972765573188) (lf 893029) (lf 893029))) (node (node (lf 1319065) (lf 3260709) (lf 1319065) (lf 1319065)) (node (lf 16443187381) (lf 963877535123947578) (lf 16443187381) (lf 16443187381)) (node (lf 6375989263) (lf 1080987067146305576) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091627) (lf 120955809267726) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122606218076311) (lf 3293521) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 136355549569144) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711868569) (lf 1080990367291850816) (lf 16711868569) (lf 16711868569)) (node (lf 1859763) (lf 140752253354076) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4764803079) (lf 141304224719037) (lf 891809488611885104) (lf 4764803079)) (node (lf 2751782921) (lf 107213659177000) (lf 2751782921) (lf 2751782921)) (node (lf 96718788228421268288241696) (lf 1026937272937513044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140202699612319) (lf 16577331248) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10109185075051814371347) (lf 141303956250849) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131404458745999) (lf 878300894658461736) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 9298185919634883772444) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1112511168515915868) (lf 7449927751) (lf 7449927751))) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564823) (lf 1116999922857476160) (lf 1564823) (lf 1564823)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324327) (lf 96767761055776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 53328528793625) (lf 3277149) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714816837451367415836) (lf 837755302262030364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117015867118911640) (lf 8486529204579442917448) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114357) (lf 8191147080333092323342) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1122313) (lf 70927023726655) (lf 8117459212916736180292) (lf 1122313)) (node (lf 101166412513416) (lf 16107724944) (lf 101166412513416) (lf 101166412513416)) (node (lf 106115288670369) (lf 131956831551590) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010313297) (lf 14764703795) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 954862087519273106) (lf 3383707) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106114751783081) (lf 1008913530458210348) (lf 106114751783081) (lf 106114751783081)) (node (lf 110514207752328) (lf 9371981904228622581790) (lf 110514207752328) (lf 110514207752328)) (node (lf 6912811049) (lf 5903597689503081414664) (lf 6912811049) (lf 6912811049))) (node (node (lf 121506840682651) (lf 3277117) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 1026937276360065108) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 1135039059036438572) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 129754184122416) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 106113677910169) (lf 3309929) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 131951999713310) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846119067) (lf 1080987070099095636) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 9445723835731228196878) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548871) (lf 17114816747) (lf 7231970441589584003104) (lf 548871)) (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 963864887921655852) (lf 4228243487) (lf 4228243487)) (node (lf 139103322218701) (lf 9298194966416557129828) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 7379454317793767399556) (lf 70927023841401) (lf 1153030364848586822) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 878294296783290396) (lf 130304812916909) (lf 130304812916909)) (node (lf 55531042054213) (lf 8412471988117571960860) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 882803943590625306) (lf 7181475939) (lf 7181475939))) (node (node (lf 1261038684137005078) (lf 3244315) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8855301943827497287824) (lf 900827139937992756) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15906480325) (lf 8265042157312772997160) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 8191345235418162102280) (lf 16846282987) (lf 16846282987))) (node (node (lf 86441664369572614550798358) (lf 3342663) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 1144037463741677664) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038103) (lf 1080987068354265146) (lf 14967038103) (lf 14967038103)) (node (lf 2023669) (lf 122059079008326) (lf 2023669) (lf 2023669)))) (node (node (node (lf 873787397950718084) (lf 114852675792889672658288700) (lf 1153009474127659040) (lf 873787397950718084)) (node (lf 6912598055) (lf 3473791) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583841) (lf 1116994971833925690) (lf 70922862583841) (lf 70922862583841)) (node (lf 105785658228184424664186958) (lf 882803942382665736) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 88520417992841) (lf 141304358969585) (lf 9445804944504986124382) (lf 88520417992841)) (node (lf 16040468655) (lf 878297595452440606) (lf 16040468655) (lf 16040468655)) (node (lf 56630687883271) (lf 1080969474154692636) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564549) (lf 990899682174271556) (lf 7852564549) (lf 7852564549))) (node (node (lf 101715631349897) (lf 3359023) (lf 101715631349897) (lf 101715631349897)) (node (lf 466967) (lf 131954483085370) (lf 466967) (lf 466967)) (node (lf 13893165199) (lf 9150611973642008690728) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 140747018862606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 122606218043535) (lf 3424597) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 139654084452478) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711852233) (lf 1144046259633373248) (lf 16711852233) (lf 16711852233)) (node (lf 8121131109) (lf 130857722298476) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 4764917767) (lf 139104664527069) (lf 1071953475720052784) (lf 4764917767)) (node (lf 401449) (lf 107214464483380) (lf 401449) (lf 401449)) (node (lf 106115691421873) (lf 131955757809750) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265145767599913156766) (lf 13153894451) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 963877533915988008) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436416071) (lf 1135039057962696732) (lf 5436416071) (lf 5436416071)) (node (lf 127008828350631) (lf 87970057289736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 981871590655615122) (lf 3408183) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 963880284506996808) (lf 2023575) (lf 2023575)) (node (lf 8043744303020015894674) (lf 9371846803936382615596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 10738073632) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 53330676293661) (lf 3211615) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187741) (lf 1008892088102420508) (lf 106115557187741) (lf 106115557187741)) (node (lf 6241869851) (lf 9371972920119112007752) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 8191237152325639897102) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9740205152083657170950) (lf 115457138711704186634747966) (lf 9445624786226239815748) (lf 9740205152083657170950)) (node (lf 12550774947) (lf 878287699444989976) (lf 12550774947) (lf 12550774947)) (node (lf 7121298999747529801888) (lf 138554572406908) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600452128) (lf 14898937907) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1237015) (lf 3293449) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 1116999921515298860) (lf 132504104607919) (lf 132504104607919)) (node (lf 647179) (lf 8264916056523206393896) (lf 647179) (lf 647179)) (node (lf 8120770601) (lf 8781289765007005958152) (lf 8120770601) (lf 8120770601))) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 1135023667417153620) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 9150422825756193669166) (lf 16443416773) (lf 16443416773)) (node (lf 9372026984762097385646) (lf 108864268189756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223381137) (lf 3260781) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905971869) (lf 774711504548495400) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725987057755) (lf 1117024663211278420) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515448) (lf 9445795893325266255886) (lf 13872528070710259515448) (lf 13872528070710259515448))))) (node (node (node (node (lf 548899) (lf 9372081034554964132026) (lf 8117450185926272122912) (lf 548899)) (node (lf 3557138473) (lf 3539321) (lf 3557138473) (lf 3557138473)) (node (lf 12953575599) (lf 1116987275252531244) (lf 12953575599) (lf 12953575599)) (node (lf 8265136760400524181660) (lf 1144046262049292388) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 9961593097067773902854) (lf 70927023808577) (lf 8781650087062056714310) (lf 9961593097067773902854)) (node (lf 61026184060967) (lf 878307490923020316) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 9297915703657241051164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 1112511164489383968) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805780631) (lf 3490079) (lf 10805780631) (lf 10805780631)) (node (lf 417811) (lf 1035935128759353396) (lf 417811) (lf 417811)) (node (lf 5436465223) (lf 9150485872852442087464) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 9445732839631948070920) (lf 1941613) (lf 1941613))) (node (node (lf 105014166282395) (lf 3244363) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 1117018065000661092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430150857) (lf 1080973874617188416) (lf 14430150857) (lf 14430150857)) (node (lf 2007219) (lf 14764703824) (lf 2007219) (lf 2007219)))) (node (node (node (lf 565253) (lf 141304224768237) (lf 8781650066171335786528) (lf 565253)) (node (lf 15503532199) (lf 3211649) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 1135012668878323776) (lf 70922862567473) (lf 70922862567473)) (node (lf 105785658228184424395685918) (lf 12013748250) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 87970662170760) (lf 141304358904001) (lf 87970662170760) (lf 87970662170760)) (node (lf 131404458762415) (lf 963877533244899358) (lf 131404458762415) (lf 131404458762415)) (node (lf 98531217821732469624815622) (lf 9371846795140289593372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134156258156770) (lf 1112519962998456388) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 900827140743299136) (lf 1564857) (lf 1564857)) (node (lf 1071978770998018190) (lf 9371981909726180720680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127393965) (lf 107762474844186) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 756688309945958424) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101141145) (lf 9150539933640156676168) (lf 15101141145) (lf 15101141145)) (node (lf 8389566549) (lf 693632413309550606) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11208302727) (lf 9445872513900345131228) (lf 8781650074967428808752) (lf 11208302727)) (node (lf 3825606697) (lf 116561319952468) (lf 3825606697) (lf 3825606697)) (node (lf 141300197744817) (lf 131956428898400) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371950412022486253726) (lf 13288128563) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10537345157) (lf 9482770504547611443392) (lf 10537345157) (lf 10537345157)) (node (lf 1369121227842879528) (lf 131954482937896) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535120437257) (lf 8264916051025648255006) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 108860778528776) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 131954818703432) (lf 3825639465) (lf 3825639465)) (node (lf 12544308438262509879364) (lf 1080987067414741036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735787) (lf 130852622024736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10625756967207516225564) (lf 3342687) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 1134992877669023772) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967087323) (lf 1117024662405972040) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 891790796914212878) (lf 991351) (lf 991351)))) (node (node (node (lf 110512261111943) (lf 141304358985919) (lf 1153029265336959044) (lf 110512261111943)) (node (lf 128655344124076) (lf 878307490654584856) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933327044768) (lf 9298023787849274884120) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321437) (lf 15839158380) (lf 15101321437) (lf 15101321437))) (node (node (lf 10671562903) (lf 3244303) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 878307492130979886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695949) (lf 7379481348182792060968) (lf 1695949) (lf 1695949)) (node (lf 1621361843396739112) (lf 7231916385199915925512) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 990895282853224602) (lf 3547567) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416524441) (lf 1035945575126450262) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 9371846805035894243374) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363505) (lf 129754989428796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 123705863938193) (lf 3211631) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808194401697948) (lf 954855489643642920) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725987057693) (lf 9150621006130030886998) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 7231970438291049119770) (lf 1153058410315284664) (lf 1153058410315284664)))))) (node (node (node (node (node (lf 90117) (lf 8389615675) (lf 999883785980477466) (lf 90117)) (node (lf 123708011454609) (lf 3359091) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 1116985076229275688) (lf 4362592315) (lf 4362592315)) (node (lf 12839492372788973043740) (lf 1117024664016584800) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 110512261177481) (lf 140203773386943) (lf 8707863109667572662340) (lf 110512261177481)) (node (lf 7315267629) (lf 1026927927625547800) (lf 7315267629) (lf 7315267629)) (node (lf 680003) (lf 1144046256949018648) (lf 680003) (lf 680003)) (node (lf 141302345490593) (lf 15972884590) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14429708439) (lf 3375385) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 1035935128356700206) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794255) (lf 7379562412976084877352) (lf 1794255) (lf 1794255)) (node (lf 7449960547) (lf 7305757404690416893960) (lf 7449960547) (lf 7449960547))) (node (node (lf 52229017165851) (lf 3293509) (lf 52229017165851) (lf 52229017165851)) (node (lf 11584834534455804051482) (lf 1026943873429831776) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232641372183) (lf 9372080992216517935150) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663541424) (lf 120959433146436) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 1597573) (lf 70926889492573) (lf 891800692518862880) (lf 1597573)) (node (lf 10773348927599370633250) (lf 3416479) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 17114325179) (lf 131953073455150) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1135043461646352504) (lf 1826911) (lf 1826911))) (node (node (lf 96217938927759) (lf 70926620958785) (lf 1071977664975962192) (lf 96217938927759)) (node (lf 11142112670088899641358) (lf 1026927927893983260) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7822338331541218279556) (lf 9150359765465805717532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693667) (lf 1112496872717058108) (lf 7315693667) (lf 7315693667))) (node (node (lf 10268893321) (lf 3178789) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 878307492936286266) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 9298113868637915480104) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517228) (lf 107761669537806) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 122606352326799) (lf 3211601) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 1117019164512288870) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101255833) (lf 9298167925027583557696) (lf 15101255833) (lf 15101255833)) (node (lf 2056403) (lf 122060555403356) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1006706695) (lf 139105067049149) (lf 882802289357127728) (lf 1006706695)) (node (lf 15503515783) (lf 107212853870620) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 1135017066924834888) (lf 70922862469153) (lf 70922862469153)) (node (lf 140202833862863) (lf 11811577904) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1204243) (lf 141304224686305) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1116999920575774750) (lf 16040583343) (lf 16040583343)) (node (lf 8486430125394151096454) (lf 8486529180390187106332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 135805658841168) (lf 1892455) (lf 1892455))) (node (node (lf 85232590957988797898440714) (lf 3326257) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 1035935129564659776) (lf 1466535) (lf 1466535)) (node (lf 184724396580942) (lf 9372080988917983051816) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 129752707727386) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18144022470681) (lf 3178845) (lf 18144022470681) (lf 18144022470681)) (node (lf 95507501207548606221221916) (lf 756690508969213980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117015867253227672) (lf 1080987069293789256) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980582645) (lf 8707583856803861233678) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13355901063) (lf 9445872510601273245884) (lf 9445615774628938547260) (lf 13355901063)) (node (lf 828759099802173576) (lf 126456924602470) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115557105825) (lf 1117018061578109028) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010329681) (lf 1466448) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 14295670941) (lf 3416479) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 878304193461829676) (lf 106114751783085) (lf 106114751783085)) (node (lf 110514274869385) (lf 1080987066475216926) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913040425) (lf 130851011411976) (lf 6913040425) (lf 6913040425))) (node (node (lf 10478164998020239958042) (lf 3522875) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120705081) (lf 1144024269602144328) (lf 8120705081) (lf 8120705081)) (node (lf 14295916741) (lf 9298185928430976794668) (lf 14295916741) (lf 14295916741)) (node (lf 140203773485287) (lf 11811815472) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 106113677910173) (lf 3539297) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138589) (lf 963857191340261406) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846151899) (lf 9372081006510169096264) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 1071934784022380558) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 90119) (lf 16980599019) (lf 8117360113933724549152) (lf 90119)) (node (lf 8265006124671624773776) (lf 3539315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341807) (lf 837764098355052588) (lf 4228341807) (lf 4228341807)) (node (lf 139103053766813) (lf 9372063005305799114848) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 7379454313395251101828) (lf 9445881518900173848766) (lf 999907975236288582) (lf 7379454313395251101828)) (node (lf 12685025453) (lf 1135014318682636312) (lf 12685025453) (lf 12685025453)) (node (lf 1728707) (lf 7379454319987958022172) (lf 1728707) (lf 1728707)) (node (lf 17248821409) (lf 990890333842407438) (lf 17248821409) (lf 17248821409))) (node (node (lf 18143619768329) (lf 3522841) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320616) (lf 1144021519413788718) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1925339) (lf 9298023796645367906344) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 891787498379329544) (lf 16846266603) (lf 16846266603))) (node (node (lf 52228882915343) (lf 3227975) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341499) (lf 131956429316192) (lf 12819341499) (lf 12819341499)) (node (lf 14967038163) (lf 1080973874214535226) (lf 14967038163) (lf 14967038163)) (node (lf 1007699) (lf 140750642741316) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1335443) (lf 68726792364093) (lf 999887084515360800) (lf 1335443)) (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 864793392700719162) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 12013600776) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 927837190414786694) (lf 141304359002353) (lf 1153052355081388112) (lf 927837190414786694)) (node (lf 11879702695) (lf 1135014318951071772) (lf 11879702695) (lf 11879702695)) (node (lf 1630279) (lf 1080966175619760156) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 107764152664132) (lf 958565) (lf 958565))) (node (node (lf 12416393353) (lf 3309861) (lf 12416393353) (lf 12416393353)) (node (lf 16443220149) (lf 1008913531397734458) (lf 16443220149) (lf 16443220149)) (node (lf 7449731087) (lf 9298167911833444024360) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639781) (lf 122055320911886) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 105014032031887) (lf 3342673) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 138554572243011) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101239497) (lf 9371981922920320254016) (lf 15101239497) (lf 15101239497)) (node (lf 9224480056518695862450) (lf 129757271130206) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1543626759) (lf 141304224653533) (lf 990888681219424304) (lf 1543626759)) (node (lf 335911) (lf 94567664214060) (lf 335911) (lf 335911)) (node (lf 96718788228421268288176160) (lf 1035944472192270420) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140202699579551) (lf 12616958003) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1237139) (lf 141303956250817) (lf 1237139) (lf 1237139)) (node (lf 8781505959783715618958) (lf 878307491728326696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120453701) (lf 1080990364875931676) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1153057309192093790) (lf 7449927719) (lf 7449927719))) (node (node (lf 102815008776339) (lf 3506485) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 1135014321366990912) (lf 2023615) (lf 2023615)) (node (lf 14698586323) (lf 8412616112101741101100) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 103364830920736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 53330676293663) (lf 3293533) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899516968988) (lf 864776900026302492) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1794139) (lf 1080989268317077576) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 7231970431693979353102) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 40134926082057) (lf 70927023595583) (lf 8191246189211708604484) (lf 40134926082057)) (node (lf 828759099802173576) (lf 136352529252472) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197695665) (lf 1117019161089736806) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555735073) (lf 14765416540) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 954862087250788484) (lf 3178761) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524493969) (lf 1026927928967725100) (lf 97318524493969) (lf 97318524493969)) (node (lf 647235) (lf 1135039058096914462) (lf 647235) (lf 647235)) (node (lf 8121000009) (lf 6493893499862860808200) (lf 8121000009) (lf 8121000009))) (node (node (lf 12684861595) (lf 3326269) (lf 12684861595) (lf 12684861595)) (node (lf 12953526453) (lf 1035944475614822484) (lf 12953526453) (lf 12953526453)) (node (lf 14832804037) (lf 1144046258291195948) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762366017710) (lf 130853695766576) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 106113677910161) (lf 3178861) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472861) (lf 1116979578671136798) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956933029675162) (lf 9150593983432754987092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034805) (lf 8707863079980758712334) (lf 8658034805) (lf 8658034805))))) (node (node (node (node (lf 286731) (lf 17114816731) (lf 7305757417884556427296) (lf 286731)) (node (lf 1368227) (lf 3424633) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1008900884195442732) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218653) (lf 9371981942711529554020) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 122891) (lf 70927023841377) (lf 8191345269503022563398) (lf 122891)) (node (lf 129754989985965) (lf 878296495806578716) (lf 129754989985965) (lf 129754989985965)) (node (lf 11953940565910847266882) (lf 8486258964412544385052) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15504023779) (lf 1112511164086730778) (lf 15504023779) (lf 15504023779))) (node (node (lf 1261038683667218440) (lf 3277083) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8855301943827363070096) (lf 963877534721294388) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15906611405) (lf 8412616109902717845544) (lf 15906611405) (lf 15906611405)) (node (lf 1958123) (lf 8707854069482969071624) (lf 1958123) (lf 1958123))) (node (node (lf 86441664369572614550765582) (lf 3539273) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 1035953271707844708) (lf 12819325083) (lf 12819325083)) (node (lf 14430036119) (lf 8486529196882861523002) (lf 14430036119) (lf 14430036119)) (node (lf 2056437) (lf 129755660517446) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1089541) (lf 114852675792889672121417788) (lf 8191345248612301635616) (lf 1089541)) (node (lf 11342766243) (lf 3506559) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010417) (lf 1135009370343440442) (lf 35738222010417) (lf 35738222010417)) (node (lf 105784551419033653416149022) (lf 1112497968739041288) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 97316511015049) (lf 141304358969569) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 878307491057238046) (lf 97318524477583) (lf 97318524477583)) (node (lf 98531217821735768226848834) (lf 9371810766343270563868) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497681093) (lf 999906881429028932) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10805780617) (lf 3408175) (lf 10805780617) (lf 10805780617)) (node (lf 516119) (lf 1116999922454822970) (lf 516119) (lf 516119)) (node (lf 16040845519) (lf 1080990365681238056) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 87971265249306) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122608365592719) (lf 3490133) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 1135043458626453624) (lf 35738221977629) (lf 35738221977629)) (node (lf 14295834777) (lf 9372081002112122585152) (lf 14295834777) (lf 14295834777)) (node (lf 8121131093) (lf 140753327095916) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4765048839) (lf 139104664527037) (lf 8191345257408394657840) (lf 4765048839)) (node (lf 3825541129) (lf 107214867136570) (lf 3825541129) (lf 3825541129)) (node (lf 106115691421857) (lf 1144031962760986710) (lf 106115691421857) (lf 106115691421857)) (node (lf 9371954918371161194654) (lf 13154803780) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14161240211) (lf 9482770506747171700928) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 1008913530189774888) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535120453641) (lf 1144046257217454108) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 981886983952629915) (lf 3424567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1008916280780783688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 120957017227296) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 53330676293657) (lf 3277151) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472891) (lf 1026906486611935260) (lf 139101174472891) (lf 139101174472891)) (node (lf 6376087635) (lf 1080990367828721736) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 8707745986390446866446) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9740205152083657170948) (lf 115457138711704186634616894) (lf 990899676335702084) (lf 9740205152083657170948)) (node (lf 12550791331) (lf 878288798956634136) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933595545776) (lf 139654084034686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976450695200) (lf 14899634270) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 2080579607) (lf 3326217) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849681) (lf 1135014320024813612) (lf 132503030849681) (lf 132503030849681)) (node (lf 876611) (lf 8412490009113151242280) (lf 876611) (lf 876611)) (node (lf 1621361843396968520) (lf 693629114774667272) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 1144030866671910996) (lf 12953526441) (lf 12953526441)) (node (lf 1745093) (lf 8265006131814288850990) (lf 1745093) (lf 1745093)) (node (lf 9372022478413690945710) (lf 12617121852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 837761899331797032) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725718605909) (lf 1144046260975550548) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018101) (lf 720660608143589402) (lf 17249018101) (lf 17249018101))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 8191237162221244547104) (lf 77978150488493595035746308)) (node (lf 6778363945) (lf 3187075) (lf 6778363945) (lf 6778363945)) (node (lf 12953575583) (lf 1135001673762045996) (lf 12953575583) (lf 12953575583)) (node (lf 9298167940976811344028) (lf 9372081021903331885156) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9961593105863866925062) (lf 70927023611969) (lf 9445732873716808532038) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 900827138327379996) (lf 34637904994319) (lf 34637904994319)) (node (lf 11953940565910645915652) (lf 7822194192156302082076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8634112179769926238370) (lf 135801497845808) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268893321) (lf 3178785) (lf 10268893321) (lf 10268893321)) (node (lf 1482931) (lf 131954483036212) (lf 1482931) (lf 1482931)) (node (lf 6376005711) (lf 9298059825442386935848) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478765) (lf 84671925010446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 122606352326811) (lf 3260747) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 1135032463510175844) (lf 1548349) (lf 1548349)) (node (lf 16711868629) (lf 9371846814931498893376) (lf 16711868629) (lf 16711868629)) (node (lf 2056439) (lf 14898937936) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122437) (lf 141304224768221) (lf 9445732852826087604256) (lf 1122437)) (node (lf 11745419427) (lf 3277185) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 1144019868133081152) (lf 70922862567457) (lf 70922862567457)) (node (lf 105785658223678075989245982) (lf 10737836064) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 96766755192968) (lf 141304358772929) (lf 96766755192968) (lf 96766755192968)) (node (lf 131403519221903) (lf 1008913529518686238) (lf 131403519221903) (lf 131403519221903)) (node (lf 98531217821735768159698950) (lf 8412670146501176623132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757741859012) (lf 1153057307447263300) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 32437673631771) (lf 3211569) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 954870336271843392) (lf 1515687) (lf 1515687)) (node (lf 53331750412361) (lf 1117024660258488360) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 108861986488346) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8191210140627843104910) (lf 3424599) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 900803498022076440) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711950489) (lf 9298113886230101524552) (lf 16711950489) (lf 16711950489)) (node (lf 8389566517) (lf 7231844330904412749838) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355786375) (lf 9445872513900345131196) (lf 9445732861622180626480) (lf 13355786375)) (node (lf 3288670217) (lf 117660831580246) (lf 3288670217) (lf 3288670217)) (node (lf 141300197744801) (lf 1135030261064368224) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 13289021510) (lf 1843297) (lf 1843297))) (node (node (lf 12147990681) (lf 9482761497348356702400) (lf 12147990681) (lf 12147990681)) (node (lf 1369129474381430828) (lf 1116999921246863400) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 4899512329) (lf 1080969474288910366) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720617126) (lf 9127460872) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 33537319477275) (lf 3391803) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 1117002671837872200) (lf 3825639449) (lf 3825639449)) (node (lf 1531287651155091538) (lf 9298167914032467279916) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140203907735783) (lf 140748226822176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10625756967207516225560) (lf 3375457) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399599773) (lf 756691608480841758) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832853203) (lf 1135039060915486792) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8191246159524894654478) (lf 1040503) (lf 1040503)))) (node (node (node (lf 110510650499205) (lf 141304358887647) (lf 8191345268403510935620) (lf 110510650499205)) (node (lf 128655344107682) (lf 900827138058944536) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602263833815416992) (lf 1080973871932833816) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490653) (lf 15838666860) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 14429659287) (lf 3260687) (lf 14429659287) (lf 14429659287)) (node (lf 106114751766673) (lf 900827139535339566) (lf 106114751766673) (lf 106114751766673)) (node (lf 1679555) (lf 8264925063722461151272) (lf 1679555) (lf 1679555)) (node (lf 1621361843262521384) (lf 7305703361494888349704) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 131955758227542) (lf 16711622825) (lf 16711622825)) (node (lf 16443482325) (lf 1080980470479093806) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347121) (lf 130854501072956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 123708011454621) (lf 3260783) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 1008898685172187176) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68725718556701) (lf 1080989269927690336) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 8117450182627737239578) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 8523833435) (lf 8707854079378573721626) (lf 155653)) (node (lf 7084274890716363292816) (lf 3391859) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 1134999474738790440) (lf 4362592303) (lf 4362592303)) (node (lf 12839492374438441811996) (lf 1135039062526099552) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 110512261243017) (lf 9445881521099734106334) (lf 8781650085962545086532) (lf 110512261243017)) (node (lf 59927477755949) (lf 1035935126880305176) (lf 59927477755949) (lf 59927477755949)) (node (lf 811075) (lf 9371657643955939688476) (lf 811075) (lf 811075)) (node (lf 17248821469) (lf 16577839214) (lf 17248821469) (lf 17248821469))) (node (node (lf 14429642887) (lf 3408153) (lf 14429642887) (lf 14429642887)) (node (lf 132503030800529) (lf 131954482987054) (lf 132503030800529) (lf 132503030800529)) (node (lf 1925327) (lf 8265006128515753967656) (lf 1925327) (lf 1925327)) (node (lf 8255299691) (lf 7305793433487435923464) (lf 8255299691) (lf 8255299691))) (node (node (lf 18144022421519) (lf 3342661) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091634) (lf 1035951072684589152) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12618104422856248672278) (lf 1080969475765305396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753663525040) (lf 122058944790596) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 1204359) (lf 70926889492541) (lf 8117459193125526880288) (lf 1204359)) (node (lf 10773348923201055637508) (lf 3441021) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 12819226783) (lf 837768496401563700) (lf 12819226783) (lf 12819226783)) (node (lf 69825498701911) (lf 1144050660901109880) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 113810124972175) (lf 14167680482238421467232) (lf 1153042459476590672) (lf 113810124972175)) (node (lf 11142328850567662002214) (lf 1035935127148740636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8412634141899923931268) (lf 9297933718055750565916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 891820483057057843) (lf 7852630117) (lf 7852630117))) (node (node (lf 10805780617) (lf 3195173) (lf 10805780617) (lf 10805780617)) (node (lf 11363716799950966136882) (lf 900827140340645946) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5302181903) (lf 8412724196293774934056) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944845590572) (lf 108861181181966) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122608365609119) (lf 3244369) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 1135033563021803622) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711868617) (lf 9371954901322555981888) (lf 16711868617) (lf 16711868617)) (node (lf 2056371) (lf 129757136912476) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1543577607) (lf 141304224719085) (lf 8117450194722365145136) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 86871082819614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96716463925156082222497824) (lf 1144024266179592264) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202833862815) (lf 12013928496) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 16040452239) (lf 1144021518340046878) (lf 16040452239) (lf 16040452239)) (node (lf 8486466154191170060422) (lf 1080989265364287516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927779) (lf 999920075568562268) (lf 7449927779) (lf 7449927779))) (node (node (lf 85232590957989897410068490) (lf 3375413) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466519) (lf 131954280783936) (lf 1466519) (lf 1466519)) (node (lf 184724396580936) (lf 9150422824656682041388) (lf 184724396580936) (lf 184724396580936)) (node (lf 9298240007367613317292) (lf 130852219371546) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 35736342749213) (lf 3195229) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899919687708) (lf 774704907478728732) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1117010369560772760) (lf 9150593976835685220424) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114405) (lf 8781370833098833657870) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13356032135) (lf 2089087) (lf 8707755018878469062716) (lf 13356032135)) (node (lf 101166882300070) (lf 16107307019) (lf 101166882300070) (lf 101166882300070)) (node (lf 141300197728433) (lf 1135032460087623780) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332689952801) (lf 974928) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 810733705035399300) (lf 3514795) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 97318524526737) (lf 878307491996762156) (lf 97318524526737) (lf 97318524526737)) (node (lf 13490512009) (lf 9371954882630858309662) (lf 13490512009) (lf 13490512009)) (node (lf 8121016393) (lf 140746616209416) (lf 8121016393) (lf 8121016393))) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 963886881576763476) (lf 3825541145) (lf 3825541145)) (node (lf 1745107) (lf 9150620983040286703660) (lf 1745107) (lf 1745107)) (node (lf 131407411994799) (lf 120958090969136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 123705863954589) (lf 3211625) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472885) (lf 1008893187614048286) (lf 139101174472885) (lf 139101174472885)) (node (lf 14967070875) (lf 8412724220483030745172) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 8191345238716696985614) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 155655) (lf 16980599003) (lf 8191147090228696973344) (lf 155655)) (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4228341791) (lf 864785696119324716) (lf 4228341791) (lf 4228341791)) (node (lf 139103322218709) (lf 1080990369707769956) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7379454317793297612932) (lf 9408965512754617893054) (lf 1062958370958999622) (lf 7379454317793297612932)) (node (lf 15906250925) (lf 1144021517937393688) (lf 15906250925) (lf 15906250925)) (node (lf 1859779) (lf 7822176177757792567324) (lf 1859779) (lf 1859779)) (node (lf 1153045214564941984) (lf 1112510063769780238) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 31338296188937) (lf 3162395) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855234388183685070992) (lf 878304193998700596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1053962173398220994) (lf 9371810772940340330536) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941739) (lf 8117459179931387346952) (lf 1941739) (lf 1941739))) (node (node (lf 52228882882575) (lf 3260743) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107355) (lf 1117015865977405536) (lf 12685107355) (lf 12685107355)) (node (lf 14430134471) (lf 9371846811632964010042) (lf 14430134471) (lf 14430134471)) (node (lf 679987) (lf 13288210502) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 114852675792889672658419804) (lf 1062937480238071840) (lf 1597587)) (node (lf 3154452519) (lf 3408255) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 1008908580776837178) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364451359) (lf 9127780360) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 927837191354318991) (lf 141304359002337) (lf 8781650099156684619868) (lf 927837191354318991)) (node (lf 12819243183) (lf 1144021518205829148) (lf 12819243183) (lf 12819243183)) (node (lf 56630687899719) (lf 9150422815860589019164) (lf 56630687899719) (lf 56630687899719)) (node (lf 827461) (lf 135802840023108) (lf 827461) (lf 827461))) (node (node (lf 1253513) (lf 3326245) (lf 1253513) (lf 1253513)) (node (lf 1098981675520925874) (lf 1026927929907249210) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14966972615) (lf 8486529186987256873000) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 122606218076303) (lf 3375445) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 138554572824700) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711950549) (lf 1117024661869101120) (lf 16711950549) (lf 16711950549)) (node (lf 2007157) (lf 130856782774366) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 141304224653501) (lf 999895880608383024) (lf 2617368583)) (node (lf 2751782921) (lf 107213927612460) (lf 2751782921) (lf 2751782921)) (node (lf 96718788228421268019740704) (lf 1135023663994601556) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140202699514015) (lf 12617932860) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1269907) (lf 141303956119745) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 900827139132686376) (lf 1450033) (lf 1450033)) (node (lf 4899528773) (lf 9150620974244193681436) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 78074452492296) (lf 6912794663) (lf 6912794663))) (node (node (lf 120409073901723) (lf 3522869) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 1144021520621748288) (lf 1368215) (lf 1368215)) (node (lf 14295916691) (lf 1080973873275011116) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 107762877497376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 35736342732825) (lf 3342685) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187765) (lf 900805697045331996) (lf 106115557187765) (lf 106115557187765)) (node (lf 6376104027) (lf 9150611991234194735176) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 7305793436785970806798) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9740061028098481635332) (lf 69827243663455) (lf 8707755023276515573828) (lf 9740061028098481635332)) (node (lf 101166882300040) (lf 138551552508028) (lf 101166882300040) (lf 101166882300040)) (node (lf 141300197695649) (lf 1144040758854008934) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313249) (lf 14764925020) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 954862087519223940) (lf 3211529) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132503030849705) (lf 1035935128222482476) (lf 132503030849705) (lf 132503030849705)) (node (lf 745551) (lf 1144046257351671838) (lf 745551) (lf 745551)) (node (lf 8120999977) (lf 8190993954647226564616) (lf 8120999977) (lf 8120999977))) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 131955624009812) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 9298276000423524368428) (lf 16443482325) (lf 16443482325)) (node (lf 8855513644349823500462) (lf 140749300564016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123705863954577) (lf 3195245) (lf 123705863954577) (lf 123705863954577)) (node (lf 103915996946589) (lf 1134993977180651550) (lf 103915996946589) (lf 103915996946589)) (node (lf 1810525) (lf 9298185950421209350228) (lf 1810525) (lf 1810525)) (node (lf 8121131065) (lf 8781650056275731136526) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 286739) (lf 17114816699) (lf 7305793446681575456800) (lf 286739)) (node (lf 1859747) (lf 3449251) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 1026915282704957484) (lf 8523341855) (lf 8523341855)) (node (lf 139103053717661) (lf 1117024664285020260) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 221195) (lf 70927023841345) (lf 8707854103567829532742) (lf 221195)) (node (lf 1433647) (lf 878300893853155356) (lf 1433647) (lf 1433647)) (node (lf 11953868501719538221060) (lf 1080956280014962716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789603) (lf 98417028759584) (lf 15369789603) (lf 15369789603))) (node (node (lf 10330428900450345598984) (lf 3326235) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1008913530995081268) (lf 434227) (lf 434227)) (node (lf 129757137707204) (lf 8486403086197690269736) (lf 129757137707204) (lf 129757137707204)) (node (lf 1925347) (lf 9445723832432693313544) (lf 1925347) (lf 1925347))) (node (node (lf 88521357615255) (lf 3162443) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845889723) (lf 131956696973323) (lf 16845889723) (lf 16845889723)) (node (lf 9076798001593970114710) (lf 9298194943326812946490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 130855172161606) (lf 2007267) (lf 2007267)))) (node (node (node (lf 73733) (lf 114852565098911132447113276) (lf 8707854082677108604960) (lf 73733)) (node (lf 11745435815) (lf 3539327) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 1026926277821235264) (lf 35738222010401) (lf 35738222010401)) (node (lf 105785658228184424664186910) (lf 12013649934) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 97317584773263) (lf 141304358969537) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221927) (lf 900827138461597726) (lf 131403519221927) (lf 131403519221927)) (node (lf 98530627489893313900199942) (lf 8412616103305648078876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081079493) (lf 1112511166905303108) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 12416458905) (lf 3440943) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 1135014320964337722) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14966972559) (lf 9150620980841263448104) (lf 14966972559) (lf 14966972559)) (node (lf 132507057627309) (lf 96767358402586) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7010483411371519295630) (lf 3539285) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 1144050657881211000) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711852185) (lf 8412670170690432434248) (lf 16711852185) (lf 16711852185)) (node (lf 8121131061) (lf 140753461313646) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 9597689991) (lf 139104664395965) (lf 8707854091473201627184) (lf 9597689991)) (node (lf 466985) (lf 107215269789760) (lf 466985) (lf 466985)) (node (lf 141300197744829) (lf 1026943870007279712) (lf 141300197744829) (lf 141300197744829)) (node (lf 9371954918371161129118) (lf 13154312260) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10537345171) (lf 9482770506747171569856) (lf 10537345171) (lf 10537345171)) (node (lf 35737416605737) (lf 1026927928699289640) (lf 35737416605737) (lf 35737416605737)) (node (lf 4899528713) (lf 9298275991627431346204) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846534) (lf 103363220307976) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 981886983818403986) (lf 3506487) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 1026930679290298440) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 1080980470344876076) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503584176538181550126) (lf 122056528871456) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10625612834976808796184) (lf 3293535) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665325) (lf 131951865495580) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255168603) (lf 9150620998433449492552) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 8781532962685419290638) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 84122371432583) (lf 141304358985967) (lf 1062957271447371844) (lf 84122371432583)) (node (lf 102266259734690) (lf 878294296514854936) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602264933595545760) (lf 9297915701458217795608) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12987084341976450596896) (lf 16577708126) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5838675991) (lf 3162383) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 1144008871808360492) (lf 106114751766697) (lf 106114751766697)) (node (lf 876635) (lf 8486276985408123666472) (lf 876635) (lf 876635)) (node (lf 1621361843396968488) (lf 8191047997842755108872) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 121508719763613) (lf 3473729) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526425) (lf 1008923977362178134) (lf 12953526425) (lf 12953526425)) (node (lf 2007253) (lf 1080973873409228846) (lf 2007253) (lf 2007253)) (node (lf 141303419363565) (lf 120958896275516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 864783497096069160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68725987057749) (lf 9298276022413756923988) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114361) (lf 8707583863400931000346) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1106053) (lf 70926889607277) (lf 8707745996286051516448) (lf 1106053)) (node (lf 6778429481) (lf 3219847) (lf 6778429481) (lf 6778429481)) (node (lf 17114341567) (lf 1144008873016803372) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976811278492) (lf 1117024664419237990) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 9961593105864873598986) (lf 70926889590881) (lf 8781713137456840015942) (lf 9961593105864873598986)) (node (lf 61027123601455) (lf 954870333855924252) (lf 61027123601455) (lf 61027123601455)) (node (lf 125908377215173) (lf 8264916049926136627228) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1112510066051481648) (lf 1876069) (lf 1876069))) (node (node (lf 1253527) (lf 3211553) (lf 1253527) (lf 1253527)) (node (lf 1532083) (lf 1116999922052169780) (lf 1532083) (lf 1532083)) (node (lf 7449747535) (lf 9371846801737359360040) (lf 7449747535) (lf 7449747535)) (node (lf 68726792429613) (lf 87970459942926) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88521357582479) (lf 3293515) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 1144039662764933220) (lf 35738222026805) (lf 35738222026805)) (node (lf 14430150809) (lf 1080980471687053376) (lf 14430150809) (lf 14430150809)) (node (lf 2023651) (lf 15838576720) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221568645) (lf 141304224768189) (lf 8781713116566119088160) (lf 13221568645)) (node (lf 15503515811) (lf 3309953) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 1026930675867746376) (lf 35737953509409) (lf 35737953509409)) (node (lf 140202833862875) (lf 12013797408) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 96767761850510) (lf 141304224751857) (lf 96767761850510) (lf 96767761850510)) (node (lf 11745419407) (lf 1026927928028200990) (lf 11745419407) (lf 11745419407)) (node (lf 127008023060679) (lf 1080980469271134236) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155788370116) (lf 135802974240838) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 32437673615379) (lf 3244337) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 963877535526600768) (lf 1515671) (lf 1515671)) (node (lf 1513262256791076936) (lf 1135039058768003112) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007368016167084) (lf 10335420442) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8191210140627843072142) (lf 3473751) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 1026904287588679704) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711753881) (lf 9371900862525073948744) (lf 16711753881) (lf 16711753881)) (node (lf 7852564565) (lf 720654011073822734) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10134610055) (lf 9445872513900345000124) (lf 7305793462074738245692) (lf 10134610055)) (node (lf 3825541129) (lf 123154966773827) (lf 3825541129) (lf 3825541129)) (node (lf 106115557171377) (lf 1144037460319125600) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690051153) (lf 13288529990) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14295474329) (lf 3195139) (lf 14295474329) (lf 14295474329)) (node (lf 1369129474381430824) (lf 1135014319756378152) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5436416009) (lf 1080973872335487006) (lf 5436416009) (lf 5436416009)) (node (lf 9076870067985174806694) (lf 120955406614536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 51129505521691) (lf 3440955) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 1135017070347386952) (lf 8120639541) (lf 8120639541)) (node (lf 1531287650685304900) (lf 8486529189186280128556) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507192058031) (lf 103365904662576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10625756967207516209176) (lf 3440993) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 774706006990356510) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846135515) (lf 1144046260170244168) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8707754993589701623822) (lf 974951) (lf 974951)))) (node (node (node (lf 110512261111941) (lf 141304358887615) (lf 8707854102468317904964) (lf 110512261111941)) (node (lf 128655344124066) (lf 954870333587488792) (lf 128655344124066) (lf 128655344124066)) (node (lf 1597507) (lf 9371846792941266337816) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 16577822828) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10671546515) (lf 3293455) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 954870335063883822) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794253) (lf 1080962877890134056) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 792708306576998408) (lf 1925227) (lf 1925227))) (node (node (lf 18144022454295) (lf 3195205) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622809) (lf 1117010368419266646) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1080987067548958766) (lf 16443416773) (lf 16443416773)) (node (lf 140753663541484) (lf 140750105870396) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 106113677861009) (lf 3285391) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298010295745849426076) (lf 1026913083681701928) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12839492374438441861204) (lf 9298185957018279116896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 8191237158922709663770) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 286725) (lf 8523833403) (lf 7231916398394055458848) (lf 286725)) (node (lf 8264866511433774596240) (lf 3424627) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 783720902826508332) (lf 4362592287) (lf 4362592287)) (node (lf 123709890977949) (lf 1144046261780856928) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 6198790635083801870468) (lf 9445881521099734106302) (lf 9445732872617296904260) (lf 6198790635083801870468)) (node (lf 7315365933) (lf 131954482806808) (lf 7315365933) (lf 7315365933)) (node (lf 1614019) (lf 6862945485923151052828) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 17181335680) (lf 15101304993) (lf 15101304993))) (node (node (lf 7895918115861830975622) (lf 3424537) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607889) (lf 1116999921649516590) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794243) (lf 1080969474959999016) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 882780299124572168) (lf 16040960235) (lf 16040960235))) (node (node (lf 34636831121423) (lf 3162439) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 131956428505099) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12618104419007622332438) (lf 9371846808334429126708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007733) (lf 129755526299716) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1335431) (lf 70926889361469) (lf 8191246169420499304480) (lf 1335431)) (node (lf 10773348927599102148612) (lf 3539325) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 17114325167) (lf 864790094165835828) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 1144052859924365436) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 783713206245908614) (lf 14167680482238421270592) (lf 1071978764487606352) (lf 783713206245908614)) (node (lf 91277957943850287122137102) (lf 131954482839580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412670170696942895236) (lf 7895990175650529263644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 891820490371940420) (lf 7315693637) (lf 7315693637))) (node (node (lf 12416458905) (lf 3227941) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 954870335869190202) (lf 12685090997) (lf 12685090997)) (node (lf 7449862223) (lf 8486511172588747358248) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399468076) (lf 9530114062) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 87421577519247) (lf 3260753) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 1144040762276560998) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430052505) (lf 1080989267780206656) (lf 14430052505) (lf 14430052505)) (node (lf 1859795) (lf 130856648556636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2617319431) (lf 141304224719069) (lf 8707746005082144538672) (lf 2617319431)) (node (lf 1384489) (lf 107212988088350) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 1008922874427998292) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140202699612375) (lf 11812134960) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5570256915) (lf 141304224555201) (lf 5570256915) (lf 5570256915)) (node (lf 131403384938639) (lf 878296496611885096) (lf 131403384938639) (lf 131403384938639)) (node (lf 8486466157489704943750) (lf 9150611967044938924060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024071) (lf 999920071542030428) (lf 6913024071) (lf 6913024071))) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 131954483134528) (lf 1564839) (lf 1564839)) (node (lf 5839167571) (lf 1080969475228434476) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 140747824168986) (lf 1957999) (lf 1957999))) (node (node (lf 35736342749209) (lf 3244381) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 810733704497758236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1117015867253129368) (lf 9371954905720602493000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114389) (lf 792711605111881742) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7305658333200028598407) (lf 70927023726687) (lf 891820483728162884) (lf 7305658333200028598407)) (node (lf 96768366002312) (lf 16107307075) (lf 96768366002312) (lf 96768366002312)) (node (lf 141300197728417) (lf 1144039659342381156) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010329633) (lf 2023504) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 954848893111255172) (lf 3547567) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132503030849709) (lf 900827139401121836) (lf 132503030849709) (lf 132503030849709)) (node (lf 13490495625) (lf 1080989265498505246) (lf 13490495625) (lf 13490495625)) (node (lf 8121016361) (lf 5682236760618164142088) (lf 8121016361) (lf 8121016361))) (node (node (lf 103914654638235) (lf 3195197) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 1008922877850550356) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 9371981911925203976236) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 122057602613296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357598865) (lf 3228009) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557073053) (lf 1026907586123563038) (lf 106115557073053) (lf 106115557073053)) (node (lf 14698569883) (lf 8486511196778003169364) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 8707854072781503954958) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 286727) (lf 16980598971) (lf 8781442900588476366880) (lf 286727)) (node (lf 8265006124671490523280) (lf 3375481) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341883) (lf 954857688666898476) (lf 8523341883) (lf 8523341883)) (node (lf 123709890928797) (lf 9150621013826612281444) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 7379454317793767399558) (lf 2105473) (lf 1071965570347958342) (lf 7379454317793767399558)) (node (lf 15906349229) (lf 878288799225069596) (lf 15906349229) (lf 15906349229)) (node (lf 1613893) (lf 8264898035527627112476) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1112518859862933518) (lf 6913040483) (lf 6913040483))) (node (node (lf 1261025489527685128) (lf 3195163) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8855301943827497320592) (lf 878307492533633076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832738501) (lf 7822320299542938452008) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 999873890375827464) (lf 16040943843) (lf 16040943843))) (node (node (lf 52231030431759) (lf 3293511) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845873339) (lf 1135030264486920288) (lf 16845873339) (lf 16845873339)) (node (lf 14967038151) (lf 1080980471284400186) (lf 14967038151) (lf 14967038151)) (node (lf 111830139851395718072385586) (lf 120959567364166) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 114852675792889672658419772) (lf 1071944679627030560) (lf 1597603)) (node (lf 6912548903) (lf 3441023) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 131953878761530) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 16577003528) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 927837191354310790) (lf 141304359002305) (lf 9445732885811436437596) (lf 927837191354310790)) (node (lf 11879702671) (lf 878294296917508126) (lf 11879702671) (lf 11879702671)) (node (lf 56629748359175) (lf 8265006121918684200988) (lf 56629748359175) (lf 56629748359175)) (node (lf 7315693637) (lf 990899676335603763) (lf 7315693637) (lf 7315693637))) (node (node (lf 1515673) (lf 3440941) (lf 1515673) (lf 1515673)) (node (lf 516153) (lf 1035935129162006586) (lf 516153) (lf 516153)) (node (lf 16040714439) (lf 1080989266169593896) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 130851414065166) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 122608365592731) (lf 3391829) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860061) (lf 139654083887171) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101239449) (lf 1135039060378615872) (lf 15101239449) (lf 15101239449)) (node (lf 8389599349) (lf 140752387571806) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 4764852231) (lf 141304224522429) (lf 1062946276331094064) (lf 4764852231)) (node (lf 3288670217) (lf 107214061830190) (lf 3288670217) (lf 3288670217)) (node (lf 96718788228420168508112928) (lf 1008923973939626070) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9371954918371161194702) (lf 16577429564) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1728659) (lf 141303419248833) (lf 1728659) (lf 1728659)) (node (lf 26941189365801) (lf 954870334661230632) (lf 26941189365801) (lf 26941189365801)) (node (lf 40136939708425) (lf 1117024659453181980) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 84671522357256) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 837756402579759250) (lf 3359031) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 954873085252239432) (lf 2023591) (lf 2023591)) (node (lf 14430134419) (lf 9150485875051465343020) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 108862389141536) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 53328528777241) (lf 3162463) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187757) (lf 954848892573876252) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241869907) (lf 9298185943824139583560) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 8117450176030667472910) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9740205152082650513412) (lf 115457138711704186634747998) (lf 8781541999571487998020) (lf 9740205152082650513412)) (node (lf 12550791341) (lf 139651064135806) (lf 12550791341) (lf 12550791341)) (node (lf 141300197630113) (lf 136355549151352) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010214945) (lf 16577691740) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 954862087519273092) (lf 3227913) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751783057) (lf 131954482970668) (lf 106114751783057) (lf 106114751783057)) (node (lf 876623) (lf 7379472340983537303592) (lf 876623) (lf 876623)) (node (lf 6778593321) (lf 8707502788712033533960) (lf 6778593321) (lf 6778593321))) (node (node (lf 121508719730843) (lf 3375425) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622745) (lf 1117009268907638868) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 9372062976718496792620) (lf 1810645) (lf 1810645)) (node (lf 9372026984762365821102) (lf 107764756545596) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 123708011454623) (lf 3244397) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 1144001176435408926) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555817045) (lf 1080990368634028116) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034745) (lf 8781713106670514438158) (lf 8658034745) (lf 8658034745))))) (node (node (node (node (lf 548883) (lf 16846119099) (lf 882793493264105504) (lf 548883)) (node (lf 6778331171) (lf 3506553) (lf 6778331171) (lf 6778331171)) (node (lf 12953575611) (lf 131952939237420) (lf 12953575611) (lf 12953575611)) (node (lf 9298167940976811344076) (lf 1135039062794535012) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 1171471) (lf 70927023808609) (lf 8707863110767084290118) (lf 1171471)) (node (lf 26941189316623) (lf 878304192388087836) (lf 26941189316623) (lf 26941189316623)) (node (lf 11953940559313576148996) (lf 9150341751067296202780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772475619) (lf 999897534305124384) (lf 15772475619) (lf 15772475619))) (node (node (lf 1261038684137005064) (lf 3490077) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 483379) (lf 1026927929504596020) (lf 483379) (lf 483379)) (node (lf 1695823) (lf 1080973873006575656) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 8707863076682223829000) (lf 2056427) (lf 2056427))) (node (node (lf 88521357615247) (lf 3195211) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 131956697751652) (lf 16845856923) (lf 16845856923)) (node (lf 15101255893) (lf 1135039059975962682) (lf 15101255893) (lf 15101255893)) (node (lf 2007251) (lf 140750776959046) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630585349) (lf 114852675792886373586534460) (lf 9445723845626832846880) (lf 4630585349)) (node (lf 11342766215) (lf 3178881) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 131954281414720) (lf 35738221944865) (lf 35738221944865)) (node (lf 105785658228184424664121374) (lf 16577052686) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 97317584773257) (lf 141304358904033) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015240155279) (lf 954870333990141982) (lf 105015240155279) (lf 105015240155279)) (node (lf 98531217785703672605851654) (lf 9150485866255372320796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 1071964470836232243) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 12416393353) (lf 3457327) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 1144021520219095098) (lf 1515699) (lf 1515699)) (node (lf 16040714383) (lf 9298194933431208296488) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590573) (lf 103364428267546) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8191075032088930599054) (lf 3359063) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221912093) (lf 1144052856904466556) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711950537) (lf 1080980472223924296) (lf 16711950537) (lf 16711950537)) (node (lf 8389566565) (lf 7231817309306648477710) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10134560903) (lf 139104127525053) (lf 8781641067768174051376) (lf 10134560903)) (node (lf 335881) (lf 109964250185800) (lf 335881) (lf 335881)) (node (lf 106115691323553) (lf 1035951069262037088) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918370892693662) (lf 16577495108) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 12147957907) (lf 9482770506746634698944) (lf 12147957907) (lf 12147957907)) (node (lf 11215908654132681343016) (lf 1035935127954047016) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436416069) (lf 1080956280149180446) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 107761266884616) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 981886983952621714) (lf 3522871) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543157) (lf 1035937878545055816) (lf 4362543157) (lf 4362543157)) (node (lf 64327672045637) (lf 9298113870836938735660) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192090855) (lf 129753110380576) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10625756950164884652056) (lf 3318163) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 1116978479159509020) (lf 103916399665309) (lf 103916399665309)) (node (lf 6376087579) (lf 9371981927318366765128) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 9445615749340171108366) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 110510650499207) (lf 141304358985951) (lf 1071964470836330564) (lf 110510650499207)) (node (lf 128654538801314) (lf 878297595049787416) (lf 128654538801314) (lf 128654538801314)) (node (lf 9445602264933595480224) (lf 1080958478769815576) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12987084341976316379168) (lf 15838576691) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 5838725143) (lf 3211535) (lf 5838725143) (lf 5838725143)) (node (lf 97318390276241) (lf 1144021519279570988) (lf 97318390276241) (lf 97318390276241)) (node (lf 12175328519692063621130) (lf 1080958479843557416) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1621351947657871400) (lf 8191075019440519381000) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (node (lf 16711688377) (lf 1026938375871692886) (lf 16711688377) (lf 16711688377)) (node (lf 134705007206597) (lf 9150485876150976970798) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 122058407919676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106113677893777) (lf 3162479) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401697964) (lf 900812294115098664) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555767837) (lf 1080987070233313366) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 792718202181648410) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 1204357) (lf 70926889607261) (lf 8781532972581023940640) (lf 1204357)) (node (lf 6778429485) (lf 3375485) (lf 6778429485) (lf 6778429485)) (node (lf 12819325103) (lf 864786795630952494) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 1135039062928752742) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 81605370723245044522893318) (lf 70926889590849) (lf 999920069864292432) (lf 81605370723245044522893318)) (node (lf 61026184060943) (lf 963877533110681628) (lf 61026184060943) (lf 61026184060943)) (node (lf 125908377247941) (lf 8486276978811053899804) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693667) (lf 999895880608145456) (lf 7315693667) (lf 7315693667))) (node (node (lf 88520954929289) (lf 3277089) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 5436465167) (lf 8265096200508301541416) (lf 5436465167) (lf 5436465167)) (node (lf 1639378441399517284) (lf 96766553096206) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 122606352326807) (lf 3342667) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 131956831207435) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101255881) (lf 8412724209487914467392) (lf 15101255881) (lf 15101255881)) (node (lf 2023603) (lf 15972810832) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1613957) (lf 139105067180253) (lf 7231970450385677025328) (lf 1613957)) (node (lf 11745419399) (lf 109964249595915) (lf 11745419399) (lf 11745419399)) (node (lf 70922862534705) (lf 1035937875122503752) (lf 70922862534705) (lf 70922862534705)) (node (lf 140202833862871) (lf 10738393120) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 792721505079378056) (lf 141304224751841) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16040452263) (lf 1035935127282958366) (lf 16040452263) (lf 16040452263)) (node (lf 8486466157489772093634) (lf 8412724189696705167388) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099008066820260036) (lf 1112511167039520838) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 85232590831888008332066826) (lf 3260721) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 1008913531800387648) (lf 2023609) (lf 2023609)) (node (lf 1513262256791076936) (lf 1144046258022760488) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8855504637150434525356) (lf 120956614574106) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8191210140077751713934) (lf 3490135) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 131951597060120) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117015867253227720) (lf 9371909869724328706120) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852564533) (lf 8117288046444081840142) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208351879) (lf 9445872513899808129212) (lf 8117450201319434911804) (lf 11208351879)) (node (lf 97318121824393) (lf 123158389719136) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 1035953268285292644) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010329693) (lf 16577511494) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 12147957893) (lf 3227907) (lf 12147957893) (lf 12147957893)) (node (lf 1369129474381414440) (lf 1144021519011135528) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12101424440460528091144) (lf 9371846796239801221150) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8121016421) (lf 122054918258696) (lf 8121016421) (lf 8121016421))) (node (node (lf 51131384569883) (lf 3473723) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 1144024264971190283) (lf 4362543145) (lf 4362543145)) (node (lf 1531287651155091524) (lf 1080989266438029356) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 140203907735759) (lf 107763951239216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357631641) (lf 3490145) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 783713206245113886) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832853147) (lf 9298276015816687157320) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935)))) (node (node (node (lf 92919001391241) (lf 141304358756543) (lf 8781641078763290329156) (lf 92919001391241)) (node (lf 1417261) (lf 963877532842246168) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 1080987066072563736) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 15972810803) (lf 17248821471) (lf 17248821471))) (node (node (lf 14429642899) (lf 3326223) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833297) (lf 1008913530592428078) (lf 132503030833297) (lf 132503030833297)) (node (lf 1925325) (lf 1080966176425066536) (lf 1925325) (lf 1925325)) (node (lf 7449976939) (lf 8117360100739585015816) (lf 7449976939) (lf 7449976939))) (node (node (lf 18144022454287) (lf 3227973) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 1135024766928781398) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1761367) (lf 9371972905825460846638) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 108864805060676) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 123705863905425) (lf 3309935) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808193998979228) (lf 1035920282936459304) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12839366271999406669852) (lf 1080990369439334496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615723) (lf 891797393983979546) (lf 8389615723) (lf 8389615723)))))))
set_option maxRecDepth 524288 in
private def p44177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236263dc4ff09f20b243b78779145704b4060493189fe13e43fb835310fa0b2486289310edd0a9e287865b09f613e48568ec91d8a424c7f2903309c2018426084c30b1a164c36786d320e231ec86282a70ef21d6c060812d126215cc2e4493189fe13f445e87f70fe60d4c3d5842110310a9e2878ec51d9242b4763888f09fe13e43b78d7510ea21f43d583530f5a1fcc2b883551bb217243f8813706ea0de450780c11e22366468b8a2b059a10141268931054d31ee15d80a305921d74060835319ba04dc0e48c7aa0e302ac3ae8c40a0430b14057501f91b61d8446a4fcf858a02aa759c51b0a223e147e78eb30a22146429d851f0cb613fc27e84f9203e478c3ba887b188219543b780a30b1e3f327e7c5130a22146428d851f0cb613f427c90871fae42047e790690cde477480c4fd78a32147c32d84fd09f219a43358fd720e247748105087a10e19a483d4eb38a26144428c851b0a3a147c32d84ff09f2477c8f38fd1210a41ec8358eb51d6601843ba866b20360b1486280ab0eda1dbc214819d03ce12f4369835323d31fdc2e1494193ae25028f3c5130a22146428f865b09fe13f427c901f23c61dd443d86550ed212f47e69069034619ac80a51e38a3214742c7906ea3bf477c8f151e590f623428f1c51123c3146c7c251df8b32407e28985110a3a147c32d84fd09f21944327887b1fab41fc7ea866b0346407a8eec58f23b7068c32851af807e143c8d751038a26440a8ecc19d03420d4a4f9c66b0a89195e4eb89f28ca7195c2818652a3af14142858650a3ab1d7c3ac850ca2a31f8c211915091131f8c44443dd87ba203c42d51d3807a139c25351d186f609aa47ac8f5143623aa8e7c33d067206fa8e6c67d0c39472e1a68347037d267e4cf84f6a39325f44d1517f883a11ca477ca0d11dd28a68bf8a28a38f23dc8e2ca1d13d9470e2e385c1116247063e387f8a37f107445c8478870f0c5c09d8386a37b0c5c1c351bb945628a23fcc7e106f61fe28dcc5d7031604fa8dbc34908f146d60fb847692fb28744be51b3930e27aa8d8d123092d46be2b584a2a35b262c50688f8a357273c50d89a092ef25dc4bc8a26a35304b40444949942a25224acca2b12b1469e18280bca34b08e436c49478cb21a32471c8e3128e0c928d1c0f70a8e161a8d0c7e30c7e22241a48594a2bb4574192519f8fc21fe28cec133011145363f0914ca337163c3285199826608228cbc5610f5546563e5872d10b1464e09480e4a3231f841bd914ca31f1e8c42e518d884e1db28b6c7cb22d9462e1b9841d060611ca4dbc0e10c3125368bf89b691cf239c4a64325862a0c928c4c7e3101222128c3ca11230b288c4d75183a2e2044a8c0c7e522a945fe5158a0ea2fb238c4ad8384a2f70dac23951798e66217a8bbc9731427285450951758f9621728b9c11522e3239450b516f9012216a8b6c72d10b545ae8a98a108ce310a40da41bb921619c447389e2836f06dc1a481baa2d30bfc3c25167943a24728b2c7cf10b9458e4738976a29f453c08a4907942a241a8b0c7e10f8a455419d87f8a2bf1f843e483710ff145768ab8110a2b7288c4824a0392060442474c8e914061e3a8acd13f1205455e8a98904a2ab1a4c36c51539446251a8a8c8151111253e474894f0669437e19a90df1205453e4838a1512e545363e187f8a2971e941a9496f92de11128a4c13301192426083835291cb23944845147863a1f8c40a87aa865b0c6c1965047a08e208c8225145825a02328a1c40b2283200c1c2c317070944fe51589b6a27b2024443513b8d0e04a489cc173041d218e2ef815090bf218c3c9885e9a1b1f2c43087a10d711b063e68860889b1014226833521be25ba35dc7e5047a1a6436b447b8d761e54360447788f60ce423b4d099a1a341444b8d08a26f0ce41a38268a26b36b471188951c4944ce2bc8618a263066c897c0cd02a144b63e886b6a25722ec20e8888a2530de4135446b88d611641a951278b1e1302892d1110d4e27a64c186f711c323844f4512393de4486506897ea23f0d1c23945898fbe162288ec2a722370cd488cc935142a254a518c489098528065188937940224da136c2390db5099e133833b04d9445e12086930dad445605480ab01160224081842506f24322878c4d521e1444e158876ca22311fc3538037092d443e3538720a21b27f44e4510b88fe1abc01c8496a21308f411d876ca20f1f2c3d55105806a095c03751038e1a1432880c7070a1943fe10a87aaa1fb049407250fb930624ae4eb892aa1f317843d550f7853e026a87ac5e50a1943ce01c824f099e43c6024806e8137024c04d50ef807209443568224a1db0abc05550eb86f20992874c37508f1439e5118a04930f286c4c350e5924a438e50e88eca1c30cd44a290df9456253a86ec5cd0c6d436e027809a81b310a440480d8a1b3286c47a50d7823e0d4a86aca1b1219434e4878a1d11ed249e5068926a1a31aa439050cf8bea1ee441849df93c2277a866c403062e0e7c1c250cb8a8e161206cc7e30c8a22b444440d581aa036401850c98fca08e41a950c7884620541cc50c58a6e02ba861c40703961132860c7e30ece42fe12086dca17b38743718d3aa1771b846ec50b984721b5a85bc59501f6172285ac2f7052537e63ee87df1bf135c620184051ae142ce1ab839d088d) (q (ReplayFast.packedGroup 6 0x1c5c38a87aaa4a7009c13a5251858a486a908c87b242147362ec91cca49f1a1430e524d935624864b68920a13b1434809c7110e1e1eaa7f0d0131fc24272925c4dd23c5488e0d191e0a13b3e4c4158f8ea12f10dc0ec4fe1a026488c7f0909d212e3e3284dc5790c41425e40d851b212e209484d868902e615bc310521784fa009c057509d9036176433e81730c393f8692692231f1a145c28f851d1fc2492c7ee909d0346485a925c51f24963c927f0cf930a3a147c33e84fd2026206c28b882524963f7c7f091e110f607840f5864f0c36166c46a524ba026209428e84fd0a2e068c7cb91e11f29488e911924ca4930dac2385247890e00f427384a4a4473e4c80988252446206c2ec8f970cf648962b78616a447488c28f8f8ca44749349238f8d244a488c7c95225a44a3c92911cf250a3a143c8aa82cd0a2e13bc7ca921702f606b49119248a48f49347c68f930a3a0b3405e9225018201542878f95248e05ec0d6922322aa492a926cf8d0a363e428add099211e149c84550998a3a146c84c49afa2b626ba925c4ef2493443c7bf52478a2e4082922c5e30e221432921c1730c31438e87189eca48317940a9523f842a09f28f0c68323c148f64418654a4771e543d08860a473203c13e523790f61dba91ac7c310c148ce2869231891a1eaa4b3ca1d12cd48be1ba8470a45b197c300522b86e611ca914c5530c05489691481ad244a3d3a914c1591e9e47cc9125013a0263e328aac2851f25404e80990658a3e3c92809d0130a3641940d18f90a0cb3dc428d90651f21247e4fe891ea0cb404c0d6915520ca3d3a913c93b05b54196809817b20ca0b3427792251f261c8c911d2231e7548960ad8f3aa44713c427689eb143624340a082c507024886389921f852609e290eca1d1389486e389876ea4331c4c13e802f0a1947ee01391faa2ab14747ca50138a3e404c79250b18d3a12a2809cf710a2e42c48fe8ed90a36404c8aa8f90a42f0b140565013a0ca404c7cb51558a3a146c83290132162485c341851d0a2e3e5443d86550ca6141c27e850b0bca1f9c7c9851709de13b439189ef13e23e3c79d8a0d13fa057c4bf89c90c0618042a9853b058a02bc3b9801d00be455488884a91efd485e28b8f951f2e481c7c850b1a0ca42c290ac9f1221a1802909c7130a19484633f8654a41f176432a50b1859a145c7a784372162287449d82db052a4836056920b815e482602a80c0a40f176443d867b0ca94196140828320c948160b08600a40713742a251ff84b60b7a809c51f1e4a13bc7c9872313da287449d851723fe404c8fe8ed8a403033443151fd80aa02c40545013a3fa015480980aea3ff13bc7c9872313e227f44b489ed143a24ec28d851d0a2e01a48fe8f951ee23e4421c82db052a02bc012801d004e017c02e91fb02b247fc7c7815f23d63cea8ffc1590d02397c72d85d90caa220c1a981350ade039a8fec2cd018202b4809c29505b610e42219012a3f70f1c8fcc38123ef1c4c13e51f3819a47ae2f28150a16327b427787231f2542b62a282df20e325044d4505b8fce1f8c32c4fe98fce1f8c3274eb38366109c0574e8d86861ea436b4e8b806e1ab412b84c393d2125a153c51f054e47ac26190710a1e3acc745866f215a3fa2745ceb320e2143c26191eb0a3e196c27e84f921623a2c7df8e8d0b1e138482d865100ca018c0d28353026a15cc2e050b19d6641c48f590ad80c2416e27d84f920b53ace838850f098647ac1538eb30a3614ec28e851f215e3f94856866f00c2138481991f30f0a414c62080b123da3c42838d1eb0a36147c838866f21623e128fac175041d47ce27c91f1816a477615d80aaa163196c27e84f90b1e194479181a31e99421e2b687f50b8541c61538f8a9faf068c81044c3a3d60a9c759851b0a76147428f85ed0cd219ac2618fd7210d130e7988061098613ec27c903b20b7138489344c380c2196c27d84f923ba42c427084c320e202d4058905b0f0a3c648f6c25b04ce345a8eec4fd09f247728f5c2a70a3247ac3348f96a3d714648f68f7ea3c7093c0374fd5871a054a153c5190a3e0a9c7ea91eb1e4a143c28c8f8f0a32147432d84fd09f219ac7a791e31f2947be07383e301d547b628785191f1d47ae7ea85191efd244e4fe8912a3cf1de43b74fd5854e147432d84fd09f23f542878f8910f6163c3274fd5854e163c153851d0a3e196c27e84fb09f21944327887b1faa3cbc270806109813f5628e851f1fa9478e0d191e190f619528efc03d011920f641e88490f5544a602d84e3146124c63fb85c6854f146428d853b0a3a147c8f082a712623e440308f2aa10304a47e4c57301cd24c64988f909d8f04a42b980cd007e039a498c57312613b1632b89ca9d2f116c23683529aeb0c8418f80309263196c7d684fb09f2138426085930b1a1f9c26186cf0da624c4190831f18f700fc018493189fe13e44988c7b0fee1fcc1a987ab1aea0b0c3b74d7589fe13f445e8395103131ee2e4813502660d4c22d88d90ef21d748948c7b01763bb47e4825b17ed31ee8ec90c4926321d443e87ab06a61fcc09a85c8854f146428d853b0a3a147c32d84fb09f20a9c335902720723a6474b8fc109c2018426084c30b1a164c36786d320e215cc49885c918f621f4097835298f73a5c74c8c7b06a604dc1ba80c10ef2) (ReplayFast.packedGroup 6 0xcd2480c953066923764a8833481932404064401b91ba006a46fc8df00354a0623f84db0d4e00dc94050db8a4a024c86d5271807a12928e9c48723a546963f291a4a27b1f8c89e518b9172462a895c7e32255445e3f2911684db1f94136511189b64442263c489098d12fe24484be910b1f8c442488d8fc62232443c7e3110d154624585508947121c251488b8fc6222a36cc7e50db142fe3f290be8dbb1f9436e46d58fca1b5285cc7e521711b5e3f286d68db71f9436d44c589121312260c48909811a6e246869a8943121c25044a9890e12a2253c487094d129624384a48b2b1f9c2ca4e8d8a6e49c23cfc79f1d194abe45e91909bf31f646fc52ad816a4aae030853121d94aa64fd89d393fa274a138c02b04e20552953c0b7254b016c092803b2547139404452a192fa23b2899c68722654a7e297850ca2b717748ad51af891213848d751338a1e44ca94ec52d23354a4605a8125242a098412f91d92522081294dc4f90a061862431c0b5032e218c105802501a2115c23480a725330acc1a949ff93ae27fa931c48724c54a5e4338752a3b714d42ec867d23b54a5629b929385761db28eec53723b94a468ec80b508ae0ba41a9805d014d4a3e3548726a51b00f428784870ad6139c251528b88d24a1a944c80f04f54a1e02b805906a54a1636486f2a5070cd44a98a15126a0a92940c49724ff448c39048f392da23ca93ec487235d49ee0b48862a4f313442a0527789a61502048c25721e1023e047801d012149d638982b104ed49ce4158600a1cf0cd43c790e712a149c602f82c7015549be1b5926d86ea039291ac1a706a5456e2ed87aaa14f456c2908523214d351e6a38f5092af0cd44bc8956a003235c91a88d8921f28744874ff3a002057c0b08ff2a00340a40ad9000a4d70dcc238523f8e2a48fa8b3c35300be0af405749c5a2ce2712934cf4b1e6f3cdc0ae8f74a0c7122c286505fa0be208c83150c7863a431a933cb3f169a225c5a45265804a02a2930cfa302be3d02914c1972401489e4098888a44b20ac3914d419a8234ac44b8d42a4470b041a9521580aa00ec04351ff90fa0b243b74969883625a40de4399863a10841cc51f3a3e6056c0b08f3ea3f70b1486251f39ea6057c7994a0589de13b44158a04a1631e8438886d90ee527b6336860093930c741cc497f858a1c4c13b4969867a11c22b3c43705b5075638b87aa8067159c28c8f730ace149428c8f2703aa159c29085190066068c7cd46038e2609e2019c56703aa489429085190a2e47f401989690c063b6a4b4cf9b02b23e640af91f31e79180e3018f9b1f3a145c9038fa1050213bc412872313ea25a44a1c96d128525a614091fe8c0710e428b8f9b242a3e647d0815f2446179479e40338ace14647ce85670066180c91282810a2e13bc91489688c0714642908f9b0a32489428b92071f3a0a0428b84ef0c0625a639189ed13e228744fe893b12d20b6c14a91fb015d180e28c88251f4100ce28b81d523fa159c28c8edb0ace14642908f9b0ace489428c8281244e10e421592291f3a07542b385190a2e13bc276872313da27bc4f88a1d141a27f447689e512fe27247cc86030aa63e84341887b2446141c27e85e3216221843e5825b09aa44448788f81006612a2858c8d50fd2096c26a911121e21bec7c08033216148a628c922910563e72914c5191f31489e29085191f3610e428c92158a2e481c7d051198a921eaa502d2150e45243612d90f083ab159c28c81d51ee513ae502878e878f0b14389921683ab159c29085191f36159c29285191e4e159c28c8f9d0ace14641e38f5109d610dc27784ed050a44640bd81ad02f23e64415872313d627b44f88a1b143a27f4486891d12d2272491481d4a233159c28c85231f3e0b3428b82c5241924664f0891889d705847cc43c78ace0f1c29285191e4e14647ce85190a46196c930867b1ea210dc166851709de0a14275817b035a3e84412872313da287448e90971a8f056c79e44eb88ee4834275815902b6480479e44eb858a42ac3c088251962184c6d743c78ace13ac1e344f1a1aa25921e3c5250a32498479385190bb23d447ce84370a3213bc1428d4702f606b47d088250e4627ac4f689f1143628744fe890d127625a416f82db1cca3cf40ad822d0a46149427884ed078e0f2c18b8359081604fc06291189a8f0a1421b82cd0a46146428b84ef241a195414a8d47104a1c8c4f68a1d244d351e23b90ab0ec2351a275c5670a3213ac7ce5119866a446415444eb8ace149428c926109d63c9a930c5210a323e6a275c567050a13bc9308723244a27b450e893b0a320b3428b84eb240e20ec0d981ad1ea210dc16d8e63052a0e6491041d589e213b479e815b027e0f2c0ea80c30646042407452258a4614647cf44eb8ace13ac91252618ace498440d85210a3248947cd52638af212a2912c5d92449498629285191e4e148428c8f9b09d7143c14285230a32145c27884ef09da13ac7a88f9f1f02481c0bd81ad1e7a056c26686a7221e27ac4f78a1b141a24344bf813f000a125a92fc5ff24bb48744d1525b835a47ca7f0c9ed143a268a6a3c2931a8d159e7f08f7080e7143c2b3407180e600040385259869211c28d8d10f0d4e46c22b3c4870ace185a2bbc4291111159e2bb8567213926ee50a89baa4af123438a850ca4ab))) (q (ReplayFast.packedGroup 6 0x2aa9facacd0dda2d6a163c2c705920d4a9f9c5692741488e15e9222a7e306c40d98352a533109494c50d78cc2435a9f7c5e90a194fb605990eca7d705b40668154a7d3258c3c753e784ae01c29f2c33903714f8e0c185d7027d4f863428616a7bf017402f8352a46b06ac91a53dd8a62122488153db8a8e16142ad918513714f6601f92fd8a224bf29ebc5d102fe4c3c09f53d582564a1a9e9c12f27a304741a9537989124de29e7c91f11f5478609691e0a28b00ec8a253cd82da47829e5c11b06a54f260328352a78f14a40c48098a78b03349e1c03b277f15bc9df53c180764efe09680e68b17162c2a853bd8a2621442bd861ea1eb1c1c87a53bb907e4e849db87aaa35b12dc8d68098a7731c4c87a53b7842a1a6a9dac37304c94ece1558276a76314a40c5809ca75f03943ea80e6a75b203c1cc53ab834614d48fe53a9816214dc74691d923f94e9e0588055274b14dc7e753a38ade03a28f8c53723e112ce29186c909654e86385939f8e121eaa9cec0e5256a039a9cdc2150d794e663bd884b0e814e5e25b8295272b1b0c3b653938c121d0a9c8c70b0e12158a9c7d15b0f561c2c286538d8dd6325a9c5c2c504f94e264aa89d0a70f121c288850ca64b148c99253858b1a15429c1c5e9072e05527e4c03f1f914e06146873ea6ff16d410753638a524d8a9bec58d019e15429bdc26717ed4de6383929ea6ef12dc8d690da81df0c8c074c0ef003e03a29bac5dd0bbe27229b9c70d051a09da9b8c135041d4dbe41f87aaa6db065c057536b8a221acc35a849d22b6187c395850ca6d3179c3d553678a261cec831c851107e456c83187aaa6cb065c96b5081807e42029b1c18b01314d2e25284a3269614329b0c37b04c94d7e01d919ca6bb13349a95319807a4c620efc0b100aa077c0d0819d26b744540435359908a1eaa9abc51326ab212c39d53538d5a125a9a8c0b7269f00f40999318a69b21d42b1534b8bc64d263598562a68f236c46c9345901222329a1c0ab03c202ba9a0c423102a2232945c52325154cfe2758904a67b1a4c36b533b89f2141439f5339815201741a953378ae612a299ac7070eee1cfa96ec52b25b94cce48984f6a66304cc043532f8186050a996c5350ca9158e2b185710f554cae2e88142a1af17342ff41318262435a992c6ad099a4c92994c593020d4c9e35684db092d4c9624b86c912f6261c25b5323807a138c02d9319094a128c04586b3217216742625321883e27224c6c9d313194c7e28886b50e861f34254531d8a224bde01e857325ed4c6e3e6885ca633138c02d8088a62f21ec3275315902e0e62989c0fd020200c2988d0d901314c3e48988fb01314c36343861ca6170d1c1325303a60e010c4769302a613208c393530792fa4442982c02501114c0e127803709b601ba980c6a90ded43d629990f4a5ff272491f52fd8ae6128a97dc4a325f31f4435c52f789ce128a97ad0d3013d4bce02d8030a5e3208c39152ef8b3a1302976c58f097d237e13b827904220e0446f891102854bae9508496a5d31f4c973c36f06594b96099808ea5c7270c2ff52e1a50e021a96fc46f04154b7602190f6a5b702dc2378204a5b311bc05b820ca5af059489752d58892256c4b852d38ee6194c361857f09754b4615780aca59f17344cf52cd8a62018414a80aea59717440a052c98b56083a963c96314694b1601f84a8a5871c8c960c4f50c014afe0b291e09443179451052bd8f8a1a4c35c411f823e445295dc9ff0ea14ae601e805b09c6022a958d0d50ba24ac409f52b7920228ba95ac7d506594ace86a85d102864ac600b8950a5171b2425b527993fe263a93bc457251540860309020a4c7143c01f9262824f010c04c41198232049c1a952518a5e130291ec0b5057614dc05652298a0a09da903c53100c23f3a84dc50f213547fe2988061015d478606680e6a3730a7c86d51a3831628548cdc00d0131449e01580e4a24b1bfc14f8752a22b097c1308352a19714c403080a8a16f14b485b50bb8a6e0f1a85bc5d92335130e23f84c2a167015488a50b18f3642c2745c4db1d15429e3f390b6a133146493c4a3d8a3249da51dc4db2249288e29b91fe944314cc8f04a1d8a6648f250dc7df2345285604a91b8941b14b4893449588fe125224cc47f0931126e23f849a892711fc249449788fe125a1c4c31707110e0e18b83828b0b1f7c2c24a0b8fbe432a3f8c7d90fe1161e3ef858690e71f6c439486f8fb621ba438c7db10e112ee24084ba828b02540a24143812a050a0a0c095028112ce24084b28973120425c44b7890212da504c6df217504fe04a813e813b024c04e409f8126027a04cc093013112d624084b4940f100c85949fd82ca48a24d8c9b1214d278629b92509363146484c49798a66481a4b1c97912c5242e4bc890a933328544cc4901942a24024b6ca15136125ae4b6896a925b25b4496491592da245247fc96d11fd255650e89548037287400d4925943a24924dfc9e1137d26ce4f089b2922f278448b44eb944613aa064ca23019127de5118a2092b7288c4ad49d793ae28f24f3c9fd1475237e50688de939f28344f3498b941a262a4a8ca1b12a1267650d89f69337286c4e7478f94161e3a4ccca070f1d265e504878e89ef266c27b4995933213da4aac99709ed254e4ce84f692a3265427b433592aa) (q (ReplayFast.packedGroup 6 0x109421091f6aab31ff4a6c883113ee28b2a96c56d22b554ae2ec85df2a5a142c2b7861b1096213c42393152ab206fc1a2835122b654dc10a82b12a5555763128a0aaab746ec4ed555986961094a9b55578a3e0272aaac03b01753c1678295531e0e1334785555389b613548334f0589ae134426e8f04aaa3147c2a05535a3921502a98d5352a61553e28584fd0eea1ceaaa6c6e71995552e4ac8a1eaa9314642a055478a16140caa2c7e50fc61da2aa1c0352a83010c037553f804209eaa9ec4dd00865302a63c4d9298d54b6a96953b8ade186aa9cc4d70d4e372a869d3b121a62852a9bd1f7247e0c7c8ad552d8412177c2ee846729c211bc28585031096182442388c1115e23143b4952d0b8554d6a9a8d3b0dde3852a9ac6f10dd634baa99d287011954c668b8dcb0dda3762a97c01f003a041aa96c7e50bb6176428584bd068a456c10a952b852609ea25ec595097a1722a54c5dd0bbe13f42838503058a52a41e3931524410f1e10494e1078d54a637f851d12a1479e43d91e6aa07059ca81552782f615fc31c552582f61942a91c061141954868cd813ea043068c810551f8b9a146c4aa551d8b361302310c04f096d186e30d84fd0c41546e285814d04f954661c98397110d545e044808b046a43aaa8ac8670c6d544e0cf9114896b013c25a5511807a138c859550f8e1a09ea8fec53723f925ae4b589ccaa1b1a2c233820eaa1706941065509824a00ec22b846308d24e7494380cb26b5541e0959505864e03929adc0b726b5540e27f84fd071a54060aa94ff805609eaa7ec049096953ee8e48494a9f30334a7bc38d02a91d16272808d0b52130239ec73d09fe1d12a7ac75d29e7090436b54f1846a09924f1c90b13c553be07a835b0222240c482913f22a616143c48324847700c46ba823b06a5203607981c90229202e405880d0a1953b635e86b925fb00fc27092fca9d7104c43854e98592068405654e7899614faa72c4870a1e1432456c809115a2162a71c8072379538620b89c8a9bf1ee42fd8830a9bb07ec1f18474a9b7018429880aaa9b31ff443854d78f720d841da8324a03b4064411901ca9ab016c26085a30111534e45584270ec244f2a68c7b322e304448b887f0a99f1f3c40789c906720cb2a66c8951bab10242244dcd8eb6222a6e4c4070891346607981109a2b051c1cc4d139b92346468a86df1a2537266e686ed0dce37226e6cdd50dc63732a65c4072993227c1b187f122ef45dc22454c7a2224a0489094c589de530e4d28540a983147c2a09483013552fe3838740a97b2024444522d8b9a48b2a2bc0930316175ca2b8098a9771764299850ca95752ac76a54b9a2b620fc30b54aba9563dc2a5bc7770a6e1db2a5ac51d0a8152ce015802101cd26562408994a963520c86d54af8cba14f2a56c6c9294d52a615787130a6e47c491e850d004e065ca5454aba8f23dcaa54d31523ed529e37b94a591c2263aa51c8671c0d2236214888ca94319a429e54778d0a51daa4fc6fd10361d02a4ec5512741526e4a889eb0e45526628291d70c9e10a44435419a83244baa4bc0b503460832431c16910c55256285873ea9270a5486d54918a161862a47c67b262d52362b0856d27414c5e2999316a6234c44475513182ca44c29cfc7450e7e202c9cf548b8a6a068c054548988de083aa43c46f0625521698889a0a90723fc4d5548192a22682a3fc9a121b2049aa3ec17f013151ee335853e925b24b44fa4995a5161bfc4ca5479806a024484c80c991e626aa00dc01b01922372a34d469096d51de4258616a8eb179c2a854738a7a51c64c589a4a8df14d4328546d8ba22552a35c1a324794cb60d1932ca8d31b8c8785467a75e1eaaa32c2d9013a518e86c8938a8c314a40c4809ca13b122484e50fb80721ab487790fb092d46c623f91b0a8bf4364a19545d804a0232a2dc5e503795166383876ea8af23fc4cf40a58a06029489754558fa60cb2a29c7132715439612b90e4a8a304bc07352bba576254aa27c4971306261449588f3289b0894a25c00f00dd50be01b942ea8934e243195447901e2722a22c2832889439601a86a901224394112541f8072507aa22c6ff28725012a21d0fb04494476205911ca88323cc037543fa53206c4054543d804a03aa879c4cf006e43cc35792eaa81f178ca07543b8bc61784a0a54398cae254aa1bc957143150d601c86af093550ce0278525013126564c58994a32f164c260457b8af6465a8f2c77923c950c68af85c2a85f25f4993542d869a06f2a03c573280d50ae319857f09814276297909ca8530a7c04e50b38a62016c51890b30981509e02d848909ca283287bc52b21ed509614f90db11f2262c9455423813e0a5413c5421826e488aa0fd35d21f643baa0ec58f0dae131a3b1c5d90b1e19e426387630c9d506e40a8423110d50662108154a82f17a42f394158d661ad43d5541391d6261c945541191fe2732a07c7170a195036292940b82fe049aa04c56b280f138425154058d5e4ff29ffc05501664a6488a93fea80719e430b540182f644ba0d3c2af014e069c0d5911506a64ffe0959214a7fb1bfc39053ed80aa4fb29f7c03d090e144493884a30d664e449f78562a79704dc9e55233907e4e8491952e38ba24f8c33090d525c54fee3e586b8a7f3176488153f78a4e254294cc0a92532) (ReplayFast.packedGroup 6 0x4c488a808ead930a2c1c582ad04e95b1e386838b04f150960279424ad8b4f2c04653bf825a4efa8cec05501624672b61c6c909855b060178276ad7f14b428656bd93465aee4be910aad731dc431b52bb8a4e4aeab5bc0d7006152be28d94aead37146cb4d56b580864f1ab59c5cd0c015ac64748a1f106148c62459230ad5f096ca209110ad5b137462056ab80c256fab54c4810b9a14844a856a78eda1dac21487112d4b1914444499589aa2652b51c511266f00fc99b51318bca44c2899c5df02d244caae0c0b52b815a863868276a85714a4a15569f807a138c251563584ae58d2a04c50f281151fe28f947f28f54c560a69314a887510c24b5603849e580ab4ec27f04ed5a6e332853eac1b062429486610b9a5832b4cc58f0b815a5e28f947aad2b14a404c5441a88226129fbc5cd27ed5a4e268928aad231354945568f80aa02cc8ee568da1622722963c1e92b391dc62078807070a4b1c438476b8ee214143b5568b819a053ab44c6bd0a221ae2b43c5910ca15a164459151083a0fea4bbc7fd12ee5332b41c803106149a63df8324a3e747cc93456818c4e157ab3fc5f72b4d59f61dc967b8e3a20bab3cc3692b0559de08181bea29f03cc1b0914f1b9159d607a8110ace71eec192497792ee20bab38c36b2cdf1f3c196566d914656d63da95b4acd7200c8de5669884e222ab33c8952ccb1ff44395663833e06949ad56618fe220c44fb8a10acbf520c9d854c98f5e5322b2ec83d11a9596e427861cacb3201c439404b809601344805657883611d29cbc525272d59563bd884d0e81594e42b8740aca3004404d564f94be00c28bfc377116a45fa8d4c03b2351593643f81a50ca9592e3e287f8a5531d549548630ac1b5834319564991fe2762b23c3e708ed4efe01d945d277d518e04e946305b5591683882daac8710e441388a6ac83094416c54b1a9624262b1fc2d906be0b6a2b3c2810acd53de2ef94f6ac5b211cb16563d898e1664518563b90aa1eaa7eac5df02de3f52a7cc16b29f158e62c986d306a558de14095ceac674b7414f9632ab1714a4ac55635806a5812b19d46305b158c63358542ac5f14243b9532f87024cbab16c83b0f5528f602484d3147958062988061219613040bd857f0c6528f6b008a3cac571b7c60156298e261dcaaf9c061135257cc4ff84f50e9d4bb629692ecac4f163cad752e5816e4b92b12c04f2515497692e8600ac4714240185621825a4852b0fc2bb29b55876a40853caa471224a91561b8096061404c5619883a14d444556178c1a03b2b0ac0270d7628c2048c0350121584e29195c8a4af1b5436d87a1247e495c1a385e51391584602d8a30ac1f1a4c36a560d93b223fc04c560b84ea00ac0aa5609a2a21dcab03d5d7071a03342858154ac0b1374b01c51f00861504b00c0c900dd504e2e8817f028143c602484d5282643c2affc05504c2097c8ec80a6a3eb118c8fa55fd83320812afdc00d027d57e60b09096a42314cc908525b82d6496aafbc17108ce0ffaafac0cb023603aaaf9c531135226844ff899b0c6e18c40bd857f015e131c14a86c30ea957c60fc81e5219557be05781ed015557b60d1858f015e131c32982950d8621943aa55eb8cba57a628d8542854f15041538544abcf119c2318782abcb147428d9084a92b13f4a4a55e3807a129aaf0c317081a255aaefc1892621577629b80612bb71b3c5185469806e268c4d089a512fa261c4779469092d576628e8542abaf0e3413c44b58a4a12d2aeac7070a2652ec913850caba728bc43955d189ae54d4ab05397809e43644c393970135573e21b82deab9b17440ae813ea4e7058433085cd24e5572e7f08720892b00dc26c8494a85717344cd90d90cc24f1c0c48041285512d64c390d9009e12d404c857f2a491ca6289850b0e52187aae4c049096d571e40d871eab8b4384a6b55c381a61542ae0c1a3219556fe24484e1141956f6426873cab771764a3bc51328ed56e61ad81108abf03dc50541178bea1ee42af410f822e0cc408755b78ffa21baadac35d0fe156ce01580d12abe06f29e4c063279156c63e48371065956be2ec852d0c9d48ae180922aab5b04b42e455aba14e16faad4c02b004203aaad3c5470ab556961778276ab47106c0dc833d08e94a7e244929eab430c1ca98468f8d1e439aacfc0610a621302acec37508e9566e5eb8bd30dda2f0aaccc4e10941565e26c853eab2b143c254559385f611da993c039264d56461cf8c26ab1f00f4254558d8a4a12d2ac5c18b024d562628784a0979b2f345e7849117a5561e42b88550d6d56160bb80e8ab071ecc3f855818c1a1f3442c557f8c8a55f6214888a9fa71ab43548fd2aaf71f641b480f312014c46021931100dd55ae18e831b2ad54f6e31393daaaf3431c3b74975926e25d2abbd0c70ee555d60b98579007e03b2ab9c51f013538c626b84dd1c610f1e09483c6aae30afc1618352aadf05d4ab6c84f0c3555ae0ba8467109e0fe2ab3c2511a5d468e86a90d90a52468aab0c6a709ae125aa9bc775297d54ae68a94e104190f1e0b983c6a9531f9c3f085c281ff03fc01843c78bba177c281952b058a559cab594a9078e212caa793152ac254daab5c84f2a7555a636784c69d1711fc74555678a16140c3f287e30ee5559614182811ef1558e07e8030aac3211c3e8861aaabf)))) (q (q (ReplayFast.packedGroup 6 0x49fabdfc0392f7b094426157bbad36509c7b357b98c962352966c17b2599425e0ad9096836706ccbdbc2c923fd5e062989780af6b135c2668ebca44b0a1491252658a6a06b49328156885f10bc26b9792885f10bcbce51f9802a0844491d1f9028910be26b8f631f3a01542648531098210bc4c1892b0cae509c2c982832da62e548778f9f0dfa0844162827723fe47dc4918292af5f1744bd757a388865e8c98457b38cb2168c32a549b8dfe526abd8d7a30e4d5ebe0ae85fea88b11fca2257ad812a1744b1897abaa522682bd4d63125622682bd3c5df0c3d5e960c185d70c65004e493801304495e8e16f97a1a38a24eabcfc95b11b95db6af0878ea89317343309448a96f0254bb6520d8bca52da887c38d07f52e5635782830e4110be21785312f3910be26b97932f3a135c03084c9098215fc518848f08fe3d447ce8f630d4e509c2c98f9b050650d4128847b0aa65e7c149842f0efe3e7c6978b952da61bfc11c826513d604dc1b693f72b0a3e62217c39b04a20a0c3a382c5241a05ec21790ef042247dc491d55f0c770e340dc442f8d4e248c493899b13de24f4887872705be13bc27a87b9088610bc319863b0bea5562bcfc55319e6357c11c877f0eae0994162813706da56a413b414b8842052c0dc579d89ae5e72785c4cd09b63c2abcec4cd1f195e6e6ac85971aa95e66ae68f3caf2f110c16f55cbab9657a2bcac1610cc249cc4e29096af27136c76d5791aa5a186442a915aaf1f54b4423915aaa5b1874a96861aa7d7177c9f5578d8cda5e2e21d81d8af1352dc0bc57878fc61f9c0d18658af0b12242748a56af0713f42858740a533017c94c57818fca1f9c03084c6aeff065c0a947298a261cf43948742aefb02d415b81a1014d5dee2e885cd1de93c6632e86691e3148560929214820302d415d974529d21c1c29b87770ede040418787a508de2222b97c29110ae1cf29c0c70d27014ffe322864b0b8506c602e81b10b22032c08e8106a0771974334903aa16742cc05994db056e0acc86585310912015401d972f242a35d409593ff2e7e558e3f284c6a16702cca6d82b7219614c4b47805504c242cc03e8a3109821e7c08190c8a167098405994db056e0acc865853109125a3c02a8d7521665cfc26387e50d76558abbcc2912ca54e3e289938eaeef144c39d850b0c2d5c9627c9724aeeb147429e54698a320124a3457738ef614d415d8707246d5dc6b8f969aaedf146cbb6c5d712a15dae2e885cd20055da6059812d242a0984a1fc53500aa02cca1f57678bae060c0a057658e1a0abc13c57638e1a0abcaeb576186360c741fe575f86420c740aa50af8cca19bc857575d89961502badc4d70a815d662659548a6cb140c9b2575782f6219431b57558bbe53e2ba9c05501624d7a990c27b264209daaf4c6652bd15d468e48544ae0b1c34b82574f8056053aba6c4fd2e97142c3a1574989922832ba3c9a32bd55d1629a81a301595d0e29a80aea96f03340ab533989f214143a151d98f261e8435e430da3b24ce2080c2bb0a6e1c1ca5b91dd0ede0c3418780ad020210a41b990c8ae83158430f573f8fce040c1a9573d909a52f2b9dc36b2cad5ce6186830f06e609a2b9bc46b06155cd6386939b04f54a5e2939296ae67135cb66556380aa445403e9562ae631f2c35e572f82364852b96c86718e55caeb5489a0ae53125c8e494aeae0713bcb8156f3816e5bca08fc0b7023d510e01c944292ef22544bb55ff816257faa2bc52928ad4f5e0ae93d6a567025495952b1812a4ac2b42d1892d0959fe3e0967eacfb1edcb3e514f838e453aaefc5292bbd56cead981b68e8b016c3a254d186d2534268cc35b1a31532e3d794caa9ab1394a6a57278a3a5282992c03926494b8e0ae92e2a83b14b4a0e47638a5a1d8aa09c15d28255936341964caaa71374aa955078076541a1e3c689078d53761b594dca96f0aeca5b535d80724d72b63c28f2d8d4b1e20d92c6abeb00ecafa56678812599a310c5250c4159662079658aad314bcab4556f8d1255baa67c3d9299d538e20794e2a9d314dca74458b8bc2162aa03c03f280d28860cd8a20a4ff49fc24b4eb38a6a3acab38c3e52ce14ede38a93b6ae4b14143a05723ae3e1502b29c5132ca50c4e05b846306255c86266928aae3f472424b540182b25002b8ec4d72dda52d29e2c16d27895c6e07c81bcae3314b424493f8ae2f177c0b4861cae2b110c16d571388320b2ab88c8572d9d5c3e28f95d0ae1b144c42b970b8e1a1d02b84c4d729695c1e2e68632ae0b0e34a7f814eae07173432e874b2bd65c068d58636adff135c9a956f580b613948a284890076033401882332de95bf632f9514833305940cc968b082e0822b7dc7d30d6d5be626b96ee941b122450656f7848e4512b7ac03b019a4d7c0928165016e0234072836d04c95bce01d95fda6be04940b2811f24ee57f28f0c03b23c15bc615895d6addf52bcb76c9a312fa4d4ab75c03b024a4afa18cc319062e4caa8c6d18d0ed15ba624496e7819a585401856e58d2642e2a82c1192a095b8e14a95d6adc314a40c5930eadbf19f430c56dd89ca4512b6dc6690a855b661ec95b0a40305b490056d789c649c2b6ac5dd28295b4e1419404ada31764a0156cf8bbe05bc30f56cd8a3a4d74b65d1c90a79047eb658089023e022ab65c05900ae) (q (ReplayFast.packedGroup 6 0x1302c42c3d904f547d63438133016e47d2c41c1732a75620637f871eb0ff1f8c3b5587d8b9a17f2c3dc32706a55eaebd594b4b0f31a1cc1e587789ea17f2a51c12902e615bca51953aafdf1abcbf7910ab0eb1abc4128726b0e7268c8e29800b0e304ccc37c171041d61b63f087e311b161ae0cd8167071a4902b1cc52f11b6235c3fb887d27921304b1c8a30b0d34f2450658678aa653eea7d8540a273049489c457789124a7c3b794bb0bba15dac32c12f0aea1722c31c06109814e56162939493db208c4f658618fb61f743a7585f8bbe05bc30e57a782da5e9a0eac27d247e0752a9ac51d2a695ace33096b2b0bb08d48e8585b82da186ac2cc1770c3555b60bb956cb0af1a2c46b585588ce059c10458538806439ac08c0cb302154ee343953ab0a304a434381730c360824b3880e8947b04a42b78a3cb09f03049d254b78a4252dac26c25b21e1612e91a91feb093052c13e5847899a423a2eac7050baa2542c22c2410db554be2c8952eb0871f2c35f584190e6556c339582f8a3a60bac1fc12d0ade1722c1ec1750c3560ee1b58352b0731ab4a2158378afe16fabc9c66f0a894aee18e831f23ed3f3e04a85d72575145e19380e8885f3f3c28b842f09925d4cbc9583582d20822c19c527296d60c633e85d9143924464889121264d49fe29a81a3015d43ce8798eda9f9f145c2178f9d1ec649fc7e78edaa1e743cc7c6527f80aa02c49d2927eb05f1bfc3a858079d8a1c9abdfc57f02f65c1a4f2d10b0d5e0a1c4f256af9fc214f2b46c6a708f63182983d0c72d19476e3f387e30ca54086142882b0e4d279641597ee8a2f135c4f28f69085e476cbfe85170a3a146428d8f6b1ec240847b352a58d921bda8edc42f13ca3da476993ab1ece146cbdf51718cd2151251ec17301cd27969528037085e476c51e89e500825aba4f2c42f254a476c51e8037305e145c28e85190a3627947d68f950b1e601a4f2c51b09de070498388ed134627942a298310cd200dc88886a704b6260c37d806f00e2195c1b480450e3e20a48b858319fae3e8ac17d2a5085e476cbfe8a3ca8d320ac0af8600947b3e9451e80611f261464a344a3d947a145c28e85190a363ec47c98fab0b1e068c3408653098e1d9c0574a3d947a3eacaf6d4c3295d28f612780370a6a068c34080af058a3ec4a5a8a3d13523e4c4ff95eca8d351a4bad51dba54a10bca6291db1f56146cc16c5412987268c4be9352a3b7476c2bf858f1f261464a7e898b29853f5e29a8fd6a54b4a94a628ee0b05722bc89e5829832e49eac13c3ff04de0fe2c12c5ab01d15f9e9d3877ea54b4a94353848f08f610bc05893a72fcd608e7f08726b043106423953a98fc2171a952c42f27524eac7d58fa50cba146c05892a51f265b2c9ae53a9885e02c40998687275205cc90a913b0ade0dcc30d94a3acde03a29d4c68702664eac7d58e791cfa02c40ba8207041e0684233845f1f664ea43318fb10f02222ca51581f819600c2c07c17b240145f68be88dcafe71bfc2918950a8971bfc29189549f9f00dc88586af0506093c4c2944311e6512a49fc91f127d10bebf9842f1f9e3e747b1927fa4fe3e7a8fcc41d111525ae2b2980e879725ac1e54fcfa3f20304bf98f631db600dc217981f130a23cc8f185371f9d607e8fc97f31db644447ce4fcf80823f3ab5ed6bd2d356076030981b8b1e131c3618e8ab033219cc0bc1830bae18dac0ac6d3098d604e28d95d0b02303340dc580f819e162ac06c537058a2784bab80aeb017488c13b5809a85e23b2c03c6a704b6131c36184c28ec712243b1578f8ade1a14bc78618afe30254bf858058cba3bdac01c0610b1e131ac00c6ff0e45500e2ec881b28055ffe142882b2587058496157f982ba050a3b1c76329755fce8fc97ff1da600dcbf998012ff23daac00d7ff23f23b4cbf980c1058a536c7b080370a325742bffc42f298a5fcabfec0372ba15fee01b97f98a3a5742bfbc54721cd5fd698389a2aedf0254bb757f3a3f203042178ee12fe63ec4a5a942f13455fce77080371ed2093c51e92071f255efeb5e8540af77142ca7c56298a6e1f8c3f282c52c5147e6bdd91f91ec55b4e4328772924700ac0618922a83f02542eb93892f4947e6bf997bb00aa10bc88586af1306195cb698f9f0a6e47e47c684e514621b0cbdf51f9af765fcc217910b1306195cb698f9f00aa0b14862817b1ea2442c4c186572da63e7c4a0828304a2507c8fc82df04223cf421b91f7071a3dca8fcd10b12f6435414180392362507c27a91f8afe75eec7ce57f18ba254a293fc6ff24fd5fbe4c186570e4d5fb620d83e708e15f0635797c0a4ff00e4357828324fd5fae190831b01d55fa63359052afcf1dfc63057c390f65f0abf2c5412fc741c416c535380724d4abf0c26d18d15f7e3768c6eafbb243cae657c38cfe2362bddd7c32f765f5c7c9411b8076046c06580e6afb701548fd57d982560c9cac257d7a1325f568e4935cafa70d1c0dc57d182d6055267dc2d505a233eabe7c0f906a55f0ebdd97c31ec25f3628c97cb80725742be4c11b0196041abe3c0ab0a02141429a803104fa029c0a5c0fd02955f160c19096af7710bcbdd8f5700721ab4bb894271f555eee21797c31e92442c89089a52f755f0e21794c4a2d745acada54c5a21600e435782832242531493f57c18dfe) (ReplayFast.packedGroup 6 0x48ca999c5d726665d9ac8fd51f134652bac39d3fd0cae626a785c66b105661cc29e4f0789563c2c26a8f06b1bb034cc6e591d8caa165c32c591b835a02baa37c5e5035a51ba2c5c0d30b1558ee289963aab8f1a74ae357778ad61a143bd884b28ee5ddcb6ac5db2da95a460249690b2331c349c359179dbe21947678535035a1962c8ac53527f16426a5a89a3238a62be35493fcaed319bc2a157639f16219c7c252b7aec64adcbb2c0b31db55d8e05995ff1e0d5a3e1489762ac270334be8560b8ba205744f654a7a94e57224cac0490a462652affc03504ae43c2a5bcc732afe2fa29f6c82331014ade02493249d770a2caeb4c5f8d92135412b86a9294e584a21ac2871edd0b862ef816f2c15069e21a92b68167069c059968f1d0902ce17080b3139300f4273919c81670b840d389c90166645473a40b3af02397c059805509a21b24720803d0fca199427393ed0112370427c85af0945272673381a685c3069c17089c9322a3ad24e4c1a705c25e0475487e30f3a1e443f280b30d7a1b2462f8c6d18d21aa44338f870ef63aea0d3c0b300aa27240d3492d925a1c820d3c1a705c25a3c7c441a7834e015401d8d750a024fb2859c487007a35d20efc6a918c1069e0ef90b305c2015405981a72352139c7bf5291855e628a90ac28d2ec9077e01d805501665df4092935f242a4a4488a95ff03be0ba4be4859f0419069e02a80b3034e272627391a8834f0b847a680550166069c79c91a92ed213247c294b70dfe27247c354b79f02199424094b72ee9069e02a80b3315e097c0d349c9825a02cc02a82af014e0a34bb28421139152dea5b89a0b20b05ec31958fdaf4a24544ec58fb93525dd2b8ec03d09ce5c729ccc50509f24e62aa4d54928e24a2ab8ed3cb01114a9626892a4ad871aa4c80543f95c2087457552299fc24ff2249c5f309251a56c8186f685c31a54b4792291d023a1401d805501660abc053943f2d1e48a4059805505c23ec415780ab0a6a3eb47cf910b22422694b4d8f58a87f077c9485229a1660b840598695287e485412396c3287e02cc90a8261216663f417093ab0d2a5c7409290b324515c767c98fab1f4a00e4c7d543f85c21a5485998af048e50fcb61cf9d0d4e3e3401c96c2a87f5c74a1f5903939e2692b8ed9150a3a1a548859121134a14f44c1892b2f8209fc4bd86af00721bfcc57825f04c2091c01d90b308fe0154059968f3206642c9f682af2f8e14140538211063e09e491a8227084264141918353306657d42b78fa2a87f62bc13082e10d2a39e473e943f3211423626b84cd21194d6e01c971ca453015405982af014e06749f6850529161abcbbe80392f8209fc9148021010e4d6c12396c31cbd54d6a9a910ab2133d5cc848faaaf8300e4be059158a6a4fb24e4c03b27da0a34bb2991100560854a6789c8b2271e7435e5911855e4dcab98c48d09f614243a097310e7d643e7a7866b1f1d640e01c8e5f1c82640c73a590d8d5a5b0ac2fc4f50c6d0b869f6848f00aa62bc12f985f056e0b82c2fc48f016662bc130812d0a0a00ec02a80a7051a4dccbb2802b042a533c210985f1393272499c4695a1665e72170c03b0a0235d413082e105da1a52c85c66b0cba3d52c84d35322422694b4d59078a3a146c7d6590580723cec7998f451e823cf4c81c6652d9964066ae8cf30dce3582c7fc523256163f68fa94a2b1f71974b6658f98b86176c2ca52d982661a2c96c518f8f2e463ac0fc17727855b3e42b85132d9e16acb1d46958a024cecb9287cb0d7a1e7434a981f06a563de08184c6b1eb26a4c79c9ff0e9d63c62b79476b0bf09e40a395d72739272640789c8a99f1af43e987d12b512726a6789c907be0392914d3ed055e48a2b1dc85730bd210e421963aa15f19ac85758ef8cda427ac76c28b04ed452e3cd914ab1d715a406780e6b1d337646e986e71a2d490e2899242b1cf05c442b953aadbb016cb6e58e5a8b60552c71c3ed01d563863619112b1bf013c99258dd8ac215428cdc17f23365732c6dc56f2ad9632e1918226a513540c944873ea9cf1464a73560b871a582a944c70d31953c6602d84e5011a1fe42e44f15a5124c82788cf191e22198c78a58d9851a1d02b6fc5d902e65b7ac6bc17108c6083ac6ac82724595a6634096989f73060c7dc58d3ab621722adec2912b796346285861e9fdb14747f658cf85f20bb413b58cd842609f2302c8270c09632e1c6874110a65cd2c64c0cd318f059407258c58d3a4e02a33c21501f2519ac61c17f2b99630615696c6b17f1794a7c5751aea2125ac5ec513270162ee42b85130e8552ce38680e9299e52cc13d545f82f6517ac5cc52b0bae062ca8a58b790ae1ca2c5ac18928654f5601d808b27aa023ac59c41d0edd62b6ad880ea856b0ad4c5658b182d644bac57c0b32c41444e3899112b15b0ae41a954f782de53dac55c28b314560ee18d983ab1530ac48fb53178cfe4c5ac53c87b24370ac490d58a5a4ea009c86258a3a9f2142caeb58a1855e47fac4fd1bb10e55d16232830aa92f135c785548b863a0c7c13e4469816a5d1415b86810346476ca45805f0a6a04641868469292d6276c1789ff313726a4a5a5899816a625e1579744b12b198c29e58938a522542c48c8233001623e1128211311b0a2c93a588b804e0084044588980b61312c43c551004a))) (q (ReplayFast.packedGroup 6 0x1ce409382cd186e2d1c060807724e236642658e528293396c0938e3d086e543c38682cd06820cdc2388c350292359c06041498a62122418e831b2816309c61590cb0e720e9c28684350c1605240bc4c35aa1e0d0419b847106860c6c05e940b0e6e30d46b382631e155fd613f950eafbb0a3ca87c31f063a543abeac4d929895e9e21b8a98aedb0d0c1a0831f063a09d413d87130595502e18e831b184e30ac1d48c389e172fd410e8c26824f39147858e3d2f4e049c71a4e3991de4412093d40b063a38e4bb193eb0a3e39ac09390d92fa1049e28f9433024e5f52a05c51f281639acbb6851f2fa32684b18540b86820d1409c81b51cf205fc28f97a91d025f44a0594332fab38ac6b38e5aafa343649e897ad93425762bd4c31f063a62a29e8d0d9134223dc8e2865b0cde19947438e7312f2176494e8e811cb61bfca5a84cb09924f4472957a7ab8e3912979c17725e55db686c90d523355d8e0bd831d064238d471c818902ae1794739545b86820d1418e8321029e516cbaf5761a84e38aab5ec4c927b1571e18f831d051a543aac4c29523ed3c2e7858e3caadb15ccbf554038e7a206c30052f390ae5d82785cf0b1c894b3628993789e170c7c18e92cd1cf2035478552cd863e6442959c77908ca21ec33f88d6a4cb0aec29b87070eee1db2785ce81057647da783c4dd1c55386618f832109124bca6b3c489063e0c8401d92f2979715bc2ff4bc98bca49925e3c055216525260b7825c8bff00ec09697ea80f7016c859407780ee01ec6ba44858f765a0a241c949064910d618e831b17922f1c1ce8bca84bb177cbaf417d8a264e7c428873c81ab36ac05986ff01aa147421a8d671db2397472c8e191e0e3e3cc879631134626844d2921d11de13747858f7124b63cecbf885d102ba5d949598009090a004424185ff0c0205f4401806f0f720974126976c9e1702cc76c84dd0a3a0a1c7854f078a3a1bfc93e857924c6143c264869d0a82268c8e294030e3d386676c851d2ffa3dfa6b3c43501aa36ac0598ed91f2257a44d089a511de359c7bf8e191e0e3e3a948c4dd22093866af489a11336268c8e286650a3a1bfc2bc92630a1e1a7438f881b2f4e3cec94881830bae056431b861b10ce1a147cb4d6781663b645a2d7f52bd110d606a8061086a2d14adf80b31dae11fc26b8e191dba571c3358ecf1ace5dd25a2c43500c20354adf8e192b8e0184298851d141a163c26484c70a821b0c4d1897d259a2d148888f82a59b444479c4b458cd62d1270cc0610a621bfc28e8a0d0b1e19e426484c72b5e1504361886531e910d606a87471c3202cc21a8ed71dbe135cb5e44358a3a56249668435134a23bc4d0851d2ffa3e0c783c4dd0b9a5b9c88244358a3a4b3433295891342266c4d191c50dfe15bc21a97fb1e72060c2eb92910c6e056cbb1956d1edd10d628e98af2ffa3c1c21a52cdaffa3e125a2c15d0a3a1bfcbb297ad259a05ec0e390cb23fe51d41778b44aecb0574bd456e780160044a945589abd252d426c8f8481ab36ac7c680b301aa3b6a70cc03f00c214c4244958881ab386406a541f9236075a948d0d53066005c9f14e19807e018429884890dfe1d1c8d795bf09c23e647cd98630a4e15fc70c96e71e7938663308183283e5e9400b97dd13a10e4606683912fa103567c0847f00c214c437f871922221a9c94084db130625ec13f865711c2620440d80d51f3220ac7b98e1930363e6a70cd83325223cf206ac0610a6212243a3856f1c32163c33c84c70c361b0c35d86f301aa5ba63f485c29c3315bc7c0847f0e8e3e6cc198f3d02da4fac30d934108f61a147d0877d10ce3862b66c2e523fd571e0d698a0a8eb51d486555898ae613842538a312c2a4cf488b8031068e60448ff54ab8a621384030803f2dd14f46287856b27a25b42a3ac2f323fd4f46ae39588a59b57644d489ab124227fc0eb92cd305d4d2647489ad0ab94ade34b86d6a5171f4c3d550a9a14a19848544f07855e0a2c1704e018b1a63726d5c855016657fc7684d67afe2268242ad5ff10aa1344bb248559e0e57fc95b80b31c5e38ac36488551dba19acbba89a31352268448789ff130e4a2c259800b001a15fc6b38ee10a224854c889337070200ac6d58ecf0ba25fe26d5c39726920e5ca3a94149acf148c24086ff28965fc43a7951f0b96645a42ac0b30d9238ac71784ab0e8e49f42bc92630a1e583c42a8ee1324a1acc35a92331daa456c76f98f10cca3b9490a99110876219c9a08e211c0236ac39685b9082e187ca6e95a890ab02cc255874724c6583c6b3850f0af238ac7178719050e52ac0bb82af27a2142c38a861f10aa1ae26b3d2630d3a143c2bc86c9016638ac71798731dc2649435986b524663b548ad8edf31e21994772843b31f6219c4eb88a710360a3490a97a7218e359a95bd5ff2ec93c1e05992b709a23c1a95bd6cd2bfe4adc0598ed71dba19acbea9774b06f209c21d88a6ad9b57fc05992b71dae134425584e926ba00e436486ad2d9a260c4bd865b11c2261c37984b30ade1fa4c1b52338a6a48cac93c2af315563ce407885c931f63cc4c759258a22121c0bb885724fa15e4931936b3247140c30f53d1851663b413c802b0042084c1c580ed01ce0c9c9e85921b222533e10a94ceaadb1a14ab652338bb219e47f485d90a2615bc4b596d110a2) (q (ReplayFast.packedGroup 6 0x254404c85cb2a4966f647f96b4aaa3013c26895512d2566ee0c49428b373147c4bd912121b2261c4d299b7a8665634313853eb36b45443b559b39ede3dccbe68f70b3630ac430159af846600c2cd6c811110966ae0bb98b6a69714b4adf84e12696019495b92ecab5b15ccad659a98a3a58c2cd3c2350595446e88d82a2a20314dc88055af8d1254be425861a8ce319e42ec858f141a4a74ad780630ce149de09992e504c2097c93b81a5033e5cfc9d49114a4ef4b9409980b723b6083493b8457011254bc88a549189fe524207ed151085206dc0de922701fa0552114c61307d6217a111c70d04f101b601a806c800f08a40038222b34b205c99059a384a2095c77f47a78f4e1e842f54725a43a471439259a1a9ba03aa89bd1370621667eccf8d2f0dbe34caccfc6ed0dce3832ccec3470672098accdc18b2621666628f98f52d2d665e2b796deb32b1c1c2999386b32719ac90159918e2655b262ac47b18a9663e288969eaf5b0004ae85529aa525eb2cc6d15f0b91662e4ac8642b31343f42b781730d0e046cc75859528615546a389550b30f217c62d5229a4525762cc2c50b272d660e2b696d0b30300ac0ab42c985924312c04d8092a81552e401882f2a9646f26b0c36d2cdd20de11a8d60906720cc3c38836b2ff1d9c88b597d86360db41a95345883607bc0de444f884e4d12225c44f065e112ac10c8b1327d44d6c6e9135304236c2cbdd69b29064f1acbcd3c7290657a2cbbc06129b649fc06058a98a1e62a2c9bc03d09c6016c04653718d164dc2c6ec865326d12161d48484ad2b0d84b4a5731890e5cc2c52c2c5314961963fa9864b0a315bcc2857ed83c65fb2b82c28f2e0940ee335903aa24b14ac892571586ee5c52a0cc0cd2831190e20786429acf00ec6b355118bb66372700c5e71c012f1e5e39510ab7b1decade5831834a60c2be4c0572f915bc638996f0af0f14d4bc34e9580ee3a52760c7391d81237e04a88dea5a714cc969536b890e4daa954c527255157ce29395f2b2eb2044286597389ba52bacb8c4e1025215ccb4c596f8b461962cb6c5e5035a4842cb5c03f025215cc95f596989ca46a2cb3c51f3059659628f8043290a565acb1c6271eed4dde027887b0a661dbc3b482950d864ddacb0c529012643644a88011278d4dc62369370afe71204bf951e78a66479a0d7c1af07264832cafc2c5035a5d0ac2bc46f30ad4bbeb6b95e309f24bbacaec25121321aa4c8192a4b1eb268cc7a89a0b05b135cc16595b8072135ccac51e3806a478acacc6ad2ea1550e1279542b2af147cbfe594b8a6e652acaac4e126f5654e4d288ef252150e637f943927f9471e8e391b8b2a3165cacf594f88863df2ca6c5050e75652e9d28713058a009c014850d015a4c548fb54298a5650a2ca4c75d222d5bc614596f0b28f00f4273808889271a9c37f847f238a25f44aa84933101651628f95d100025302982c01f260908160928171040949e6b12927932871b2437f85230ea165061f383d104f564fe3b08427110d64f600f8025011564ee37f9456b26f44d4c109936b2731094165582191326082c9bc8911b5d608644f8e269ac31094b9f4d5d85d20dccc104d4b9aba352c3728d60b26b0bb4a785933ac2a09eac98c45f041d64be2ef816d0c311d963b28241256d0e462f48390a49f212c927592da8aa1ceaa9dc5950b8544ee89d817321fa59c4a9d592b8992171238ac03d24e2128c3e88714b25314cc3b9876d10f61e12c8bc42f0175580e385850500b65a7cb0185490981643e05a8daaa697121c00e934aa4835e2492056bf8bca1224b5f58fba3b21ceac7ac90f21b2466ac63c05b14625b9404558a98af25b7ac53c70d0e2b1c5435c589b8dfe489293dc19b24f561ceadf801d2811618e0d68654b07b14ccc5357f980424c82bfac66b2c62268c90e91c52ffd5d8eb6b92f92d3d5d0e02a97428d3308f434c86d8a58305fca194725a5821c92baec32502c6245c4a557159196467ab4ac1c71b915916384869aaa3b16c4a8e52a1a5424d4ab01d4152dad55b6243850f2975522e05584250151190e40383848c7b190c31e850ca817144c425953699bb370c66e86291bb94f460219694a57701dc755523780c214c451850fd82e604a49d1494980760c6c1908125318d1ce64a487391ca53c2e18d8321232539e601d90fc8e7339e4ae387389c6314cc91b4c3590ae60f239ccc351cf2252401c8e312a1e1ce413f82951c563914785824f0c160b64740894131354826a5a948325b93c2e72296031c6909760b4825c9c7b1c1c28994ba9acf0494bf54c3586860cdc13296dd2fae396a613c0b3085d252601f8077025255b239cc70d291510d614a92ba824f15ac30b4077824e0b3403b8435085e0d0c19b8e530e722f1c0608e2b04c6093c3bf8c008e7310d4305c31f063a514a21ac127063e0c7421a82951c6a0a7c8fb8e80886b01dc73c8127059a5db413f8341068a38f471a851f0c16518c04e843721b239344d096310a8639ac21a93d08c1738d40bf9762886b25240da4077afba01da050c537014243121d3d0712e29052692681d88143482405640779c9a052428c81271c7a10dc18f870d063a09f414a82cd06820cdc23897f500ee502c06080bd014242cc72996452eb901de0a481271c7a10dca8782cd06820cdc23887370e66) (ReplayFast.packedGroup 6 0xf941f0974d07c60f34618820103fa07a4229846702a6343cc1d87e10fce2f8c7498ecb17a22f5a618c14f07ca0f8439e83e301c266ac6238c31179e0c1c0604c31945632dc0a783e507c21cf41e6836f1e6e30c465f4f378e7a233cba6933908363322623c14f07c20384cd58a2b188e3716737983a9a8b311c23c4cc9b2de1a32623c4192d8d30ce17893729457053c1f283e114561cf41e68c3185e2088a616c34f25312f0e28d982c94572f0c0fe8a2a978733240a783e507c2384c99c873d07c60f341cd836f1a8a04b407098b701be035c5e18d9317e7017c6e24bc38e7a0d1c65f8719179e668c5e18c0517f2300c5fd8bf317b61ecc44e840d0276552a5f5c2571da52f3e6238bce97a32fac616813b17a222745ec4c2d986622746164beb97ca22745f64bd797ae30c409d8bea9b8b0d1c1a78dc49c2713ec28487429b8b08ec0554db98a2212a2687d33917de5d2c32a4cc9829e0f8411a8233079a09d265fc201119e11e265dccc9197617d465f4cc589f666ba651c7fd0c521054c204387881a0e1a631ca130fe11ca631484152cc909ae1d79682829f0dbc0a7826b068e36e2135c14f1a1e03841b7831b196e384c6e2834b1946035c06d87290f9235142de812d28aa09ac6318cc533963252394c14f0e52331e1b7826499872a8c0184c97953600c2394c0db1946053c9748f370e52566c649c081201132466488c97198d32466618c910dbe324a661c6e70dda330a81ac5012c5d40260fe80c098c748fc631500580aa029a7fac51125893df68dd965898c71b6463186d69e6f3cdc377938c9e6f331c3788c909bdb198432e9008945328a4b2c47298e5232d2651cdc50836343c0ac968b1bd928265048ca29bdb37b40a7820108ee231c4678e131a1e03841b7815923e634d490f945526ad37f627c99229bdb05646e2841b1a1e03841b781292d1647ccb37861a9a3f347c7bc816102be3fd26f2cde50bee17e46f64de59bca17ec6fe4d1f9ef240d40ad9004988f056462397de98a73d740af8f34989f347c2fd8d2a97df13e427e865497c7313c6298bef0c4a2f8a70ad2611eed314e313862918a537160a78dc49c27053c1b784191b7138460f48e0f883606e26cac419047e60ea6c9c1e918d535b615582132c4609f26b2c0650a5e60526a5c4ff04f1351e27d85070c313516465915e9a733d646d58f4e9a6f1c745ec4d3589fe634262ecd471ee5157e317855e989f3174627862f17c934c6c4484c10a5e1aea696c7e10fc6234268dcd1b20be3de268dc827104a41f267ac50d091a33d2689c4870d6d321e64398e90dca1bc46994d018e825e0ca4e4c6b883631aa4a3c4a324fa13e427e894699eb154440c87aa99ab121c666c72d0d6d32de3f1841d307532b624486d8991710643f282413075321ec748e1d0dd234ea635d2570369318e297876f0a164e148094a099412327c6e94c3f9a362ea2394cc8b0dda32da1d5cc3f1a25053e1b7832d0f2a1e4406d96712b625154687831b199a60ec235841d029e09fc39483ab33621b5a1d5cddf060e31ac6318d931986383c7088e13075622447be4c63a9c2318a635cc871efa31ac371962a98d731ac3768d37112234e261fcc3f0dc21bbc3758d34987f30fc37286e91a6130fe69686f11c1d1ca61b7832d0f2a56c4a2a8303060209a43948085187e328e6e58e0d0dca385261fca09187e327e3758e1c829f10741b7832d0f2a56c4a2a814f06060bd413480851a9a1ca46a58a090dd63592394d0b90db214bc90d414f81b6035c20d814f083a0dbc19687952ce256c4a2a80e10e521b6436b852f24360bf4cd847299bbe0bf4c808cad193e1aa47bc87291e6e671a64fcca30dbe327a666c36f01ae037cad894551a1e42f4cd78d4f1bbe0bf4178925306de5154ad88d0f217a084cb5b4cad995a1b7c3768cf4995b35b465183af1a89325e66686e3192d321e66a83ad0782321c3768cac99ab34041d58c990dda3352680cd950dc63402a70c6e717f9495ec72814e9a9f08f46a750bd805e142485e82e904f942f60178029217a09141788ddea17b09046f0c5091aef00bc13e4d1b8dda2b62687c36f082e515419695b12ce2037c06d87910f2660eca7082131aee37141558d0f0a0200a427d85070a1244bc13b92c703d20bec17a8d1b048a06f48f392569a1f0aac1098d7701b6035c06f80e106de0c6cb5b99af250e090c6ef830705fa09dc27f850b225e4b14963888f1172233c2748d0e9bbf667c85e8e149b8b0dbc6dcc12908e135de1b7831b09124f24b5b4d4f84865ada68dc21300be5f1a623c5fb0bf2311a67acc9319ea0f0469b4d0f9a1e346c37486e7196e35dc6f08db91b8a353c6ef85f908261d343dc99cc9a3730fc3788c6a9a1f300c5ff86e519f234446458d1b1a3a33bc68784130e9a17dc3d799cd87825562ce5c6e30dde374a727ce411cde058472742b380be0acc0534bcfafbe2f442fa8bceafbf2f6462685f718b53296bef8c60993b3e1c1428f6e9937327465285f5193567262d38a310b295ade06f96b6b35f08dccd759c782523d2ac9cc235014664e2499c95b12656716268909928e25632951c05b02664a8aa0fc17f2346507ace1c4d729865a5ab49c04f2d2548b6411922ca8871ab412b9442b38300d412b999aaf5b5eb4cbc59bf9096620aa92c09321b2))))) (q (q (q (ReplayFast.packedGroup 6 0x9d63728b98847f146c3318543235618ca11dcfe10a8508de3258429020622243d18594829f1044079894e81bf19a4336901681af053c11b823b04ea2f3c06f80e101ae119411f87e7192616fa232cbcf060e053c23281fd01c22f4413a823b07c60f9460887e31c8239bc744866d0d4630c460985fb1bd530f63b68886986338144488e069823053c06f80d7047e08da5e7c14f07c6037c06b80e117a209d411b83e5179e39bc11fc7d307c20f3411f983b08321e725e8c27517a12f5e02c808a928f40346f6900a900f121c24686bc8f3b629c13c4451903248c213ac12d04ea08dc4a380d701be16e42d78451198a128c23d445186de251c0a782370402201c5eb845105d2037c1f083cd0b7209d42d787d330761e746084275829e0f941f183e1040216bc1b78807128e2f8c5e997832e4a0f3413a847905d2088a5f1c303261611e24a3c36f029e0f841008807128e22ec5f183cd04452f8e06f814f07c20dbc10085af100e251c45d82370fa60f342dc923f182128ae2f29612928f16e406f8807040216bc11d82370fa60dbc6188a2b08f2106c20e8be30d2630f435f85a3128d30f61b788070402053c11d8c3114563512618c7e5190d28ae0a780d706360f941f082370fa616bc22885a3307628ac6a78be29833121c27d87410d7d304613c86bf09fe128a5f1c23b190d2f4e69a965292db10641778478917710641788478900f2f4c4b688bb119e223c2d7823b029e0f341f2839b1832304450789592376201c2fd8e2717c6365a403cdf31b1e201ca719659070e04e43118e1119c1306671185fb1be130465e9896d1176233c0a78455111e16bc1e683e507360dbc18d8c111832322c61885fb1bde16e43728db69863233c70f85b90dca376a60ccc310bf634f46c08e271b2e432460c8e1e986334846bd8df31b1e43246f78c198e9a1dc2608c14f07ca16bc44783670b721fc43d987af0de236ea5e9c8bb119e053c22a888f04760f8c1e683e507360dbc18d8cab199e334466987af3316283c6088ca90ee21d3466590c917a63252608c14f07c61194467823b199e322caa68c95046a331a5f9c40b07092f8e0a783e50736201c1c394e32cb204e43118e1119d52f4e1b387f092db053c22a83e1079a037c06b868512d908ee11d814f07c208dc07080d70b52037c2de83cd1a960f943e997150fc20f841e6831b1a02128c91f86be979b1074444423b8636053c1f283e1046e1f4c3f0971501c2035c2d48a2b01be0dbc20c8d95047528ae243848d09f6340435f4a09883a22d423c46a3997a33042fa8cd08757013cb90423781c208da13ac41b083a115466442378d4607f41d58237029e28ac1f183e506de304450482750b7656845f14a0981be08dc2538a2b0d5a2822351c3ab046e037c253814f01ae28ac1f083e3079a0f941b7831b187a2f4c60c8bf318861a8c6188bcd0e3a05747a14c439e723e1c0ae8d370d452f4e0a783e307560f945e98c490bf6319261ecc4301be053c1f183ab046e129c51583e51e9a30f47a8812d1da2136465a8db50bf6373a621c14f07c60eac1f28201179d30f67ab86af1e99306673e86af1cad0eae11b80df094e0eac60c8c43187a3e0a5f9d68b2c26364c91a85030a0e2fca61ecf99025a3b7426c8c3c988704b462181fd1832053c1d58a2b07c230447a98edd007231347b28cbf049e33ca626c4651f523e6433784d92ea1310e11b80df094e0eac7c14c19846e037c25383ab1456306260dc6a920f930667d286af1f0530564678784982738242fb8df4982301fc180826697c754c44678be2981f030461380bc8d47306c5e285fb181d1a864d686a311d108de2de814f07c60f942dc86a1179e08da504c6a91f0d08de11b80df029e035c1f0845107560f344b6c23f1b891a8611b80df029e0f8406b83cd08a20c0418386a10fca377a350c23f307508de649814f07360f941e683e10b72169c1f18bcf0d4232dc4b68237075628ac65f496d9822306c6058c1319ea306460e8a1f0c4a3df2350c14f07ca0f8c2dc8bcf046e169c1d58a2b07c20f341cd836f068e04a423c888f197e30546088c1b1816303c60c87df0a8e1edc18b8803144a5ac44b686a10ab108de09480df029e0f942dc84c9075628ac1f083e3079a0dbc18d8c8d00d2035c11b8e9d20aa1aa45049045189a54d482b95710c0528262438a090182668c5fe4237988609d410d8237188d323664685b9085e326477f80bf179d32662dc8081179e3d92646c5b9191a3be48228081179d32368e98ed2989b1ab482582759bca32ea11fcc4d042608fc13a423784c608dc6264c43993632346218d5a991b17ec2fc8d52988f326462385f90bea323264ccd231a5617dc64c4cf5913a224c6b74cbf85063e92627d61307224da2626c2132c4609ea623cc4f191d310e2fb8d569833306c6058c190f5e5a0a618cc4d18ca124462143ab825a0eaa5f1c4790f0a0d1c1329530941366bcc1d845104c90eae0a78bd1040228ac1b7831b0b7216ec3428a0907561e14a9843ab829e0f941f18bd1040216bc6fe836f0b720f342dd86790636035c2d18685141211441958d3517c60d3c1d595311a9e373427d850719e92f8ec1d87e5075528265eb8451060643245044bd7b33a11e25e8c14f07c60f94070861a80eb02f403a80ae945704b45158cb7029e) (q (ReplayFast.packedGroup 6 0x552e0dc81550e6b00ac8fb464d9022204c18388b923f2193439a5549851e1e02a9bc7dd0462053a874c1fd21d148660418266a3d7284cada512781e606423acc307083a22e43ac91b52b2607ac8f5878310261d843af953724311cd628687350f011d66183841d117252fc8da959303fa07ac8f5993f110e1d6413e8021224d54f618388b90f0954de39a9220a3d720548a890c7110e47ac2f2802d2a474754a70c7350f0952fe1b583e108e509063f2824106a552f63b482410edd362e6cc8ddb0746362aa4fc4e7284e3dfaa4ec5110945513e34c86d9091a00c2a23c51f31ea150a708c0f91c213df67be89daa7e7333c13e53a98fce4ea211dc66904764c229f3d65f2bd54e6615898eca71b17440af8287300e1802706c65d0b9a146c15d85371c1a18dc0bd80af008212dca3894ae9c1b274c70653078e2647dcc7693068ce3548c3384d9590365c2a680c2351a012f4e42b96531b2a2f4a9c2c1a304114dbe1098268a6d3380c702889f1b414d5e344965aa61713943679610a5d31d6c46a5299a1b21bfc4a8801121ed4a4e128990ca5030c3408c9930931f1b244c79690a4ef54b4bc88561108549ae386828f2ca549863f387e5097d494eb6a974ca45b619cc3c521f8eee52fa8d9c33d067206f28d8c5f72eb945de44e85f509094566bf5915b0a2663ac9b7861ea2af638c07350bd909a0a3ca9b50b9a876665270ec4ab0d92583c70e505f890e11ea82bc417083209f282ac8410e8141161eb827aa02f09bc40c500d9072211491848419082214c918500b89ea1c7a804c037289d3cde10982bd2d413c1ecce926a9aaf093c01a8d569dff13749f34ef98cce62e2765c0fb3391064620691bd0322246648c89609d3b106c0de4e93880a5322740c0b53052065c01280a69cf310e414082da9ce7059cb8246918f6e1ffc348878e9cd7147c04c94832d2d394e90e8955293e1802726c5cd1a8139164119807245938d62738e278d0249da706c9a7295d382e29b9013252512d6299897b330a12d2704c16d0bbe4804a0c81bc9bfb18dc14a88650edd37d626895489be30a349cc91029bdf0a0c7ae4ded8506363a6f5c2c532ed37960588bc69bbf50cca4190989b9f22d44434dc590060e1a6ddc25b2c0912d6265897b224212d44d2865b29cd36de88b92369b6b09dc13c8215071e158a6cbc42f017d313e1c6827b042a313a6cac50b277a4fca6c9c65d1a51363e12d96329b03522c0dc4d7b806e4bacaa04d6f80ca1b4c5184d5ba4be14f26abc0432a8223d487b499d853e27ac4fa8657009626744a189a9224a0b6c44d95d89aa7204c3b74d4f8e0e1ddcbbc4d4ba3ee63b48634d45ad9644426a0c0933125328e2fa81c91126328a69bc5f9077e332242ec427101252f489e885d1c7a216a0e2c363038a37224a6c7b30abe25343f84d1986c61ecc0e38d1922ae0c92687c8a31a1d34d61bb919e9a471074913415388ea595c20b815280eb01d40604d0f86c607448bb95829a131ecc2a384ea9a031094be74cf58a8e15723c5c5e30c9d1e1e3e183f30e6e48ec35b455b8f0e1e2c2ad4cf387e24592519c0f502290f8e1f1973a87cb18bc20a855f2cca26fc5194105915e0f9423940ff820a03fa675c0f3039256e2670c0f50225334e07a85470b0e45640894ccf87be511a664c7b9064a252c47389b3144e156c3c58830998f66b48c48740998b20acc004cbd89ba52d265dc51d2db532de3a3888f10ce46246ee8e210dca1ba471287f91a7d32d628f851d1e5d32ae35c81df1ca532a61f5885c98871af439d41df83be32a47224bff899e572235fc2572bbd119637f852b133d077e7318e4503be310a21ac04328ad077e03e97fb1c5501f65ff8e452b8e3b040ef87470d720c7c3d487990d4e1af43cf8e0d0d92398c72d807708ca135c70c827f086a372c03e831283bf1ae475587390e32391495d80b7063e1ea43cc86bf03bd2ffe5ff8e809953571c7604c9b90f64002646c1f71b5d1ae60338e448d471aa4697407b8b6216ac46d40679cc6019c03b8e5b255a019c72d807b1c561a8c735807706360c84aba46a380ce396c03b86a30cba65c473946a39c6a010c28f86a332a614fa351c0691e0d019e01f8067016638ac39c97a918be3a02033c4ab0e721c6418f87a90f320d0c1a286a300ce1ae426886a909ce372a621d7a91d011a8e2438d74863f0c7c13f950f18860c7c13f86a30efd310eae3831f1d8210d47318077063a09fc18d846302e20fd221ac2871c990c7e6218435191a0c7cc888ec0991714d433e81a3241d10d66218c8d0166322c21a86ff1ca64a047154435886a323464d8c430166322c7158c5f1cb5326e3cf8c9989c248da646ce63191a38acb1a8e34991b1ce46458c8d00f638d472d86a92d2646cc9fe4c8d9916119639c86ff08c9322e21a8e8098cb34246a08895113e22847054c4d8cc25c1a025c51d0dfe27ac4ce986113ea250c86c829f224a43dc04e82db2c7e1024b73862d00962014ae94c4986360c8473c4c43886a398c39c87190efd304e5378c11913229aa21ac60b17fe30447318e350a3e10d4a588e5b182626a44a09640982701a4bad8e532ec24a3473995eb1cd53046305831f063a398c7158e352b1254f25ffd7a91c892f46bd082d8979f300c5ff86df17f91a8e305976c88cb394c26b80392361) (ReplayFast.packedGroup 6 0x1404831880922e90aaea9b8509090e14041558c6b1d721ddcaa24c6b890e122475487e30fc20d443f285070a0200b43648ba3174e224444c8867174a2d0c75a846307a60fac82d8dab18d50aae284802f2e760aac17698ecaebb5d745d242ab8a125cec2438489005e008c01482ab09923c1404582f331d90aae148850909f65cec18f88410e86121c24686bd0f8a12243bb86d52f420aac27456c995e22bb43738ac685570c7c284802f004600a413b96c905560bcc9e58086af432b34bc8cb5b2f0b1b9c5ab57619596227c56d575d9746227c5a1574d9e0a5d2e59c8b5b113e2d72b9dc2cd1956415280ccbb1175222645a340df81be41cc3379018ae6f2eb45d4889f168d5c56b8a8b8aae4329b40fc8b8eae2b2eb444e8ba8ae0b2c5444d8b20adab1424017828d04f55b2e5d8889517595ade0178023005200b4b2756b185062baa934c50724d15a563738a6aad07141c28097b28393072455d81d3156559fe8d2876cacd74694565565f84721b72b2dd6bb11ed0f7e1ef827aac831b8c5ab563fac7e2b941d28b0eac7f0e7c1ce8ae0839307240e38b3ea5e31424978563382f647eab17c66b288d58ae9cb89a0ab8f00dca7355a185f249d282ac50909f60a4482a5599890e1224ac4cf052f0954de7d0953709125f5c7cb5537890e3e2aa80c8ef121953be54c8b23075e2d2a922c5352489539e12b84db3011537e88a9736a30703d41b491830fe146de19e91b68e2b13fc38a543d8a1e15acacc53db8bbe4b324f1c67313c6043a983c2b1260d4e26386838d051e660413d52f1805e09ea8b9c16722e54b1e89089a529cd49a6016815107b6055a8b9c1972e0945761c6828f2a0118163348604a2b30584c6a4e81825215bc0b991589bc700dc26c97289baf50f48a24dd18a3662526e3d4bd23021da22a8c01d003e16342a88503098136fe3f085be9b7b42e428884a48d2f1b6436d8697110614cc3b74d9b81d6455cad84d8d80b6090c36c4d87855e3a026bcc2c30e2609f413b838b052534068e2921d0cd2208cc3b92f086f30de46804d5190121f0c454885a9a3b18948dd913f2cca0cccaae4ceb8c2a4c6a66fc41b03c611c2664c373060646fa65cc8910ffa537a63ec7b50eb1012e0259800988b203c4304b618f8a1ada5afcb09113e2c1a4d7c7af29921fc41999172906b179429a986281f303e42148645037245449f5868c906703cc203894e8abb151c67089af0ab91f063d7889d0fe11a4612095891a69156e20c82e908f112161ad87bb077e45721eec22d129d0df64608d3484831f146e887c91b0e1f1c6de87c31bc61fcc120837d1b36156c1cd83bd075235446c684172b42087468e437d8f92361c1208c7d06b61f1c6de87f3062a1f146e887c31bc60f741da94d7128a252c473913f13661a442d08dc70bea228466442418f8e36f41208cdf0f86378c2dd8dc70bea16a46df87ad2c5e4f6a120c7f30fea1f246c387c71b7a1eb4120837d1b36106c0f492c708f20e6c192835918890df63e38dbd04821f0c6f187c91b0e1f146e88357076a49a2120c0f90b5236fc2a387c31bc616ec6e385f50fea1f146e887c91b0e1eb43cc87e1128a252c47389591366289cb3f855919720df43e08d79048234046eb86e31a390df63f987c91b0e1f0c6f1841b0842366c6c6837d09091f063f987c51ba21f246c387c31bc61f046cd83b506fa1a9c41947c1a58e0e6c1e895c68ab758ac6bc87c91b0e0c543e28dd11bc61ee463e835b064a25144a588e7227e23944d98a270f821a442d08dc70bea045c2ad86a710691a4663e87b90aa62d7c5b08dbf0b821f7c2a380f51416161cad3865b0d2214842e693890c6d1f0689f87c91b0e0d6c18a87952a6e33ac6eb8dc70b4236fc3ef8a1b029e12ac11586d887bb457c6c3835b062a58bc20381c707ba36f43e385ad0b361fe46e38dbf1a3a1f7c31387c11bc60ed44509695229e25cc12689008f8353bc1cd83b3073a32e46c6861531e50f768af8d8706b61f04adc890522a60c94a6b83b1073a378c6a88d8d0f8646441ee8d1d0e6e08746e8562f81e603dc63e85a91b7d58ae1bb8d350f2a1f14b158d1d05d253c2b15cdd10dc63774a7a8dd686fb0df42dd914d1b8e22846f156198c265862b11c1e5014602f2b0cc8c322f1584e30a86c0ac0b051c2108cceaba70fbc6b055c7a2863632ad0c37305ea11ca917c1f3245d566e1b982f508e156264658ddc90270dac1f08470838b03dc31388a3038a0d8c4b98a131376204a622cd1d06023112aaad64b0e7953863e29714a387176430e4d2389ce477a409c5850f121fc23afc7b5112e1d668b583248c9b59ac0b1891712c1191e183841d117243a432694e11a46191c40988870eb60c7c3f1875923aa117cc9f875f07ce080ca5f95550176039494397c900560d4c1229219238555d69e484c6aa9b1f1c69a55238fbe0cd44df85888ebf22e420e87e3063e4f7c3af9618832304ec0c853dfa7be02baa70c307083a22e4a5f875907ce5384a91830711721e0aaa5c35b2ce55386183841d117243a4aa651278276449a8eac307117219343ac80bd2a921d84050464d8c9a07ac20e8307117211e419e90e90eb20f9c1e794bf2a96222432494e12a9a4752aa5c76110262204aa5464d883a0c1c45c90e90eb20f9ca5f88870c9a5536016802301c9))) (q (ReplayFast.packedGroup 6 0x63d6011802d01d542fe24684890eba42faa1fd43f0432086c58b58f3b1d62edc44d8b8eb1d7228444a8b90b1d322844518bb2b1cb30f45d988a3171d62161f79884b1c72ed444a8bb2b1c310a489e58d1aa6e30f444f88952afe2ed2c5bd53716962d24448889d169a55fc59f503fa00e40fc2219010a00f10e421d9006b12b11ccc49c3d307d209eac3bcad906e62d1ac31c1f914d53ae644e8b3e987b227c4508b8c85572a2444f8a788483105c13e40df81be30f41208eb90e661cb41559034a2572d5c8d28acca06b12342448ba317322bc48d2821b15b50aae61e8eb90e660c7c06f82ab091a122489586ed206a1f8c420986330cf1d6c36a5863890e41845765035863e54dcb3588992322618c56b9867206a1e0ac33c3733269618e24684890fca1b64420911f8676447ab35c48d09122e9c8d28adea3231234244966b168544ae396831f2a6e12342448b930fca1b5436c875b10820cec1a38b9d08e622645a04eb9848230f406f82ab2a6e123424384891d72091c89586d50db21d6c8c894e118d613a4c3186ed173622445ce5863868e0ceca9b802300522ecc5da889511262d245c6847904064cc2a70c6ef0de22e628c8c509005e122424680df187a090475c912b0daa1d743978276a25754dc243848917462e943f787eb0de222745ab8b850b7213a42d5859f150a01a45b5855d16f13ae61208c3d01be0aaca9b8eb917465d745d28ad7112222741b98ba7170a46fc1018a629d7312342448eb90da9416e24684891726469456a4eb9891a12248d2875b15b62b744488ade848330f415595370a1213ec2468023005a12248af8eb90daa469436c875b22c20cec1a3914d233e1d0c3e3824120b611cc1f380eca0b72d2c5658b41169a1bbc4498b390b6e2cfa120d15f2a6e416c1208b9b043a2c7a120d537114222545c88b9d0b6e1bbc120505b95ba225456f4eb9a2be30f406f8b191d721ccc8c88aed04322b5a75cd15f01be54dc011802d174a416c5d388931d71416e06f8ba5187a142427d905b168653843a1864714c5416e8af9537004600b44508eb9970a16ec2d680ea987b54dc75c80df055612342448ba1234a1b641a1833b068e416c61f9867168e11e423988412e2a080c53440df81be44acc49987701be44acc4991750d860aac5cb8ba9168e0dccc3195370a12121c2808bad112247641328bb1068e08d461e4eb98a121404aa28eb8a2eb45d45d45893a0b60ddc5a3512b81be54dcc4a87e10f32416cc4987f52256629c5cb8ad90e6e1ba45d68b59114216dc5c558a78dc62b62c4ac0df30ce61de36f8ba8b0cf10aca9b986730ed624e1bd905ab0ef5cdcc318b98b0cf10aca9b87e92e6e2e5cc31c7372e61618639c8eaab0831f8c4049230b0532d24befc6df1681462e6ae918b206930ce28484fb10820a3c3a140df85565f7c1338c3301be09d40418a612f531b7c5354275af5209d45aa57a98dc25ea206fc2ab2fbe30cc28484fb255e1d0c1bd8265068e64d43fc87c70f264abc13386c32a6e13ec011802d0f0640d444496d1305261046cd8487026616ec06f8b82b083121c370984114f604cc2dd80df16a56106011802d0212366ac1dcb4f0dc22da2c14c7f90f8e099c011802d010a366abefcc33090e1224bef873330521b8c37386e917362e645aa915f0b622c5c5b483590f7613a42d285bd00d22ddc2ae8a82b0532b5437086df159a2b6c2d88023005a16f46cd57df98665f7cc148ad50dbe2b6c8af821f159160a637186e71732457cc0ac219162d5f7e57586e3158d30ce61997cf2d2a30ccbe7872d091a121c011802d09121af48ec87ad0fa61f44bef973b301313a4bf5c08101d55f7e3619537090e122456e8adb2ec22b3c448889d0dca1fbc56f8ad32f421074444863f09d2020456880690aba29d2b9dc6e70dd22d6aa8cc4870912020c27450619ede0a047af4c33855630cc243848d0d7a1f443e9872f0a1200bc011802d04ee0afc87580ea98d72d6c5ae889116c530ce155878296bf2d7c57c42ab805e5cecbef97eb2e765464396872f0912123463586d5055654dcbe78c332ec25b2483086e730115d86bb08adcb0132ecc1dc8b48ad2b5a545244c33805e30ca830c487091241743649060afd75ceca8c872d0912123463586d5005e5fac9b9580789d216e404357cf891a121cbe757ebaa6e123424382f12eba5f3e3e286bcaa335cec244848d18d61b5415595370a1200bcbe78b932fd6384c78a827704f6546417682f1174e2b5c5a1889b11321bbc5c28ba30b6e2d5abf5c2fd05f21ccc5a18ad72eba2e9437788a116ae16dc5c257df85da4dcabe7c50909f65f3c1468742af9f5ceca9b8509005e1ccc13b82f305da0bc4a6997cf15aa2d045ce86e70dd2226c5cc8b550b6e2e0abe7c487004600a424486e10dbe1b8c5668adb2f8f13a4bd9c5bd010d5ea636f8b5aae770a34b984eb98912123436a84871d523ae43648ba0a73f2ea45d091758dce2b62635cc6b0a0214243bb954509f6123424384890f32416c19d87f50db248c43b48809188544ae27d848d090e122c35e939ea0b7142427d914d233e1f1439d4799866e1e648cf4c6b8a021ddcc7082ab059a32ac28085090eee5514a9b848d090e12245d091a50db230fc19d8347297a2e5c63597152e6e4764895868108e931ae28484fb091a) (q (ReplayFast.packedGroup 6 0x184c555869d07da037ca9b87bf0f4a216c1f9943e8f7f1f84246848b1086354410e97048d432aac34e86a1163e306cc9887bf07da0d5c54785ed03fe54dc246848b1a36183c5b88aef2d9616845bf85470ab226d4473821f15e6344c8a38b3520230e741924d1b8a0e13ec8e0861698372a3c28384fb0b6216dc30b46a195560fb454795370a0e13ec3508c1b1a3663ac30b86e30dde35742d88b569a37037c2438f8715561c740ff85b71a362b9c3c08a569a371bbc5554c1b843a2c6a350caab0f6e0fb4a9b88a1151e17b40ff86a116362e2c2d0860f16f62db42a38559136a239ca6b85bb150d1a8655587b707da54dc4508a8f0bda07fc06f84871f0e20745778ac915a60c5430785a1159e2b443ef85470d421562577c0df005e1e14ad0877c95570fb454781ff01be54dc011802d15562bbc5b08b9b11422e0c3078c1a95df121c23d8b9b113e2e62555c48d090e184c55598431706228c5cc4aab891a122c3f08b611706226c5cb99c717391e060fc878087db037c243847b048212342448b4115de2aac5a583ed15964694957982916850fb61208b4115562d2c06f84871f0e07fc68d83f307da50fa68dc24115562d2c0ff8a8f0c262cfc68d824101be54dc3e795b110b62d244048c3d912e2d32555c0df090e2bbc7c382412a6e1c745728aab1692224444e8b4d167e30f454781ff01be142401782f9202205d41ed878104fa3f2c80ec4270ec2669a808c24101be42d452a4aab8482037c2438aef1f0e1c745728a8f03fe40445558acaa02305dcad88d1b843a2c3a1f6c3f107da2d2c38e8ae4987b1bb45654c1b8b7603aa577c241168d2a3e0ff8a8f0a120904577901116952bbe12080df2a6e121c23d8b411836208c7c34aab85f21e1254ac3ed20892a3e0ff84872a6e037c54a8d1b151e0fb41ed8aab151e121ca9b80df113e206c120973715de411c17f8a6a95df54dc06f8487113e30f4221986320392aaea9b80df15de2284246848916c22aac5c58b97163616845bd821d15b216dc5ac91a51e1312b45d04aef890e1224836882320d12aae06f8b612a6e22842438f8710462aac60d8b8315aa037c2438023005245a42dd8257010e3c22555c50905f20dec132993531992a3e06f8509005e4654555837b151e64d413b4a8f96c22bbc5cb871d151d2aae06f8b61090e3e1c9c58aab0e3a50fc56a538b890e037c7c38b610d522baa8cad537113e206c1208509005e5cdc7fc98e2952b142454a81ff2023037c42f900787e600bc1ef4a95952a07fca9b8bb311322edc12097370a1200bc68c8ff984ee1424017993f102a09ea7e5c0290a0202a405587612afd1e06284802f0f013466a9b82412e6e037c284802f1a3229b43c0c2ff052602f43c083db27153466c749720952f63a45c7973707da2a5c68c81f914d92a5e221843b152e3d7268cc4872022401c54bc2ff14d92a560ff8a95152e34641f695b09a3334643fc8d1381be2d845cd87c71a26123424485bd234a2d743708ba49a332c7c06f8b611736087456e4d13804600b46cd4b61891a121c5b04a9783fe037c246848715562d8454b4aab8a1200bc82295b0952f2a545cd8af3043e2c7a54ac1ff01be1424017885f0f86216440783f304f52a3e2438f86915b123468941ff8482037ca9b8a9903fe22b45548a8f1142226c5558aad0f86202442c4a8f915a2aa455085bb005a008c2d680e6915b07fc1208a9901be54dc0178023005200b444f88a311322aac5508aad154e217c45680d9101246541cd87cd0f9e2a3c6618a9d152a346453885b90dd62a6a0ffc241153254dc283848d090e122c0148501005a668ccd58aa9114622645508aad154e18343f194d301b2202418f8a9d015e054454788432462431c3e78a97152a0e747fc8fcb1a3205fc5388a4303fe4042cd5c2411532668c06f9537091a122c3f099ab1542226c5538aad338f0c7c4218d50b357090454c99a3004600b430685bb01cd668ea9b850709f61874555861f113e16b4554599f97522ec44488bacb32b225c5d45985aa6e008c01680e501da08042da9714b2df14240179892b167142428084193165654e0179274b0cf05ac0b684752cae105cbc4511f85fa447ab60c5092d8156963229150993b008c01680e50b5e03b2120c241193a48ae17e8509005e447e17882769abb12342449866993b037c3c2824087fb5a54531424194d2123424483fd193a0bec88f86d901be56945d08509005e654c6ae82412455654ec539175172e1f1469a55a585f61e1264ec0df193a0c1c3c24c9d8a1200bcad283fd01be121c5778c9d1ebd0ff6284802f32820ff2c98cadd16ba1bbc5cd43fd81be008c01683fd060e0c0482f8c3f22be34d43e380ec987f30fc5cb43fdb2a664c4284802f07fa65bccc0896d04ed6606246848906760dcc36c939eb2df037c3c243fda2be0ddc8a683fd082e11e21e9d5370a1200bc13b827b12da1d841e983773219654e06f82fb005a0fa41f0802332a645a45d680e52a6e16ec8748ba9083a22445d85953805a0fa417d83e12a6e008c07280ed0b6a43a420e990cb263008c01681f703fa64c41f080e4b263008c284802f005a64040725589a6625622c91c28f04f56436c869923172222445c75923912e22745db590d97662ed44498b8cb2030f3413d512795762a8459591271501) (ReplayFast.packedGroup 6 0x7d42d681e505ce592c8d38a59092229820f2cae703ca295a1b7c72f16c10b9e2db802300521e6424384891e090aae55e8491156d07d608880750b6e008c01481f503f2022406c8489292e295a07cc48d091244aa03ad537113e10ac014850115525cdcc72878101f201d45998815327e02bc0c98af130c629ac0f2c2ff0179064e284802f2d3901d607c95370856227c40183a303ca0aac03a835701b62c7203ad53711ce639418b838108561e041b78ac3080e5cdc03a96690c7e2df407b844515e20b9c1c2895d1202064c22195491eb91116284802f04fe09ea03ac8e731ca07d418b8ac3080e10acb9b848d0a0212245af8a6b00ea2bc41688bf312ba257c4ad893712e2111448c822b04621b74bae49199202061415148e7b1ca07d456184070f0210acb9b85010e8e1d6c3b0975d16be08c4535807515e20b445f98933054901d617f807483cb0e8c4018317085654dc44f98e50f020dbc07c8ac3080e5cdc1b081c701e6079448087a583261d6c3b0975d04622d7a0c9c22b2a6e5cdc24684890dba5d74118822f16be5d84213966905da188c1658097032624641c2436faa6e5cdc24684890fba1f7cbae8b7d0eb61b7431f834711150796a9b889f01f22b0c1d1840712ba450207cd5370f0263942159737085263443228dcd0ec25d745af84290c8a54dc44f95a5166663443b08d71091208dc6e68df916fa079407c9537113e08c41d1831715120d8407a88e682230564011802d0f4a04448af836e82231e941dd9537113e10ac246848b2e6e63943c08d5d2eba1f742ba85af0b2e451c5448b7d16660d840e680f5062e100c088890312b2253c6e2823115862d7c3b098d091cf24044ae9142903b10a4b5247a582b254dc2158023005a03b4073915f31ca121c244812d0b725d323ccc5bb0119187e5cb849116d9183ec798b4d1696224c59f41ff91ce2d1a06cc0d922be03640ff8159004600b4076836f8b6a0392120c7993081037e5d688a1171503660ff824101be54dc243861f06de0364b9b8bb31f0e183c1f68b990e3a2bc48b48a6a8c1f344cc7240d98c3e07fc61e836f16661e9401681590a0e0554a9b84870c1e0364561813b1d2261043e78d1286df0dbc30f9537113e1e940ff81590482037cb9b98e51aba5d7436f8b9b07da327230fc7a5005a07fc0ac8507187a055412080df2a6e12342438b49136a5cdc5a594ef1f0e357440e8823113a5d7459f861f156610a432288890f261adcc1449b584822d241b7c1ff02b2008c016836f15551e9612095370f4a2d245a68891169626d454a82410f4a26d45a49537169a22445a587bf03fe0564011802d2c2d26d6a9b82410f4a2d245a6889106de2d2a3d2d53703fe30f406f848709121e043d28899166e2ec41d0831f1f0e26d4cd9848d090e122c42195870fca2e7436f8ba6936b0dbc54a47a5aa6e1e0412087bf03fe30f44da87a51a27056464e49b583fe056406f8023005a217c4da9616987b07fc0ac824101be54dc011802d187a1efc68c8d130f013466a9b8241187a1efc0ff815901be008c0168b49169a22445a58d13901e2a3c68947bf8f7e499a61ec2412a6e12342459147187a3464c728b491d722d2a68cc1ff02b2037c011802d151e1f340764c3d902a07fc0ac80df004600b43eb90c7187a0f64689d58101d930f60ff81590fae431c284802f102a108c44393990482037ca9b87852e6d187e59181590a0e13ec243813b070e3fec4b0861f122e058c0e18b358b5e29e23ebc507005a0554ad281508f03638c44f8899176d0dbe06f8a8f03fe0904a9b836f0f4a217a1b7c31b0f9e610401681590a1200bc011836f169a225c59f860d01ce1e04973436f86361f3cc20802d02b2008c3df860d01ce0dbc3eb4aab81da15bc54a4a978fc6202418f9230952b07fc0ac8023005a03b43e6824101be54dc42c8c9d10121efc61e8b3e936b54dc0ff82411692183c30680df151e0564011802d136a039a547c7cf101e0f6442d49b586de1f3c3ebc32d0f4b1424017878187de09ea307c159004600b43df8b8d0fc620244da831f24621f343e780ec87db123424396fa83ff2a3c0ff860f07da05dcad843ed8c1e0fb454781ff0482037ca9b8509005e1e0444f88990f4a5cdc54b8ff9176d1e96a9b861307e21f5a3c0c60f07da2a3c0ff80df2a6e1e943c086130faf1f3c8b787be8f4b14240178a948f0354dc06f848704825cdc1f698e503fe14240178a6b03f21e0481f86a185e609da307c3ed151e07fc12080df2a6e1234243848b15561a7435087a52e6e63947c3860f0fae2cd45d98b1d31c61c748a38af10f023f2c10e97610a1200bc6894b358d422aac34e87a503fe2a3ca9b83ed31ca183c3eb82412e6e037c246848b113e226458f8bb7228e2cd468c83f69a270be480e827c966b087410f8add166a2bca3d2c6a107da2a3c0ff95370c261e9460dcb8b136b228c5d447a5aa6e0fb435081ff151e184c3df87e31556037c246848b063e210c4da88a3163a087410f87a515e22cd617c8292936b2e344da8aef8dda2b4a4dac48d0912469436f8b848f7f1efc5c8889917191efe451889b17691e9656988a315b51a861f68a8f03fe037ca9b86a10c261f0c3d287bf1aa21fe4569889b15bd239e5d8889b17151efe3f08a8f091a122c3cc88428f4b1a843e181ff151e)))) (q (q (ReplayFast.packedGroup 6 0x37c44e8b3f02c707040b181f914a9058e03a8ab31646200ca9b889d167e2a64a778387027625744b0891702c617ec59d8b35081a0c5c0358075169a54dcb9b80f30f4a55ea1d7d53701be22740e0806b0a0e00bc0118029005a0dbc0ac8191321a5c54b27841d0c8e07ac8748ae91576054454083c1046e2cac18b8803081a3714893895d0c4655ec8fc8dcd0ec22e141188afe832354dc44e836f02b20704283802d03de080c100815114d2291c5378a41032208dc529419181e61074534831710060ebc206838703222574311957b23f237343b08a630462293a1b7c36f03f6080c521436f805e008c014802d154207dcb2743598e5e11ea11bc14f218d07a620b836b079a11ca06fc06b00ea14240178b49176a107406f836b03d252fcc80847283d301d45a495370c1e0d64b8a40df80ea2d2406f82370c1e01d4cc28b4881bf2c7403a8b4901be0efc1b740df80ea2d2458e835901be07a4aa58a8886df2aa411bc1f714d507a6a9b9715171a01d45a4806b176a10740e0837503d207cc2398ac3155217e40a78b33081a04ec326414f8a1200bc0a740dfaa6e01d45a4806b176a0d64b8a841d0a1200bc4a2895901be2a241ba81e903e611cc5618aa91b8a2ccc0a7c815079e64fc13b40df80d62ed424480df01e603d4561823716f9037e03a8b49163a070453581f7090a2aa2035c0752a6e2194035990d333e037c4488b4906de053c1acc20314d5053ea9b88910c1e053c20b8023005a11dc23c83d124d9053ea9b8891163a1ff43ed85090a0e00bc0168b33081e183c23b92f107ce2aa40aa814f15b60dcc45d827c829f46dc1d487bb06b21a3c583822d029e11e420d8ac3070e120c4ae414f862a0ce41ba8a892ce625140a78641129d1a3e1ac83a9062a106485f88bb17460dd41178a892ce625144ac894f070e190607a8ac316fa19040dc436f80d601d4a9b80df11222d24432999f321a1424017836b06de22ec203827c8c1f0c1c535440786d6105c1e6847486df0daca9b88910a1200bc0e081ef040207ec5618a89155203cc1b78b33082e0f3488f847286df1ff41d78387027606444b0862f122e2df40b185fb0b2e2dba155c023005a039a088c5090a0e0d2c20b845081bf01d45a5953700d62194ccf990d0222037c155411182222e940358bb30dce2b72155c075169654dc0358865333e0dcc1818264822301ac03a8b4b2a6e2194ccf990d091a122436c80df94da0d1c19d8307040611e2035c8652a6e037c088836f00d616b418d82aa80d754dc088836f0b5a2db406c8489163616842db85bb16f62d64543861f06b6592c8b08ad9174201ac2568cd286df2eb44498b8a8223008c01681110b7a16c48af80ea82235f3c1b7811116b90dbebe7831f01be2194a9b889303ca2e0c2d682ab0b7616b4c7a42ab8fc214242838023005a16ec3e492311032105ca6e80e683cb1ab406c40df90ca01d406c95370c1e16b459d97cf0b6e2d042488b3880eb0364a9b842b00ea219444a860f0f0216dc2d697cf16ba2dc42488b9a80eb01d406f8bb32a6e10ac0f2974b05561bc4bb042e7ae6e08bc116975d217e2d7a155cbb32a6e5d2c2468489234a07d6372975c83cb01d406f8bb32a6e10acb9b8bb71aba5d7437397612a3229b206fd7cf00ea0364a9b8b9b03ca07d406f41e580ea2e6c06c81e5171e07d62db8b5d092216b45b841e580ea2edc6ae8ba50fba457c58f831506ae04445ae81e50ff216942de879316fe2a2cc1080f503a62c24adc84050462437a0f2cb9b0dc62b72088cb9b01b213242488b710f8e1fe4c984075aa6e2284088807503ca07d4c7980df327e1e4c3fc836e83eb0794088807501b216b4be781f50b6e42fc22285a1084e1d84c9f957f11161e4c3fd88150c4616ec3fc82e70556101c36e8acf16d629f45b2868f164d1b762488ad517262a0c5bb8b2d0d1f0d7c11780f5095a0c5ca9142e7959a2d3c5aa8a7b16a22c945ab835f045e1ee407a87df0a8e0c5c201868e83eb5f3c06c861f03e90796088807501b2079417385ad0dba1c742db97cf08891c7606c957f0b6e5f3c38e8b59159a2d543ad96408e3b187c3ad871d09221e6656a86e917251c76c1d8b6a8dbb0364b2585b7088a20743c987f8888b2d8c5ce849116e50b9ea9b88a101b2123424498f315fe08dc2028b750fbe0b9cb25915f0ff246945c18b150f8e2e1418a835716ce08c42488b530b7a2a0407a95c485cf54dc06f836f31e5079608880752a6e22840f298f301be2bfc55d82e706df0dbcbe78b8286df2b4c6ae86e317090b9e20295371142036424684892c96457c3fc91a517062c543e38b85062a0d5c5b387dd046212445a985bd088a2a020f2c11100ea0364246848905ce16dc0f2827f2f9e384c2d6836f22be46942dd86dd0e3a423410f8b108dbb2da45808abd17262c5c54184050fba08c418a8357088b535c07990e086df044417381e500ea5f3c2db80d9004600a424485bb22be02341b7949716c62b346ae964086df605456a42e780ea54dc246848b2d962c1456085ad0b4210145b68b7b0fbe0b9c5cb964b0f8a2b642dd914706be08b41698a871662071c18b83a3106625ba173c0d9092207d62db8b5883cb044403a80d9005e008c014802d0b6e07945498a9b06de330c24885ad1539079608880750b6e00a428080af01b2) (q (ReplayFast.packedGroup 6 0x35212ec5270ba908de26b984683eb1204a2541c382c25e320dac9492de5058e12e8862829f123424491a4827729b406fc14f2a6e058c09d971501be0c1c0e140df836a54dc0b1813b2e2a64340a780df0a1200bc23b81f507a6506c13d41f5aa6e058c09d81c3805e008c014802d14d62274b2741b5829e54dc0b1813b321a1074b8a80df004600b417e9647297e49b48df413b85ce16e40e1814f01be01ac011802d03ea0c5423b813b080e0f44072413b80d6037c0a781b503ea2a340e1831525e211dc0bd9647079e49a4556813b166d07d60da817b05ce070c0a780df03ea11dc11b964723aa0f3c9348a4114a604ec521423781be053c0e182e703ea0bd4b6041f59992121c0118029091207d20dac2e70386053c06f8487004600a424481b5046e33240fa87d708ee0bd41e88de0846f06d417381c3029e037c03580d9158a0c5423b823700d6037c05e8a6e846f10bc0d696cf0d1906d60e1814f01be01ac06c8023005a08dc562841b062a46dc23c81b5085e0ebc1b580e4875f01ac0a780df08f20dcc56f833b02c62ed428484fb0912591c3a191810dce2e9a18ac30714dd08de17381c3029e037c24380230052122466481f5046e0bd46f041f5860e07d20e1c2e7029e037c0358029176210742cf83150fb22dec1d782cd077e2c6c20394dd16622a9c3eb83170b722a1c1b480f502762b04abf86450e8e03f404b91dd05760c045828ad9045a447209dc1c302763cca1dfc2e7077e16e454343bf85ce01ac5d8859f16f60ebc3f180d9059a077c0a780df083a0efc23a90550736123424380f52a96251489f85ab16da282c3118bcd0d5a1e4c35b8b96877f058ccc0814e875f053c03581631762107406f998108f10c560a7806b02c62ec420e80df062a11e419d8373091a12248ba86d917450c560b18a6b062a053c1c3c509005e0cd218ac163029e0c541778a6a862b058c0a7806b1762107406f8479091212348608ba306e645d2173c16305ce0c545d4433585f609da18ac2e716b20c543788ad8862b053c06f806b1762107403a8b59066a0c5423a8509005e156cc764335829e01ac5d8841d01be01d423c83158de261da173c163029e037c0359537091a12241738cc9234a2ed463586e5174d0b9e0b182e71aba0c5456d8acd0dca2b5a18acd5d2f22357437886e917450bd68df833b0a1200bcc9f8761102a5c4c13d91d51f950b9e0b1806b2a6e2ed463586f115bd0b8ea1f8ad51592087c56341e594c2295c2488a5882c7053caa6816303ca2d6406f814f06ee01ac5d88a090fc2107423a80d9059a077c82a8b610c3e03620f2c5bd0b62058c0f2915f1635079619198f482c7053c06f806b004600b40b181e506460b8c34881f38b7a07ca171c377237e33241838a57060e121c011802909125f1a0fac08709d107960a7837703ca01ac8af8b2082c7053c1bb84c902c60794be7831f0fc2053c06f806b01b21424283844516421f1c203845083cb053c06f88bb0a1200bc20e91bf31da11d20b1c4c9029e037cbe7806b01b2058c2a98491088a33246ae879882c7053c06f806b1a6a0c8c26497cf06ee03643e38445237e332417e943f159d053e0358075169a053c5a397cf1aba2d045a186e100ea053c0f28163004600b459c81f38b6203aa0a7c075169254dc06f806b169a058c58787bb2e6e0d7444e8b3f03e6454459183a903ea053cba5420183163cca0fac59f0d1a2cf42f685ab16760c94ad389b3129507ce03a95371692227459f8163161e0d743dd831500d62d34311863f0c8a2cf455980f703e62c8c1d481f52e960b8c505820085c701d45a4835d11c626e2100c5ab167507d603a8b49062a0d740f98b2301ee1f64a9b81f51382578417386e5232107d607b80d9099a16220f9c0f700ea2d243ec95372e6e01ac5a6848d091620548a3941b327e1d6c5af975d082208c419a89bf0dbe282c5a087d11675058e8af80752a6e5cdc0358b4d02c61f4c6ae98292eb9058e3f1831b24625cdc6ae975d3052121c8ec414f9aba07d206fc07501be053c0b141e5af9e2d0406c85b5167612442de8b3882c75f3c0f28b40829f037c0a781fb0b5a058a0c8c02301cd058e01680230402039a0a7c0df00d6141c24585010912053c1a48341083a106c20b811108a62e4459b8ac50caa1f242ca8b2117020ea4cb1414f82c6037c1bb84730322053c0b1828f0f09053e06f81632f9e01ac284802f04f607a40a78af71642087c5ce419182c6037c1bb84730a1200bc0c8827b07a214240179901330906460b180df06ee11cc1f394bf3309058e0b1806b24562ec422b80df06ee008c014802d0322373c44581f31ada452a0f9c5070a02067cb4341918a12654c1718d7702c754dc035922b1762118c06c8507090e00bc0118029005a1224863915128360ac493d819b24ea4dcc0a882fb05ea07cc043816309d22d620b1c163104e209478984cf2129058e7bc8f731046132c26c8f0c81bf54dc1c38163075e037c44e806b03225ada1d7c30704065c520b1c3872a6e037c44e806b00ea12342439737169a2cfc0b198b7103a1d6c3bb87932eba1adcbef416380ea037ca9b889d167e058c0358075077e2d321c3d53701be22740358075075e2d3459f8387077f1a048a84387aa6e037c44e8075075e2cfc1c381ed14a90e1e03a83af2a6e) (ReplayFast.packedGroup 6 0x416011802d24dd0226114808511c629241b58089069e11ca044c229010a29241b5810514de238c1748a5901c202240fd8a430a0e122c28084890692106ca0c991d040e291c2ca860d1482296a524c1fb118e0222471d96f0109231e011802d2325022604282e914b21f340fd8a43045214240179893091a122c23b836f07fa1eac19b808887fb0cfc1a58470845302141a7822886df141c016880f107605548f94229859a021406c81df06de1f34c208a6f07fa08a2307d67101c908a61148a5e88eb66545c544518f866102114c1fb010a59c464e41fb810a008c01483eb03f6292416688c701b2077c22882290c1e567423a837311c511462288a5e918f11444638084949311440fd808507d611dc463c8c714bd183e1f585090a0e13ec24685010696105c20d90632f111146228808503f60dbc1f5861502f20d3c1f585072a6e11dcc33889706ee183c5d448e3810e5662228c08507d60ba453788af101233ac52c436f85d229620fdca6903c607ec04283eb02b20ba42838501118a29641b78a4719d6038c30a880f101229448bc8a5314de19545268629074a3dda1e8c48d09122aac36a42e985d202141e8845111c629a24acc7c314d5238e04288090fc6091c246848b063e1d6c3d58a630f865a521e8ca6f14d20214246848707a21f2c66643d18aa60f441fe8a5f01b20ba41238487004600a4244980703c9228606c97cf0b6e07921fed537010a225c1be8a6a87a302141a7c8c514d10c0e57b8ab285d329241748a69010a0c0c462878285d329240428509091a00bc24482e9234a2314c49918a85d3292455598b305d20dcc0428509005e22bcc4a42e98a121234280848906060ba4b3f413b97621d345d04137961218a4557408b869e0d0c8064089868211c2042c085149229a40429599004600a4043808b0b7216f409d808911aa35741fe4089810a008c0149599010e022c2d38123026e04cc2de85b914da04ec4478a6911c622e406b8089162e228428385010c9e0d9c3f88a0f142225644fb8aa107a22c4c38e8b209543141c280864f16ea2e441f28abb0836384423881390736538c65c8b2b028e2a821e8cd3722ee2ab45948a9f082e0f449174aada27e5a0438e8ac5166e2ab40a38e10962f021401180292b32021c04585b314b12c565cc86e717252b4e56986e317052c26311862513722b42580cb09217e2e922f8c5f112a92b5656d86df15a92bde31186251372296a570c50909f664b2560c3e7158122864508a6a9583142427d874120bd2ade5cd8b17076a2d02559c629148d2aae2848023005214040168489297a513c3b448a1810a22821c2c40325aa0e1254ec48d09160c6c9454a9b95ca0ed45704a999ef20a047b44a958fc21f8c4694a8797522dec8c18a8695272ea45d086df172d295e2468cac949f10bc83a4a418c5e3852504c7d3100d276e24684892cbd0216534808514d91e2607a8903121644fc50c85850f1224ca4dcc48b0912040c2ca496f8a0e14040cd86549297123424387ad0f5e1edc35b8b9892670da43f8491786d20d845a440898f761ebc58e408581be223c0178023005200b448b88651296022404281c10d1623542d885a52c9e296452d86250bea1c744ed8672810b0224042894b122e219406f850709f600bc01180290a0200b449988d52c9e24642d885a50c2e296452d864f0bea18948194933811202145208487091213a403480df111e23242cf8a6b14b60de63d791828113245c2468489234a0c7c4328509090e008c01485010912298c52b9599011224cc4b783790ee6293c3a68237136b41bc268907692df298c4328487091600a42808489148e5a0c7658a5b095a18bc83584d7211524ce3f089329297037c2468489234a232c4b7894a936709d482d8b570dd62e8a4b7c0df119e232c1b989170ffa223c2468489234a0c7c4718487005e008c014802d09d202140348a6314d6593c52083690f82283c50b91bb11ca187c4af8a47149e106c41b8a5b0c4a28ccb2c81c1039e294c23883d11485257e3a694ea922f037c48b80df091a12248d2895f14de22c445b8919129602162438489010924660178023005200b448c4085810a13a24afca6f01be121c24488b1116e257c274808500d200bc0118029005a29ac52a964f14820d8c3e08a1712c32394087495f81be22c42468489234a252e5318a5712671b94535491994aa593c0e98a40922f22e453743859006100c1d18384920301d424584890206165433f97b880eb01d406f8b4a80d7037c0358bb691c7238c53488e78a1200bcc6748e391c629ac450d599004600a445048e394da037c53488bb8fd2123424487790daa0ff2450d7b30115218e3138b80903b3dbc4158f828fbb3d4c4158f4a8faf1edcb3d47a58a1652623cccc492a111e0601c97328223107408847298e1a457238ec8931a391ba6bee8c328dbb05d49ab4105883a0412348c2912ca90d6e1ad83248d1f0c1c649464d80b634c2323c4e72b5919063708c9e8c7f0da4b3a461f91261ca22fdc52f261517561f9961887c7078c1f1457786ee28222adc679216d121617599388453231c114437d8f860df2241c52f1add114620e982a81bf206c06f440d8a5e15da1e9d86d2c710efe2929376875f025499943158bb65d0217ec4ff2c050bd627393ee85cf1474bb440d58382))) (q (q (ReplayFast.packedGroup 6 0x283c209989e83cb2d745b187fd01be223c5a981e516ae0c0c5ad88d106ce42fc3e08afb141e104c8dd88730c3e188c4dc8ab48607232c1e841e596ba037c07dd73b11962d6207ccb5d16c61ff406f888f01122d4c123837316b20c7c46580f916b61ebc0f280fb141e46ec4af861f15f620dc55a40fbab6a24cc5888a7b01f6035a0f2cb5b0f5e037c4478b510c4a07945178a1313761f04ada893306622c4453d955d01c22d3a0f2c7fd01be223c042895f03ca56dc57d8ab50e8e1212044c08916b1079620a862f2cc902261818acd069e2d6c1b38445111e233c46188b716722d745b184090f5e1fc450c916327ea2d540f28088888b0c0c1a780df16ba021c207cb5b159a1bb45aa434f959a021418f848d0046122c01487e1119216ec2d080df14f602345a88b5d06ca03d43ef87c330821eac5b187fb101e2c9418b840f069e2ce422282f305fe2bec573822d2f3e4332222c0df16ba1f8418f848d09161f0c3d5880f164a1e14399884115ce0b541cf8f5c869f0214183820301810c0e1818b5b11924abc06f8b5c8607091c07c87e901e2037c5ae808704e903c612380f9010a122c244888f119e230c45b867f16722d745b183630f5e1ff420487f1141e46ecb33887112be1d1c57d8485156a18bc5a885a30b2e165453d8b4f01e2071ca6841e5810e2d7406f88cf16720b4c57d90bf2f09022622383b9076a2b9c588872f07d9021e3e5836e810b0c0c04481e5010e2964534831f010a1f34c208a6d0606304ca9b41e58b5a2282043c553060603640438089069e16ec30a81e4869f021c044834f0b421ecc30a855314da0c0c06c953714c21114248889916b51ece1818089010a122c24488092341185653683032a6e304453480850f96238a1a7c0870aa60c0c04488a10b89021e04485b70b720214043834f0f9629821a7ca6d14d20c0ca9b8085091a121c1a78899199a2e621a7ca69063e0214c20834f1739021e2468487004600a424484e9010e4694bd48a6287132d24c148b410dda46421a7ca6906de0212181c089010a230c53441fb86361f3c3d54089811229540178023005200b4b2781fb010a2904451895883f707ec04283890c2a2964246848b2a6e211c41d830314a20d5c1a7839d14a60c74b0291470f56291c53787e70fc2296c4a68a6a869f02140fd883b108e213c1a7438983f6021428384fb148618643e683892a6e213c41d830314a20ecc1a7c34f063e29a2225c3b115c50c0e04281fb1076211c246848b06361eac181856f29510c0e28384fb01b626da174cb6f16d61b7c5b441fb810a07ec17487c3071254dc45e8a6885d300bc01680230052593c0448a55059a021453588a32a6e0ba4528831b0f9e610446c88e711750ba60448a5514d60d8c45180852b6a28648b190c3140e291c5299605148607441d9844a843f311413d41fb94d20ba4a9b821f03f602142468489117a22ac53687b3234a25c404480850a0e122c014850106065814106865501ba3b2c5358a6f148e296448c8a5a860700bc0118029005a593c5358a6f14a60c0c5288a292b6925c604283f11ac1256e2048403166d24661b1894c8f67087c011848700521224ac4436f891a3352174c08906de29541748a5e8c1b306c5a3436f810a1f0c1c4421f843e0dbc1c4ca4114bd0dbea9b836f010a29a445e8a6a86df087c0fd8089010a1fa4306953706de3a54c2088d90f6624641c48ae90e660a4a3d9c509200d0f7e1f983de8713087c306953706de3a540428919149a07ec0bc8139043e1834a9b836f1d2a02243f48085308223643d985070e66311443097890ff625c44ad8a5308060e224b8c363145a2844ac18971166e102443986230c4a26e4594497192e228b42018449073a2924181965894932c840718b728f670214c2095370112141c5a687b302f204e448c8ae50e663114430978916461fec207838912b628b4b2c86231372081a48ccf491c823d2c80682851ead1ece042848d0916390441e460d8fd2022404287bf14926104451860c86df07ec044891901ba036c52f8a55111e02141b181cb14b22944ac18a470f662844b0291532022294a10fc0850f86087c5358a5f2a6e02244518a54843f087c04287cf14a1087e04287c314d602144228849111e1f2c3d680892b6a0d74508915305260c9410f8aeb07622d0210fc21f149907ee011802d03f64ebc54b808903f624641078e95010a141c280984114be290c537836f06063fa474c436f891a122c41e836f0f552a5e52f81fb004600b40739537010a1f345204a6d81122952524c089010a1efcc20831f1715183618f8b4683f707ec044802f004600a40168a551486593c0e8860d1e163a52306c02f005a008c014964f0c1a2904a9b808914aa290c0e880850a0e12342458501107a61047f48a6f060604a474c4a4181122954042889b14d2238e54b8a6e8c1b022452a808510921f0ca9b82e9914629aa0fdc089010a141c0178023005200b40fd81392ebe4e0c52a8a432c9e07441748a5106ae0ecc1a787ad0f9a46c452c434f805e00b401180292c9e0214283848d09161404c2087ab14de3fa41818f7685d300bc01680230052593c0428507091a122c28080e10f9e2964c2087ab0bee29bc7f483031d9108a62178f8083f704a40fd4207967a18945a64137826e2b7a0fdd1f31485) (ReplayFast.packedGroup 6 0x7ac0ff87bf063e467c3ff85a509d20cf419c880f0c9e02c40aa81be868b087c07c822f2a6e021428385010f861efc0f58655010a087c07c95370f8611143df83070f9a122c24485c30b2a0cf41a4847310a61e12117c21f01f219dc0428509005e08bc46288bd07d2210404080b704120d143c987cd10920a4c2e189b912de4c821a2c22f118a087c33b808507d221040408209184e0c7c283848d0916140401685d5068a20f41a58fe9037e05541ec88c68bab00b433b80230baa166407345d5843e08bc45e85c3043e141c07c85010c9e08bc46282090cee0fa462288c70a0e00b40aa8487091213a461391cf2569103e5388aa9153e103c55143e9863e2134806833f2cde231a117c21f01f219dc04285070a020fa42ea822f1072213431483b303d6195442a900d0fce0df470a8aa690ab008c785462980463c2c3ff45d5810a121c24480b709d10fa60428507005a5d7c0aa8151101e07ac3ff83b2845f19dc04299170106020407c83d10cee008c016939f0b62039a10fc02d045e0fa4431821f063602140fc85d5067e18a40fd45d58cee218c2db821f07de0fa446195d328aa30fa1f8cd391f3e21547c643e98cee16dc10f85ab0b7203e40428023005a54dc07381f90baa0fa480c43e3aa32021210fc02d043e08be33b85b9004616ac073421f845e230c43187cf0c260fc4284802f043e0c6c28484fb201a1cfc19f9454845f218c309808503f20fc433b85b901f2141c24380230052140401684892a6e4594346885f101e16dc2cf865907c6406439684e92a3201a4438966f06760d54a278df90712256c4578a8916662df45d18ce1062e03d411748af913222863768b9c90e32b7c56d88991595218e33b85b9004600b42d580ea9083121c24484e8900f19dc0428023005a020407246a185fe1a82400c7d5187d1ffe3f087c324610fa61f49592889758fc591844b16191f56246848730851f0618391b48f670fcc14942419f1e188479440f9810a142401780f91156534c13b873322d103e633b80852a3209043d980f9187d1ece0118029005a12241a1831f0dd7513c9cf42418f8622a4120422f845e437a372c1712b6119de244979d011119ce283850110ee193a314c0850a1200bc806880f181e1856172827c866b18545a58335161d185630a8b1f07622bca30ac3b915351836c9a87728b7f1c6439c8e628abf1f843e1848d09161eac40788412daa11da23ecff31ee50e1e243877b08f507460e88089005212248a2949683a30e1c044848709125ed40e88089070e1224042949700fe008c016847581d611463e8880686830d2c1a0900c888f2b3c59d82d315f90d16246848b068a0d4441e444588ea2ec2207c7b123050ece30688d92a6d0e1e0448275891a1224a7082751366416c8d286eb15b50df61be8b9110c62b121bec37d1576189455c437d8c5218bc5ba434f853e4f9a0fdc48d091607ea0f3c48d09121bc437281e715b10cd619183bd1535079e8d28ba083a3476454e41cba86a448c5ca40f98f96610206ec31f039502265ac831f01f2022406d80dd039722c4228807481bb022407c8b5901b62ce45a98b5b11460d8ca9b88ab16ba07140e587c11432458c0e880dd156a37241da80e1162103760448b5301f22ce45ac80db16b6228ca9b88ab16ba07140e5836309121f040e88a1713be28444fb87af147e021428384fb08fa00bc0118029005a079c06e861d192e17e41dd88310cee19cc81287ff1002146ca40975883a300bc0118029005a074406e8c9683972d6c5ae8b3906c62d4c4518b4f0bea560c50b89df066a072c55a89010b7d0cd65a9848b091219cc31195aa838b172459c8b5316b6228ca9b88ab16ba123424581c5076a0e8c5888b250faa451a0e2cb5316b62ce4451953711562d743d78a7b126628648b181d306c60214246848b29963a4c2248ab515f6100c80f8b25090a451c3e8840e81b70c7c59c8b53091a121c5b1889b081254dc1a78b5b11aa0d8c06d81c514f617240e987cd089225cc9d48a13201a24cc3d886b716a907165a98b63113654dc0428507091a00bc011848b005214040168335169e03742ce8c970c9e2d440e88625038a3ddc55a883d03ce3a6219ac3630812226c0178023005200b4ac18d0f141e286464b91631baa072c55a960533162c9206dcb5316c60d3c5ad836311360c7c283848b0a02122419a837d169e560c507913f070e036c588839d164a581432a8ab5214e157c5a843878736141c27d802f004600a40168c970c320ecc1db83a116222b9c59287cf0e6631121bec02f004600a401680dd01c2325c1d98b10866b12340178023091600a401685c90f9a4ea43d5880f164a0e741d08334869f226ca9b88bd16ba0d3c1cd83b52b622c421a7c89b2a6e22f45ae834f146a458c51689f70ffa433c5a78387299a074c1be438786c20df62da8a7a869f599c30f86230c4a2ad44dc8b50866b2c440718c9681f3022404280f901f60cd420e88af21d22d6418f98410f9a1f0c2e4433581f202245a98b6316b22314a9b889706fa2d6a198c085109a119c60740fb81f60212181c2ef066903ee17780fa81f32d7406f80f911722d6207dc387010903e65ae80df011203e456681e501f62d5a0f2c1e516ba037c1818b6316a62d443128b5d0ffa037c4478b5b11a20d9c85f87c115f6)) (q (ReplayFast.packedGroup 6 0xf8c2cf80fb026e2b443768b76826f0744243848909d21ee407c806b00ea01a44479182820b03ec082813700d6245c07c8075111e03cc0a881c7022a242c50c81fd16de2ecc5da83e516f907f607c806b00ea223cb3c80df16e1054607c806b00ea223c59d8b3d16960f945a64137957a2b0c3768aae820b03e40358075111e29f45448a79151a29fc48c8a7281f75f3c0e8848d090e1af43e987d1010a008c01684893011037e07c806b00ea223c3d789330fe20d8c53c406b891a121c035821f01f60ecc06f88cb03a222e40fe806b0a0e14042cc864f026e3e6c09b806b0766037c07d88cb03a2021408280e303ee07f428388b90a02166432783e305c64d6c0ff87751f5904de07d80850766037c46581d107c601ac08281f70b3222e40fe8136820b121c24483b301be03ec46581d109d201ac2cc81fd0b660f8c45c80f90a0e13ec30e810502a204de1be813703fa141c1d980df01f622e428088cb03a201ac24480850b32193c183848d0db21b541a68775085e3a720a8c1fd0a0e03e427d861d02a212241d980df01f6232c0e881fd0a0e22e4280806b0b32193c84997d7213d05460fe83b301be03ec46581d107c600bc0118029005a0cc42fc8aa919861bb454841058a0e14043278069111e021401681c103d6119c1be81511c2a2a7c5548a7106d21e2451940fb8cee0f7c07d806b03fa19dc042810503ee03e41d980df07be234420e848907d20bec1f3959b08e20cec8c0939e87d3142427d848d090e1d04896410580d619dc2d980f9004600b41f487d101ca0414a2a8509091a0f8460c43e98cee03ec1efc5b100d50ece03580f907662ecc1ecc5b10ced0ece07c806b0fd207441f18add08a20c0e3768b9a843f1f4435e41fd80d616b42d581d082ab451c13e40d78b864ffc4dc406b80d602140aa953d010a1424017830301ae07f4035841d004600a4016848922fe11c419d83730dd5035e284802f004600b410f811d01ae6504076415581f20e840aa81fd810a07dc016802303fa039a1d0c0850a1213ec18382fb0e810556035857703a20f8c035857701f2055445c8d5d01be2b745d986e7174905560358577083a03e428484fb0e761d04409848d004600b4244939f0db20cec2388ac101d901ae07c808500d6055446688cf03a254641e8939e86df008c01680eb043e49220aac677010a121c2448155068302042744155810a008c016815501f20d04042806b11a20c1c283802309161404016848901d6039c10f836b19be11c432a83492a750d1619e9258868303e4011802d037f03ac3f085090a0e0c6c3e4923110320f340df421f804600b48f741bf804600b4c56415583ee039a07dc48d09122a4c8d28c3e81f302142438023005a122433b80f9043e03ec0aa95370f7e16c4274915f2fd5055607d821f01f219dc0df83b330da21040aa900d0b6217fa0aac21f01f203ec0df83b303be0554284802f04f60214284802f0c2a1eca0efc31d101e1ffa0dfc1550a1200bc1ef8677108219dc10f8155037e03e404285090a0e00bc28081df0caa0784b02827b03ff0bfc60741df8cee087c0df8087117a0f8c07c8023091600a4016848903fe077c2ca834d289e04de1988137067f2c5437686e317450cc65c18aef1719077e33b8085010203ec0aa821f090e12242e181df33663de20ffc677037e22f47bb8677010a020407d8155043e008c2458029005a12240ef85c30b2a0d34a278c2701f20214284802f0a0207fc14a87730efe0bfc13b41ff8cee13247cd8fab328a3caa0efc08501c6584c407844b05fe0a4a0dfc3e3063e4034399872d067e59bc17140fb82aa02141f581bf01f623143e041bf82aa0fac04281f70cee020c18083731b2e11dc1a0847081f705541f5808503ee03ec166847707fa06fc1a08345201906fe042815503ee0fac07d82cd08ee230440040fb82aa0fac04281f703be03ec23b83fd118240344004155843e03e40428509005e05541f483b30606087c07c815507d20ecc284802f20ae087c07c815507d20ecc0ff8331037e041423841ff82aa087c07c8677004600b4a9b84450b6216f4073415583fe03e4042850109120c7c0aa87c3117a1ffc8cf877d0f0a0cec17990b082ab07fc0df821f01f202140aa95370f7e0c1c6074155863e07fc0df821f01f219dc0428507091a008c2458501005a223c46283d9107a21040348081184e201c3e781fb06de203c41d815501ce1664327840f036e347c1be86a707123ddc1d08b2c87b307fc0df86770f220dbc23e84730a0e087c2808fe906960d443f381bf01f200b41ec815503720df473a447d8f22087c3cd81ff10c215bc6a3447387c6021460782ff05c507fe0df8677091a12240ff831f07c61cb41f48473109621343ba900d0daa393c648447387d219dc0ff8023043e03e4042802d2a6e1efc347860e87d319dc0118085090e00b424484e90b62020407341ff837e087c07c83e908e654dc2df855f03fd11ce3f081bf0a0e212c42688c1201a077cbaf8e9500ee11f4bd38f7287d306fc10f80f907661114a9b884b109a0d041a2900d1c9e2a9a1a2c33703be0b3423841bf837e08bc01693c2845f210433b41bf843e03e433b8085045e54dc0df81fd0b7a1efa0dfc21f0cee03e41178345037e082401680230c1d06fea9b80850a0e121c280802d0912) (ReplayFast.packedGroup 6 0xed4ad88b1882ab121c035813b2086122483380df01b212340aa8f870eea41dc36a86c916ae2bb40e48ad70de20b545d188cb16850726244806b090e419c24680d901be05547c387750daa41dc3648ead063e403427d85090e860724be78ba283931224035848720ce036406f81551f0e1dd483b86c9091a1b540428b571e0a01fc5428ead063e40345d28aed09f614243a1813b2086223c3d789331422454c35e82810fa60d6c58c4155890e01ac09d90430e32121c23d86a92d6104ee244806b090e419c06f80d9091a1de43bd838720ee1b547c386c90d522e4a088cadb160e0b4c5a440f98dfe267439040df96b2079c0fe80df16b201ac06c80850a12141c2438023005200b424487e10fe61fdc2dd85a1116622fc9188f0507a22aac40c808d039204ec11a8485083e242206fc0df00d603640a881fd01f207fc3f9923102aa21e408888d682ab123424480df02a207f403580d903fe1fcc91880fb0daa2d640e48509005e122c0e881550275074606f815103fa01ac06c81ff0fee12242438b591e0a02140118029043e4f2c0e8808c843f12242438b591e0a00a411a914483ff2d640f3c1e7175107f65ac806b090e122475384d11d5505463f38dbe81f32d6407c92310ffe1f2c13a40f980d60364246900d16b202142438023005212243c9880901f22ea43fb8f050d6e2aac1e88151011a072409d823503a30bac132413b82762c120e4c06b090e12244da41518912121c782808500fe04da07cc1e716b1037e5ac806b0912121c06f8ea701f21234011802903ce07440a88f05202a2ea409987c7011a48c48d281c9174244b43708b9683a31224035848701be3a9c07c848d0b5a09d43e8912d039248c20a8c48900d6121c06f81e71d4e03e406c906717521f1c2cd92310ce641ac3328b8a81bf021424684870912037c2da8f0500fe054407d86d5190d054607c806b090e037c2448f0502664aec2da81512461037e24384891e0a134406f41c980d6036428484fb091a121c41c8c4281bf123424385750d7a037a0c8c023005a11c440983e701c9037e243806b1d5603e42ba9231004600a404680fb13b6037c5cb859b0c8103ee03580fb01b105463e8827481f721d455540f980d6121c2448ea916b2134475640df9e122dea035c08500d608bc041867681af12b4257960c81130bacc2e4075a8e212da035c0fb01ae037c044806b0b6e30fa035c0f900d601d406b8a9501f6123424488db11ae1fcc09b86d90daa0d0c43a9230826f2e5cc538ba081bf132433b40d781ae0f6406f8137005a04240c8413781f21424283806b01ae037418f87e100ea19dc24384890fe648c440c88c90a02169432784e909f6185c4478151026e07fc5c88b8f16ea0f9455d413781f201ac03a848d0912035c06e88c901be141c27d8617090e19dc27485010b4a193c284831f0fc21fcc918881902a207440fe86d50ef21b6411594f506fa072409b888f16e62b3c59d8b65088e2bf43ed835f01ea3a7c22641ff81f201ac03a848d0912035c06e88c901be141c27d8617090e19dc27485010b4a193c284831f0fc21fcc918881902a207440fe86d50ef21d1ca7a837d03921fec0348137111e07fc4378b4d176e2b7c58585f505a6414a0ffca2f120e043a0fecabf174a2e9c5b58ca31709074607c8677090e122406b85a500d601d446480dd0a0e13ec30b84e90a02193c284831f0fc21fcc918881902a20df4016802901be042408381c90ff601a43fb813701f6223c01786c303a21d0c137824506a610040878903237644fc4398b7317022e44b408ac483a30214243848901f219dc27481c9005a00a406b85a501be042403580751192141c27d861701ba14043278509063e1f843f9923110320544083837d03fa02dc36187f703a21dfa0fec6c301f201ac03a80d71192141c06e85010cee12242d2864f0fee1f8418f8509204e1b2481c81d1aae21dca0a8c0fb01f2021428484fb03c205420e4c0f90a12141c03580d701ba0c7c3f080750cee121c24487f32462206446485010b4a193c27484fb0c2e037c07d81c1039205460a381b7016610bc0bc83db0e8504de1f18676820b2e743708ba681bf03e4035807501ae232406e80fb111e19dc2de85a50b622a2c5408a8d150629fc53e87b90bea1c743fe8a1f0d4e20b206bc0fb010a121c24481d107c613a4040815100d603ec1c481d107c6041403580f900ea23546ae80fb01ae074c5698b8481af035c0e880fb01be166417440df80d6245c0e88487091213a40348085010204dc07c807511aa07fc06f81fd142e2dd44728a3283ff03ec0ff41fd81f201ac03a888f01be26bc50b839b07460eec4728a33101a2ca454f8ab9102a345209bc0fb01f204da06bc1d1010a121c24484e9010201ac07c807511aa154c06b806901f6223c0fe81c912c2285cb3c81ff867e2b6a0fec1d1010a121c24484e9010203ec0a8410583a20214243848909d202041f180fb020a05465448a830dda29d2082c1d101f20f8c07d8105026f2b741818bb2820b07442d583e301f604145b48b6f0dda2b3a082c06b122e02140e883e3090e12242748069010203e403a88b70b56167c08280fb111e04dc5a48b99176a2df41558ce10ffa1024042848d0912240c48291bb13ee5364b3e874715e21b5417f8ba32c46257c583413783a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e014808701b603740458b4301be0c6c18e8b19073a2cba06fc0db0116037c5c2808700d603644228507090e140480698410fce3fa45d38b790c4a3ad206fc0db011601ac06c88c31741022e043806b01b2022c52b4029810e01ac06c84890052231404580df029e460461f40df80d6036401488c501b62e82014c08700fe01ac06c80850742037c45c802924324e7a014c0df09f61424043806b01b222e439d8111083a1f8c1d0848d004600a401684890daa513c43a8343246205540e2808503ee2b04917836e81bf01fc042848709120d0404380db00d60364447848d091204140888775119e1b5406f8ba3174a2a145b58b850f5e24cc8c3811682230dac28484fb0e820f845704105b1ea037e04380db00fe01ac06c888f091a121c24484e900d216ac2cc88d10eea1b545d18ba5150a0de45bc408780fe02142468487004600b424484e90102021c1f6912d01d5021e0c980df00fe021403584870912021c27480d9091a1b543bc8081004600b408281110f660392088c0df010e1f9408290bf0a1200bc91c81fa820b036c06f807f07c601ac244808701b2123436a877903a20454082813b1601041608880df00fe0f8c0358489010e036424686d50ef207443a38d5d217e223c4a58105145e284c3f883630711041603580d9111e04145858af908125362082c06b01b2223c08287fd29d5044606f807f07c601ac244808701b2123436a877903a242fc0884115832601fc04284870912037c04384e9010201a4011802d0052513c1a3833b00d6036424686d50ef21d1c6ae90bf07c6223c467811515b62ecc5448b8d176a2c1c1b287fd29d628bc483880d158607ac0c8411580fe0f8c08a8b9b0dda2b7208ac07f010a121c24484e9010201ac06c83e3111e1ebc08a87f112660d9c53a411581be01ac06c88cf0326021c85f8023005a00a403f8489289e036c042848709d2123436a8779010201a419d834d0e8e357408a88a12cd5045650b88e5141e46ec03580d9111e122c24487fd29b256dca75832f066610543118aff14ee045455885950c4a073cbf68ca68327037c04390bf00fe036c1f1819320be40d456386ed15d5074603584871ebd021e035848701be021406d81d115da0bfc7af80db1746021c5d287af01be074403f83e315ae0d9c3ec806b090e132406c888f0a0e13ec24481e50856233c45c8b85174e079c552861d0bf241a48398eaf0a3215044d489a11282261c16d84b70fe208b42098051286d079e04281d115da0bfc1f3829283cb036c043808501be074457682ff00fe0f8c56b8b4305a62c0c0f287610efd079606d8b43174a2e8c03f806b01b22e9c46a84090b722a140f281cd077653220f2c07f0b722a140428aed05fe01ac2438aa503f2588c55f81c71e99021e06f80db00fe0f8c56b8087067d074603f83e315ae417c10d8b928393119c46d40df890e122403f84e900fe0214041848708f630fa06dc0db090e11ec06f40db81be036c361807f03920f8c39796c8839301fc042973122ea0bdc90c41c580fe008c01680ed0b6603920aac50909f61f343e8873a82772b741698b4a820b2b7c1698b4c81b7036c06f40f1850e37ba06fc6c300fe0cfc1f18ad481b7123424380db01be1af43e982191639037e37380da81bb01ac06c884d090e3a84751900c81b709fc03f806b01b2223c042848d090e122482f973107c6021c2748add15b602043d78a7512660da450891530d7a1f4c56483bd2ce501fe06f806b01b2041403f80dd1196232406d40dd81be123424480dd234a091c4d9808701ba037c0828b5b00d60364078810516b6037412380df091a12248d289b3090e0d645048b1106ba2b9c5ae83bd00fe2d8c3af8b5280ff041406f80dd010a0c1403580d9117222c445b81c500fe099a082c0df091a122406e91a5048e041403580d9010a121c2458f0509a201fc09d88b9116222dc45589b30b920d643e88a09228e0cd41fb905c8277037c04280dd060a122424691a50a12140409d837b02aa18343bf415582aa01ac06c80df027622f42848507063e121c244810509a23aa43f992311032232c06e84fb0e8607241ea95b0839301ac24484871d5212348d2824703921ba482e41c9956e1b845d28b19076a46420aad7cf0277121c06e8247091a12248d289b3010a3c1403f8023005a282423a40dd890e00a424480dd03a2037c03580d9111e12245668b5b2e761bb45ab8b55217e3574b078afb16c61d1c3ba84130faa0fb45ae8b1129b247ac51740dd81be01ac06c88cb01ba232406d848703cd041606f806b01b2121c014848902aa07246ae8105119623240e880da820b055424384890052074406f81c91aba42fc0aa81050e32121c035813b20862b345ad8afb0dda0b4c5aa8b390faa30540f241c982aa0724bd0848702aa079e014848903a3451478241c982aa04ec06f81050e321dfc243806b1d5a122418f80d90a12008c01485011196037446480db0ee63c1404687f7024655c20aac13b01be041438c877f02aa121c0358ead063e03642848507091a14042448247234a0d644d988bd119603743b987f3202e48c2082c15500d6121c756848920ce037c18f80d9010a12347c387750e5e403483b86d50d922d5c5c98ba51e0a09d437787b7119603744648ad7168604145c2807f150a0d840e989770736) (q (ReplayFast.packedGroup 6 0x2172280c023335d13ee011910089e7008c87a44af80466452256c0230c791236011938e8917008c9fc448980465752243c0232425121601193b888fb008c6ba44758046202a239c02329751146011940e883b008c88143fd80461432018c02300610aa61f482ab1da210741548f1d251a3d241418f5309a24264a5886a904a20f844d4882b1282238416f8e930df50aa61fe841d012e1d1c7a4828309a21aa4128909907c203ec4d189a90d9a4714492894111c2001c12282d905be1bec1ae8405113e11244ba82a887fb3d641fe841d1eb21bfc1558ed107d2146424084d10d9242646fa89a31352268400581f513fe261cca1874f09660a543158f552e8606b479997f1251a3d4a226c38b058209e2225d8911fc232ea20ec41d1ead111e01e807709ce128ca5882951b691116011828f217a1c1c29b9101058a5b1c30196a1071e085434c87ab0ee61784088442780461c1c02a853722020b148fd931523ee1a643b687730eea10a420fc649022110761558ed1263a0fa220ad03b206d103e16295d688073d6405983fdaaa23c721fbc0231c790fb601580cb30150fa628c982d1e990f9e3bc911287cb1de4c1e43e390560f8684c86a930450f7e3318e7920e2150a00cc01909e624b411243d989ce36f21e8c4d729890ece38383b2877f20ac1dac6a730465d6a1d9c775077d0e8665d88270cd249721c4d9a504f50e1e98792ca86fb0a14122c6a904a209121bcd415266d0dbe2e6865d0c010d9e01c929286c74774013988d32950d7e1438f4a86b71f94c3f4359a4ca1a64c8843419e9e57fc7ac433fb2163d4a19ac02b1e290cce31394fc866325aca0a432fa542024218ec6c310ca3832181c87b1b8d0ba69f893de85c7142c90842db8bb2523a169c43905bd0aaea3c8f4e81b7008c2889335243e0aec29b9265220242e44059181282a0d3419d83470bce036a064c0c9295d09d60209290849720ac3918a052d5d09163938007076a0b7a11ec69d266d08be41c9358845717240ef85c6843f1aecc88421b82ce0e34bbf42198046033463d420782ca5a2a0ffc70d04f907f62138767227907ee11c918083e7008c6f841e7a5f649c20f2c145001a4d8a0efc7d12231074e415938c83a3154caf141cf89ae45c20e2c88f0d1906fe1f795848327520ccdd41918046506c9dc915082ab008ca0d8e3d22a1053e1b694548277482c05e4137804608f41218030822f22a489e4115944a287c50991bb0fe20cbc43941118046489ccba8888820b0d844198a0281f71aa434a909880eb146403a909881bf1f142b895e281bb54c48c08c8681b706e49ef40d98a4a586ca1990db030e4a0a045d2e911b50226a839286810b0214123828b17d63dac7b182550496021c7b08089228a391c72180551e3e00be6ef99c5296203dc0174089810e139c1458f631ec214641478f692f963d7a043c05b0a5e13942604085848e0a3c145827f1ed22fac7b1990909a2135c7b08f5f00fe64dc09980bd25710206209911a80ff138cacf406b871a059cba7827c805f1044941402d84fa0f5413b4029a73609da011c06b01b201fc0148023117a16c4be780808047008c3d6802f0e3222b40168b968103008c0408b9b0f7a2dc2040c0230f721edc5b4402f80461eb401487e100fe01ac06c848730c248c40168b97115a20e42d88bad0f722db2016c023005201fc3de85b116d9008e014806b01b200bc01188c1117a2d1a011c02900fe01ac06c8023005a020404288b50b6206fa042c02f1696021401487e100fe01ac06c850709f61234243848b091216c42db87f30b4a185c59d8b3f11ae2cf42a385f5228e1f7c2ac90691d623abc59189ad2462200c47480fb0d8e1b545a14085805201fc03580d90a0e13ec24385010b6e232c4588b3f169616c42d286171676081c32785f520f5020601485bd00fd00be03f802f06be0d841f1802900fe16f453a402f810200a40ef807f010a142401780890106021a044c02900d6036445488bd07a210ac09b80290f86077c3f0806b01b222b441c80dd0e6e07ec225408180521f8403580d90a12141c040831b0f9248c404488b1103200a403f85bd0b6200a4011802d2b620f5c073408981020c6c01487e10f9248c43fd842b00fe01ac06c848d091616dc2d288d70ce603ec8a3807f005216c42db85a501121f7c24684890daa141c27d861700d6121c045907f20de3adc84285810b06036c32e907681b72e1459586cd0d8e614a045c07f005216c42db85a501121f7c24684890daa141c27d86170b7a01ac2438ba10d921b143658ea520d641a40458b2b15022d9c20180f52fed022e0358487091219748334089891a122436a850709f6185c035848716fe2d945ba8b790bea41a4364907e810f022413e408180fe00a4011802d03e500a603f80db011600a403580d9020a234c2cf84870912020427d8509010e1cec06f87e52c1e21d491887ad0b7213a4034888f150d0416040808700d6036424684890eea1b5206dc081011600a403580d911b6357446a4081811600a406d807f00d603644478085090e12245d18ba516861ebc1b18105170a13a43f880690102285c54288e503a620345198abf12022de2082c0db174600a45a1836300d60364447808b174a1ebc03f859f16f21fc4508918519ea16ac5b540df810e1c64035848730c1) (ReplayFast.packedGroup 6 0x3c448784ab1392015429b97db058a08c40bd80851ece657cc948f350d3217444918030810b19ac38990991342266c26885190956173462686370afe21943b986c30d3203ec0428276848342644d488e11282268c49291c50d52134412882830fc2091437d82d907c23a4c16f4081b2ba390c7238080822b42644d08987059a13447718e7f1d0602cc79786210d9a00ba06cc0d91f4a5f5c47340d986ae0b3426884ab21321aa4be689a91342238486c8987022a18ac1548edd1f0639a473680b305f21c4c79482410462175436680d90ef209547d487ef0df50aa635490991342261c4d488e12f9a0b3426883630c4e52c4ce28ddf0c420a543ef80f702f6104436682a5126a26ec2c2878d005e095437d87ef0dd24a3476f82a91dc91ba67c282a91f15189e4028ed70e523b7a1b1d0991342266c4d1890f0a3212042558627100a0d8c76b8ecd2ede143c29b86e88c4f42644d090d90956013cce299791bbe4d8c118862710623b5c8998ece90631a1c94680b718a90d8e37e84f5100a3b5c766850f05620d8c29b80b5090e08c42ef86651d9e060c491863710ca498c01f8773026e4602402d28d0f5f02cc791462b8c563e9a08ad099135223844ff89a3238a268435484d10a321b2437f8df527fa620494284cb0e9e5b9c14387af100a224408a88308c5721c47c444cba13226844c389a913fe134428c86c90dfe37d4259874f0c565b9a040c6a9213226844c389a911c227fc26885190d92589437f8df5254a650c3a7805300a20954040435786ae132c76989099eca24069468f5e86af5f5c1ab88e71f490d5e12884d121321aa414183e1134626a48e28925128223841228721000e0b7c37d87010f6a0d5c44f966091cf3b849468f868c1f144c383877705620a349c096a1243e502c3e58699042a183a472c51911ee26244d199b691c7065c8fe48cf89562052466c5130ade64bc4004447825a139c93a8447004e622c18291de91971a2ca444815816e205208fc12b0b56047a463d45f25b12316342952e8c1f0ac4cd8860f3369230e427909a916f02d445b48c189560be627392e5016e04ccc4582f8917f26848b84889ade23de240ac77705620a3493a99b1061e1a6422b846f22261dac299881511110b2621482c8917b46043b948bb816e04ccca348b990ee20e4c2b48b7a47a47c4a748e8d0a6e065c0139306916b50cc9b1817b306a3ce2199d0d9130e0ccca1948b3a1fe3c523cec28d0f3904c6098890885f349d417c8446915f05640af8ec71d9d22b605a913a8f3b02d490a9911055e009c18780ab014e118cb92819727590e5614683950f39132ebe68f68896b132ccdc84b51f5d228643294588747547cba34121826a04848b3438587460e1243cd3c50a26639cba9880090e34a34771486f82e23f22431c3f71f0921860bd8fd51e7121760bd92d690a317a44284559809e43644c3809b0ab250ca0e8c6690a86268c11d8d010d3a074215fc2bf1d2d21561498c168f371e6c7f348538b9a197492e95ea90a30e5c34748498d0e4a023f0c5190a8226a447089411346249414187e0908321343c14833842216b2416c2ab1935206629984870e260e22406c38133610f8e1c0822281e33d7407883e2901719ac118480789d22fda401c81b31052006ccb87ffb0a2473ca5147fdad22529495247e18d520944ae780070df60b7c3da835d064a110c8b547db810634a23eac17f04ae4c423e6d0b9266d1f26a3d89a121b239aca60997b2c36061c50582a5126e26f2181c53306051f1eb9594ae8f83178c1fe47bf8a6a646a167c2cf1ae51ef628a84848f6f0a5405047b38bca4c5a3cdc42f20f91e2601b97708ec320ac80586248ebf151c30087b926911ba63748ece8e6b14dc24347338c6e1bf4b6947298ad6143cb68956d0e1e4fec93146e38a1e1b8a392c3f7184d1c8e9008f448dd7177c375471d8bbe1072378c69d0dd91bbe33786651f5d1bb6386828f31751bae0b787288dd3177c24346e78e0e4d52371c5d9090d1b863378c588dab093cb1b45bf8b7e3db421d8f5c8d97523430b46c590a2660a35ec2871056058439246b7825a03340b58fc88d1f50cc86d817b052a1cd40ab46738a3248743398edf0cef49ccb788ed48ce706b4b7898a51daa09fc320465582ba4b2a320c82b0cd658c44d1921d238a4b0a31ec5912f9118a61438cc486b70aec1ad46259056481230ec5332a8e3fa230ac01f28b9183e299847508a117e60bd97da8bc300ec02a80cd0062084c386828f089a05ac09545d5809e65ec9cb85331f4504ae08d83530256145a2dfc437329d16ee35a84448b6719ac28c9631288e65e44d08f391f0a43642f2943302f64e222d6c2c504ed169633584432c6226ac490963303b1160e9e781c288a314ccaa290f907f90f2e0b083cb2d650fa604a946c85c71de4ba2423184623d3a155c53308a10aa617191e684630fa415482310555111e27392f70ae613e48e991130d2636340fd914488070a34a05423181663c7402784d11c7638fc72084030e8e0b34273931d1eae1c5484c86a9298201d44d189a90d8608c449288e1005e095437d87ef06ba3d6c00383e704fe0d7c27c844685570aac76845778a6658aa2afc4e7025a4c147e4455982f60a54969450da63e1112011c02324891426011931281ff008c07f45078046))) (q (ReplayFast.packedGroup 6 0x5ec43288832c863dbc2d9828f046204c613b802b004e084c09881712a0d0d8e26897d706bb3e141d98f8a86af021402882a9009e00bc26884ab0cba52bccbd82791352268411889d721b2261ca1993632b1a05ec3178f39102a09e4042802f09a23d7c1288e731ede590c7c587750d160d8a154c04f1bea5f5c7c44051805e4c7402880b32fae3c8a028c05106ae021401784d10a3212ac1ae82310cd651ec13c89a91e463e147af894104a20aa47c587750cfe0d8e6e187db18b10d76beb805286af00bc04284d10a3212ac32e85cd295e09e44d489a11e4625044cd80b300aa3d7c128980d0eea3e2c154c0b31ebe015438393a7058a08c42d2963702ba3dbc79c82a5851e575a028c051053b4c74017405180a20a7405980fb26b63c8a14ec085005e134425597d71e463e247c28f5f00a61b24a5a8251046226a433589412c6e3dbc1478f370db60a7433f87831ba634cc0418c68853b370462b80831a4d014e79193ab1f090146017931d09a20214a5789a1130e26a447089ff1346249432e8279005e1c6439c851909023c8c7288e571caa3e2405986c91bea12cc7af800f0002002c02980510b0209443e3825d254a1be438186ab133223a43c78a25141e0a947c588670fde1d5414e8956854b1c34059888f2b6a24cc3f8822106aa09fc1409061089a3cdc3eb884d2796099463a42a3a82a128213cd2c726b9021601780851dba1c6439c84d1095609e402782a31dc6183c04b8ed304ce02ec1288c0107ee1dd476f8ee532f6198c118868717f50a8eaa88279810a3b74766802f0a2609e427d87190bb6177471787392fae0de476b4279810a3b7477182791b56643c89d4279810a3b8c76e802f1da6099c12884af1dbe09e477287830cc630046948687018109e60428edd26b63b5c2b5802f0a2638bc38c873928ee09062ee85db06f10216042804f005e1c6439c84d109565f5c13c8241046265ec151928d009e1344cbd88628483233cbeb804f0e321ce426884ab048208c4cbd82a505473e0c7378fa3007a0f62120d7d71212013c38c873909a20a8c7c18e6f007a139c120949d1b7a1acc7d18563055215144d090d926c6214479f42a98cb6198c7d48775107221d462088d703d63372151d7d705460a96946886285474a34099868704a25f5c02784d1337e3e2c3318545135226844a090d928664d8c45a817b1e7210ac739906105bd09e6beb8085009e37d431542558a221c1c147850c848b1a746dc40d98dda3dda042c02f0e321ce425580d901663ca4042935b0c1e3cba0c8d7711e55036601780d90956064411887190e7242644d189a912fa25049ae808512120944b1b84ab048a1444120928d0d6a39bc2228f74848b12ac72b8f831ede144c096856f2b0a0cac2224191a132268c4be935d274e021206cc4ab01b208c40179099134626a44be894111c24d74315890904a258dc952869d03220906288924683233e0c3768f6e822b1fa446a40d9a132268c4be935d010a42644d1897d26ba02c44e4913b1f050216794928d1e4500be06c802f1dc202140598f2d009e37d47d8851909564264ce289a3135226842bf890f12fa275c86c935d28663e1c0bd8115046219ac8cd98b51e863eac2f287b30a6619647d98865306e222208ac0b31e5a013c6fa88c11f61021673e873909a212ac7b497d704a242647c389a91342238486c8987010a3cb402791b929626714a1986211f620a542bf86c30e2664a47d598b50c5e4d8c27382311e8604cc42881150d3a1bec3f485c70b8a1a2c24f92f90f0a48fc0c88ddc822b474c078d3b70ac502167b490991342266c4d488e12fae3e1c12884d10a3212ac27389c90e2a08c433580851f6215cc8e9869d0dee1b0c29b97db058a05ecc9487731f56219486e408589561d1c364877f1ba609b468b408182f61952017c6a901b242644d189a1130e26a4470892509a2090404080f1010a013ca6099c50c420a543ef86cd022a0914714802f0e260d5412a86fb06ba1fbc0038ee504fe0a1c3bc82771daa4dbcba2424581b202040428245009e1344a6082410d5242644d180f11342261c31086cd1bbe104415289351376284cce280f70fbe024c86c89a911c2249490e8519090219acc5a87c90b0a1e342e7802f12aa17f412a88230e361becada8006848b03640408085009e1344a6082410d52426407889a1130e18843668ddf08220a9449a8907095608c409980b7021e2eec5de84e708f5045606c8081010a013c26894c1052a377c0bd86a92132268c12080f1134243644d488e1124a243cbe6851909563e24771811509ce095438a86fb06ba1fbc0038fb504fe0a1c96c82791ef608c41c6919b1e890216354909913460904078921d2f9a12ac07d82451d9a0ac43898537116e08c43398ecf02ba02142e889ed1dbe479c77240858d5242644d1865d0d7a3b540c18084848b02cc79182f9046219ac35e8f210516111a07dcee301663cba078d0991342261c4d489ff1346471426885190d92589437f8df5099662049f699430e9e014c410841310e62804151408181b2090435490991342261c4d488e109a202047698e431c8e3dac38980f11e3e024c0278ddf298267143108411052a1b0c36386cd054a64a401789371ece09543e385810df61c043f6899681e302047b5909913461c4cbe68f5f007a) (q (ReplayFast.packedGroup 6 0x3cf476d99c11f35189e292802f1e1e400c815803509aa1f52198c511266e1c1c29995451b8e220419844458a2213cc3bb8707005e189c76d84d50122111447546279ea23b6c7cd803509aa1afa2ead31d0b71173e0c583868b7301d43bb8081009e1c1c0178f81099a16e47a8935d12f643649cb94330a0614cc0bd8f9b25ae4d8c79e45b9805e3e0426687770e0e16e42ddc97b26b916e6027802f21b24e5c9e385331f3501d603a80808b6705fc1c345ada2be17122c2c081059a01d21b5c1330d16039601d80cd02ca4e74072836b0411151ea7c8c4f072217942ba85468aef110c3368da0810b00f4288808481031c6404045478f2e0cac2f580cd02d603b21d9c7a707f90cce066803080eb149404b802f1cce3d8c73180750a220ecc05d8edb09aa096c01f933704ce00d40488bf711d642e424e90d91f360cccaef958b17f63d4479e85b9257d0ece98e8075805e3d8c04b84ab1f025e7403a80bb1db613a42a34075895600bc7c0979d1ec61c1c03a85771ee60ecc7a8825126ba43ec4c1897b0422250486c898705a6436ca1986211f420a540bd86c30eea07fc3b6876b0a064b5c86343b3805e013c128935d130625ec4a090d92f2e4f1c7d083b31f3515de0178f631f0212acbce935d21f625ec10890d9051e524cb504075805e3d8c2bb802f1f0212acbce8e631cce16149ae897b21b2261c86d94332b1a0a540bd857f00e916160178f991f0209fc2928f5126ba25ec86c90d521b6466c14a98a31e79151e12d937a89970dcc5f140818102151a1acc6ad04ae402212ad41707f90206040802f1f39036e1288c008103020425583590e0e14dc01784ab1cce3d8c73182510b0a132c7c08511270e095476d9337009213548f180350d3a1cbca0b8dc711da249406d8225218e084416281fe899700bc1288f9909565e7435684cb30724d7476d8015042225ec01d8055006243549d397db019a3d440bd97988b0b00bc1288707095616147c08511263a3b6c99b804909aa478c01a869d11da249441982248b0b0944bce883330710cbe12b82511df9095628884ab051e109a06dc5111cc6399c2dd40818102151c13f802f0956036c059802f09563c147c0832f1db5020601780811e4e00bc12a8f9c810302042a3457785023dca040c02f149e1c1c040410184b62faa040c27f005e12ac7b18f811f320a0401c979d0d5a3dcc24b84cb058a180c4bd8edb2bae0e0486a93a72fb63cf40408f5081b7019c7ce926502021f9406d4547805e3c9a12ac255005e3d8a12ac02f09561c1c13f8e671cc60a047b985ad00420952286c0372882125a275c34723024632265c03725d6243225ac685118512c614a9606893f153c2ca44478ae604b4074443d887a4cea222d0d9272e50cc281885c887b210499c4411838257e421b817b0f6e0b5a1f0c83b27c10f66289971080e714cc2ec82db0cf6213c3f3807286330574bd785d106321d7a12cc259087a0b7a1dac56311021e2a1bcd3631e690d7640183b486af144c3ba86e6863b1974c3e42a98d16056410442a58fee236214ec5d128d109e638587c0848319944cd85d703061cccbb7423d848213ea09bc5110f9904c609b944e805f51e40174085ac52095421340758e1a0a3cb63813080a31c34152402f810a00bc2688051047a3b340278df51dc61c1c03a877704f23b7c29983b3272e22fc7724279805e0144042823d1d9a013c6fa8ee300ea1ddc383809309a2146424084ab0c4619742e694af32f6239413c89a104623b5c86c8987272e144486d93630c42140c14a8ecf0d861dac34791510d223b54457828d1ca501d60288085047a3b340278df51dc638a4716802f09a23b4c13380bb04a242646008bf7338a52c403a89a10eea0a5c14d86c30d8e436477294330cd203dc5fd85b90b6e16ac5dc8c03179e2fe41b487eb0e5a151c46e8c05103e13aa11ec0511c5e021401787190e72134428c84ab2fae3b5c11e8edf0a6a0a7423482311b5619aca3d8ee313521c1c15d87772ee6036c4eb876f1dca0a4443298371da90a76028823d1dbe00bcbeb8ed70a2238bc38c87390f9a0144769909913522384128802f2fae0a7476b423d80a2021401784d1047a0aa43838537057649943bb831d0edd0aa6268862309563b8c3648df51b56643c020800b0f3a5df43e39911055e1dec445869918421d2c636423d810a197431180512fae3b5c2f6802f1da6099c12882a9047a03045fd8c010eea1a3211ec0512fae3b5c1548537005e1c1c769825104ce134404294af1342261c32e86230a2214641ab823d096e1b0c1ae8379231a04443b4437989a226844c38519096e1b0c01780512fae3b5c71787190e7212ac3978573007e04a495f85370e0e0b1412a95770c050d8e01385ac86bb0144beb8ed72d4600ba11ec4d1010a52bc4d0899b0cba1464020823d096258ccb83423d810a134412894af135223840178511047a1bda1abc7750d1634a2154c0511da609442688085295e26a4470802f053b1444771823d2549014614e8051005e134428c82a90e0e0d5c1b1877706ba09e429f85771f090d7601783630eee021426884ab0cd219ac1ae823126ba25ec46384b486c700bc383804f010a1c6439c84d109560d8c8b886692fae6714a5880751352268472b8f851ebe15fc14a86c313ae436429994330ee6) (ReplayFast.packedGroup 6 0x238419b82510f6e122437b4337a24226944bd899b00aa02cc19b43cb89ca5b74928848304ca164c19c81b92fb50cde79a83371ecd02060429427072a04ac189808501020f2c966928d1f0a199428d8f390bba02cc48497810e321ce402a825109ca17ec92884830af615fcbd289d512825b74096963704ca0db4ac28f6e87970e9c7c1408187960e9c33580551e723e142e8815d0a3657a42d289a12fb64e947c5899b0eea02021e5c0b31e6a3d7c7b3815d0a225a7c2a98728872b0214a13808502560e5401c93a70fb63d521cad3a707950216042812b072a08c403a84270e4a1f5c7c7442797863e42042c075010a04aa1cad3a702550c4e095995f072a0c4c095842700721ab426b96ff22422694bb889f31f450e56095995f062604ac02a80b30a6e1c1c2388395084e3d7c1288f831f0a19ac28d85cd2bd626a44d08941133658dcc068f6f0eea3e2c2d284432f2e056416e827f096111c603a80858e321ce40428f7e862704ac21388e30a6e1c1c118839532be238c1898f4c880714bc0c8c4030f1504ae0c887330a5e016c0958e631cce5b743e6942709ca469c23880bc8fc305740bf85290cc21f54be2439580b614448598395270d1f6e35684d70a365c8a3ebc66b32b51f5648e891b121e4364a9044ad8a3e06243328632872b5b5c2719261282d0cde28d86652d365e94264857f24a106461ca84ad0e660cdc297812b0916135c356803903223c721cac395095b659c19b83f709591f1e05e91a8895b1ccc19b84ad0f8e1ccc19b812b1a9e02f43e647c7a7b61f1c9468f3902b63dba3e3d3db251a3ce47c28f6f02fe19948d1891b212e16cc7af84031f1512b619b812b251a3d3219bc733284e04ac19b84ad0f8e1cdc79547cd80b665a23e3cfbf1f8213ce01c96f8895b0cdc1cac3951e4511c692884830b2612b219bc733284e0cdc23884f30f6f3e8c39bc0390d5a135cbb844f388e2670c19b44ad85621e2c90d828d10fa537a199c03b066511c639994270e6611c425643958e66016c27292510b2614bc93085fb0e321ce409585112d3e5b5c2b187d10b3a4c64c9b80bd05d60e5488a44ada5fa3e0a238c3370e6614bc27292fd1f0a50ac4d095e8866f1ccca13833687970e9c7a6433782560cdc189c3131ea50e9e27193d8866f04ac39992fd1e990c4e01c96f91ea90b968d9965685730e9cb6d421d80ea3dc47cb843b1f1e058438382e505f6087429984f30ede05e42568cae843b3e5c21d8f8f104e1a347c88da31a0a0f2c39b821d1b3d08fe03a8f8c845f0cec238412b8e66139443c873300b6139492885930a5e4984241822f047e0cdc095423f859a32ac3bb80b705220ae4189422f8e66016c27292510b1a164c24185fb047e3dcc3db8337045e1f1a3e4c1f901d11f1ea138f271ec63e647d08f9b05020944b7a8f3d05a6057c8d18938866f0cdc3e0c2652db91ede02d84e524a216342c9852f0bf6509c1668cab045e1e2a15cc2b922291e5e7918f2b1e621e4601c878f8d5a135cb8f8dd0847f1ccc11f85130e321ce43c781750a5e1a1c27285fb24c249da3c7c733047e4f6c28988008f1b0f1c20e412ba84e5b740b896f504ca0ce422f91cf0256165c8cc474b852a0f8a11fc7190e721ccc297805b263a1d2ca1384e50bf6584492886c30afe164c2c6822f2dea08fccb38f1f09ae00e43c6423f9e463e0c7c58f391f0a17440c5823e845f14bc93084830eea1a2c74b822f07a51e3635697bc8e971ccc29787070eee551405b87190e72016c3a5478b8eee0a34cd8915124351d7e36186f88e974a8c272802125ca49441308593056a4dca399c0751f1a01d498e872f9e4a659c7bf47298cba173492f95ea8e37138c98c92b9090643aa22bc51b0a3e3f6a15cc2b908ae0c3a374c1332a191b9e4d1921d06391b3626a8eda8d8f5e747c0411f82e200ec08f463d833e18f233dc791322519ce28082648c4f057c50a44278a26177c27d4075884e0b3465584ab0c1e01d22d9c6672f15132e292804f0b6511ce0af8f3c86c71c1c9d2828f06c5109e03a802f1ec6132c2138513005e1c1c7938edb006a11cc7cd84d5121a148447589872b92122636181558a6e1c1c16287730eda1dd40aa8489085242ea213c4cb005e12ac79385370a261c1c21382c5051e42f437696c71e6e122445e44cb805e3d8c28984cb09e64f14017832f04ce025c2558f9b1db602ec01a867b09aa44ccaef8f508997144c3838473005e132c1978267012e19cc0db80bf17b608043134673899619ca35fc8f52b15132e289870708e600bc7cd8097095600bc02786bf036e1c1c10086c704fe502c1408f732ca63d4405e8fa104a2110c5ed84cb17c11b1e255802f009e1afc1008097036e1b1c04b80bd051e2f72363c4ab005e013c35f8201286623dc492890f251a3cf47c08c5d1ea243bc00a93e28d7f4a3404b85130d0e3e6c79e8f8100724d8cbce86ad11ee25f424c8553186a2002100c18904011aaec73868f8d0e233233dcf05100d19ce255831b8d0e144c87e8173025219542b7831b295213a494d936b25891956343988321fa04a42b7884b3319081e0cb82068bab03340b2939c8b73069450e458593360202222c4430cda0762198c65f1f41020629b817b0146228431b40758b0a16e435c80810956175403a8777088a0cc4292802f2d7a)))) (q (q (ReplayFast.packedGroup 6 0x4dc0808f7f1cbe144c38c87390479040612b84dd264e1ab489089a507ee3e446e88f97281609fc804407b89ba01ea06cd43d281215ac35a86b30aa2123203dc0d90a3604dc9ed80350102103c03d831304ce02ec0808bf709c20b4a189c0d9080604da169cf2333363ce203dc40f026e1c6439c80810626040403d81370a2613ec2ed85dd0e321ce4189978100c214bc383827f05a6505492990630c121b3caca80210d350b4e13f940b0102099c38390611f1605541b182c523f6215cc5d970d0eb60304af7802903d608763e28c6480f704dcbc087190e72144c27d85dd0bb60ffc040813701b2103c38c87390626144c27d810104ce172c030851b0a5e3d7c169807b1f16374433189a913422504470899b2f2e0b64c068f4d052a087203dc8570eea300468b80c130f2119c03d42d385a625044d48dd124063e2c332848885a73dbc7af82d32c6e3e2c244c78d1e99100e3118402881f2f0c06cc4dd091204dc28987190e720204258840f02024de41fb85dd0bb639d47b38f2b1f0a5054aa1835711e203647d7894105020b4a207c52f0e321ce46a7840f10c512c624481370a5e095c3568d7b09163caa244c1370a261c6439c978109f60fdc2ee85db09120ffc7c2448989123a2a213c1370e321ce430743ffa82a50f219bc3f708050c4e29787070eee5514289806124ca0aec27d91dd0d9e47fc2ed848d20c64d9c20687c50e820bec342808a8493099c12d821789ba11c20e7c51b2e0214fa0c7d73d07fd04de09b8081031e3b740e78f29042e3e8c021851f006a39bc29787190e721c1c26e825725224c4447688eb11de062c4be90d9134a3cfc993809b1ba23e0c14a8fa9270e144412a87752a9e17a42f38248842f010c73787190e724a44476897d264e0e547c141cf839e146c09b80610102063c76e84dd04ae085c33286631ea63ea48f8877504ce60b468b84e11f05085e040818f1dba095c26e81cf026e085c133995b09623e0a10bc62300c214bc38c87390e0e1ddc15d91f123fe51647a984290f6e3e0c28884270221073e0c78fa301023b7409b8deb1f4614bc3838777057649948ff94590d8619249c38e8b1f05063e19b8217026e020426e8257031e099c0e7865d062612c626184b08a2f15fc3184313866e13740e794af1342266c4d488e1006a5be42e6865d0a36188c0408137042e063c133825700c260343ba8f8b06260b1410ec77500c214bc38394db23fe57bc10e817b03d61cc431b8d05112a34aa189c0c10d1a2fea0e7c081026e085c19b818f04ce095c26e81cf0626145c3348deb1f5e13843ba8d168a2f085c09b8081066e137412b818f04ce073c18984b104ae1374261c4e100c214bc91b8d171a221d74af744b1818211c62708bf6862737ac7c241cf831e095c26e852f264e44844d281cf1bd61c1c7d783130eea4e520c7c25709ba5e04030852f0e321ce43838777057649948f891dd031e47fc3b786c30da64bf47458f851e9a191443d93f1035a19ac7c58f3922e217440ae8d2913460c041bd921d1b42380c44f8600879705c428b4337826e085c04083371dbe37ac030852f0e0e1ddc15d91f123fe1dbc768864b0c9219acacf938709923b5c01c9958842f04dc040821701760f2c26e825704ce2fdcb1a8c010eea3cc4334995b09c23c8a1e5c0811d9a147c09b982d25fa3b5a10bc3cb042e125425884d9006a1ddca7393271e56448423844b18796085c24a80352df11256b1a8f2288e326948b8983d1e61109e348840f8a221c1c3bb954524360a34cd8938104aa431a1e5c13701020cdc76f8ecd07963b5c26b851f00721ddcb7f9121134a5284c1e8ee4879714bc38387772a8a1c6439c8395ab7e138400e8dbc866f020410b84f31dad094e28f90d9133637f4aab4249908a1eac367876c847f057c8d14217a5fa04da0c6c5370ede5d5c050413780ea06347c780811db2085c11f8f911ec2093c26e8267026e3dfc274995b1a2e19a43ba8f96826f01d472f87190e7204da11fc0750a3608fcc168f7e847f14442e6865d0a36020403a8ed91ec2093c29b8707019213749018267008226a44d088e1133660343ba8f97058a02ac060821d8c4614dc05590c52bde05ec0d081eb0c6e0444682877311321d7a10bc0751f1e1c6439c92650d86063c7c8946b046219ac10b8e8b1efd085ebb9946b0e0e14dc3bb82bb0ede01d472f8511270e42e499a864904fe0a4405682f70439063e2e6865d0a360aec3bb80c909ba0104a5791dd218a16144d0418d810201d479296351db104ae0c5865d32c9006e26c847f006a010c049865d295e65944d189a5031a063c4be88ef092a125caa0855504a6092410b801a81934a4426e80c881030cdc11f812b2f02020405985371cc64b342ed84e50bf65b740968483091a09941b698650c0e4e8a19bc337038208fc095805501660e54a1383ca872b020411f8337072a3e6409580b31ec6094402a8707066608442079839084e132433092510b1e3e6a207c27f0502103c7b9442782560154040823f066e0e547cc8333042202cc7b182510d5a00e4731978121de24a44958927123e260c49e849b0aa617842088f72872b08fc04083a71f010cde040812b274e3d4211fc081047d0c4e01c86ad098502166c080a881030214a138081072a04ac04283130fae1ab426b93531306) (q (ReplayFast.packedGroup 6 0x20c60178f7e90430f8c188866310ce381c01795d90fb63dfa40ac8150622223c01483df1042222cb3484f1034247fc0178efa90430f7c40a83e310ce0c443c88ed2902b00d43c7888f06220f8c433866307be00a440a888b2cd206848ff802f208120567038527005e150c82087dbabe61b0c0c844f1816213c23c8c0b118e513c64459669034240121e0c3c1076e229a1f1c02907c63e7a1e1c4f107850f8e01487911f110f7e3ce831187be3e6c1ef8f2707be1f6c18883e30a4e0a7c9358f7308720a04a31817b0316480479e43e386221f6c1ef88151ee63c9c433888f1f320cc42e688272c8628e451b921d21b263542fe92dd07c6154cb758eda902b0f7c40a8f269033222cb3496c6902b0c443ed83df111e0cc440a87ed1e7920560c598b913b223fca14431186220f7c7b147db87be1e5e0148f9e87bf0f7c7c299671e550f7e3ed888f0052205440c83df0f2d207e70391f91b410f7ecb3829f0cc6146c1ef85431ede268486c94292762218240cc02906221f6c40a85131e3e219c28d8663111e150c4d0899b31723cd43438e0723125c5a40acf2f32ce3e223edc0290fb620549ad8fac902b1e443edcf850052579418887db1f12150c4d489d710ce20547c18f6f2c863d7a40ac7db0052223c7c48867051e05c4b428e0718e607b46768e731e46062c79c47ed851e1c34944431186221fb43474803b35a22148c498fa8fdb144c42b817505225e0c98643118fda200c0148f9b1f3e219c05b831118e5200e3f680291005201e9a096690445200e1888803100b3eb49ad8f84900702dcb9687f99f1213cc7d343a58b5637ca188c0b7111e47e444291892cd21e4c1d287f906212006295818b3172592404f47f1ab165924c5c47ed9002223c3f6995b0fe120067c08edb2b8e3c9a3f8c88f0f2e1fbeb1a8ed68fdb3c443ed86630cd2571c7f247eb8176099c1978c008923369c2488d9c873b0e743f588a3113638923f5c39d1b62225c6d6443588fe10d23f0cd991bb222646ee47db8cd2198c83d47d99116221419c8793233d1f162d085b709811ede27c994c8f1b5e04c25441f8a06107a265c15d09951e2e2e887e08f131dec45c477789b21e223bac66d306d121624288188ebf148c4c746e782ca619a07fd2f30dcd007e00f80fe80c7018c99443e18bba0f82307d2ad116d077e3f381de8713142c1c445198a26493a1a1c3430c1d0646298819088af146422b46c58a261b1206fc4e701bd1d062b798588e67144c831473181264a62392c7471c391c1e3118cb6872b0e549a546e782ee2f4a369c4db1a891afe01499288d2f0d1c34b464b8fb23422232c09308c9191626d94428c1f0d3461642fd89c60bf2304c457211614a47ec45e18bc23dc224fc5c12bea127c07545e182be3cea167ccfb059e34122a7c23120450ea621c83a881ff153c07f859489f7106c09d44c380b613948a4435986b2130c27d98ef205516961008fb91f79167e2cf8fd1203605fc7fe459f84023eec0c18fb68b3314bc02d83b109ca120cb6245859862380a29fc52f0906498422e435986b242a481844fb8cce197c81444c38cde40ec331903289631084bdb448d8cba3eba245c48b0cbe19a4826448ba0a6198c8254489928e1994bf4447398de31cc4488c7088e3381c70288951b4111769e4919706a50e966388c6f113e30da06cc3a501b10ea66c48d85075236ba1b1c48306c5109e29783f72f6d04462148110882b15d407443b18fce558a1d2c3b1074a56421d8cc25076230aa207cca518010cde0308337246d100eb9f96770c9652f21ffc3e31ee50fde21484250edd0f8e2398f9886633e641988f9a877b21ec34188d8873b381c70188991b410d8eb9f93c924a10d66857841486af1ab41409008866f16642634313886e1994856423d84a21bda10ec6e7295d04ae021997a803704ac00d419180c248dc2cf84c680f70694441865280eb19acc02402980f601d40148f8c831f010426340d99812302c1ce8c0c805301ec01480d882ab05c4a82410180c2536c9b680c081b34bf47c0408180c247c2014c52f00f6020406c810104ce14bc76d93db1e7a04047b184db04ae00e4247818f04fe0a04a058f731f42122c7cd80291e4e1afcaa040298e0e594c376885700c20554162836323f61d6c01480c103d607b410e418f9db604de26d835881b300e403d80811db63e64356932704ae136c4bd898521aa23cc06c95411e4e018416293a5218a65dc060817b032e4024286976b1e7a09fc00683e30289036603d80811db64c9c4c0910d12f643544c1892b09b6095c3568f9900720364a738f2681b31ddc7338e63007214bc0309265057647c486286d328b23d440bd84292012143413f800f001a089cae683231e7a06b491a8f9b01b23dcc22e816b031d03660b083bd2d6501ee040807500f63b64040807b1c5e14bc09b87190e720364040807b026e0644297823d1dae38bc38c873932490646040807b026e14bc0c88ed304a208f476b82671daa0fdc76f8313017611c2189c2811c5e144c38c873909f617742ed941506ae3b94169c4390cc642b211ec48b17863b7a06cc4c909ae036476b4191866e04da080c3f7032101ee03d8035026e020403a84dd04ae0404792954111de269411e8267017630041fb87751f2237447cb423d80f6109a080c07b00ea) (ReplayFast.packedGroup 6 0xbc62c8f91039a0bbcc5141cd9b420e740e68c7f025a16a42de959f017107be07b81c71ea907a607b888f0d1a0d640e381e91c2a05e466041e9805203dc0e38f55111e0d641488f9b1f5a14747c28fa31e8205742e8962f1e5602cc76f803709b2565cb9189a30d3a4874a0141c785ca0a6428981e9038e03dc44780290f2e219c9358f7308ee16fc7b1888f03dd0c36289885707b205bcb29873d062a1f449d042e5853203dc0e381e905ca0c342ef802927ba0fc2186c28d06190cb6b6690ca861b49ac62e80291ee63e7c6d5852710ce10ec2898667111e331c1968f3d0bae060c31b830d13a2568c4878cb31a925d9c30983ad1b650cb60148cc71b4a568c672818331423ffa172c029038e07a414c80f724d63dcc7cf88670876199c447881f065a0a342898029198e603c172432d805249ac7cf8867111e31742d281b7051a0c362898cc7190a184cb8542d58afe1b0c262429983d2071c14c8f73087603dc447868d0cce00a43cb8867103d0a860c496b5279e16ca14cc1c703d203dc447868d00521e5c43386671032381a131c88f103e381c21591892cd24da4aaa830a83df36c44459341335a07ba0f4c0f71ea2071e0e382cd01ee223c01482630a2607a422182a10532219c9358477100636c214cd5e9135624841668443053200bc2898663111e00a47ca853105aa49ac23b8f7b186e5f140608f4509ca177cacf8d9907fa16842cb8491335a1cac89a42d5911e207c1f18da110ca215cb1d85851e8a0ddc0c184790836338a150c0f7038e0b34131802903d2110c14c802f074a3e2214cc663111e00a408380bd186e46dc23b91f9268a215c2398c7317d216843178c5083d3198c11881e9059a223c05e8f591e3a219c14f8c732cd2308a131c1c7059a198c07b888f00521a3408383df0692219c3fc41e99eb20c44aec41c781ee071c44780291ed63d24433834903d2146c331802f0a860c447b041e99e923c7c05e8262838f03dc0e3832d05420b54059830d03d236ac198802910ce02cc28d8663111e150c18882988663146c33183311ee10c36148972f0d3a1ddc71780fe85ab00a41ef42a1865a071c07b8029061a49ac16a828d05410d26331888f06910a86289888f10ce198c0148cc70a36150c4d489d705423c8421d8d95114d0a86433888f03120a84172843b1c950b56146888f00520c342898cc710ce0b54118430d8a36198c7ac8f2f0a8665e40c489ab00862484771830d1ef610ec2d981db02b2056c08487231e8a00ec8d980cd27390c36742830c865b3d7c01480f71f120cb46d583a58a36198c1988f7e865b00a407b81c71f12219c331888f1e463d340c4926b1ede10ec40f82e523f255fc66d42e599da0b946d841e9812e144c01480fb318a1dda0e3c66301ee223c014868d03d20ea41d2832d07c60e6c7b588671c0e207c445934123f222148c481c687c711dc2df8da0865b00a4196900e874b198c44783df074a025c07d80370f1d0f7e28d866304620cc47ac43a98cc6223c7a68f89074b219c1a4ce07103e222c9a091f9110a462421d81c7886210a46c887fb26d2071c67141e98cc6223c1a4886703d1071e0c181c7237a00bc63f895d0b5216d44dd8df7143637a21a4cf6b1eb2146c3318543134243644d1921d17122e1c7d38f2f069258bc1d181892aae0a447a286fd2dc50d267d391591ef50cc62a183118a620184433851b0cc60c42196c8670a36198c11880610a62150c188c9a1062e57cc4cd82950d8647fca9384c6861b0a4407f42a18a36198c2a189a1133643640178867111e65e40c4961b009a33b4aab86370c7246ccb2b82a10ba61f7c2c38db1138211044ab42d598e602e427284d71bb9098e0c494b683d3381c8fc91890fb24da2083c0bd18b103de07b8f9b01ee00a440240f7820e0f8c1a480f7111e00a40f48f73065a3dcc21c88671b6231cc0f5985083df462419c992d075107a69358107869203dc0838f7308720f8c16688670622223c01481ef1f320cc42e69643104e28e490e98d50bfa05642a98207025203a4a0d81e91b6107be4338f991ee6197cb218a39243a0ffcc6a4107869203dc1f183111f021fb423f8f990b9a399c44783311cc2398c166886700523cf4386828f089a3cdc4458d6b1c0e0f7c08c8c83074a3e340838db105aa31cc69f80b11db6098c2678327304a3772083c28f1e6e1c34226811908be080c0f7835307da0c3402e81072e4a165ca5943a59c0e07040308531032257bc3e286c3052a38949548fcf0c7e15fc3818705120a567c32583a4865b222c9a091f9110a462419c8793065a0ea21efc1f918e50d2607b83df1ec50a662748f051bba4d048fc91891b1503de1f188670622223c0148663102a0a643c8888b26822214b348349080206843d187fb23fe165434380f6862f14c403086630a4e219c4d489a12be627fc4cd86c3252e131c27a85168533208440a83e30622223c014879111164d04cd691892cd213c40d091ff0fb6198c433802f2bb23c344d489d72c865b1c78140f7911e207c6c88d7d19c637dc21c843f062e0a643ef80f722f91f6e293803709b25c8c34e87b7242d1e4641083e30cc6219c18888330f22219c3318e070fb621060178ed88fb71f6caec48339c0e149c03484d92b2e37743ed84e890430c4444780291042222cb3481a123fe))) (q (q (ReplayFast.packedGroup 6 0x268434290d91f1e5ad41bb97f51e4a3e541aa8f7088232994533851b09c207bc76886652bd231644d189a10d0a266c76e85cd06ee547cb008ee30dfa3b34297818904a50cfe332833e80b3015c07c841100b10e86354944c80b33b94141802f1f2e3a2474384e100b23ea4a0491330ad650f4343801d00423d1c34e85d707423ed429784831af228c408c92bd0b910166772824f050600bc7cb851b0cba57ac4d489a11282266c16c8295086202ec02c4431ab3e5efc8ff441180ae03e420882670d1610c42b5956f05260a0c1288cf6886300bc1338f8f04a2364a213c1712101104607c8057235e1a2c270826704a2345c694865d09ba3b720fdd86d03f50fc602d854d0a92193401843eb8d1205d423381c926fe55ba02bc0571f390f8e2d794d509f25a7a1d2c52f09c21a2ca0385730252120c27f85c914461fdc22e4331907a0f4a0fdc3d32b3e57742c6883c80af0fac8d78057074a0fac7d0832f04ce13841418cf705261a2c0fd8f9907c634843f5853100c248dca8e83312a610fae1d2832f04ce015c1418cf705260fac2b5956f1f410fae7d08057074a099c197828319ee0a4c34581fb1f1a3e6436683e301ae345c24e8d2087c717dc2fa8c9507e634f20e4c689109e07221efc29322ae05c401580e906da099411a802c874b15cc02b83a50753474c273803d094613e48948693254604cca7681e70fa61f2432343a580ae139c01e81331f421a2c32385c1093e007c37280e683f7099c1978d2881af1aa4ab3405781ae4a342b9805703f65a7c27c803d09c6129c38d98c683f7015c271805b2d3e13e42608593007a129c894869324c213fc05e96dd025a5b9411c842704ca4d84cbe93fb06e6191c075868d3022234ccbf91fe80af015c06bc0c11db6028612d805984ce300202bc57309ce00f407c91d3094613e427f80a1017a035c275954503f61db4a8b80bd004a016402b85ff025a4f54cbe80ea83f746040fd8bd681af1a7494684e72c1e26c46208a6714ca31a41418f990b9a50e4817908f01ae3f8a050c0f900aa139c01e84a309fe13e41d282c501421db434c984902610e968e9960f05061a749468f991f3e1bfc9fe89eb1f1a1b245cf96a88743149c12780350032004a1bbc6ff14ce4fda009d3fd2872004c4f7437586b231621aac713274a0b14511802700ba028431d91f683cf00f4b4f84a709f24af4894401f8056007a07ccf671f3603e40f3837521060d5478b437583ce03e41a4c251069107a613384e11a2d079e7cd80f904ce09440f484e11a2e137476f40f99f563e6c01780f91f2211ec27286a91b96135c7c240f99f36079c7d5803d139204cc2738f2b03d23864261805b05061aa473a8e711f5e03e43458fad0a5e120c92885fb225209942c685930fee11b425e934d11b10d5621780371b763faa1a4c47b04ce1a8a198c69325f1079e7d58f9b03ce0cc47c2826332ae3b7a198c1e71f3600bc7c28f9109ae303c2728c40861b118422a853e860336dca1e41e783ce0bbe06080db84ce036a0f7c4e12d59079e7cd928d03ce07bc1418fad05cb1aa491441e79f3607a40f38299817a1c6a0f3cf9b09ce07a429796110d8617ec0f38f9b09ce00f494681e90a5e5844361805b24a2164c03b8715084e166429f824706aa0a647aa8fa32fea3ddc8fd86b703710a66354828309de14ec86889ef13e227d47aa8fa3124e273c48f8943000e1bd42088c7c83cf00f424782510d52079c37b9903054d098e7c2842f1e5508b634298da83df642c7d141e9805e3e420efc52f078e121a0eec8ff08c9076e270959e839b0a4c6af41c7852635a20bec5112645052689a820308e503ce97e8230814b071c7cd80f3038e03dc44781ef005e02940be85df029211dc2df8c371f224f7405e417d838e03cc0f780a5005e19bc07b888f02923ddc23b85bf07c630dc05e8f411f22056c2988cb10c0e10720a4d26b014b03dc079888f0d1a07bc33781c70292041c1f18c59018205ac06680a52a0e3d9c7d1857708f225b427d414981ee223c34681ef0cde03cc1f180f701e6223c34681ef0cde00a40e38fad020e2e2428e8f671f463d042218577197605740178c59103e46dc4d18cc11f22383c1f483eb2c8e14c409d87490e7a445c6ff40f3838e3e6c07981c701ee00a40a481ef02fa3e147d681dd02b20334c5e920102f61a7428e8f77087619bc17389ab1242076c08481cd1dbe02cc01d91b32739073601b81cc83bb071c0f7802901e605240be8f770cde10ec7d682e713562484c0781d882fb0b34655885705225de4b9783d902fa5c94385870903be1f94b6784bf005e3afa0bec2cd19560a44186414981e60b3465581c701ee00a47aa81dd1eee3e147d6814902b63d020a4c51d1eee10ec7a081491e5602cc76f828d02f90526337817f02920b9a0bece75006e136401794fb2e463e442a9869d292a4df40be41dda4d603ca0e6c4d92e45070e289885705225de4bc186ca81e7071c7cd81ef03d203dc447868d06b2071c0148fad039a3ddc21d881f1f4639c44138e05231e0584660886908763684447802f05ce31641d089a313560c0417785cb243a24846948d7d0dce18140e181dd0e9a08b419e835506ee0dd42a980f31bfe12f4a918df6839b00a40e380f7111e0d6434681e903de0a44131816b19822194447868d06b2) (ReplayFast.packedGroup 6 0x3d9478f85cd0cba024c72484670d160a6c11ecb892a523daa0e6ccab1ebe10bc78f809300b63924233868b09ca0a6c7b586ff047a55bc0e681c8847b3d7c23f8f6509ae647a115c01300b207e60178f6083e305c4092868b09ce15cc7e4801f0b810756094986e839b5474037c4f90a061b7202bc0131eda03e47ae806f00ae073448080c1050e21520e6c1cd00ae3d8c7ae8f5f050e00bc7b08cab0a1e1a242b584e1287a05441f08293182e02ec91b8693257a5e3c0f8822a839b240402b41cb8fca131202bc1cb1ec63d247ae8f6502c2015c7ae41cb9ec6146c7ae8f651ebe1734415865d0a86214c4d189a518a6487447785fd007e154cb7592bf1da6042477f41bd89aa53f2041c51b2f5901be0098f5d050e123c353808280b3004c7b140579056214a009c05700de3e1c009805881a730347838bf08027034c0fc806f0026015c07c80550a3600bc0de81cb1e9a1994af489a9134223844cd8f7f1e7214c4bd2857f098e567c36184c90d5208f20e5d7550506133a0dec0b1039a13ac7c540d383f201bc00985ed00ae0a0c0e58077017a073460b839b069204e42ef816f04e23f541c694f717aa30bc06980d1037a0d2c2008425070648fc0ea896310861eb4513826b18e10d260db859f17d1072e1a481cb1f1513ae34484672271133e354808283f301bc0fc43e387c65a6a0c9c665032511ce77481831dcd01be239806e88c300bc7924349a78a1ffa0e6c2930506305a0dfd8830ade06fa0e5c56f2add01be7ce805700de0d2206bd12f2832046c0de406f88c201bc7d0408388f60732037c06f0026015c353847b05061a24b468d5f052655bc427956b08ce154c69680d70396020c37f829b1f3d01be02b86a708f6318436380d70106372a009c057002601bc7c344bd89ba65ea037c01300ae01bc3cd9967214112467e98de28327064caec447989fa5062037c0f909e6004c7ce400384b61bfcb73800300dd11de3b8814488e72f0c07c446180ae0cbc133847b0d4e34ba0eec47f03ba66ea22ac8f7013911263538c6118e248ecc2142ef8c4a3b14810401385de004c02b883105de004c02b842f088700bc39742ef802603e417781f9085e3e642e68f8d1e4e013c2948e671cc611fc2208f9f0e26110c7a8866103124f1cbca88f711f63dcc487897d13a618dc3b8803b025a504c79e94350a8e03342a9915688873e84793836b1f1911060ee91b886d73e642e68529012651147cf87130b76013c86c936321b650cc79e829502f601ac1b542ef802643cc0fcc0571f01004e0fc82ef0026015c129c4e508f654e20fcc2ef002603e428d80571f0619742e695eb134626a44d091c5124a250414184411e461cc47c4852f0e2611ec354825304a20df463080071bf61c9c0c58f6f017a0c8c10181f910363ce41c683f888830a0c7c195eb1342266c4d191c50b9a197402d851b301a62bc7c4443f86663ce2177c05705de645cb4642ef8026015c07c82ef0fde3c8a177c53100c23e0c76b8283049e1974af589a912820b6414a94db018257bc1338d28802703e402b80591f0210bc23f828308f61a9c7318fa11cce3c9c7cc8251007214a42e6968d1abe035c0098083017a0a4c7cf846705dd0d26607968c85df1a2c14d413b8a5e120c9288a3104ca0cf41b6837b01d603a406781f90979036e09d873080b30d2402bc0db00b2015c0c6c02f1f25036e0c6928d05de06342b5943d09c21a1c06d80bb246e1a4c95e93fb0b9207c430d43a9adba5b94894418d831a016402b80f90752041c7ab8fa52bd626844cd89a91282173419f84e300b63b0428d807f0a6248dc218857f0eca5e947a1843f04fe2a641c6980d32650ea60c6805700b23b0407c8fa52bd6268486c865d1bca3cb427183a91ef208fcb7a8f4287533ecc345813318fe39f4034839b08ce0a6c6d08fb1229e50a214dc05b24a217ec2c68330831b015c02c818d01f2146c14d80bb1f660ea42a183e3934243641f1429b80b2015c0c680f905363b847d984dd09c21a2c6e143e39eae3b84b5a8f2c87531a2c62c429b8182146c2a189a109c2266cb008c410b9a1374789418d80ae016407c865d1f49000e0018009074504ee892862d2851016602b80f90a360a6c02c82310cca57a401789a121b2266c141813b017a3c9460b818933760a4c5f48f95073606dcad9838d29ee30bc7c7877121b904ee118802f2bd2268c8e283a9050608c4af489a11336268c8e286650a36434416284f50dfa063202cc29b00b200f402b80f9027602f41f193188277016401e940900b2110414d805701f2146c03f857f067e2f1c2a189a1133626a44a089a3238a32fc2988077087e04ec0bd863309ea4342220c29b00b2015c07c85ed0882041e05e81072631110607c80570cba0164271829b00ee146caf589a9134225044cd8431050610fe03f8593052a5e0416c8247284264da1f1d409020f02f401e833f07c6041a14dc05900ae0d5414d8377805e4a347c7429b81f2015c02c89c906aa01a4099802f0cba070428d8f971e4a1a2caf5828304a226a44d0894113360b6416f829b06ed10467cb86891f1d0ea67ca8283315d0dde63f8d5906c20a4c1cd8449229e25ccb83890714650d562b983a880b3015c07c8059005e03041aa8ee503de3e5a1aac02f0182299428d841104623b6433295e918b2)) (q (ReplayFast.packedGroup 6 0xf425286b3293a1a0c09993a90ac621dc41c88d111ae1fdc2cd845b250e194c0f59946847f02aca1381cd015607be9d584428393049401d84e70ae6191c2af93050dca03aa025c04b0156073401794271ec1012e0e680ab009607240f7817103ed08f622f845306a507de340864722be111a0f7c1ef0d0604940b884670412312401d84e70ae6191c7e485c10e2a1fdc0158615106e0f7cb4e8d55194217dc6ac41c9839a072406f80aa8393073402580ab039207be0179427045a3e3a0e4c0ab039a00bc11f804b015605c40e6802f2262509c79d8f7f03de02542e8847f2f3a5eac7ca404b839a02ac02580df805e509c7cb404b8096073401780ab039262a4a138f8e8097073401780ab047e073401781c9015607dc017828510564eaca1380df1cb23c940258f94839308f40e480ab0d06188c09281c100d22efc4f18c58847b02ac0e6823d005e07da11ec0ab039a08f4017823fa84e3e4a11ec1cd039220ac2f680ab284e00bc2248f7e839302ac0e6802f039207dea138f70839307340559427031a02ac0e6802f0392509c8aa80331efe0d747c741c98bda14540e6802f01564eaca1381c903ee3dc20e4c63d039107de0179155006600bc7c9802f10560efc7528fcd009641ba0e4c683226214cc30e81f7039220b462482be847300ccc1642338d52385a0e6cf630156073498e93ab284e08ae7938f8d00523e7c363942483f712049d58f27226208cc79e41cd9ec607ec0e680ab284e4eac7ce8f271f1a3e647cf829f251a1b1c93c41fb9f423d8c115817103f508ce2e88440845708ac0e680ab0d02509c9d5986b08ce46640bd8239209e41448248fc71fee1bfc2408523046650ca11cc0ab0d02119c8cc817b30d60734a1393ab1f3a3c9c7c68f9f1e7a1494a1484810dfe08ce1f488f684573d8c0fdcf73039a02aca1393ab1f3a3c9c7c68f9f238e626a0e6c1cd01563e843898533275621ec5108e31297a0b0c7cc897905b62f2c0fd420f8a4a15620fdc19f0d02187429984031d2e1fdc1de41ef8e261a0430e8533284e21ec71884670ed252f48cc83bd0db2067c3fb87a92ae107362f681cc81bf00ec34094270266139c97b85730c8e129c27f81ef01be0c0c8cf41f783ee20b20e6c0ab0c7a00ec340861d0a6604cc38981cd09ce4bdc2b9864709fa359c2dc81ef06a655c4a9982390ed907be01d837106f6375a0e6c0ab0a2a069a0e4c7132af248820d3c533090e0aac389863d0d02187409981a702e231240f184510392085413b957108be0c9c8cc81cd304d078e19584148393069c0b88c490a66121c15587130c7a1a0430e8451042a35e40e4826f2ae2117c193919907f2073632482a510b1072629984870e261a0491f8e310ede0f3c20f9198834f0aac389863d0d021874299942702664eac149976d090a442410a84510aea56a419483532ae21a5c8c64199805e3e52095c65d2ee9039628f8fec8157015c98e80ab01ca139432a805681cb03947c58faf1f4213cc7d440e58d1602ac272805701ca04ac7af8f6709ae370c32e86551ec904ae272865501ca00a427297532dea041c7c18f891f0a3ce41a78f22820f641cc1640e59ec61a2c0148f9b01ca139432a80f989ca5d4c7cf85271e4e0a7c7cc8f732dba5bd412383ff1e7a08fc0c590d31272519400682dd073e173a072c467109a236c46b87f326820a3cb9a873c81af119c34584e502665b740b897532dea09948e582088157035c055802f1f2d035e02b80ab01ae213434584670052235c9a0884d08ce05c408340d7906266fcbce847f0d1600a44d88133038201a40178f911cbe3e3c7ca8e5d1cb219742e680d70bc231fc5c3961d1ab6043c38187050aae155499f40ab80ae02ac7b69079212200a485580d9899a0d9a055d9bf1cce04ac05580cf82e21ba2055c12b01ca00ec345813300523dcc1ff819901f258848ce805504da033c10681a1268e1b942d880ab23b222341cc88d70f0e0362067c46d03c653c405340ab8076015423e96210d1604cc10681a1268e1b943f987f704ca03acad48235019e591405587ab10721eda0ccc03b0d1604cc0148c49041e4dc422d928725c24d7c13684c9033241dc83386c9199506667b18f9f06ce3e32095c0b1005203e2083c28f07f503e67c08f272f3a3d8c7cf94251f19039673380d7819a059401d813301ae54349b8939c81af2524345813303325bac066803b319200a406b81eb032a4d1c1b885b1250e0d4c04682330061035ec2a80e480af004c02b8f6880ff05b406b406f86325e9202cc57f010d013629486610b9a49cc02689c30dfe6582026c1890b9a49cc0b089c3139a43644cd996112424f1cb0d809d0c6e1c040ec804d29d6104c0d34057802603e402c80571e9201bc0608ed300fe3d7c01781ef1ec101fe21784d902563c7a037cf490cca146c0178f610a8626844cd89a913fe13940378f5f12124a342e6810700fe10c491b857f052a1b0c318982f10ca27847b5406f981e1f3202bc22b039a03e402c851b00ae004c7b6806f1eca19740e48f5f09c201bc7b2865d0b9a1a2c2338cab04e207ec5c3823c84e3197405d8c5883931b4c769406faade0724037951d07d6018405d426b89c205c4a03803f025215cc84084f9094e172401292bd1461073607c805900ae004c6558f6d045607349468de509c6) (ReplayFast.packedGroup 6 0x95c3618694841300bc7bf80811e9a0aec8ff817b332603244d1800d121e5bc4ae68f3884070a3411141fb8d024a720f8c9a1335107be26e810e83a34ab47bf41c981f21a341ba40e5882e106c90640b18bca4902045c2510d525ec2025c0e500a64c74029808b009603e4341877f10f614cc05840e58116012c07c805309ce1a2c0f893d904d5037e14a86c30d7d02c609284e70ae6191c43787150c2a474c3fb92bd0c19022e02980b125fa014c05884e70266012c07c868b27520c7c3bf8483010e14bc2c991291d2e1d74297912909ce120c946803d09861a2c099829304ca1fdc2e4808b0ae2311430140b18096014c07c80b10d160722058c053009603e427381330d164ea401e831f25ee15cc32384f909fa474c45887f7016259345f7953303c2053c22340b18ae6139c323803d2b62127a029c0b100a63d7a058c0df0162074206fc04b00a6074406f80e501f200a47b58f6103de66fc7b241efa7563d9c32e878081bf037c0e8c0531ebe074407280530052079e9ad8f6a83a303940298f1f03f63da2072c0531ec5033e28d80e480d753fc9c1405380a6012c035877f337e03e2035c06b00a61c4c3438741303e43f4015988480d7014c01482930e2600ec9e28a3d066a620a029c06b0162033c4188052819f01ac0588053019e069e0178f8e819f01ac058979d00d610bc01480532756033c06c95ed1f21033eaf68fac80d7033c7c18053019e3c8c0358f89053e00bc7bf94271f0a4f9cb7a8f388277509c7c241158a3e57ac2e68731134101ae02980cf1e46012c0148f8701f200bc7bf852f0a3e395c18f81330d16021ca1384e50afe164c7c284832c223a5c32e95eb0eae1d744d0899b2e0e05ec0c582091e720564035881d10a5035e334848c819f04ec02980cf00960494014817101f2110caf3868b01ae0822067c13b00a604940b881e30a2a012c18f80f90efe110c067868b2dea139404393a90b1a045484e40d7adea509c8e780d6827704ec0148053196a60b209dc03b02764a8c11c805282775594149804b0efe1c4c07c851500a6069c09d8442834f11ec092803b0baa0334b7598c902ca11b41b693832b621b0434596f501165b0c0c6413ba53e0456297805b024a00ec34584c309ca509c043813b0a96120cb08859b0bd64ed423a808a80a7012c029888f01f31e14014878281bf5f9c02540539f02014c01480df01623e7c06c8f8c816302c43e640f78afe5ba206fc0531f4208aca138f9b005203e4147884d284e5b74afb836d01ad014e025877f1f02014c34094271f423e747cc887b05061a9c36397ef2216094440d882b13063dcc4708467022a1bea029c0530096016c29784e514621d5c928858d0f0a145418f847b01be0a4c7b98f9d1f323e0414186a71056358c1fe84752dea17aa06fc05b09ca49443f3859309063a5c345858d0a5e28c42fd883d01161fdc3e040539f423e740d38f8d1f360dac7c0404b8096014c1d380de8097014c06f804b284e03da06fc0df1ec200bc7b180df80a64c7406f804b00a607bc07b40df80a6012c07b93ab0455014e029835503a2037c0c641d181be3e72087c24b140a13d492e853c81bf014c946805303a2138c6f2804b021e037c01e81332546509c2458f6503ee3d9c41185430b9a268c4d0921d13360c742a991d32d3e079c2e284f90b9215fcb0882030c621a4c9fd98dc83a3043c06f81f8821f3d8c06fc053251a139c4e4813301be012c2478283021e64dca13824703ee07447d186630a86268c4d489a1238a25044cd82df0cc601a435492290c56021c86887270afe13d444a863083ef147c28d8f2a821f012c02984e71392037c1bb802f20ca074206fc2830096014c273928d01be043c6a68f9909ce208c1148dda821f014c946810f1f31037e4478f73104a037a087c05302660a0c025848f038201a441181f70956043c26f41f78096223c1418053251a208c0fb80de821f264c485888f251a037c034810f18ee3204114c3f307de111a0fbc88f09ce04cc01e857302e2039c07481f7003e16b2055c4ff07ed014e02980ab1ed107ee26b851f005e57442a08f6100022684a1396f521b20de47b341bf8d4e5d42055c053037e3d7a029c0531f0e014c05581c7984e659c7964053809602ac0df81fb00a6198c28d81c683f7147c0178f7f284e3e1433181c7850611ec354823b1bf61a1c7c141bf8156094c6138443015506ee331854281573d8c05581a784523c9a06fc85f038d02ae7ce804b01be509c099888f2dea5b7412380ab02e2078c62481a70a2a3e047cd8f3d1f3211fc2e6818b10460a0ca138f9b0a52399c272805b0126526ca328f9f052a14bc92885fb0e26121c2c68d530f55069e0b8813303c600ec343856f1e3102aeb7a804b09ca223c7b9882501561a1c87e915f307d037e7ce80df0d02188c09981c100d208cc0d385ed037e0a0c63b8d590376043a0d3c0df0a2a3e647c681a703f63e7a119d13100961a044478f73104a02acccb988321fa13e43e7885b1012483c0d2917b2b620e72055c04b1ee610e4447885f07fe02ac11940df81be012c4478f99007604cccc4423397aa31c40b8885e839b217c1c8885881bf012c06f8f9d10360a0c7c086c72fdd037e23d8f9d104608ca055cc8d19a1012e0e680ab01be02ac0e6804b0e321ce411f84e70a22))))) (q (q (q (ReplayFast.packedGroup 6 0x4db410d85e910b232643ca94f2829314c40308e050f8a0522103c2071ed25aac13942a38a221c2c9c882a284e714c42f684e1246e567cb0a858d32321e9c2f594f3102e07fa103c53100c24db410382730431029e03a80a686572ebc8c48baa814f58d478f4075814e01d442042278ef6615a104c16106560132057d0d9015d0756b4984d128e501d610480a7044e0754b55836703aa5dec040807500c200a476f8ecf1dc23b4428d815d2bd60cac4d08ee513361de4c06436783aa018415d90c5035a020403a80291dbe3b84768851b0a86268c90e8676844f0824053822703a90d2629883493141089e9568ee325fa079677080d51da1075665581d503ca089c7718ecd1da258bc1b341e5995607541138ee31d9a079403d8ede83cb1734af589a31342243c86c828b2de266c47678381031607921b3d6f11d9d089e97e82271daa3b347708ed106bb147c11c4227a5fa0d7403dc07b044d0d7676a996b1dc23b7c767882b02be214a138c0412b7d02be0c480af045108ce100847280d7059c231828b071a09a41fa87cf10b21c5c03541d59d9a32ac138874703aa3b8437f82331dbe0d74767962f044e3b421aec2711d9a32ac0ea8ee10dfe08cc76f852d0e8e0a2c1c684e12b7e4bb4b0a8065256e09ea119c093074657ac00889a132f2436476893632ae63b3c14a823283ab14441ae81d51dbd0d7628e865d0b9a57ac4d0899b0e1a1a4477298b910ce3b3c31b817b031239cc768427184e2147476a8ed125fa08e4770427184e265ac76a8ecf1056057c42999711dbd0d3e38698d884e34bf477040afae06555a053c209015e09c41a780a686ab46ac155434b869663040dc434fa55a0d3a17dc2f705f60dfa079c5110d6a03ca1a7c4e12b3e164c91b96ab0e8e00fc2b984a70d266284a5581b9068e1b5a1a5c34d0206131c36b92b707650d2690a931532310cd690a814d829a6462192c7a125fd0b0e7f0871e84eb085413b4271814e09c437f963509ba32f44d288ef220a01040058011323e56fc7954271814e58d497e8f2c84d3059c887422789c214b4adf858f0d024bb4930801d00ca4cf436b84a50f4213f494e864f034a221cc3481191261075628884e104e1035e0b39606814f32ac0c680a701ae317c06a8231016a3dc426e81d5312e3e420ead4af1346471431440d7995606340ea80a7814e089c2698dab08d21e743bd80d684571fdc13440d781ae08aa113c4d31b5608ac32e84691f55029e7c980a7046266a44d288ef2522000400789a3124a1444c888257047e04242b993372b521a74c654181b35226944779291008a011c0068001001e26a447089a3124a243c26e85111cba396401f8573266e1a7412b823f0df6089c084810d0f6a0c8c19280eb128a03344a78f3b03025732053c4dd016a14742348f910cba1734a5789a113360abcc88879d004e1dec0538f9702f654520eac0d50462118c05a87190e8e0abc145830f0efa1a2c0ea418d805e58d479240f3a7420952057c20901e60b0c057818d054a0cd47ac418d833202be10480f3058606340578275066b138491b86c309ba664c14ec9a911c207ba13ac2752d563d5213ac4e12b3e15fc15d91ff02f60aac4e989a732e502be10480f3058606340578231005e202c13a8349005e3cec7c885d13326268c90e960b053a18047cb8f7110364aca13ac02f1f2206b4cc989a511de09d2057c5cd046200bc4058537066a02bc0bd8349065600bc7cb84dd0ef2073c432921a8693057479d4335846200bc40596f1066a3dc426e882b021d02be15d8537015e0104064433582c23dc213ac2bb0a6e09d4057432b9046214a194c537057602bc18cc0273119063615d8029058606347ab83192d563eaa18cc4dd0cd6146cb4d89a113361384218418d80520632161c60f05850c0e05a8197055e4d9405642c3a55a066215fc2af3222009c05342ab8a361974b8340f3ac6a03ca138c52d24c20e5203dc53300f6138493040f3841209c4079410f850e043a138c2711e5e00bc6558f251c6e138426e807b03ee15044d489a511c223bc948852f008228c414dc6c303df095c980407b89c2120c29786810b1e4bb403d86cf02320ed4b4c40f3817207bc138829b055603cc81e42ab80523d5a14dc29b005e3e54152d2fd1f610a6e0148043005e3e4c29784e109ba6664a3f997b1e8605ec7d585e50b1e4bb432c875b188109c6017826d04e200a479641efac6a3cbc14d80b91e3a07bc79082a5006a664c354825713462494c4742a584fe0ac4c46821333265ce44d18779243a582c798429b9e5e3c6c14d81ef90563c7433581ee85375bc47904271a5fa3fba136cfdf00523f72129cfc300523f12125c53100c2164c2c78084847f32f44d288ef1dfd08ee28284c084730a1c32042298b9a6582104ced7041208a424a423382ce0a2cb03422bad2251c4bba4229805e3dfc29887471dae32f44d288ef1dfe04249568f4d01aa3e1c1148f6f02c208ac9568f4d01aa3e1c4d1921d06225acc7c5881b0ef6644414694cf0e7908a69568f4d01aa3e1c2988747045208ae7c2821f843e600a114d2ad1e9a03547c383111f166484ade42099dae3e2424a80291f0e3b5c2f6802f1efe02047a6866b04523e141048f6f103a07be143816103dd08a60408f4d0a6e00a47c380611dae1aa4c0197493326) (q (ReplayFast.packedGroup 6 0x11820b1c2e300ea058c797803709b21abc88589830cae2384ae881bf04ae13bc38f86fb07ca227479842e3aff601d2139c0612196092c04284c70d7614220b1d95700e9006e03a8163003600a401b84d904e60b8c19a8081321606fcb778faa86eb604c7aa4335805e00a401b84d91f225ca43578f9285c700a401b8fa530263e8a139c02f0a6e00a4139981d1f2509ce19a946b05c609cc11842e3866a51ac29b82bb006e1364c0186c32222574435394c71476260c277975104fe091c32b866b0cd21c7c7ad82e30fb906fe01b84d9037d0cd6a35802f0a6e00a401b84d91f4a3d4c7c798032ffa444435386c309de260cba8865711c2196c337871f0de63ea440d87e923c9006e0b1802900ea0cd41ba839500363cb21cac1f72ff90dd60fb8163005201d401b95d11f490cd60b18075066a00a41ba95c71e590dd601b84d907ca1ab424b9121134a45c4b878f30866b058c0148075006e3ca4b878fa4825704ac7c843018b1e19620b1c30102c601d401b833506ea4d6c1ca96f91f590e560178f95043f14c410f4375806e13647d8851d06ea3d5cb76947a86eb00bc9568f92866b4d6c7d34301860201d4ae38f2e86034d6c03a42a7ab8e01d200dce771cf6006c7d54273a2224724cc9416380ea13640b18217805e54d47ca416380ea058c01b84d92a6a3e9c357910b2e5244847d689a52b82664c7ac416380ea32d4bfe407582c63b4c0b180751ebd05460a4805680eb058c10b807502a207e40f6c50f00c21c4c16293a50e6a47ec06083c701f210320a8c075042e058c0fc97810a62143c655943d0602138408094db23fe48dc13981ed03c21a4c0a893fb2a5901d60b180751ec9085e0b180bb005e058c7b08beb04ce085a0b1c2a702c63b5a18dd2ad03a25c6418d42a782c621040b18075235e3b7214ececd03cb0794771429b8ef211bc1e94241850e43420f7c67912d64f4c84387aa82c7058c03a829b066a14dc15d860f1e9a0a747c284dd00523e1cb4d89a511de26a447089a3124a268428d86a9006a441412b81ef001e004411286c3048209fc14387131e72575c7b7429d82c600a403a829b1f0e0cd47c1802f1efe1374030853730061d8c361829d054d0cd603a8163092a0a6e19a82bb06ea0e541cc8231005200bc7c9850f0a6e137438987352ada172c2ef8f911e761994b4d8183039e26a443288e105361dca1ccc02923e2007405a8e8d0a1e15ac343959523020e64285870f27f6185a1ccc0b529d248f428782bb0a6e539494a87730ef2107a1cac50f057647fca04802105761cd4c4691f72abe4dd21bac0291f4a183c7a9802f1f1e137427096ab246e3e8c361829d2d350cd619a8375072a08c40178f250086664425e8f90872b0cd4cc8845708c244cc0178f911e76562c86c89a124fa13242a04375a35e0cd6b1a8f2882c701d4655833502c60dd218dc53100c26284c88968f31821aecc7b81b883871dec34281c283a314c4c509215262a10720b1cf831f12058c7a68dab01aa3dfc7c3851309ba07447c286650a8a0c447c5827990961dec1a741d18a2614c472b85d904f20ff438486790b1e15ecadd87a482c73e240b18f87255a0c6a0b1ce570dfe0e547c2868702c63ce404a85d7132a07421cad5c119163dfc432875e86eb0cd424a434b8cf2589a19ac07506ea0cd4655834b072a0e64118802f1cbe3e5428e856b2eee3e5c26e866f2f2626844d2899b11de3bfc084803f24664f347c898191e750e6605a850f0d0e15ac8998c35057e48549d693150c2d0e561ca8231005e3e4c06a8f94872b0664655834b0a1e11a4343856b22660e647c98257072a1ff21cccc5f07310e5634e839509510e6689980b51f223cec01a8257055e0e6413f82871ee205d423184b50efa0c3a1ccc6a90dfe434400c983313d50e5615780b5003a0084bbe90ed0a06141494d93f30c2d0d2e7c78fa706963e3c73782570ffa1a74288921532220a343868021042a1d0c254880f0ac50d2e62f8fa4866b0dd403a833486930d34be94335a35e0cd2180c4e106010cd61ca8fa52d561444298806131424ab41a4833506950e567d380d5255a3d4a1bac18d00ea0dd4b1a98731e510e0eb8c8f2c86eb063403a91af019e3ca41ba8fa286f31d3c36f88a486eb137402199791ea615044d090d92b1665ac79f41518ad65024270943d0d0e15440a841cb8fce072a1b8d3412d0a21341fd4227909a089a0a8c6b30d6a15ac2888151297250521b5c50f0af264ba19fc6ef1eaa198c7ad40a7867e3e8a03ac075014e3b4a0f8c0af03e1029e03a80a703f1086e33f878280df060c2e6865d0a3a137465e81cf13462684bb2886d243a243c4cd870300dd052618882e6814f029c03a8f5e814f01d4053821b02910b1e07c875b0fee597210dc061309e15cc27080290a620184094821b268657bc074826b31a5086e094996b0ae61384acf8593246e5aac014978119560b1c3ae8057074a19a41e58f5d104e086a161c2c30a890d9e7b583111ecd09ce270959f0182092a0a4d6ab029217b406092fd040f1dfc02b888f0391052610381492d561c643bf8057111e19a4411821b04e600fc2708573246e445c25342738a620184af7826a843717b4629885f1c0a57c46684149840e5aac298806126da1c643bf85ed00ae223c33488232cd2052442f853100c2) (ReplayFast.packedGroup 6 0x1d412d84dd00523e2428e8531059a188cc0199770d860a5465e89a9134a25044ff88e111de0b743aa87510dee1be403884090e0a1ec444c836910e6318c51740f5835e131c1ba824a81df49ac0d78783066e55ba009c3110025008e32e801b1ede01d41669061006a093c07e90ad0e520eec10e401bb2ce008c077801b059a10bc1e88eee804700bc00d80231db1006e01b801b1b76006cbea801b059a03bc07a8d97085e00bc26c935b04a609b47f7818f033e0f8c7f5419f859a163c33c82db1fe203e4370418f859a10bc2478fe703a20b34217802f04da3fbc26c852f031d03d600d97d501de006c166842f006e136424780f51fd6146c7e9972281eb03bc00d82cd085e4d6c017826d1fde123c0df879b0cfa60c43118e8f1d82645c2ad858f033e0b6c6b280f902320d4c12d8c5918a22efc60080f50b120db48e88373137e30a46378c37142e59b20dfc2cd085e3fbc017826d091e06fc0e8c4911fd506fe29782cd085e13640c7c58f091e093c7e98e8b031e14320d9c355295d03be01480ef066906be14786ed1e6e4cf2097c70d051e079a077c02f05c604bc0d981af26b603bc0148fad037e3d643788776837f00a4c838857006e136491641b3895e03ba0d7d35b00523dec00d84d9049e0d5a07ec55300360b3412791e32fca01c4007829502120884a6d91ff064603040f080e881df006c077935b01f903be014935b1f4e06bc077827f0e1a113479b81b300524d6c3eb8f5883671c6439c978127a600a40b8982d320e1a040d8823d270906be9ad80ef003600a41408f7a81df03bc097d35b003603f601b80291b763cba077c02901fa3e9c07780fd0052006c16684d901823d64a6d89f304b60a54bf140ef80360184298802901de606cc8340ef806e13642a080ef29f503f626c94c3296903be4d18925134a23bc2a980610a62093c8f180712fca003c084829504424d0c0774083846a4f7a011c12f003601d41ef812f037e006c03a8cab004617642c7855b02f65c640419317035e135c07e8ed11d9a3b94000851f290a5e4a0d7c58f1aca0d2c440855b08521f8c03093f12ad207ba041d7190696219433c858f08fe07947708ee3053a32d437f97090a5a26a44d089ff2a4a063c3a74023825e020c0df801b00ea32ac26b858f091e06bc28a8edd03e6008c0e88ed11dc21a9c3d996bf0cd63b9437e88230585008e4b5858f1aca14b4bc080612c3e06cc15d802327a655a417487ab064e15d43fa82fb2b5225fa0f9cedd1da23b84771829d0a3a024c1de9696835f62fc76e81af03a30ecc76741af8052087a097c12f003621020adc51f0a363bb2097c1bf003601d4956812e81fb3b34b878ee08133557c9834083805e006c76c808301320e7c0df801b00ea03f4097d9671d9903f615880610f7e0f7a041c01b1082006c76a8075003606fc1cf8395013204bc76880fd03ca020a07ec5df03a20a340f980b91d9a3b8c76f8ee5067e062443382e702b626a40ac89d7225e03f41e08c1c825f02641ca8cab0a5a05b406681af27060d2c33c8e010b1e15bc3f188870c36211c45487ab0b8604bc9e986d12ae9056e173924d0b6502661cf801b00ea0f1c04c815b00523b44041cedf1dc2020c766415b805e006c76c8099072a0e7c0df801b00ea3b541df83a4813300bc00d8ed9073e0f1c1ca81bf003601d423f815b01323b3c7688ee31dbe3b8404a85d70cca54a204cc075003606fc1cf8395078e056c7678ed11dc60a747708cb502fe0efca5a89a3134225f486c8099000255820add7191daa0a3406781b701723b3c7688edf1d9a056c2eb81830cca08cc3ea8be517ba076430983b917d90f1e1cf81bf003601d41e383cb07bf3b4439b8ede879700bc76c80612e923b541d2c02907490f1e1ca839f037e006c0178ed9012e074414e43bf899219c20c7c6c3031d0ef624989a2876b0e04a094233817206dc5e082331dee3bd40bf8eec874b0e9477043b39d9a6664768439f80ea006c0df839507660e7c6c383b503ee5f2c77043b59b0e1a3a1d9c39f072a06fc45687fe873f0ecc898839e8767006c76a439f80ea06fc1cf801b07650e9614383a487670a1c26b83a5af82442c771898307ca195cc3a8ee4873f006c7708395037e006c6559719051a0e7c38685130bb205ccb6f93bd239a15a41d1c83f11650e7e0178e32873320941cc439580363b5403a801b072a3b7426b89e51dc10e6614397ee872b006c03a8029066b4d6c77141bf803601d40df842f1e02006c775851f2f9601d218dc77f00ad085e2ec85130696156cc78856f0669079e2a3838d2a7d058e28e851b20b1006e0b1801b037f00a40f3807482c7006c7b4801b00ea645c247826708f61a9c5f58bfc8037058c00d8075037e085c01782e380524d6c7ca421780520c6a0dfc0750036058c10b82e3037e3eac3568776837f2d140e091112ffa06fc4c184ef067e195c11682411eed0b8e1718231016a123c274838382e615bc343812921fa1724465915e862f0c5ca5a42e385c622b47ab437582ea14c4bc0884885c700dc95580b506e9085e1718075070600bc7c9802f09b2085c1f281bf0cde3e5a1c1c163054e01d2171c16300ea32ac2348231054f14d4c0e416382c601d415383951e5a00a49ad8f2e84f3144c13c416382c6006cb1a82e2866b6384b6842e38706))) (q (ReplayFast.packedGroup 6 0x138cc8585431342266c38c8f591f5a10c414a82b90635002ea1380038016006c0018ed68017002c00188408017000c0118edf00de3b7428780450016198c3328ee503be3b42005c0130046000c0378edd008a14bc3a3850f003601d416680bb1dbe3b340ad800b0a86268c4d489a1238a24944a0899b090e099c2e585df05060df435482511d9e1c9c00382df05b230040c587bb080a03e431b888f2ab10116009802300063b7c766801b00ea0b340ad800b0e323b8c02280710cc60c6a022c9a9134227fc022406f8046000c0098edf003601d40ad800b00de3b54bfa882b1da222bc429406f8736004c0118003003601d41668ecd1dbe197400581151dc657ac4d089a91282268c8e2852f0176099c14186a904a24c2439382df05b22fec6008ee51192300c74984e12855011686c80da804761cc00980031d9a147c715801b00ea002c76e80450a86268c4d0921d238a436401184e1141a01ec01380411da255ccb1797ff052a3b3c76a838d23ed008e0018edd004601160018e2b0cd601ec76840238026000c7718ecd003601d403889a121b209c487b401380065aac009802301ea3b72011d6ab0026000c76f851b0016006c03a82cd0cba57ac4d189a9134247144a0899b240e03042988061059a099c14186a904a21c9c16c881b052a57bc21893431a4a1274623401380063b7c00d8075059a002c38c877f00263b8a001c01b005e008c7bf802300361254011801b09ba01d40058003008a01bc0648f8480df14c400d8075059a65dcc01876706950116011801b09ba01d4166800b0e321dfc7c4804500263e12022c531003601d400582cd0089000e011801b09ba01d40058f8300063e1403795ea8007008c00d8f83000604147c440038a62025c011801b09ba01d400582cd0e32000c1318045b2ee600c14a86c33139008e01180450319008e26e801b00ea0114017800b004603247c840038b9a137400d80750016146c2a089a511de000c4d04023803601d401780451cb6137400582cd0e32008c7c7850f0ad6176433c96d10c3201bc65e85411f2a00cc141807302ea0fcc07c80c1182d008e017804500463e5407e81a30d0214d400d8075005e396c72f84dd00160b3438c806f0a82040485d803307b60e2c1e78121270903f626e801b00ea0114017800b01fa3d3a011c01b00ea00bc26e800b296a268c4d089a5238a23bcc4d80231ee2496c79d4045803601d4166825b09ba011405d9954808b137400d807504b6002c16687192d561384acf92370b26049c24195dd2b3e16342c992372f020b34133804517ee0c7c07c875d01821a2c74b91ff19f2340c0d0973f05a20b1c1498cee824f1dfc3cf80571a2e223ccce90c911160dcc1bd87e0820b006c03a82cd1bd5040638982c50d7e1a644bf40fd80de27ca077c56501cd032628d854100df269447789a3124a096c14180350741011e14190d08027004c02b4045859a47b2011c51d00161bfc00d80750ba20fa4b7380092495004e28e83110375002e017800b00263b62005c00b005e004c7c9400b805200bc0098f9509ba004c00580ef005e1ce40118e5f3249008e07780130016498c35986b50046006c03a825b0a2617b401787391cbe3dc47c8915b05020c4c16982311f2e104442581268047006c03a84af24121182005c029005e004c7ca801300de03bc00d8075005e1ce412d81a72c6a3c947c884dd197a08fc06489a91342002c0088047008a25049fb802304621b540c04023821200bc72e8e5f1cb21c340e080231ee20a3c2b98171084e03a419383ec804719741408023215a0414b81406f805200bc0098f95003601d4037802f00263c9400d80750026069c166826704b603bc01480fd0182202c050821b17f503f629a99190a221ce40d1868123b650ec99b40ef803600bc0098f7e80e3150caec851f1de1004e0098ee125fa006c76b4023afc65762009c023002658d47964013803601d4166802300e2004c07a877f04b613740f4401380463e940308531003601d412d84dd059a099c0778fab0a361974a5785cd0192268c4d0800d121e266c0098747274a0b148fd980d018204049a195ef02f603e47a18c8f0c6e223c0af847680273eac166877f00263ec2050c2cd014103d600d8075059a07b2077d6ab00e3008c00d8f868047006c03a82cd0046025c05d8249003601d40148f8900df13746ab4023a5fa00a439c801b1e4614c403080710152536ca45817b052a0af4011841d0bbe03d400d80fd1f0a01d412d84dd059a3dbc0a1906106263d32011c01b01fa3e1403a825b09ba00a47c4851d00c214c472a870d1f0632f4bf283170cba17340d989a31352269413f8f8b039e15fc492894111c223bc43284c705ba008c36186bb0856213437c827b0fd20e3446a8f390d1601bc7a640718a62006c0148075059a030403880ef0287006c07e8f8500ea096c26e82cd1ede418416999bf1f1501c600d8075059a030407e8f8504b613740148f890a3a01842988f83197a19744d189a9134a0c4490e890f124a25044778023051e063c00d8075059a03048b98f391f16119c26e825b00e23e1432e8267220a00340a195ef059d050e23381090382006c03a829501460b741b082a90b9a0dbc1c28142831f006c03a82cd2fca0a54af7826719e1008e014801b1f12147401140fd8036) (q (ReplayFast.packedGroup 6 0x4c0178f7f09ca02dc1c1406f859a01f401d807480670a5c873400b80de00cc217802f0016659c792406f8006509c0198003016600e4017970f1e4900ce0019427003720c4009c0c90036000c0098029014e01bc02a803309c649442bf8fab0bf20222053c01b0006004c014928d1f4902261aa95ea80ef000ca13990a803701dc001801b009600cc05380c932160224009852f22521b0c06789a3135248748e2892512822384bff828304a21aa412c97970e4e001c37a88290eb1033e03b80030036012c01980a70192642c04480130a5e44a4361963109da13bc14182510d520bbc02397a313de27d449389cf1286001c37a825918f901de001801b009600cc03780a70192642c00984e300ee3d52064c003284e00ca053c0890006004c014801b009600cc037928d00b6138c928857f1ea632fc3549427014e3e8c28d95e92b96268427a899b320a5f6a044c003006601bc00d804b1e92004c9468f650cd6138ca138f6700ef146caf589a113360b14218406f80060324019c0030036012c118802f251a069c33584e7002601dc792853700aa00a401e871500663e4428d85cd2bd226844cd82c52fb605ec31b88650ee61a64098814b28a500ce0018089005e01dc792928d034e00cc00184e7002600a438a801b058a040435f869928a600b41ed84468067006c0178013005200cc0374089803607e203bc077012e0222064c01b009602f43e6800280ef033c064800306ee1adc03b40cf805e147c00d80130052000c03783768193025c001801b009608c42718003009608c402d87c68113004c001801b00960a6203ac0b708c608140b88125034a01d4b31406b8b2644542cc401b8036004c00180870b2601ac02d84e70396019c044807322290226001801b00d6004c033803d00e6166200dc01b000601ac04481a70462004c05984612de201da044c00309ce01ac00980b70266622cc464077ac5e00bc79d4075804a0222039c28b071666c2035c06b0036000c05980130052139c0398fa51eae3cb428f802f1f2614bca138fab28565f42039c00309ce01ac00d80b3002601d403b8f211e9601cc28f852f284e58c47bb942b134101de0098029000602cc035801b00ea01dc06785fb2ec613f4043857f284e07dc11c990b10563d5406486a903a627ac4f88f3313364434155940106dd033e11884d106ba3c9203bc013000602cc00d806b00ea01dca1381f7321620ac29e89a3243a471406486a90ec103261af928e80ef20ac118880b02c2043a03ac0031e523dd47a981a7050e1aa4a1380871f4615fcae595e909ea26844cd84ac80e700bc7b8406b800602dc9a7801b002600a4017800300ce00f42478f8f1f2601ac7b8882b000602cc792851f1cbe02dc14386a903a61c9c79d8657135214f426495fc80374a34001401380064a3401780131f1e00bc00d80131f2901be001804b04623d847b897f51f25006e017806f0026000c00d80b30096202c7b08f9305060b9200dc013034e006c037d31d000501ae001865d1f22527c039401b802600bc7ca802f00263e4c01780131e4a006c035865d005e000c00982310096019c03a806f134652d4264807280df00bc03782871ee101d600982310006012c32d80b708c661c2039ce271f2101ae009801b0462000c02580b72bb2268c4d090d900e601d413f91c50dfe00bc79d806b04823dc203ad5d91342436401785d12fe25b9c5338a5d26c61df43418f9080d7000c0258463004601ac0b3838d2a06206cb0383f50e3e0a5434e95572b1e05ec07092da80e757644d1823100df4714c00882b10361bfc28e802f000602dc7b8828b0046292c1f48f3a8047118c14582688037006c00981988037004c00d802f0cd657644d08461015e3e4200dc013005e3c94b17802f1e7617947c9851d0cd6150c4d191c50c5253e47b84013803601d403780131ead006e97e806f00263ec4005801b00de004c011877f02a23eaa011c00b00de008c00dc01b000601bc00980771f4a138c28892710d6a1acc0be998f00b6072c17e803d051a0fc403887ab311216748ef82eb060a080c407834e803701bc00982a50016000c037990b0166033c009807709c6016c0e580731eae3d5417e998f02fa14442a992710a86268c90e831d10360d3c146830500e2006a039c00b00de004c0398075874e000a039c00301663eac0f88f2c80df000c02d80459176012a009c01300161c64011806f1f4e1bfc03780030016004c38c805b09c63e8c7a98f29014e0624af499791342004486c98332aae3cfc14a804523be4c6417b871500e609da022cfa32bd226ac4908003021201140eb869d02b248a413f82872c0e3dd2037c013001601bc73f8003019e1c64271806932163eb407d8f591d0606241048f7b0e2a150c4d090d92aae0a5403998ec80df002c03b87190006138c38a807300ea09fcc85806e80eb138c02d81cb276609dc156971d27960bac8ef407389c60854b0a84f92ec501c635d93b3267901be001805b09c648a434e92712bc6011427c855323be4c6426082f7060a5e6a022c05b09c64bba009c0130e32000c059800b02c61dfc244854306ce015a009c719059a002c0098023817a081a00dd1df0b3a6222009c00b320e002c38c82cd0efe015c0098fa71ea605247d1401385060b3438c801308960c6a009c2cd0006) (ReplayFast.packedGroup 6 0x1aa104c8f712fa077e888814281bf11fc967406b805201aa03fc68d06b22f92035c07f027601ac08340879c9a0822035c133028601ac60787cd0072037a035c0fd0266016490e927302be056c04b8087026201ac10e4059831214a447b89d12866313402c80c8810f04cc90e927303bd01fe04b856f00fe021c04b813b028604cc098821b043b0324bce821c84375b748d387cc810f025c2b7807f036e021c10d421dacb64b0210dc6ad08f6339a03fc07f027508264f581f6840f21ec3bc85330ede52f415a846b0fee5f0a07dc2b107ce582206fc0c9009e5e74353849712f61c4c86c8987278e436c31080df01f9038624187790d0a11acb1683d2810f038407d406b810e14bc02d83b1311a01cc010806a820320944158100840b1494240809312a21bf49cb41f98d52478c871902083ef208c38f41f38bbe0ff20f8c15d2c16271422241efad76050a0f6c5d1026107a635491050d7a23b20f3d6f102bd077e0ef815e830330340c08c0683cb05fcbd79411285107860ae813081c305fc07041df85160e34a7c816b0a16516c13d802105160334a7c98ab072205ac1c6850b0bce0ab492b968b04f60d44a3341d5a1aa57ec0c941d3a9f2057a0e8c3e911ee51f20e7d86d0661072e2988272800700e400140a180d20282045c2830115002e05b800a838f4bf413541bf84264eca0ddc33b068506ce2f395c2834f5d540f341a58a2209520cfc32107d90066011815e8013002400c419b8d6a15f47fa419991b2113c46d4193a1b2435404f874b0281063e0bd9201040103ee10080fa831b10dc14082d683035c4c20c822e81c30624070417d97be25a460f407f8bbe01fa0bac17b02fe4804098400180020ffa0b3c001065d058e0008c5c82bf00047b9415b8002398a0a8c0011cc1052e0008f9e82930004732414380023e7209dc0011db504ce0008f508263000479e412b80023e82093c0011d8504960008674823f0004816411580024142087c0011d35041e0008f98820b000485041018002429207ec0011f3503ee000902a81eb000485140e18002400a06dc0011de5033e000908e819300047c640af80024222044c001209101f60008ebc80ef0004848407580023e02029c0011ec5011e0008e66805f0004793401b8702004e14a8202801705cc03a40038d5a09444f484988003000c009800b000200a4017801b284e041a00dc00100523e52009c01b00174d6c009800b00a6000c0598089005e012c02a851d000200a47bf8f83008e509c272853100ee26847c2959f2c2a266c2bf97a5087d014e0578053001601f4017801300063dfca1384e51f0a48dc332802f00263dfc29882cd000200a420e81af0bbe41847b782511e7210dc16f893f2f8902be2f68003001602cc484400b8016004c79140538016004c00187af00a5029e38193e8806309ec99780308113000c025807d80263d3203ac7992271011e0178013000666a4af49069284e41ea005c00b32ce006e000802900263e22005d35b0016011c001801b284e004c7af81931f09002e03a800b0006000402380290332509c39b8fac80eb4d6c005c0010052004c7c480470006004c03a8f8b0cde006c02d851f284e13947c2818910ce0b9c4d489a113fe266cc2f800a80eb004c001801b0a3e01d47c19631134202bc09d4079ac2a533c99d407584f20002023c04700ea00040098f4d00524d6c7ac40758026000c02980b700ea04cc27292e53116000c12f826100b613940e580010e321ce4014870d051a4dcc17682ad08ba445499d859300e2622203ac013000201d401480791f123e9c7d682372bd901e603a80792f3a637c7c79353239204aa03cc0130a3e3dfc7c18f850cba075203ac0010052025c29c86870026000c02991f50266000428980b70e1a0a3420e85df0712009c010933100ea19ec9c994a880eb000420e85df0026000c029828d23ea0e2410a85dd0e1a1a1c0998513016e1c6439c87332a5a0d3ca9582ed0445011e00194270462000c0098053016e04cc34098d70006000438c87390026014c71384c9005201d4023807d1f2a397c7c7935322422694b93870d051a3e5c96c878900f2066cbfc407d808e01d400180010e321ce400980531c4e132428f8029007601f47d38e8526a644844d294a11f6a0a3403c407db1be01d203cc00300021c6439c801300a6389c09980b70ef64b64a4380792cc501d600180010e321ce40098053026602dc28f80291f12395c7bf828d008e3e0c0ea86691f161dec23792d9290e01d4a8940478002025c34740018002000c0e3804680eb1a04a8540478002004c7c3400b8e9e0b5431c4007816e44ea000c0010006309c00581f72f950006000800b00263e140018013005e3dfc27282cd00963d34af489a1133626a44a089a3124a4714332851b05061aa4128804706fa0b64bcb9229000e1c9c16f84f5052a3e243dd8405010e15fc25686311e4610c4aac400180263d7c009800301663c8c0058f8508f600047c1802f2bd63dfc4d084e500ea3d34057942b0a5e3e2203ac003002600bc9538f7e801f01ccc468213023d000600986a9000602cc7918f850a3600bc7bf805b09ca01d47a695e932f206244d189a1001e000449290d9013a0a5403e8f6f05160b8479c81b72346339c5f38159060a4efa03ec003050e5bdc11240758006)))) (q (q (ReplayFast.packedGroup 6 0x19fc095877d1046076434e960f03ee387c4f5821f03da5fca0ecc4a723a616dc05c97e1081d0736064804f090215cc005814b0dfe14ac09981d923a607340e886bb0db6090c10c813083b3002c0a580c90d92013c24085730dfe14ac049869d2c1e073409684e70b8215fc25d8989238a07d4c4085f10be6379a0e6c6c90126025c09d80b9132a312c2f78c5680cb01d42b98033001601920c3c00b02961bfc38c852b08fe073409d804303be061c353898312f614b42c786572a4a4fb433f812a839b002c0a59427030f032429580932f3a061a0d3c13b284e032203dc00b029601ec0d3813b284e06cec6f80c88353237c09f829525e904f61c0813d2845069eae3807a830f0eac249898880f701d40c3800b0296056c03d95ff0191061e03a801f02750616296830080cb56fc2c7852d09c2019425f933d094d053e97b84f90ae60ea48e9414da64a0452036c56500d9044ebdd81a681ef1a1c0b485df019a15bc9f5920121fa44ecc419419147a490ca4881eb2db202ec54780210d424d1a076c5cd2df9039642b874081a70a54a3040c58ac2162a05fc6c5274102862c685db310d026e06682af051a4854c8898a11e6e1e340a3802128a1023e099814301aa052a03fd92702bd01be2989215029a6282033c14b1b560322026d7810a624854c8898a1084206e419e81030d7655d2019c03f00e900c61478030801700a40058142803f012c0338e34801f0a2ccd8400b809a007c340800f009601bc005815b0262014c09d807b0086032426a87132ada041c2e8803311d6478a019c533040a083c43d80f8803f0134007804b00de025c0a48151026203f402980bb0276562c47b88fd238a243c4a081292276041c12d801f02be05c4a8680a0803f14a40c5828500fe189c810922528ca10b421980c7018a1a7c35287010065003e0058067009a003c03d868101921494cc881070ae604a4047815f10560be409d86a9050e135412b872713d627bc4c389cf037a03dc37d400f8016003c270801f00ce01bc014804d020e03f401f8573094e1a7404d815f000234341438e4502561a2c14d409b8ae6138401f84a70252501c2978171084e078c01295db2d11003e026800b001e01bc09880fd0192062c17c813b006a095c110408f884e00acc46401f801601bc02680970a1e1a1c2b5803f21fa501c0948173147a1ffc25a801f286101be026996b001501b62c681b2809b04cc047809b00de00a4036804d0016050c02980c90262163c0bf81f10256501c27e9316811f013c292809b00de023c0368053027604c4a0693d711f20014a8040a181f2028204dc09700de023c05f8029009a050c029813b0506093cc5f815f052610dc069408f809a509c064804f0a4a026c00584e7007a01b42f6806f012e02f409893d7018615cc096855f01d6023c0bc83270ce5026e014806d00de050c029809b0116057a04dc6b7001501fe14282de80df04cc03f806d0bda00a402680970286078404d815f02f220ac03780b9043a2f62037c00b007a139c2b9812d088e474c03780e6813701fc036800b009a026c06483192b7d026e09884cb0516203203fc07f00da00a4005804d012e011c05c803f0ae6026c1f2814302be20ac0b080cd0bda04ac42f866d0876316c5ec8c3901ca5674cd0409b819a15cc01f85e5059a1ae4515816b31621084a288fc901da06a415a93d3079a0f54280830880ff01b42f6802900160b3435c804d00d200f4a138573019a4bdc09686b723a603ac27f8fc902be050c0a48151008e032419187d3029e01fc0ac882b0a4a013c09581cd087608940bd8187030a48341c08407078a31e4685896506ca4364089809b07ba240a03fc2070f6501b6083804d0a661b8c0054059a51a041a026c23100521d1c04b813301fa050c0a48151020e14a40c485cd0cc201b409881b703c2016409d80b900865ad403f838711f6223c4e9804d2d710166099810700da078409880690cc217340c485290016123c8d187d5283e01644e181d9121e5ebcb5983612b9a1ee4006855d2c1901b601481430266002c06682330276010cb5a88f711f24874477927302be05ac7e4810904ae01b2119c0290286002c35b815f24e6487402c423180164a3409d804324fa132409980fd2d6a38e447c422f812614a4cde80de844b160ca194209a54e04ea0e7c30d039d081e2c8820683df149402791ac80df053c30a406b9efa0492007c0970a4a1822005c06b03de01ac007802900ea050c037815f001604ec104810709b62792104c0290286057c1438681025243f42b798832b62206c2e484c92fdd002e0af8029028601d40238681284e002cbce89e5020d01be023807500d6003c0378222801f01ac00781ef809600a403a805302864c0c09d400f80ea00a403580fd02860894098800f02be07bc09d8209020e0a1c0ef864512f6005486a86268413025c3ff41ef81fa04c4014803b016e4a8cbce80c903de013c47b9362801f089409880fd00d6003c09d818b005208249e8400f88c6011c1668cab016e003cc384225808e01ac0da8223ab8e04ea0dac165025202dc3cc81b525925baa110c4d52621022e21b882b011501ae03a802900d508761f2885e80d7571c035821d0276509cbce80c9026204cc96081ef11ed0876035821d0f79087e3e581cc843b4f1409d406bab8e) (q (ReplayFast.packedGroup 6 0x1b2441f916d03d636a46ff85071a6a388444b8724808b07040048107008e002c0a5815b012e01140af80630bbe01c407e828d04f2201c095843b10ce4f14900816d017246cc0a98c3a80e3380428980bf2d7d018e022815f0382002408381632e320024083806300cb09e4095406381fa07040048107012e0a8409d928d04360292022c1c10012041c023800b0296056c04b8291038604ac022813101ca03fc10b865b043603f43f8813a808b00243758106807303f41cd8053012e04cc21b818902f9008e05e804b0175006e212942d0595004e3d280130c9d0066127818c8027178c40883fc802313540f740098046004403180190192013c004813900ca03f4023815b03da002c2f681290036056400084630522078c1b882270256197c400829500260e3c9b981eb00560084077401b8046004403180190192013c03280fd001217340f696e101fa062c027801b132205041c0870d051a09ecb4883ab004e04ec0228074803714ac47f8915013e006c0a0402380320324027848100ca03f400481ed3276050a008c009026607b40118075030e0042011c133001207b401180118022050a011c1ed0032032403280fd0012062c2e6813302ba198403182cd009e120409c852b0bda024c38c81930e1a0a3401185530aaa155c0ea803b025a270c300803909ee267c1d7891311fe04f4c614039812e04e40db80fd031605440a4852b0e0a1c0c4cc892f144a01c41cd817901ce030c01c81a880e30a2441781c519b1018e00c80c9009e120403280fd001204e42e68151029207b4295809300a6014447b88fb11fe243c4e984650286018c09981870cc21e2cb06941300ea605c0f2858101be21b43218557014d018e0f6806501fa002409c80510032032447c898b00965a4409d4019801207b4295801902861bfc0318053053e0764102813280c707b400c81430dfe019407e8009031614ac04980110266018c47b88fb11fe243c1f489d301be005c07680750c4e04ac0af868b038d018eac5820880a3036c0294019a5fa01d400c80238276019407e80092b1650bc47b40198012019407e81ed012e1f34b6e801911ee243c011804b0179008e00480b705d6080c1da813280331f34b6e812d09ca4bf40c5800b276250a414a805326e60a341828078801301440a180090276061cae380748013019407e80090266062409881ed0a56006447d89d3189a15fc011805b09ca1934199402383da019407e85cd0a56008c049801911ee255400481330cc2062447d89d30c6e1d2447c898b00a2050c098804702b6002c04b80c90a72013c25b82f52f3a01d200cc0510286006403280fd001204cc0c48131008e056c0f6852b3376014c3bd809d28660a5406484e50e1a0a340df820326e60e4ca6f85930c99014602881ed0dfe019407e80090266062409885cd0a56024c04b813b01725ad411781f7019a23dc03a815f03ea25540b580c9148a3f24a0384792e3501460f686ff00ca03f40048133031204c42e6852b0126008c23293f7289223fc4e1857f337649cc029815f278e0274a198041052a0324272823b1d75008e23f8075001612040a780c8803300640f68065001203f4099812b10ce062429580ed13aa276447f802313ae04c43ba805102bd008e09980d301f900660f6814300ca03f4005812b0efa219c411832b0286208c03280fd0cbe07b443386ff0b9a14ac0498953010e27fc4eb8378801304c40f68023052a0a7c029806501fa07b4049806302861bfc354801913d64fdcb54847f019201d49a8813b04ae002413f828701ae057a031c06501fa011c0ad81ed00161c34028828d00c6080c9b98807037e04ac1c9839710ce0464cb5812b02be209c010802b0bda01d43568165299e039c98d8e1a804704c403280fd008e056c0f6800b0bda025c06886fd0dfe050c03d828d00c6201c095886700e265ac03a86ad00461cb46bf82f318cd008e023802302be209c6c182ed036a08046a14071851a0294288834f0e7e1ad40d280710a721384383407b808e056c03d40d180ca011c0ad81ed0bda07c4103806300f7014c025812f0276057c1408d8e80c71c34345804702b6002c146846f0ef606fc10782ad033204643fb8353032a034496c806300f5083e386828d037e1dec237868b04060c3c1858393016e08ac9a3420783da050c102806501fa14ac049801913d64364b2893f680331aa43909881050e206c00c420580a6012c6f6813a83e3019407e81ed0a5604ac43381f10286208c3a989f9238a1aa4c4041f180ca03f4095865f03da219c2e6852b0016024c3a989f913f627fc4e989e701da05ec739815f104e590c4538053051a201c0f88af512a5080612b813a83e3019407e921d076e6352065c0e701d2032cc3d41d18d4e6202008c1d1002214ac0f881d081b70a7c96e94292762036c025820083a3174437f852b03a211940068915318507de9398229138507660ec801103e3005c9eb41ed8016052a0f5d25504ea1eaa0ecc17f07d211520e6c00b0296014c96e91b9034d064e027852b026207842e8817f03ca5ebc02989c3051a064a032c0650286061c03a81cd0192509c11141cd80ca050c0c380750016637c0a541878016052c97e931d00f70324aff813a80cb002c0a5807b0bda024c04b87190dfe061c03a80330ae6019406486c9039a) (ReplayFast.packedGroup 6 0x15bc005813a805f00bc083403d8052309c01cc57300e900be09d8007001615cc03a8c27005205842a98055016600bc029814b086e01148a28247007203f486b89cb12820b7a01cc0070166014c6138029007a052a018c161020d00be1408052802b1c4c6a5400b8016001c00a80290085005601c8031000e02cc025801502f2015419982110016057c01780750266052c21b828121de01144939145127a091c16f4015800e02cc02581330072005401dc16d026100560a5802f0062057c1408437002a24e412882de802b261c86a8051006200e401d802f009e057c0ac80fd27c6030c00a812d01d656c48778929123e5f1432d983f0b861324272857f09660322028c00b00e9013e0058007095e010e6138074806300bc0058075029600c40228042807b509c01e404589ca00f2021c0070296002c03a802f00aa4514b729237007b03640644031807200bc005807502ee041c0b581310ba2001c059803b184e0a3c0a5804b0266056402a843d01b20324a1384e52b3e03f4b0a857f0a4e1984c7e80308073002c03a93c1018600ac8f0800700aa00ec23e811b005e02cc0258c270072041c09680e9064604cc023813103c21c3401e815f050210dc021838103fe09ec16082bd102665f41288c8880870f0c995403d864e00f2018c70d006100f6911802c8073001c059804b0266001c61380b3009647849e080c3095e00ac02380fd026200e486a891b007a057c0b181830b662314095403d8e1a0a3cbec819e8073060c2eb870d27c605140b18381324500be00380b300a5008e099866101f9002e01e80590046474c273869d293a001c059804b00aa04cc02981430296094414193fd0dfe5e8c4f5800b06360a54ba195bf035a05ec06481e131fe04c2011c059005e00f400380b3009600a4099805302861aa412882832f4604ac27384a3094e13f401c80290e26001c16280b30096008c35f867f257a191a011c7132fb60b1429b803d016606e47078347067210a4210955f04ca1dcc91f869927f6008c0ed40398052050c00380b300a6012c099808b03a500be1a6833d000e02cc02a812304ca348a011c05b011a1d142d188d4800f001c0174021816617b40e0801a803f02cc2f681c10286006e0078075027600a497e801b00ce00a408a95ff0111006e014825b00330324009c03521e2052a008d84d0295003e008800f085e00a409d8013011201240a64013891e093caa984e904ce03045fb4011801e10bc09d8011052a004c147815f00a604cc00c942f1275004e217813b002610bca87853100a60304c0e80610a6202a409983812f0203f400d813103c22444bb3401b8226051c0af816105022f12009d50f00220af414a853100c25e04014870d027609ec0108215283a014c060813301fa072c0548661022605ec0af95f9127e0062008c0c129b5003e16682af1956003c02381430052644490a828d0296009c10982151b560324a0e80110099003e09d8013001e26048884013826607840b0807e801f4434007848f0e321454009873507ca172c09589ed0265004e38c808e801f1c6404780fd2c524434157813324e6003c0af817b0651003e389910d123e0b34655866124e6435c0eb815f0aa6042414598ed001e01cc0df80212b520f5c065401180da026c1cb857503d5002e354825117a21c82004c01307f9001e0038133001603240f6800903661b2403a928d027605d400840078016032400380fd03da006c0118075003e317c09d402383da06cc005c009000e03f4c39807508fe006ca13813b0b1e14b433c804f03da1bfc29587192a4a25ec0ef40098012041a003c0070036002400581ed020e01d48d78c5f0191002e005814b003611fc00380430dfe515c01180070c46006c0048097020e04c42b7818f27a238240b6920111ee0474081897d27465d54ad8992b2215008e00380690c46002c00480970046041c07b81308047006c37f8435000f008c294801b00160024049814b020e04ec02986ff278a001c9468131026601d42eb847f12aa35044e889eb1df204ac116815f02c60ebca0283ad03a1008e0048023020e4a3409d4023859a006c00580090296041c09d8075278a012c09881330bae077200dc009020e050c00d867901ca006c005814b008a014c03181cd11fa2504099829f0071006e022809700460024083913b0016052c07e80450036014447d89d311fa25040988053053e002408381331df204ac34280e50073159c0af401b81fa002c0a5804500a60a7c04b80230012041c2ef8063026666ec47e8941083a1bac29c815f050210dc00c8039031a060409d826f0036091c272993d02ad018e0048063020d013e021804f034d01160048107008a04cc031c0970d550116005814b012e070402280c900c604c40bf807102560a3438681bf00f203f40db880710ce1b6c3648ce880f31c3414680630012041c289804702b61b1403c856f12d60e8cb6840798012041c02280c9009e002c0a5851310ae5b442b5932500e901c60048279020d018e0228009020e144c023815b0016025c03188572c7605bc1ec8679062a15b429c93a103e5018e0af8009020e177c02280c9008e002c0a5815b012e1c341468279083a06fc095853908761b1406286db00c64eec99c406382b6011c06286790d8a09e4095828d0a26018c0b691c280c7))) (q (q (ReplayFast.packedGroup 6 0x243ce80070ef604ac00c81070052052c004800101fa149c05a80b302764aac15f80c902f65a444c680ec8033001c4568009800e04cc0048021020d0026032800700520b34033801d19560134003888f0052019c298814b1b56163c00c81070a26176433c8008803b001c011801d0256007c016802900ce0094003801f005a00a403385310296018c0af8023025604cc21d801d035a03f433380a52afa016c4338da50e3a1a32016c007016604ec00e807509b6008c095806302be0e640a14025a8ea0174052401db2d6007200fc303000d007600e91af000e00742ef850f0e6a019a00ec007003a00a4059813b00de01b41a0401d800e018c0af803100460b34655885f005a007c32d835928de20d429a81ad0bca4a740588fe90afe506c2118381314a47ec13f959305fe009400e804100be050c88981010d8646042b993d3094e03ac6cd84c90646016402a804b00ed007e011812b000e02cc09d802300c6057c016801f0266040442f843b020e023c15d803d0d1a5aac3df80c9008213540f4403d9b460c1c702401f800e007c08f402d807a00b40a1403d800e008c32d83590a6a00f2016c007004601c4016868c80e3008c031815f0202661a018c03102650176003832d28ea47fc29880230bca600c02e91170e79019e033800680d7001c2d5995080bb001c29a9803030a07f48ff401ba26a0e74308801a80b7001c178830729b501666d788a31c4500ee003853710ea1c443b74023800e008c342803b016a065c0b492de8077008c342803b06d601d201dc00700460164423883b00760b3465580b30276011c047996d0ef203f40ef897b130e016c0648e010f56404c367929480b7001c1668cab016604ec29081bd17fe15fc36195111c15016601186850ade616a01dc0230bbe04e401d85188047001c02c800700461dec3bc808e80b302d40cb846f0d160594105402380460164028c007016601d400781068047001c02e805900a265b4035802300b6001c059813b09aa0322011c00700d6017402c805132da0aec0ed91ff0afe05ec0838133004603f435480070b9a14dcb78921b02be219435e89d10c6901ae02e805900a200a40a1405b800e02cc09d810702660324011804903d2079a02cc007059a32ac05a819708de1a2c159986d041a016408c405180a2016a00fc01f0209016e047800680a3001c02e805b059a32ac0288071000e144429884e103b616342cb80f309410146003805d00b6144403582cd195601cc29884e103b648dc2c9858d054603cc39f938709420cb42f4856303561b440284073800e01c669c806d8042001c07a8dab015d01ae00385350bca64640038001011d018ec93800680bb001c3bd877932d6023a02dc007008a36ac1ad812680b3001c05982b708b244da028c35308d61fdc9a3403d835a02b415d803c809f4aac003402d835a14d4968402784ee09f4016838b07b64f4c074401b88ea441a00cc00700320004b5580750bda509c0074019800e00042a785ed00360012000c0070002032400c804f029601d4c4c80d900a500060278001004e068c0284019809e5aacc4c801880a3018475988870bc607ea000c027313203e4c4c93ab02ce068c34086530b22163c02d815900b201441a380010b4e16a406e400182b2322c0d186810ca6164441a91db02b64e1411e800080a3016c02e81a30d02194c2c891db02b6014202ec15919161a0441a8135270a117c000405983461a048ed989902b64eac29a999d00b204d41b9938480b7322c0d18681265a178c41a98992756009c0e0862304ce335c6948c951a7e016c69e8cf319fa0174092806b13ba33fc5098ccf2b6a0ce48a68d3a80bb225c44d8d3b1a0e1f0c654405b9126187caad8124804f056c013405981060d4a009c013019d009ec4c80270b1e013c00cd3ab02ce0062028c53522cd006600c813a804f068c341804f0a6a475c3288653313213f42f1887f00b2009c03091ff2d56131c88b805100ea170c217811730421cea028d899009e068c341802723fe018429a84c729e61b449d58267141a01648ed85b10362488c74b837f01c64e12013c05903461a0c329887f0a6a19442f1804f23ae476c9d5805b24fe4f7c013805f00a21fdc2e386db09d2127434d856280b7068c34191db0a6a0164329887f0ca2178c02793ab0362016c3fb916680b761142e185c709d21274078405983461a0c329887f0a6a476c090405592ce0f24415810680a304648f4404f809e3f5c02e805f004e0074012946b034614d402884fd0a225e1c305897f1af20a4c0aa916680a314d4243850b009e3f5c02f806128d64cdc8c082c50d7d013e014946b085e01d2025c989097100f65e4941b106900e616293a5015a009c02e955f2a3606e200bc0170095006e034801a805f01f4087984d024d005e05980068017012428640058276002c01c815b0276001c0238005005e057c613828f0225001609d800b000a15bc0834005807a04ec00380b30296014c00280fd284e032402780d900e9001609881e10cc2060c01e814b0a4e02540a481510276002c2a9802f21ae4b8c4e189c7000a005c06390d513364ac4890825d2ece605c38185730c8601d44ae849b0d622662027c13b0ae6002a01ec13b001600f40034045af0201f2021c537055e06ec95590ed015a009c04c402f805e) (ReplayFast.packedGroup 5 0x50c014819b0d6600247404039807201d400b813b009200e4021804f005203640a5404380ea013c01480668073005c0838021002e04ec26a800101fa148400c824f007e15cccb5800b029600c401481430d52529c01187130d861db43b9802d11561a2c6238171218e010a005c4d50032317c0a182450015001e01c8006805f01140034009801200ba033c0090299003e007800680cb002418d4063835e001a030c0090391017e125800680af002402b405d8322001a02dc085000d0166004834480ab47ec0034053ad56001a028d237000d013e0038009085d0136a6d8006809757bc003404380124882020ce8d000d00f64fe80068077002406040318a6e001a016c00901f10096004877e80470b1400340218012099a00fc19d000d00760d080068037028c00340198012014a00ac531000d003603080068017096ca5696908013001c004800b011e006c003800900164ab4047400b800e183c0998019000e002c059813b001a00540648779025614dc0048143003a04c417f809111da1c4c93a99b1243a1a6407d960b2ada041a00cc007003a010a005c007016604ec00a80c909aa095c00481430d52002c03a4015800e02cc09d800d0a6e00741668cab28ea587c04082ff0e2666c4258801500ea3a2c361980301f5005600380612b7e138400c853e801b003400a801b800e02d4064801d0012050c059813b0086317c0a54015800e00340338537000e0aec00e911324361a6400a400d800e02cc09d800d2d560a9c03a400d800e002402780b5011e0aec8ff817b003a04c402382cd195602cc09d80fd0032175c00d801f00421324270807503be25ec4c290d511e601441168163027e00348824021800e0aec01d91ff2b3e577429f81030b1a116421481cf01c2400200fc0070036007402780b50012023c15d91ff003214c41668cab0d0a01442709407015614fa00dc007003a013c05a8009011e0aec8ff80190a620b3465580b3027604ac00f868d2d4e1b0c367801b09c23a2c03a401b800e01ac29880472b3e14fc05085a10852106c00d87e1287a136c03a401f800e013c05a813301fa04ac3338009011e007415d91ff00320d2402382cd1956007c63f8e1127a610a41ce914d08e1007e00380090286013c05a808f025604cc07e8667057635f406a853102920544059813b059a043408580210ede1dac70384ff0d8621aca03801f2505008600380b30276013c05a8133021604340048143011e04ac07e8667057635f400e91ff003203540308531008e05240a882cd1956454408882c91b2213fc1b1840b252a138494186c3003f01d41268a3a80330cf49f24009800e)) (q (ReplayFast.packedGroup 4 0x12c694400b80a21a4c006801500460154025801d06c66194a764005800e0324099800500d200ec0268003009e00cc03a800900a615cc270806100a2129c447994900ad000e0048007000604cc0648107000a4bf4034800f00e9000e003800325fa0322001c017027600240948007005e000c03a80c90032056c083825b00423a2c361805d001609fc140815f02e2044ca598c468017005c09b813a8007154c00b813b000e0064064807509b6002c36180028017003400a963c8013006400380c90012070400280690076005400580110052085c010871d0052003400a81c100be016c263806302be016421b8bf48023013c8d780748017002412d80048013002400380c8801304cc8d7856f00ea013c014821702e656bc01680a50255001e00c8007020e056c023800902660014034803b00220124255824f09aa57fc00980290082050c2b981f905064394011871302be08440134007802200fc0048133000a15e4034803b0a1e002c0a58031090e17640034011801201d40278133000a00a401b8010801312ac01c800900ea013c2898173000215bc343812921fa6144c738619003e56c4c7c4009807205cc01e803f24c615e400487190d0e43f4c289883227628f4a48801d00364fec01598850649002601c9263007e005c09d84ab006a) (ReplayFast.packedGroup 1 0x3009e0024003802f019200640ad810700ea00cc00a800d000a000400b80fd0276096c2b984e100a2129c349800b004a0194a7996e50cbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44177 : (runProg 6 (evenMask 217) (s44177,get4 s44177 0) p44177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h56 h70 h74 h82 h85 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s44177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3111 57),(R Z7371 u104 104),(R u1 Z3 1)⟩,⟨Z822,Z3830,Z822,Z822⟩,⟨Z1553,(R (R Z4795 u8 8) u56 56),Z1553,Z1553⟩,⟨(R Z2353 u38 38),Z5846,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z185,Z3251,Z7758,Z185⟩,⟨(R u18 Z1106 18),Z4096,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5052 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2468 108),(R (R Z6094 u6 6) u70 70),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u91 Z555 91),Z3403,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1244,Z4400,Z1244,Z1244⟩,⟨(R u101 Z1894 101),Z5361,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),Z6826,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z727,Z3637,Z727,Z727⟩,⟨Z1447,Z4648,Z1447,Z1447⟩,⟨Z2181,(R Z5582 u56 56),Z2181,Z2181⟩,⟨(R Z2909 u104 104),(R (R (R Z6993 u6 6) u70 70) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3166,Z7452,(R u65 Z22 65)⟩,⟨(R u18 Z904 18),Z3874,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u91 Z1591 91),(R Z4821 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2381,(R Z5865 u56 56),Z2381,Z2381⟩⟩,⟨⟨Z332,Z3280,(R Z7805 u104 104),Z332⟩,⟨Z1168,Z4164,Z1168,Z1168⟩,⟨Z1759,(R Z5098 u56 56),Z1759,Z1759⟩,⟨(R u52 Z2544 52),Z6494,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u108 Z598 108),Z3475,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1969 37),(R Z5386 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6890 u6 6) u70 70),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z758,Z3689,Z758,Z758⟩,⟨Z1503,(R Z4696 u56 56),Z1503,Z1503⟩,⟨(R u108 Z2255 108),(R Z5734 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7015 u6 6) u70 70) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z88,Z3193,Z7643,Z88⟩,⟨(R u91 Z980 91),(R Z3976 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1625,(R (R Z4864 u8 8) u56 56),Z1625,Z1625⟩,⟨Z2415,(R (R Z6044 u6 6) u70 70),Z2415,Z2415⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3303,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u85 Z1188 85),(R Z4240 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1813,(R Z5174 u56 56),Z1813,Z1813⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6618 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z642,Z3550,Z642,Z642⟩,⟨(R u91 Z1383 91),Z4532,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5415,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2803,(R (R Z6927 u6 6) u70 70),Z2803,Z2803⟩⟩,⟨⟨Z777,Z3724,Z777,Z777⟩,⟨Z1520,(R Z4751 u8 8),Z1520,Z1520⟩,⟨(R u108 Z2271 108),Z5769,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2956 57),Z7077,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3209,Z7695,(R u65 Z127 65)⟩,⟨Z1032,(R Z4028 u8 8),Z1032,Z1032⟩,⟨Z1645,(R (R Z4890 u8 8) u56 56),Z1645,Z1645⟩,⟨Z2439,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2439,Z2439⟩⟩,⟨⟨(R u74 Z501 74),Z3326,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1228,Z4320,Z1228,Z1228⟩,⟨(R u108 Z1846 108),(R Z5281 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2650 52),(R (R Z6728 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z687,Z3595,Z687,Z687⟩,⟨(R u27 Z1400 27),Z4587,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2144 108),Z5496,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2841,(R (R Z6973 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z805,Z3763,Z805,Z805⟩,⟨Z1537,(R Z4773 u8 8),Z1537,Z1537⟩,⟨(R u101 Z2313 101),Z5787,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7144,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3132 121),(R Z7426 u104 104),(R u1 Z7 1)⟩,⟨Z826,Z3839,Z826,Z826⟩,⟨(R u27 Z1560 27),(R Z4800 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2361,Z5850,Z2361,Z2361⟩⟩,⟨⟨Z189,Z3260,(R Z7770 u104 104),Z189⟩,⟨(R (R Z1119 u6 6) u21 21),Z4112,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5077,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2477,(R (R Z6100 u6 6) u70 70),Z2477,Z2477⟩⟩,⟨⟨Z565,Z3437,Z565,Z565⟩,⟨Z1248,Z4416,Z1248,Z1248⟩,⟨(R u101 Z1899 101),Z5370,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z6842,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z733,Z3644,Z733,Z733⟩,⟨(R Z1473 u21 21),(R Z4659 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2195 u44 44),(R Z5659 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z6999 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3175,(R Z7462 u104 104),(R u65 Z27 65)⟩,⟨(R u18 Z909 18),Z3880,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u91 Z1598 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2392,(R (R Z5953 u6 6) u70 70),Z2392,Z2392⟩⟩,⟨⟨(R Z348 u69 69),Z3291,(R Z7811 u104 104),(R Z348 u69 69)⟩,⟨(R Z1174 u21 21),Z4180,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1763,(R Z5111 u56 56),Z1763,Z1763⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6536,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3493,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1349 74),Z4484,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u37 Z1973 37),(R Z5399 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2781,(R (R Z6895 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z763,Z3694,Z763,Z763⟩,⟨Z1507,(R Z4712 u56 56),Z1507,Z1507⟩,⟨(R u108 Z2259 108),(R Z5743 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2943 121),(R (R Z7026 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3197,(R Z7652 u104 104),(R u1 Z92 1)⟩,⟨(R u18 Z992 18),(R Z3988 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1629,(R Z4870 u8 8),Z1629,Z1629⟩,⟨Z2424,(R (R Z6056 u6 6) u70 70),Z2424,Z2424⟩⟩,⟨⟨(R Z429 u10 10),Z3307,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1194,Z4264,Z1194,Z1194⟩,⟨Z1818,Z5181,Z1818,Z1818⟩,⟨(R u52 Z2600 52),Z6656,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z648,Z3566,Z648,Z648⟩,⟨(R u91 Z1388 91),Z4544,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2093 121),Z5463,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2817,(R (R Z6934 u6 6) u70 70),Z2817,Z2817⟩⟩,⟨⟨Z784,Z3746,Z784,Z784⟩,⟨Z1525,(R Z4756 u8 8),Z1525,Z1525⟩,⟨(R u108 Z2275 108),Z5774,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2976 121),Z7113,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z141,Z3220,Z7735,Z141⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4036 u8 8) u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1649,(R (R Z4894 u8 8) u56 56),Z1649,Z1649⟩,⟨Z2449,(R (R Z6077 u6 6) u70 70),Z2449,Z2449⟩⟩,⟨⟨(R u74 Z508 74),Z3341,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1232,Z4344,Z1232,Z1232⟩,⟨(R (R Z1867 u104 104) u116 116),Z5306,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2657 52),Z6733,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z701,Z3602,Z701,Z701⟩,⟨(R u27 Z1404 27),Z4600,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u74 Z2150 74),(R Z5504 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2853,(R (R Z6979 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z809,Z3799,Z809,Z809⟩,⟨Z1541,(R (R Z4780 u8 8) u56 56),Z1541,Z1541⟩,⟨(R u101 Z2322 101),(R Z5798 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,Z7162,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3142 121),Z7434,(R u1 Z11 1)⟩,⟨Z830,Z3859,Z830,Z830⟩,⟨(R u27 Z1570 27),(R Z4805 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2369,Z5855,Z2369,Z2369⟩⟩,⟨⟨Z193,Z3265,(R Z7775 u104 104),Z193⟩,⟨Z1136,Z4128,Z1136,Z1136⟩,⟨Z1726,Z5082,Z1726,Z1726⟩,⟨(R u57 Z2493 57),Z6254,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3445,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1252,Z4432,Z1252,Z1252⟩,⟨(R u101 Z1937 101),Z5375,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),Z6869,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z747,Z3651,Z747,Z747⟩,⟨Z1483,Z4672,Z1483,Z1483⟩,⟨(R u108 Z2203 108),(R Z5689 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2930 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3181,(R Z7467 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),Z3884,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1616,(R Z4846 u8 8),Z1616,Z1616⟩,⟨Z2403,Z5990,Z2403,Z2403⟩⟩,⟨⟨Z384,Z3295,Z7848,Z384⟩,⟨(R u85 Z1178 85),Z4200,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1785,(R Z5144 u56 56),Z1785,Z1785⟩,⟨(R u18 Z2561 18),Z6546,(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨Z608,Z3536,Z608,Z608⟩,⟨(R u27 Z1365 27),(R Z4500 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z1997 101),Z5405,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2793,(R (R Z6900 u6 6) u70 70),Z2793,Z2793⟩⟩,⟨⟨Z768,Z3710,Z768,Z768⟩,⟨Z1511,(R Z4720 u56 56),Z1511,Z1511⟩,⟨(R u108 Z2263 108),(R Z5749 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2948 57),(R (R Z7034 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3201,(R Z7665 u104 104),(R u1 Z103 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4000 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1634,(R (R Z4879 u8 8) u56 56),Z1634,Z1634⟩,⟨Z2430,(R (R Z6061 u6 6) u70 70),Z2430,Z2430⟩⟩,⟨⟨(R u65 Z443 65),Z3311,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,Z4284,Z1203,Z1203⟩,⟨(R u52 Z1824 52),(R Z5188 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2636,(R (R Z6716 u6 6) u70 70),Z2636,Z2636⟩⟩,⟨⟨(R Z666 u69 69),Z3574,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),Z4560,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2112,Z5472,Z2112,Z2112⟩,⟨(R Z2829 u56 56),(R (R (R Z6938 u6 6) u70 70) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z793,Z3752,Z793,Z793⟩,⟨Z1529,(R Z4761 u8 8),Z1529,Z1529⟩,⟨(R u37 Z2285 37),Z5778,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),Z7132,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3233,Z7740,(R Z166 u8 8)⟩,⟨(R u85 Z1073 85),Z4052,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1653,(R (R Z4899 u8 8) u56 56),Z1653,Z1653⟩,⟨(R Z2457 u44 44),(R (R Z6081 u6 6) u70 70),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z512,Z3357,Z512,Z512⟩,⟨Z1236,Z4360,Z1236,Z1236⟩,⟨(R u37 Z1881 37),Z5320,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u52 Z2667 52),Z6746,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u74 Z709 74),Z3615,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1424 91),Z4616,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2157 108),Z5529,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2857,(R (R Z6983 u6 6) u70 70),Z2857,Z2857⟩⟩,⟨⟨Z814,Z3814,Z814,Z814⟩,⟨Z1545,(R Z4784 u8 8),Z1545,Z1545⟩,⟨Z2332,(R Z5811 u56 56),Z2332,Z2332⟩,⟨(R Z3075 u44 44),Z7171,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3155,Z7447,(R u1 Z17 1)⟩,⟨(R u18 Z894 18),Z3864,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1584 91),(R Z4810 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2377,(R Z5859 u56 56),Z2377,Z2377⟩⟩,⟨⟨(R Z322 u8 8),Z3271,Z7789,(R Z322 u8 8)⟩,⟨Z1155,Z4148,Z1155,Z1155⟩,⟨Z1736,Z5086,Z1736,Z1736⟩,⟨(R u121 Z2529 121),Z6332,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u74 Z592 74),Z3465,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4452,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1959 37),Z5379,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,Z6877,Z2753,Z2753⟩⟩,⟨⟨Z753,Z3665,Z753,Z753⟩,⟨Z1496,Z4684,Z1496,Z1496⟩,⟨(R u108 Z2251 108),(R Z5713 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z7010 u6 6) u70 70) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3186,Z7481,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u91 Z971 91),Z3888,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,(R Z4857 u8 8),Z1621,Z1621⟩,⟨Z2407,(R (R Z6038 u6 6) u70 70),Z2407,Z2407⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3299,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1183,Z4224,Z1183,Z1183⟩,⟨Z1789,Z5156,Z1789,Z1789⟩,⟨(R (R Z2589 u82 82) u116 116),Z6564,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨Z618,Z3545,Z618,Z618⟩,⟨(R u91 Z1379 91),Z4516,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2009 u104 104),Z5411,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2799,(R (R Z6922 u6 6) u70 70),Z2799,Z2799⟩⟩,⟨⟨Z773,Z3718,Z773,Z773⟩,⟨Z1515,(R Z4735 u8 8),Z1515,Z1515⟩,⟨(R u108 Z2267 108),Z5758,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2952 57),(R Z7060 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3205,Z7680,(R u65 Z117 65)⟩,⟨(R u52 Z1007 52),(R Z4016 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1641,(R (R Z4885 u8 8) u56 56),Z1641,Z1641⟩,⟨Z2434,(R (R Z6065 u6 6) u70 70),Z2434,Z2434⟩⟩,⟨⟨(R u74 Z496 74),Z3315,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4300 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R Z2644 u116 116),(R (R Z6722 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z671,Z3589,Z671,Z671⟩,⟨(R u27 Z1396 27),(R Z4576 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2138 u44 44),(R Z5490 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2834,(R (R Z6944 u6 6) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R Z801 u8 8),Z3757,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,(R Z4766 u8 8),Z1533,Z1533⟩,⟨(R u101 Z2304 101),(R Z5783 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7137 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z177,Z3241,(R Z7747 u104 104),Z177⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4080,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1657,Z5010,Z1657,Z1657⟩,⟨(R u108 Z2462 108),(R (R Z6090 u6 6) u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3385,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,Z4380,Z1240,Z1240⟩,⟨(R u101 Z1889 101),Z5330,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6819,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R Z721 u70 70),Z3620,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1428 91),Z4632,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u74 Z2161 74),Z5550,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2894,(R (R Z6989 u6 6) u70 70),Z2894,Z2894⟩⟩,⟨⟨Z818,Z3820,Z818,Z818⟩,⟨Z1549,(R Z4790 u8 8),Z1549,Z1549⟩,⟨Z2345,Z5829,Z2345,Z2345⟩,⟨(R Z3100 u116 116),Z7343,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3112 57),(R Z7372 u104 104),(R u1 Z4 1)⟩,⟨Z823,Z3833,Z823,Z823⟩,⟨(R u27 Z1554 27),(R Z4796 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2354 u38 38),(R Z5847 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z186,Z3257,Z7760,Z186⟩,⟨(R u18 Z1108 18),Z4100,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5053 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2471,(R (R Z6095 u6 6) u70 70),Z2471,Z2471⟩⟩,⟨⟨(R u91 Z557 91),Z3432,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,Z4404,Z1245,Z1245⟩,⟨(R u101 Z1895 101),Z5363,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2712 37),Z6830,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z728,Z3639,Z728,Z728⟩,⟨(R Z1468 u21 21),Z4652,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2188,Z5586,Z2188,Z2188⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z6995 u6 6) u70 70),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3172,(R Z7453 u104 104),(R u65 Z23 65)⟩,⟨(R u18 Z905 18),Z3875,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u91 Z1592 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2382,(R Z5869 u56 56),Z2382,Z2382⟩⟩,⟨⟨Z334,Z3283,(R Z7806 u104 104),Z334⟩,⟨(R Z1169 u21 21),Z4168,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1760,Z5099,Z1760,Z1760⟩,⟨(R u18 Z2548 18),Z6496,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨(R u108 Z600 108),Z3488,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1307,Z4472,Z1307,Z1307⟩,⟨(R u37 Z1970 37),Z5388,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6891 u6 6) u70 70),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z759,Z3690,Z759,Z759⟩,⟨Z1504,Z4700,Z1504,Z1504⟩,⟨(R u108 Z2256 108),Z5736,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2940 121),(R (R Z7022 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3194,(R Z7644 u104 104),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z3980 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,(R Z4866 u8 8),Z1626,Z1626⟩,⟨Z2416,(R (R Z6053 u6 6) u70 70),Z2416,Z2416⟩⟩,⟨⟨Z406,Z3304,Z406,Z406⟩,⟨(R u85 Z1189 85),Z4244,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1814,Z5178,Z1814,Z1814⟩,⟨Z2594,(R Z6624 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z643,Z3551,Z643,Z643⟩,⟨(R u91 Z1384 91),Z4536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5417,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2804,(R (R Z6929 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z778,Z3742,Z778,Z778⟩,⟨Z1521,(R Z4752 u8 8),Z1521,Z1521⟩,⟨(R u108 Z2272 108),(R Z5770 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2973 121),Z7079,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3210,Z7696,(R u65 Z129 65)⟩,⟨(R Z1036 u82 82),(R Z4032 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1646,(R Z4891 u8 8),Z1646,Z1646⟩,⟨Z2443,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2443,Z2443⟩⟩,⟨⟨(R u74 Z504 74),Z3331,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,Z4324,Z1229,Z1229⟩,⟨Z1848,(R Z5294 u56 56),Z1848,Z1848⟩,⟨(R u52 Z2651 52),(R (R Z6729 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z694 u10 10),Z3596,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1401 27),Z4588,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2145 108),Z5497,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2843,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z806,Z3764,Z806,Z806⟩,⟨Z1538,(R Z4776 u8 8),Z1538,Z1538⟩,⟨(R u101 Z2316 101),Z5788,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7150 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3136 121),Z7428,(R u1 Z8 1)⟩,⟨Z827,Z3841,Z827,Z827⟩,⟨(R u27 Z1564 27),(R Z4801 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2365,Z5851,Z2365,Z2365⟩⟩,⟨⟨Z190,Z3262,(R Z7771 u104 104),Z190⟩,⟨(R u85 Z1123 85),Z4116,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5078,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2480 108),Z6146,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z570,Z3439,Z570,Z570⟩,⟨Z1249,Z4420,Z1249,Z1249⟩,⟨(R u101 Z1901 101),Z5371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),(R Z6848 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z739,Z3645,Z739,Z739⟩,⟨(R u85 Z1475 85),(R Z4660 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2197 108),(R Z5668 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2924 57),(R (R Z7000 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3178,(R Z7463 u104 104),(R u65 Z31 65)⟩,⟨Z936,Z3881,Z936,Z936⟩,⟨Z1606,(R Z4838 u8 8),Z1606,Z1606⟩,⟨Z2394,(R (R Z5954 u6 6) u70 70),Z2394,Z2394⟩⟩,⟨⟨(R Z349 u69 69),Z3292,(R Z7817 u104 104),(R Z349 u69 69)⟩,⟨(R u85 Z1175 85),Z4184,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1765,(R Z5134 u56 56),Z1765,Z1765⟩,⟨(R u52 (R u18 Z2556 18) 52),(R Z6538 u104 104),(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩⟩,⟨⟨(R u74 Z605 74),Z3495,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1352 74),Z4488,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z1974 37),Z5401,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2784,(R (R Z6896 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z764,Z3696,Z764,Z764⟩,⟨Z1508,(R Z4715 u56 56),Z1508,Z1508⟩,⟨(R u108 Z2260 108),Z5746,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2945 121),(R (R Z7028 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3198,(R Z7661 u104 104),(R u1 Z99 1)⟩,⟨(R u52 (R u18 Z993 18) 52),(R Z3991 u8 8),(R u52 (R u18 Z993 18) 52),(R u52 (R u18 Z993 18) 52)⟩,⟨Z1630,(R Z4871 u8 8),Z1630,Z1630⟩,⟨Z2427,(R (R Z6057 u6 6) u70 70),Z2427,Z2427⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3308,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1199,Z4272,Z1199,Z1199⟩,⟨Z1819,(R Z5183 u56 56),Z1819,Z1819⟩,⟨(R u52 Z2601 52),Z6688,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z656,Z3569,Z656,Z656⟩,⟨(R u91 Z1389 91),Z4548,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2096 121),Z5467,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,(R (R Z6935 u6 6) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z787,Z3747,Z787,Z787⟩,⟨Z1526,(R Z4757 u8 8),Z1526,Z1526⟩,⟨Z2276,(R Z5775 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z161,Z3221,Z7736,Z161⟩,⟨(R Z1040 u116 116),(R Z4040 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1650,(R Z4895 u8 8),Z1650,Z1650⟩,⟨Z2450,(R (R Z6078 u6 6) u70 70),Z2450,Z2450⟩⟩,⟨⟨(R u74 Z509 74),Z3351,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1233,Z4348,Z1233,Z1233⟩,⟨(R u37 Z1878 37),(R Z5308 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 Z2661 52),Z6736,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 Z703 74),Z3604,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1421 91),Z4604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2154 108),(R Z5505 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2854,(R (R Z6980 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨Z811,Z3810,Z811,Z811⟩,⟨Z1542,(R Z4781 u8 8),Z1542,Z1542⟩,⟨Z2325,Z5799,Z2325,Z2325⟩,⟨(R u52 Z3063 52),Z7164,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3143 121),Z7435,(R u1 Z13 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3860,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1571 27),(R Z4806 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2371,Z5856,Z2371,Z2371⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3267,Z7782,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1147 u70 70) u82 82),Z4132,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z1733 u38 38),Z5083,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2516 121),Z6276,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3446,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1253,Z4440,Z1253,Z1253⟩,⟨(R u101 Z1939 101),Z5376,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6871,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z749,Z3660,Z749,Z749⟩,⟨(R u85 Z1487 85),Z4676,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2205 108),Z5693,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2931 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z35,Z3182,Z7474,Z35⟩,⟨(R u91 Z964 91),Z3885,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1617,(R Z4847 u8 8),Z1617,Z1617⟩,⟨Z2404,Z5996,Z2404,Z2404⟩⟩,⟨⟨Z385,Z3296,Z385,Z385⟩,⟨Z1180,Z4212,Z1180,Z1180⟩,⟨Z1786,Z5147,Z1786,Z1786⟩,⟨Z2573,Z6550,Z2573,Z2573⟩⟩,⟨⟨(R u108 Z609 108),Z3538,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1372 27),Z4504,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z1998 101),(R Z5408 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,(R (R Z6917 u6 6) u70 70),Z2794,Z2794⟩⟩,⟨⟨Z770,Z3713,Z770,Z770⟩,⟨Z1512,Z4724,Z1512,Z1512⟩,⟨(R u108 Z2264 108),Z5752,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2949 57),(R (R Z7035 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3202,Z7673,(R u1 Z104 1)⟩,⟨(R u18 Z1003 18),(R Z4004 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1635,(R Z4882 u8 8),Z1635,Z1635⟩,⟨Z2431,(R (R Z6062 u6 6) u70 70),Z2431,Z2431⟩⟩,⟨⟨(R u65 Z450 65),Z3312,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z4288,Z1206,Z1206⟩,⟨Z1825,(R Z5189 u56 56),Z1825,Z1825⟩,⟨Z2639,(R (R Z6719 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R Z668 u69 69),Z3575,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),Z4564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2117,Z5474,Z2117,Z2117⟩,⟨(R Z2830 u56 56),(R (R Z6940 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z796,Z3754,Z796,Z796⟩,⟨Z1530,(R Z4762 u8 8),Z1530,Z1530⟩,⟨(R u37 Z2287 37),(R Z5779 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),Z7134,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3234,(R Z7742 u104 104),(R Z167 u8 8)⟩,⟨(R u85 Z1079 85),Z4056,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1654,(R (R Z4900 u8 8) u56 56),Z1654,Z1654⟩,⟨(R Z2458 u44 44),(R (R Z6082 u6 6) u70 70),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u27 Z518 27),Z3359,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1237,Z4364,Z1237,Z1237⟩,⟨(R u37 Z1883 37),Z5321,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z6771 u104 104),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u74 Z710 74),Z3616,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1425 91),Z4620,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z5535,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z2858,(R (R (R Z6984 u6 6) u70 70) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z815,Z3816,Z815,Z815⟩,⟨Z1546,(R Z4787 u8 8),Z1546,Z1546⟩,⟨Z2335,(R Z5813 u56 56),Z2335,Z2335⟩,⟨(R u108 Z3090 108),(R Z7299 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,Z7448,(R u1 Z18 1)⟩,⟨(R u18 Z896 18),Z3866,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1585 91),(R Z4811 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2378,Z5862,Z2378,Z2378⟩⟩,⟨⟨(R Z323 u8 8),Z3274,Z7790,(R Z323 u8 8)⟩,⟨Z1156,Z4152,Z1156,Z1156⟩,⟨(R Z1737 u38 38),Z5093,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2537,(R Z6464 u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u74 Z593 74),Z3469,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4456 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1960 37),Z5380,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2762,(R (R Z6885 u6 6) u70 70),Z2762,Z2762⟩⟩,⟨⟨Z754,Z3666,Z754,Z754⟩,⟨Z1500,Z4688,Z1500,Z1500⟩,⟨(R u108 Z2252 108),Z5716,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z7011 u6 6) u70 70) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3187,Z7482,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z973 91),Z3890,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,(R Z4858 u8 8),Z1622,Z1622⟩,⟨Z2408,(R (R Z6041 u6 6) u70 70),Z2408,Z2408⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3300,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1184,Z4228,Z1184,Z1184⟩,⟨Z1791,Z5159,Z1791,Z1791⟩,⟨(R (R Z2590 u82 82) u116 116),Z6568,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨Z621,Z3546,Z621,Z621⟩,⟨(R u91 Z1380 91),Z4520,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2016,(R Z5412 u56 56),Z2016,Z2016⟩,⟨Z2800,(R (R Z6923 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨Z774,Z3719,Z774,Z774⟩,⟨Z1516,(R Z4741 u8 8),Z1516,Z1516⟩,⟨(R u108 Z2268 108),Z5759,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2953 57),Z7072,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3206,Z7681,(R u65 Z118 65)⟩,⟨(R u52 Z1008 52),(R Z4020 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1642,(R Z4887 u8 8),Z1642,Z1642⟩,⟨Z2435,(R (R Z6066 u6 6) u70 70),Z2435,Z2435⟩⟩,⟨⟨(R u74 Z497 74),Z3316,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4304,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u52 Z1834 52),(R Z5264 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2645 u116 116),(R (R (R Z6723 u6 6) u70 70) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z674,Z3591,Z674,Z674⟩,⟨(R u27 Z1397 27),Z4580,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5492,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2837,(R (R Z6945 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨(R Z802 u8 8),Z3758,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1534,(R Z4768 u8 8),Z1534,Z1534⟩,⟨(R u101 Z2307 101),(R Z5784 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7140,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z180,Z3245,Z7754,Z180⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4084,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1658,(R Z5017 u56 56),Z1658,Z1658⟩,⟨Z2464,(R (R Z6091 u6 6) u70 70),Z2464,Z2464⟩⟩,⟨⟨(R u91 Z548 91),Z3386,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1241,Z4384,Z1241,Z1241⟩,⟨(R u101 Z1890 101),Z5333,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6820,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z724,Z3632,Z724,Z724⟩,⟨(R u91 Z1429 91),(R Z4636 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u74 Z2162 74),(R Z5555 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2900,(R (R Z6990 u6 6) u70 70),Z2900,Z2900⟩⟩,⟨⟨Z819,Z3822,Z819,Z819⟩,⟨Z1550,(R Z4792 u8 8),Z1550,Z1550⟩,⟨Z2348,(R Z5839 u56 56),Z2348,Z2348⟩,⟨Z3105,Z7356,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3117 57),Z7385,(R u1 Z5 1)⟩,⟨Z824,Z3835,Z824,Z824⟩,⟨(R u27 Z1558 27),(R Z4797 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2355 u38 38),(R Z5848 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z187,Z3258,Z7761,Z187⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5072,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2473 108),(R (R Z6096 u6 6) u70 70),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u91 Z558 91),Z3433,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1246,(R Z4408 u56 56),Z1246,Z1246⟩,⟨(R u101 Z1896 101),Z5366,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2714 37),Z6839,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z729,Z3641,Z729,Z729⟩,⟨(R Z1469 u21 21),Z4656,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2193 u44 44),(R Z5604 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z6996 u6 6) u70 70),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3173,Z7455,(R u65 Z25 65)⟩,⟨(R u18 Z906 18),Z3876,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u91 Z1596 91),(R Z4826 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2388,(R Z5870 u56 56),Z2388,Z2388⟩⟩,⟨⟨Z335,(R Z3285 u56 56),(R Z7807 u104 104),Z335⟩,⟨(R Z1170 u21 21),Z4172,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1761,Z5100,Z1761,Z1761⟩,⟨(R u52 Z2552 52),Z6533,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u74 Z602 74),Z3489,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1330 u10 10),Z4476,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z1971 37),Z5397,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2778 u38 38),(R (R Z6892 u6 6) u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z760,Z3691,Z760,Z760⟩,⟨Z1505,Z4704,Z1505,Z1505⟩,⟨(R u108 Z2257 108),Z5737,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2941 121),(R (R Z7024 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3195,Z7646,(R u1 Z90 1)⟩,⟨Z985,(R Z3983 u8 8),Z985,Z985⟩,⟨Z1627,(R Z4867 u8 8),Z1627,Z1627⟩,⟨Z2418,(R (R Z6054 u6 6) u70 70),Z2418,Z2418⟩⟩,⟨⟨(R u1 Z417 1),Z3305,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1190 85),Z4252,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1815,(R Z5179 u56 56),Z1815,Z1815⟩,⟨(R u52 Z2595 52),Z6654,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z644,Z3563,Z644,Z644⟩,⟨(R u91 Z1385 91),(R Z4539 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5451,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2805,(R (R Z6930 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨Z780,Z3743,Z780,Z780⟩,⟨Z1523,(R Z4753 u8 8),Z1523,Z1523⟩,⟨(R u108 Z2273 108),Z5771,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2974 121),Z7080,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3211,Z7702,(R u65 Z130 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4033 u8 8) u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1647,(R Z4892 u8 8),Z1647,Z1647⟩,⟨Z2444,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u74 Z506 74),Z3337,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1230,Z4328,Z1230,Z1230⟩,⟨(R u108 Z1853 108),Z5297,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2655 52),(R (R Z6730 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u74 Z698 74),Z3598,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1402 27),Z4592,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5500,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2845,(R (R Z6976 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨Z807,Z3794,Z807,Z807⟩,⟨Z1539,(R Z4777 u8 8),Z1539,Z1539⟩,⟨(R u101 Z2317 101),Z5796,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7158,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3137 121),Z7429,(R u1 Z9 1)⟩,⟨Z828,Z3854,Z828,Z828⟩,⟨(R u27 Z1565 27),(R Z4802 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2367,(R Z5853 u56 56),Z2367,Z2367⟩⟩,⟨⟨Z191,Z3263,(R Z7773 u104 104),Z191⟩,⟨(R u85 Z1125 85),Z4120,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5079,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2485 u104 104),Z6148,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z582,Z3441,Z582,Z582⟩,⟨Z1250,Z4424,Z1250,Z1250⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5372,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6850,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z742,Z3647,Z742,Z742⟩,⟨(R u85 Z1481 85),Z4664,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2198 108),Z5671,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2928 57),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3179,(R Z7465 u104 104),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z3882,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,(R Z4842 u8 8),Z1608,Z1608⟩,⟨Z2398,(R (R Z5955 u6 6) u70 70),Z2398,Z2398⟩⟩,⟨⟨(R Z350 u69 69),Z3293,Z7835,(R Z350 u69 69)⟩,⟨(R u85 Z1176 85),Z4188,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1773,Z5135,Z1773,Z1773⟩,⟨(R u52 (R u18 Z2557 18) 52),(R Z6540 u104 104),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3496,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1355 u82 82),Z4492,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z1995 101),Z5403,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,(R (R Z6898 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨Z765,Z3707,Z765,Z765⟩,⟨Z1509,(R Z4716 u56 56),Z1509,Z1509⟩,⟨(R u108 Z2261 108),(R Z5747 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2946,(R (R Z7029 u6 6) u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3199,(R Z7662 u104 104),(R u1 Z100 1)⟩,⟨(R u52 Z999 52),(R Z3992 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1631,(R Z4874 u8 8),Z1631,Z1631⟩,⟨Z2428,(R (R Z6058 u6 6) u70 70),Z2428,Z2428⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3309,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1201,Z4276,Z1201,Z1201⟩,⟨(R u52 Z1821 52),Z5184,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2604 52),(R (R Z6713 u6 6) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z660,Z3570,Z660,Z660⟩,⟨(R u91 Z1390 91),Z4552,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2100 121),(R Z5469 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,(R (R Z6936 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z789,Z3749,Z789,Z789⟩,⟨Z1527,(R Z4758 u8 8),Z1527,Z1527⟩,⟨(R u37 Z2278 37),Z5776,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),Z7128,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3225,Z7738,(R Z162 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4044 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1651,(R Z4897 u8 8),Z1651,Z1651⟩,⟨Z2451,(R (R Z6079 u6 6) u70 70),Z2451,Z2451⟩⟩,⟨⟨(R u74 Z510 74),Z3352,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1234,Z4352,Z1234,Z1234⟩,⟨(R u37 Z1879 37),(R Z5309 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2662 52),Z6743,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 Z704 74),Z3613,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1422 91),(R Z4608 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2155 108),Z5506,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2855,(R (R Z6981 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨Z812,Z3811,Z812,Z812⟩,⟨Z1543,(R Z4782 u8 8),Z1543,Z1543⟩,⟨Z2329,Z5805,Z2329,Z2329⟩,⟨(R u52 Z3067 52),Z7165,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3144 121),Z7444,(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3861,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),(R Z4807 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2374,(R Z5857 u56 56),Z2374,Z2374⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3268,Z7784,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,Z4140,Z1148,Z1148⟩,⟨(R Z1734 u38 38),(R Z5084 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2523 121),(R Z6318 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z590 u44 44),Z3449,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4444,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5377,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6873,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z751,Z3661,Z751,Z751⟩,⟨(R u85 Z1488 85),(R Z4677 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2222,Z5700,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3183,Z7476,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u91 Z967 91),Z3886,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,(R Z4853 u8 8),Z1618,Z1618⟩,⟨Z2405,(R (R Z6030 u6 6) u70 70),Z2405,Z2405⟩⟩,⟨⟨Z387,Z3297,Z387,Z387⟩,⟨Z1181,Z4216,Z1181,Z1181⟩,⟨Z1787,Z5151,Z1787,Z1787⟩,⟨Z2584,Z6552,Z2584,Z2584⟩⟩,⟨⟨(R u108 Z610 108),Z3539,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),Z4508,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z1999 101),Z5409,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2795,(R (R Z6920 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z771,Z3715,Z771,Z771⟩,⟨Z1513,Z4728,Z1513,Z1513⟩,⟨(R u108 Z2265 108),Z5755,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2950 57),(R (R Z7036 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3203,Z7675,(R u65 Z115 65)⟩,⟨(R u52 (R u18 Z1004 18) 52),(R Z4008 u8 8),(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨Z1636,(R Z4883 u8 8),Z1636,Z1636⟩,⟨Z2432,(R (R Z6063 u6 6) u70 70),Z2432,Z2432⟩⟩,⟨⟨(R u74 Z486 74),Z3313,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1212,Z4292,Z1212,Z1212⟩,⟨(R u52 Z1828 52),Z5190,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2641 u116 116),(R (R Z6720 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3578,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,Z4568,Z1394,Z1394⟩,⟨Z2122,(R Z5477 u56 56),Z2122,Z2122⟩,⟨(R Z2831 u56 56),(R (R Z6941 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z798 u8 8),Z3755,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1531,(R (R Z4764 u8 8) u56 56),Z1531,Z1531⟩,⟨(R u37 Z2290 37),Z5780,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),Z7135,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z172,Z3239,(R Z7745 u104 104),Z172⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4060,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1655,Z4950,Z1655,Z1655⟩,⟨(R Z2460 u44 44),(R (R Z6084 u6 6) u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u27 Z522 27),Z3382,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,Z4367,Z1238,Z1238⟩,⟨(R u37 Z1885 37),Z5322,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6774,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z713,Z3617,Z713,Z713⟩,⟨(R u91 Z1426 91),Z4624,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5547 u56 56),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨Z2887,(R (R Z6986 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z816,Z3817,Z816,Z816⟩,⟨Z1547,(R Z4788 u8 8),Z1547,Z1547⟩,⟨Z2341,Z5814,Z2341,Z2341⟩,⟨(R u108 Z3094 108),Z7304,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3160,Z7450,(R u65 Z19 65)⟩,⟨(R u18 Z898 18),Z3868,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1586 91),(R Z4812 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2379,(R Z5863 u56 56),Z2379,Z2379⟩⟩,⟨⟨(R Z324 u8 8),Z3276,Z7794,(R Z324 u8 8)⟩,⟨Z1157,Z4156,Z1157,Z1157⟩,⟨Z1752,Z5095,Z1752,Z1752⟩,⟨Z2541,Z6472,Z2541,Z2541⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3470,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4460,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1961 37),Z5381,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2771,(R (R Z6886 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z755,Z3668,Z755,Z755⟩,⟨Z1501,Z4692,Z1501,Z1501⟩,⟨(R u108 Z2253 108),(R Z5721 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3188,Z7486,(R u65 Z65 65)⟩,⟨(R u91 Z977 91),Z3891,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,(R Z4862 u8 8),Z1623,Z1623⟩,⟨Z2411,(R (R Z6042 u6 6) u70 70),Z2411,Z2411⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3301,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u85 Z1186 85),Z4232,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1799,(R Z5161 u56 56),Z1799,Z1799⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z6572 u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨Z630,Z3547,Z630,Z630⟩,⟨(R u91 Z1381 91),Z4524,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5413 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2801,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z775,Z3721,Z775,Z775⟩,⟨Z1518,(R Z4745 u8 8),Z1518,Z1518⟩,⟨(R u108 Z2269 108),Z5760,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2954 57),(R Z7074 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3207,Z7688,(R u65 Z125 65)⟩,⟨(R u52 Z1009 52),(R Z4023 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1643,(R Z4888 u8 8),Z1643,Z1643⟩,⟨Z2437,(R (R Z6067 u6 6) u70 70),Z2437,Z2437⟩⟩,⟨⟨(R u74 Z498 74),Z3319,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4308,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u52 Z1837 52),(R Z5273 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2646,(R (R Z6725 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z675,Z3593,Z675,Z675⟩,⟨(R u27 Z1398 27),Z4584,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5494,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2839,(R (R Z6971 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨(R Z803 u8 8),Z3760,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,(R Z4769 u8 8),Z1535,Z1535⟩,⟨(R u101 Z2310 101),(R Z5785 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7142,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z183,Z3246,Z7756,Z183⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4088,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1659,Z5020,Z1659,Z1659⟩,⟨Z2465,(R (R Z6092 u6 6) u70 70),Z2465,Z2465⟩⟩,⟨⟨(R u91 Z550 91),Z3388,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1242,Z4388,Z1242,Z1242⟩,⟨(R u101 Z1891 101),(R Z5348 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,(R Z6821 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z725,Z3633,Z725,Z725⟩,⟨(R u91 Z1430 91),Z4640,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u74 Z2163 74),(R Z5568 u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6991 u6 6) u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z820,Z3823,Z820,Z820⟩,⟨Z1551,(R Z4793 u8 8),Z1551,Z1551⟩,⟨(R Z2350 u38 38),Z5841,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),Z7357,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3118 57),Z7424,(R u1 Z6 1)⟩,⟨Z825,Z3837,Z825,Z825⟩,⟨(R u27 Z1559 27),(R Z4799 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2359,(R Z5849 u56 56),Z2359,Z2359⟩⟩,⟨⟨Z188,Z3259,Z7762,Z188⟩,⟨(R u18 Z1113 18),(R Z4108 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5076,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2474 108),(R (R Z6098 u6 6) u70 70),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z560,Z3434,Z560,Z560⟩,⟨Z1247,Z4412,Z1247,Z1247⟩,⟨(R u101 Z1898 101),(R Z5369 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),(R Z6840 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z732,Z3642,Z732,Z732⟩,⟨Z1470,(R Z4657 u56 56),Z1470,Z1470⟩,⟨(R Z2194 u44 44),Z5616,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z6998 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3174,Z7456,(R u65 Z26 65)⟩,⟨(R u18 Z907 18),Z3879,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u91 Z1597 91),(R Z4827 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2389,(R Z5871 u56 56),Z2389,Z2389⟩⟩,⟨⟨(R Z347 u69 69),(R Z3288 u56 56),(R Z7810 u104 104),(R Z347 u69 69)⟩,⟨Z1173,(R Z4176 u56 56),Z1173,Z1173⟩,⟨Z1762,Z5107,Z1762,Z1762⟩,⟨(R u52 Z2553 52),Z6534,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u74 Z603 74),Z3491,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1345 74),Z4480,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z1972 37),Z5398,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6893 u6 6) u70 70) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z761,Z3692,Z761,Z761⟩,⟨Z1506,Z4708,Z1506,Z1506⟩,⟨(R u108 Z2258 108),(R Z5739 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2942 121),(R (R Z7025 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3196,Z7649,(R u1 Z91 1)⟩,⟨Z989,(R Z3984 u8 8),Z989,Z989⟩,⟨Z1628,(R Z4869 u8 8),Z1628,Z1628⟩,⟨Z2420,(R (R Z6055 u6 6) u70 70),Z2420,Z2420⟩⟩,⟨⟨(R u1 Z424 1),Z3306,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1193,Z4256,Z1193,Z1193⟩,⟨Z1817,Z5180,Z1817,Z1817⟩,⟨(R u52 Z2597 52),Z6655,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z647,Z3564,Z647,Z647⟩,⟨(R u91 Z1387 91),(R Z4540 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2067 57),(R Z5460 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,(R (R Z6931 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z783,Z3745,Z783,Z783⟩,⟨Z1524,(R Z4755 u8 8),Z1524,Z1524⟩,⟨(R u108 Z2274 108),Z5773,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2975 121),(R Z7110 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z139,Z3219,(R Z7733 u104 104),Z139⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4035 u8 8) u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1648,(R Z4893 u8 8),Z1648,Z1648⟩,⟨Z2445,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2445,Z2445⟩⟩,⟨⟨(R u74 Z507 74),Z3339,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1231,Z4332,Z1231,Z1231⟩,⟨(R u108 Z1859 108),(R Z5299 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2656 52),Z6732,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z700,Z3599,Z700,Z700⟩,⟨(R u27 Z1403 27),Z4596,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2148,Z5502,Z2148,Z2148⟩,⟨Z2850,(R (R Z6977 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z808,Z3795,Z808,Z808⟩,⟨Z1540,(R Z4778 u8 8),Z1540,Z1540⟩,⟨(R u101 Z2320 101),Z5797,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7160,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3138 121),Z7432,(R u1 Z10 1)⟩,⟨Z829,Z3858,Z829,Z829⟩,⟨(R u27 Z1566 27),(R Z4804 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2368,Z5854,Z2368,Z2368⟩⟩,⟨⟨Z192,Z3264,(R Z7774 u104 104),Z192⟩,⟨(R u85 Z1130 85),Z4124,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1712,Z5081,Z1712,Z1712⟩,⟨(R u57 Z2490 57),Z6160,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3443,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1251,Z4428,Z1251,Z1251⟩,⟨(R u101 Z1936 101),Z5373,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),(R Z6858 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z744,Z3649,Z744,Z744⟩,⟨(R u85 Z1482 85),Z4668,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2201 108),(R Z5676 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2929 57),(R (R Z7003 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3180,(R Z7466 u104 104),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z3883,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,(R (R Z4845 u8 8) u56 56),Z1614,Z1614⟩,⟨Z2401,(R (R Z5956 u6 6) u70 70),Z2401,Z2401⟩⟩,⟨⟨(R Z352 u69 69),Z3294,Z7836,(R Z352 u69 69)⟩,⟨(R u85 Z1177 85),Z4192,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1775,Z5141,Z1775,Z1775⟩,⟨(R u18 Z2560 18),Z6545,(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3530,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1363 27),Z4496,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z1996 101),(R Z5404 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,(R (R Z6899 u6 6) u70 70),Z2792,Z2792⟩⟩,⟨⟨Z766,Z3708,Z766,Z766⟩,⟨Z1510,(R Z4719 u56 56),Z1510,Z1510⟩,⟨(R u108 Z2262 108),(R Z5748 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2947 57),(R (R Z7030 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3200,(R Z7664 u104 104),(R u1 Z101 1)⟩,⟨(R u18 Z1001 18),(R Z3996 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1632,(R Z4876 u8 8),Z1632,Z1632⟩,⟨Z2429,(R (R Z6060 u6 6) u70 70),Z2429,Z2429⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3310,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1202,Z4280,Z1202,Z1202⟩,⟨Z1822,(R Z5187 u56 56),Z1822,Z1822⟩,⟨Z2632,(R (R Z6715 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨(R Z665 u69 69),Z3572,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),Z4556,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2106 121),Z5470,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),(R (R Z6937 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z790,Z3750,Z790,Z790⟩,⟨Z1528,(R Z4759 u8 8),Z1528,Z1528⟩,⟨(R u37 Z2281 37),Z5777,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),Z7131,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3232,Z7739,(R Z164 u8 8)⟩,⟨(R u85 Z1070 85),(R Z4048 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1652,(R (R Z4898 u8 8) u56 56),Z1652,Z1652⟩,⟨Z2455,(R (R Z6080 u6 6) u70 70),Z2455,Z2455⟩⟩,⟨⟨(R u74 Z511 74),Z3353,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1235,(R Z4356 u56 56),Z1235,Z1235⟩,⟨(R u37 Z1880 37),Z5317,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2663 52),Z6745,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z707,Z3614,Z707,Z707⟩,⟨(R u91 Z1423 91),Z4612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5507,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z2856,(R (R Z6982 u6 6) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z813,Z3813,Z813,Z813⟩,⟨Z1544,(R Z4783 u8 8),Z1544,Z1544⟩,⟨Z2330,(R Z5807 u56 56),Z2330,Z2330⟩,⟨(R u52 Z3070 52),Z7170,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3150 121),(R Z7445 u104 104),(R u1 Z16 1)⟩,⟨(R u18 Z887 18),Z3863,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1580 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2376,(R Z5858 u56 56),Z2376,Z2376⟩⟩,⟨⟨Z300,Z3270,Z7788,Z300⟩,⟨Z1154,Z4144,Z1154,Z1154⟩,⟨(R Z1735 u38 38),Z5085,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2525 121),Z6330,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3456,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4448,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z1958,(R Z5378 u56 56),Z1958,Z1958⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6875,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,⟨(R u85 Z1493 85),(R Z4680 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2250 108),(R Z5703 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2933 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3184,Z7478,(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z3887,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,(R (R Z4855 u8 8) u56 56),Z1620,Z1620⟩,⟨Z2406,(R (R Z6032 u6 6) u70 70),Z2406,Z2406⟩⟩,⟨⟨Z396,Z3298,Z396,Z396⟩,⟨Z1182,Z4220,Z1182,Z1182⟩,⟨Z1788,Z5154,Z1788,Z1788⟩,⟨(R Z2588 u116 116),Z6561,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u108 Z611 108),Z3540,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),Z4512,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2000 101),Z5410,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2797,(R (R Z6921 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z772,Z3716,Z772,Z772⟩,⟨Z1514,Z4732,Z1514,Z1514⟩,⟨(R u108 Z2266 108),(R Z5757 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2951 57),Z7058,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3204,Z7676,(R u65 Z116 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4012 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1640,(R Z4884 u8 8),Z1640,Z1640⟩,⟨Z2433,(R (R Z6064 u6 6) u70 70),Z2433,Z2433⟩⟩,⟨⟨(R u74 Z488 74),Z3314,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1222 u8 8),Z4296,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u52 Z1830 52),(R Z5204 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2642 u116 116),(R (R Z6721 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3579,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z4572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2134,Z5479,Z2134,Z2134⟩,⟨Z2833,(R (R Z6943 u6 6) u70 70),Z2833,Z2833⟩⟩,⟨⟨(R Z799 u8 8),Z3756,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1532,(R Z4765 u8 8),Z1532,Z1532⟩,⟨(R u37 Z2291 37),Z5782,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z7136,Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z174,Z3240,(R Z7746 u104 104),Z174⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4068,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1656,(R Z4962 u56 56),Z1656,Z1656⟩,⟨(R Z2461 u44 44),(R (R Z6089 u6 6) u70 70),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u27 Z531 27),Z3384,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1239,Z4368,Z1239,Z1239⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5323 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6788,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u74 Z716 74),Z3619,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1427 91),Z4628,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2160,Z5548,Z2160,Z2160⟩,⟨Z2889,(R (R Z6987 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z817,Z3818,Z817,Z817⟩,⟨Z1548,(R Z4789 u8 8),Z1548,Z1548⟩,⟨Z2342,(R Z5819 u56 56),Z2342,Z2342⟩,⟨(R u108 Z3097 108),(R Z7335 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3161,Z7451,(R u65 Z21 65)⟩,⟨(R u18 Z901 18),Z3873,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1590 91),(R Z4815 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2380,(R Z5864 u56 56),Z2380,Z2380⟩⟩,⟨⟨Z326,Z3277,(R Z7803 u104 104),Z326⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,⟨Z1755,Z5097,Z1755,Z1755⟩,⟨(R u52 Z2542 52),Z6473,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4464,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1962 37),Z5383,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6889 u6 6) u70 70),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z757,Z3670,Z757,Z757⟩,⟨Z1502,(R Z4693 u56 56),Z1502,Z1502⟩,⟨(R u108 Z2254 108),Z5732,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2938 121),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3192,Z7633,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z979 91),Z3934,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1624,(R Z4863 u8 8),Z1624,Z1624⟩,⟨Z2414,(R (R Z6043 u6 6) u70 70),Z2414,Z2414⟩⟩,⟨⟨(R Z404 u104 104),Z3302,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1187 85),Z4236,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1812,Z5172,Z1812,Z1812⟩,⟨(R Z2592 u82 82),Z6584,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z640,Z3548,Z640,Z640⟩,⟨(R u91 Z1382 91),Z4528,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5414 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2802,(R (R Z6926 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨Z776,Z3722,Z776,Z776⟩,⟨Z1519,(R (R Z4747 u8 8) u56 56),Z1519,Z1519⟩,⟨(R u108 Z2270 108),Z5767,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2955 57),Z7076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3208,Z7691,(R u65 Z126 65)⟩,⟨Z1021,(R Z4024 u8 8),Z1021,Z1021⟩,⟨Z1644,(R Z4889 u8 8),Z1644,Z1644⟩,⟨Z2438,(R (R Z6068 u6 6) u70 70),Z2438,Z2438⟩⟩,⟨⟨(R u74 Z499 74),Z3321,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4312,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z1840 u44 44),Z5276,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u52 Z2649 52),(R (R Z6726 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z681,Z3594,Z681,Z681⟩,⟨(R u27 Z1399 27),Z4585,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5495 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2840,(R (R Z6972 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z804,Z3762,Z804,Z804⟩,⟨Z1536,(R Z4770 u8 8),Z1536,Z1536⟩,⟨(R u101 Z2311 101),Z5786,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z184,Z3247,Z7757,Z184⟩,⟨Z1095,Z4092,Z1095,Z1095⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5038 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2467 108),(R (R Z6093 u6 6) u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u91 Z554 91),Z3390,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1243,Z4396,Z1243,Z1243⟩,⟨(R u101 Z1892 101),(R Z5359 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2703 37),Z6823,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z726,Z3635,Z726,Z726⟩,⟨Z1446,Z4644,Z1446,Z1446⟩,⟨Z2170,Z5576,Z2170,Z2170⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z6992 u6 6) u70 70),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z821,Z3824,Z821,Z821⟩,⟨Z1552,(R Z4794 u8 8),Z1552,Z1552⟩,⟨(R Z2351 u38 38),(R Z5843 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3110 57),(R Z7362 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44177 ok44177)
