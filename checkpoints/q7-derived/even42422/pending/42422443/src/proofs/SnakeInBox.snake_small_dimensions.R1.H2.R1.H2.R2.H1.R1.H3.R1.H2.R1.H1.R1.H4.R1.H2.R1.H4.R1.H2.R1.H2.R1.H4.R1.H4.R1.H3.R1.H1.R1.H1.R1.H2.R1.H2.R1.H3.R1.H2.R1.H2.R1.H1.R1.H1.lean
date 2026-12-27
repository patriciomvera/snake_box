import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 999907975236206606) (lf 57349)) (node (lf 125906229436579) (lf 963877533110681628) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 756688309945958424) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 9372081006510169096264) (lf 1859683) (lf 1859683))) (node (node (lf 40134926082057) (lf 3473719) (lf 129753378816036) (lf 40134926082057)) (node (lf 130304812916909) (lf 1080956278874701864) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 1080987065535823968) (lf 13490495625) (lf 13490495625)) (node (lf 893035) (lf 11812134960) (lf 893035) (lf 893035))) (node (node (lf 29138736029715) (lf 3408231) (lf 8707863116264642429008) (lf 29138736029715)) (node (lf 33538661720085) (lf 1026927929504596020) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966672) (lf 9298167905236374257692) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958515) (lf 9126920200) (lf 958515) (lf 958515))) (node (node (lf 10404224882845128286226) (lf 117657408987222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 1008922874092453972) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950537) (lf 963886880033259604) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 96766418878476) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335431) (lf 3326223) (lf 122055723565076) (lf 1335431)) (node (lf 6912548903) (lf 878294296917508126) (lf 6912548903) (lf 6912548903)) (node (lf 106115624272048) (lf 963857191340261406) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134604257418382180388) (lf 882803942382665736) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 114362363281476) (lf 7379382255801213173892)) (node (lf 3154436111) (lf 116559776407636) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 774706007795548188) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 16577593424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 3424627) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1008908580441292858) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531287650685304900) (lf 1144008873956327454) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1859763) (lf 8191047997842755108872) (lf 1859763) (lf 1859763))) (node (node (lf 33537050976269) (lf 702645114081869848) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1026938375871692886) (lf 68723839311901) (lf 68723839311901)) (node (lf 1794259) (lf 1144046258291196016) (lf 1794259) (lf 1794259)) (node (lf 16980598973) (lf 8191201122429109239820) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8707745989688981749780) (lf 4630618117)) (node (lf 31338833158153) (lf 1008913529518686238) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 117659288076374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1612353544697462822) (lf 417806) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 7305793448880598712356) (lf 6346382602072256233604)) (node (lf 97318524526737) (lf 810743599766863918) (lf 97318524526737) (lf 97318524526737)) (node (lf 1679501) (lf 954857689472204828) (lf 1679501) (lf 1679501)) (node (lf 17114734799) (lf 882803945067020336) (lf 17114734799) (lf 17114734799))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 954870336271843392) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 1144008874627416104) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 7231970428395444469768) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915351) (lf 963853892469833752) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557073053) (lf 1117015865977405536) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135030266031145116) (lf 8855446060660679245876) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841393) (lf 882786895388639246) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 7231970438291049119770) (lf 1543577607)) (node (lf 12416524453) (lf 878300894658461736) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 864793392700719162) (lf 1646665) (lf 1646665)) (node (lf 16712081637) (lf 936847138716516372) (lf 16712081637) (lf 16712081637))) (node (node (lf 114358941221000) (lf 3408215) (lf 8707755012281399296048) (lf 114358941221000)) (node (lf 132504104607889) (lf 1116988374428614702) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192783) (lf 7822284264148849655836) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 936857579513495603) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84122774184073) (lf 92368640958504) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 1144021520621748288) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 954865387127341114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 846753699786244108) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 878294296783290396) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 1135033559263707238) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 9371900858127027437632) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926621089857) (lf 846766893925957646) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 1062963868517138446) (lf 155655)) (node (lf 125906229469349) (lf 1026927927893983260) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 810733704497758236) (lf 70922862567473) (lf 70922862567473)) (node (lf 8634112179769926238370) (lf 135802974158899) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 108863462883376) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1134999474403246120) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 1144050654458658936) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 16577429564) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 1080971125033140276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 9150666010240467468316) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 891787497707782152) (lf 679987) (lf 679987))) (node (node (lf 10404369013426501148690) (lf 125353990381668) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 1035944475614822484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867253227720) (lf 1008923975818674262) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846119099) (lf 114358605185036) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3277077) (lf 7231862348601457147924) (lf 1597579)) (node (lf 11342766215) (lf 810734803673841694) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 810740301567524904) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 936823497270362120) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 114362497499206) (lf 7379454317793767399556)) (node (lf 12819243183) (lf 123158389948512) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 9150296715071022415900) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 15838666860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 974871) (lf 1035930178205564986) (lf 974871) (lf 974871)) (node (lf 12544308434414017740820) (lf 8265006123018195828766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 103363220307976) (lf 8389599349) (lf 8389599349))) (node (node (lf 86322065875085) (lf 878294296514854936) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696767516) (lf 1117010368419266646) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16846151899) (lf 7084387489496965791790) (lf 16846151899) (lf 16846151899)) (node (lf 16980484285) (lf 7674728317161321299980) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 96767358402586) (lf 9463472261)) (node (lf 10920688686960707141640) (lf 1080971123556745246) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1630279) (lf 136350985748600) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 103366105989134) (lf 1892519) (lf 1892519))) (node (node (lf 7527046286980775231620) (lf 3178833) (lf 882795695508586532) (lf 7527046286980775231620)) (node (lf 106114751783057) (lf 878307492130979886) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376005711) (lf 1116987276057837596) (lf 6376005711) (lf 6376005711)) (node (lf 17114652879) (lf 936845484885434416) (lf 17114652879) (lf 17114652879))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 1008913531800387648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 9371846801737359360040) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7674737322161552801800) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777367054) (lf 1026927927625547800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971885) (lf 1144037463741677664) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 8265006138411358617658) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 936833390257324046) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 7674728324857902694426) (lf 2617368583)) (node (lf 12416524425) (lf 900812293779554344) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 1080966174814896186) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 16577151002) (lf 16711983273) (lf 16711983273))) (node (node (lf 936845489248239752) (lf 3539287) (lf 8707755018878469062716) (lf 936845489248239752)) (node (lf 8855301943827363070096) (lf 1144021519413788718) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1513271052884099144) (lf 8265042150715703230492) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1974509) (lf 1062963873282097232) (lf 1974509) (lf 1974509))) (node (node (lf 10268876937) (lf 95667176431662) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 1008916280780783688) (lf 12953526441) (lf 12953526441)) (node (lf 15101255881) (lf 1116994973712973882) (lf 15101255881) (lf 15101255881)) (node (lf 1693419988264583224) (lf 1062926485121253388) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 55528088969251) (lf 878297595318222876) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341883) (lf 1117024658312331376) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 9150593972437638709312) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162371) (lf 882802288551657486) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 7231817312605183361044) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 1080971123422527516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705568816) (lf 1026906486611935260) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 55531981545509) (lf 9127223304) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 92919001325703) (lf 3178813) (lf 11812208688) (lf 92919001325703)) (node (lf 1062946280693858444) (lf 107214062059566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1486246157188972610) (lf 8412417942723020161048) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1941613) (lf 16577495108) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1135014320561684532) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151123) (lf 774711505487986718) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 81372987424776) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 131951060148336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026805) (lf 1117009268907638868) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253129368) (lf 1026943871886327904) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732019261) (lf 6936714439023520940044) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 7231916391796985692180) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 878307491057238046) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1026913083681701928) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 74775381598216) (lf 16443547813) (lf 16443547813))) (node (node (lf 147336437276676) (lf 3342661) (lf 122059750096976) (lf 147336437276676)) (node (lf 62125695688745) (lf 131952939196528) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432133) (lf 7895963154052764991516) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368015970476) (lf 2023552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 1116999922454822970) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 9298239963929923944478) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 122054918258696) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361549) (lf 878297595049787416) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187757) (lf 1144031966183538774) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980386005) (lf 8855274923874838855732) (lf 16980386005) (lf 16980386005)) (node (lf 14093889002893577470014) (lf 7674737324360576057356) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 114359544709146) (lf 10000375941)) (node (lf 92919941079177) (lf 1135014319085289502) (lf 92919941079177) (lf 92919941079177)) (node (lf 98530627489893313900199942) (lf 837765197866680366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023753) (lf 129754385448974) (lf 15504023753) (lf 15504023753))) (node (node (lf 1216014783430647814) (lf 3342673) (lf 936838891037130788) (lf 1216014783430647814)) (node (lf 97318390276241) (lf 1008901983371526190) (lf 97318390276241) (lf 97318390276241)) (node (lf 6375989263) (lf 7084360458003596869660) (lf 6375989263) (lf 6375989263)) (node (lf 1144046262452797614) (lf 882808889044140092) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1253401) (lf 83572548526104) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1035935129564659776) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 1135002775152721966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040562678857908) (lf 8191291192222633558024) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122058542669978) (lf 1116976279800709144) (lf 122058542669978) (lf 122058542669978)) (node (lf 9298023808194401697964) (lf 1117018061242564708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690001951) (lf 9150449853951027707962) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 12616957966) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 891797397205205018) (lf 11208302727)) (node (lf 163834346455074) (lf 963862688562855976) (lf 163834346455074) (lf 163834346455074)) (node (lf 14027399367) (lf 1080969473349779520) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 882803943590625306) (lf 16711753897) (lf 16711753897))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 891820486949388356) (lf 82814444134824463330082835)) (node (lf 417827) (lf 900818890849321012) (lf 417827) (lf 417827)) (node (lf 132505178579089) (lf 9298113862040845713436) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974449) (lf 76974940848136) (lf 1974449) (lf 1974449))) (node (node (lf 1269787) (lf 102264246198330) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 1080973874818842696) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 954868685662224448) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315))) (node (node (lf 10773132748219717271556) (lf 878304192388087836) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575599) (lf 1144046256076603504) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 9372062987713613070400) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260675) (lf 891816085010481166) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 103364025614356) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1135014318951071772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 94568604368926) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418382426180) (lf 738665109102297096) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 92919001391241) (lf 3309885) (lf 122058407919676) (lf 92919001391241)) (node (lf 1433647) (lf 105564660129856) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 8265006119719660945432) (lf 1925325) (lf 1925325)) (node (lf 1639378441600868458) (lf 16577511494) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 878307492936286266) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1008900885134966814) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 138548129915004) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1144030866671910996) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 1117018063457157220) (lf 6376087579) (lf 6376087579)) (node (lf 14020102025499227619388) (lf 738667313292935180) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 8707709960891962720276) (lf 2483101701)) (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 102266125287482) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074083391570215076) (lf 16577036300) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 86321394720901) (lf 3342663) (lf 14899216478) (lf 86321394720901)) (node (lf 1369155862660497448) (lf 138550008963196) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1679557) (lf 810742501396086812) (lf 1679557) (lf 1679557)) (node (lf 17114734827) (lf 891802890870874148) (lf 17114734827) (lf 17114734827))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1144021520219095098) (lf 1466535) (lf 1466535)) (node (lf 2007253) (lf 1008900885806055464) (lf 2007253) (lf 2007253)) (node (lf 7852564533) (lf 7674584199774221926408) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861589) (lf 864774700667502616) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 1035951072684589152) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980287645) (lf 9371810779537410097204) (lf 16980287645) (lf 16980287645)) (node (lf 17114816703) (lf 8191291194421656813580) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 7231862351899992031258) (lf 13221666949)) (node (lf 101716705222821) (lf 107213927809064) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 864790094165835828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128745) (lf 846758097833058324) (lf 16175128745) (lf 16175128745))) (node (node (lf 114908697043081) (lf 3473749) (lf 7674728336952530599984) (lf 114908697043081)) (node (lf 132503030833297) (lf 1035923581135798318) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972615) (lf 8412526031313100505116) (lf 14966972615) (lf 14966972615)) (node (lf 1144042963649282222) (lf 891820490371940420) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1261038683667218452) (lf 86871083409438) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 1116999922857476160) (lf 8120705081) (lf 8120705081)) (node (lf 14430134423) (lf 1008905284121002036) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 999873892657643528) (lf 974935) (lf 974935))) (node (node (lf 2617548835) (lf 1143997877564981272) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808193998979228) (lf 1144039659006836836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105785658228184424664121374) (lf 8265042170506912530496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525345) (lf 14898937870) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 891803995751907463) (lf 3522869) (lf 107763145932836) (lf 891803995751907463)) (node (lf 103915728511141) (lf 1026913083346157608) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512009) (lf 1008916277358231624) (lf 13490512009) (lf 13490512009)) (node (lf 1117019166727536808) (lf 12013830180) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10403111059) (lf 3457381) (lf 8191291226307494019142) (lf 10403111059)) (node (lf 1466531) (lf 963869285632622644) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 9371909845535072895004) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 8190984947447971807240) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 109960827592776) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 1135017070347386952) (lf 4228341787) (lf 4228341787)) (node (lf 15101239449) (lf 1080973873275338824) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 7305604284502109274124) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348927599102173188) (lf 900827138327379996) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819325087) (lf 1144050654123114616) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 9371954905720602493000) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 999906875724562446) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1062958370958917646) (lf 155653)) (node (lf 99517413531813) (lf 1008892087766876188) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 756690508969213980) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9150621006130030886998) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740061028098481635332) (lf 3506487) (lf 11006902308) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 1080971124227833896) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 1144037460319125600) (lf 13490495625) (lf 13490495625)) (node (lf 876643) (lf 12616958003) (lf 876643) (lf 876643))) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 1035926879670681652) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906933904) (lf 9371954881531346681884) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 738665108095483912) (lf 974931) (lf 974931))) (node (node (lf 10404368998033204142098) (lf 117660831580246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001528610971) (lf 1008922877850550356) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101141145) (lf 1117009267364134996) (lf 15101141145) (lf 15101141145)) (node (lf 17114816731) (lf 103363488743436) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597575) (lf 3358995) (lf 129752305074196) (lf 1597575)) (node (lf 6912598055) (lf 94568603738142) (lf 6912598055) (lf 6912598055)) (node (lf 106115490054320) (lf 1080950781652107294) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676963) (lf 1112496869227397128) (lf 15906676963) (lf 15906676963))) (node (node (lf 7379454313395251101828) (lf 3473729) (lf 122058944790596) (lf 7379454313395251101828)) (node (lf 4228243471) (lf 116561320181844) (lf 4228243471) (lf 4228243471)) (node (lf 1695883) (lf 7084261378811794538524) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 14899634270) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 1008913531397734458) (lf 466983) (lf 466983)) (node (lf 1531270608053633044) (lf 7084360459103108497438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 8707556831907562078216) (lf 1728691) (lf 1728691))) (node (node (lf 1279055281468424212) (lf 878287699444989976) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 68723570810909) (lf 1080981567642140758) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056411) (lf 1135043457082949752) (lf 2056411) (lf 2056411)) (node (lf 16980549869) (lf 8707709956493916209164) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7674737328758622568468) (lf 2483200005)) (node (lf 31339370061833) (lf 1026907585788018718) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 123156846215264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 1466382) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3260747) (lf 7674728330355460833316) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 878300895061114926) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906480269) (lf 963864888726962204) (lf 15906480269) (lf 15906480269)) (node (lf 17114734767) (lf 1112496871911751728) (lf 17114734767) (lf 17114734767))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 963875882702389312) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 7379508369780556333096) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 7305757404690416893960) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 1008889888743620632) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 1135030260728823904) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135030266031079580) (lf 9150593965840568942644) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023841377) (lf 936830091722391566) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 8191201130125690634266) (lf 2617319431)) (node (lf 11342749833) (lf 837761898996252712) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 900822189719748666) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112393) (lf 10335182874) (lf 16175112393) (lf 16175112393))) (node (node (lf 936845489248239752) (lf 3424599) (lf 8707800048277673082928) (lf 936845489248239752)) (node (lf 8855301943827497320616) (lf 1116999921649516590) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 62128917192777) (lf 7896071240443822080028) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926083956785) (lf 936857586157355078) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893333) (lf 107213659177000) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 954873085252239432) (lf 12416622761) (lf 12416622761)) (node (lf 15101255893) (lf 963872586382098490) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 882782497342078988) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 94568470110236) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 1135033563021803622) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612375) (lf 8265105220901695832128) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926620958785) (lf 891802890870751246) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 1062971565098647566) (lf 286727)) (node (lf 99517413499013) (lf 1035913685531148316) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 837755302262030364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1112466082901360648) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152083657170950) (lf 3440955) (lf 114361021104176) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 1135014319756378152) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646729) (lf 7084252369413516525592) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 13153894451) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3195245) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 1116991672963498036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107603027) (lf 9298239962830412316700) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 936823494652575752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 125357412974692) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 1080980468130512980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008923978503880856) (lf 1117010366875762774) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9372081034554964132026) (lf 122055186694156) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335443) (lf 3375385) (lf 7674584206371291693076) (lf 1335443)) (node (lf 15503532199) (lf 878300893987373086) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 837761899331797032) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1112503466297262088) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155211) (lf 3227973) (lf 122059079008326) (lf 1155211)) (node (lf 104465417232550) (lf 125355869429860) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794187) (lf 9371657643955939688476) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 16577822828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 1080966174479351866) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1531287650685190164) (lf 9150449838557864919070) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8121131109) (lf 107761266884616) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386186389) (lf 94568201674776) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658900734477227950108) (lf 1135024763170685014) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 14967070875) (lf 8265006131814288850990) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054703804) (lf 8191237151226128269324) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 103364428267546) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1116979578335592478) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687899719) (lf 138550009004156) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 107764152565774) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3211601) (lf 7674737337554715590692) (lf 25840603750407)) (node (lf 132504104607919) (lf 900827139535339566) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 1135001674567352348) (lf 5436465167) (lf 5436465167)) (node (lf 17114652847) (lf 936845487502917680) (lf 17114652847) (lf 17114652847))) (node (node (lf 14429708439) (lf 3309953) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 1026926277485690944) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 8855446054063609479208) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8191246156226359771144) (lf 16443547861) (lf 16443547861))) (node (node (lf 104464276209814) (lf 1035911486507892760) (lf 104464276209814) (lf 104464276209814)) (node (lf 139100905971869) (lf 1035953271707844708) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690034775) (lf 8412580091001303466042) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808577) (lf 84670985486350) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 8191237158922709663770) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 900827139132686376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142137864) (lf 900825488254632000) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712081609) (lf 806234503587856410) (lf 16712081609) (lf 16712081609))) (node (node (lf 1204243) (lf 3162463) (lf 7674737355146901635140) (lf 1204243)) (node (lf 1466419) (lf 878304193998700596) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756686) (lf 9371846795140289593372) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177937) (lf 129754385612908) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 107214061830190) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 1026930679290298440) (lf 12953526425) (lf 12953526425)) (node (lf 16711950551) (lf 1135009372222488634) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756623416) (lf 76974403993612) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 55528894275619) (lf 810733704162213916) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228243487) (lf 1117024662070427760) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 9371954901322555981888) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195139) (lf 891809487940616206) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 7305604288900155785236) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1116978478823964700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664571351088) (lf 1035913685866692636) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 64328745918533) (lf 12013600776) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 110511187370119) (lf 3195197) (lf 107764756545596) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 98967590363188) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695949) (lf 1008900884732313624) (lf 1695949) (lf 1695949)) (node (lf 62129722712165) (lf 13288128563) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 1144013270727770164) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586579) (lf 864785697058848798) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 6051198663690790535176) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 131954482741360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 1135023663659057236) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867118911640) (lf 1080987067414872160) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889558125) (lf 7231862344203410636812) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3490073) (lf 7231970434992514236436) (lf 1089541)) (node (lf 15503581351) (lf 900806796221415454) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 1080956279210246184) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 9395658764) (lf 15369543845) (lf 15369543845))) (node (node (lf 17985282052) (lf 3162439) (lf 129756331606096) (lf 17985282052)) (node (lf 62126769446959) (lf 131954482970736) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712333) (lf 8264898035527627112476) (lf 1712333) (lf 1712333)) (node (lf 9298226494919463764140) (lf 792723697793630244) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1135009370007896122) (lf 1515671) (lf 1515671)) (node (lf 14295916741) (lf 837764099965665320) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 129751499767816) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684861595) (lf 878300893584719896) (lf 12684861595) (lf 12684861595)) (node (lf 103916399665325) (lf 1026943869671735392) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101239453) (lf 7822284277342989189172) (lf 15101239453) (lf 15101239453)) (node (lf 115457138711704186634616894) (lf 8191246158425383026700) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 122056126218266) (lf 11074117765)) (node (lf 11342766245) (lf 1144001176099864606) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 864786795630952494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023721) (lf 8590909454) (lf 15504023721) (lf 15504023721))) (node (node (lf 1216014783430770703) (lf 3375445) (lf 1062939680603734052) (lf 1216014783430770703)) (node (lf 132503030833321) (lf 1008913530592428078) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448519) (lf 7379508363183486566428) (lf 14027448519) (lf 14027448519)) (node (lf 1080992568866095278) (lf 891816085010481203) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 31337759285257) (lf 107212585435160) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 1080969473014235200) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248573974) (lf 837768498280611892) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 8707800026287440527368) (lf 991351) (lf 991351))) (node (node (lf 122058542669974) (lf 1116999920173121560) (lf 122058542669974) (lf 122058542669974)) (node (lf 9298023808194401697948) (lf 1117018065000661092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825498701855) (lf 9371810782835944980538) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590897) (lf 13153894414) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 1062934183045595162) (lf 13355786375)) (node (lf 163834346553390) (lf 963877533915988008) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027399367) (lf 1116998270368809024) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664420122824) (lf 891797393312735258) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10134659219) (lf 3514795) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 417811) (lf 900827139937992756) (lf 417811) (lf 417811)) (node (lf 132506252353737) (lf 8265105201110486532124) (lf 132506252353737) (lf 132506252353737)) (node (lf 16174948529) (lf 7231754255613330292744) (lf 16174948529) (lf 16174948529))) (node (node (lf 17044376608787) (lf 107214867136570) (lf 17044376608787) (lf 17044376608787)) (node (lf 9150449853405299277976) (lf 1117002668079775816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711868569) (lf 1008911881190768704) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 666609719254876172) (lf 8523849851) (lf 8523849851))) (node (node (lf 10773348927599102173218) (lf 864776899690758172) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953575583) (lf 1144046259834699888) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9371900862525073948744) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1062952873400696846) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 107762072190996) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1144000076588236828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118384) (lf 810734804009386014) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418382426148) (lf 806234502379896840) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 110511187435657) (lf 3350935) (lf 129754989428796) (lf 110511187435657)) (node (lf 3288719375) (lf 107215270019136) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 9371846792941266337816) (lf 1679499) (lf 1679499)) (node (lf 1639378441399517284) (lf 13959299123) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 900827140340645946) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 1080958479173025822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 666607520231620616) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 138551552508028) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 1008923973604081750) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586587) (lf 1135033561478299750) (lf 6107586587) (lf 6107586587)) (node (lf 14020088513050675347516) (lf 7305703363693911605260) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 22542605918217) (lf 963857191004717086) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 105564660170816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 891789696731340812) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3490121) (lf 15838740588) (lf 95117487743109)) (node (lf 1369155863667154990) (lf 138551552737404) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15906480325) (lf 837764099160358940) (lf 15906480325) (lf 15906480325)) (node (lf 17114734823) (lf 1062947929356861476) (lf 17114734823) (lf 17114734823))) (node (node (lf 2080563219) (lf 3375485) (lf 2080563219) (lf 2080563219)) (node (lf 1466519) (lf 900825487919087680) (lf 1466519) (lf 1466519)) (node (lf 1745045) (lf 1080958479844114472) (lf 1745045) (lf 1745045)) (node (lf 7852433461) (lf 7231916385199915925512) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861581) (lf 878307490654584856) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138605) (lf 1080987065200279648) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980222109) (lf 8265042163909842763828) (lf 16980222109) (lf 16980222109)) (node (lf 17114587327) (lf 8707800028486463782924) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13221798021) (lf 3506473) (lf 7674584209669826576410) (lf 13221798021)) (node (lf 97318121808009) (lf 783718703467708456) (lf 97318121808009) (lf 97318121808009)) (node (lf 7896134315035445444742) (lf 900818891184865332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 846758101792555028) (lf 16711999689) (lf 16711999689))) (node (node (lf 114910844559501) (lf 3490133) (lf 8191237171017337569328) (lf 114910844559501)) (node (lf 106114751733905) (lf 1035935128356700206) (lf 106114751733905) (lf 106114751733905)) (node (lf 1695943) (lf 8855247889082935050268) (lf 1695943) (lf 1695943)) (node (lf 1974385) (lf 1112497972765573188) (lf 1974385) (lf 1974385))) (node (node (lf 10330428896601853558792) (lf 86871082819614) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 1135012668542779456) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 1026919682630516788) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 1062924287440945160) (lf 2040055) (lf 2040055))) (node (node (lf 303139) (lf 1144021517937393688) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 1144039662764933220) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 8855337980866691924032) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889525313) (lf 15838576654) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1122313) (lf 3359031) (lf 108862657576996) (lf 1122313)) (node (lf 97318390243469) (lf 1026927928699289640) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 1080973871396290632) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664419893416) (lf 11006828580) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 14161240211) (lf 3506533) (lf 8707800060372300988486) (lf 14161240211)) (node (lf 1466515) (lf 1008905281906409524) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 8412724189696705167388) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1007733) (lf 8707493781512778776584) (lf 1007733) (lf 1007733))) (node (node (lf 32437673615379) (lf 109964250185800) (lf 32437673615379) (lf 32437673615379)) (node (lf 8254873627) (lf 1144024265844047944) (lf 8254873627) (lf 8254873627)) (node (lf 16711852233) (lf 1117002670294368328) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 7674539165976971395084) (lf 17114833147) (lf 17114833147))) (node (node (lf 95119098552483) (lf 954848892238331932) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 1144050657881211000) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 9371972920119112007752) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 1062957271447273486) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 108860241657870) (lf 286725)) (node (lf 95119098552453) (lf 1008913529384468508) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862583869) (lf 94568470151196) (lf 70922862583869) (lf 70922862583869)) (node (lf 7181475939) (lf 9298239994716249522262) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740205143286557491204) (lf 3522871) (lf 103365904662576) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 1116985075893731368) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712329) (lf 1117024658647875696) (lf 1712329) (lf 1712329)) (node (lf 1007723) (lf 12617932860) (lf 1007723) (lf 1007723))) (node (node (lf 29139004465171) (lf 3506535) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 1035935128759353396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 8855464061865049227292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811091) (lf 846751500762988552) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501156891) (lf 123154967126112) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 1026937272601968724) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950489) (lf 1135023665873649748) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 107761535320076) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 3391763) (lf 9933160468) (lf 1204363)) (node (lf 11342766243) (lf 107213927727134) (lf 11342766243) (lf 11342766243)) (node (lf 1597507) (lf 94569275457576) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 891787497708085256) (lf 15369789637) (lf 15369789637))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 129755526299716) (lf 7379454317793297612932)) (node (lf 11142112670088899641358) (lf 117659288035414) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794243) (lf 7895918118056491204636) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 15838576691) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (node (lf 466967) (lf 1026922978950807610) (lf 466967) (lf 466967)) (node (lf 1531287650685304852) (lf 7084387480700872769566) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9224480056518695862450) (lf 90169080578056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279055281468424204) (lf 711652313336627224) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11658630518499585720348) (lf 1080981571400237142) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1794203) (lf 1144050656337707128) (lf 1794203) (lf 1794203)) (node (lf 139104664527037) (lf 846753704350023692) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 891794098670321684) (lf 4630683653)) (node (lf 89462576903014139050622984) (lf 1035914785042776094) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670170696942895236) (lf 125355869470820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 2023438) (lf 15504007335) (lf 15504007335))) (node (node (lf 7527046280383705464964) (lf 3293515) (lf 8191237164420267802660) (lf 7527046280383705464964)) (node (lf 106114751783081) (lf 837765197531136046) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 1026915283510263836) (lf 1695823) (lf 1695823)) (node (lf 17114685671) (lf 891809487940640816) (lf 17114685671) (lf 17114685671))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 963877535526600768) (lf 2023591) (lf 2023591)) (node (lf 14295802005) (lf 8265006128515753967656) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 7305793433487435923464) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882882575) (lf 1008913529116033048) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 1135030264486920288) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135026967093543068) (lf 9150666023434607001652) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023841345) (lf 10334978062) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 846761400931418138) (lf 4764803079)) (node (lf 12416589993) (lf 864783496760524840) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 1008908580776837178) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112361) (lf 12013748250) (lf 16175112361) (lf 16175112361))) (node (node (lf 114361021636748) (lf 3473751) (lf 7305793462074738245692) (lf 114361021636748)) (node (lf 8855234388183685070992) (lf 1135002772938129454) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716473473078771784) (lf 8412580074508629049372) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1657395039200706608) (lf 999907975236206643) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10268893321) (lf 11543904395) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 963880284506996808) (lf 12416622745) (lf 12416622745)) (node (lf 16711868629) (lf 1008908582655885370) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623476) (lf 891789696731037708) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1017911383462019235) (lf 107213927710748) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 1144040758518464614) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 9371909865326282195008) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926084087873) (lf 936838887815544846) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 129750962896910) (lf 286739)) (node (lf 125906229502117) (lf 1035935127148740636) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 864776900026302492) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162520133) (lf 98415417606152) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205152083657170948) (lf 3506491) (lf 122057602613296) (lf 9740205152083657170948)) (node (lf 846773498580074636) (lf 1144006673658003496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 7379400274593406222360) (lf 876623) (lf 876623)) (node (lf 1925347) (lf 13154803780) (lf 1925347) (lf 1925347))) (node (node (lf 46732801155093) (lf 3244397) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 1116999922052169780) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 9298275991627431346204) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 74775380738056) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 126453502009446) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004372998078618) (lf 1080980471888609364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867253227672) (lf 1135024765385277526) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3408153) (lf 8191093040436098662420) (lf 1597587)) (node (lf 11745419427) (lf 837756401438113822) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 864783497096069160) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062947927477813256) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269899) (lf 3260741) (lf 129755660517446) (lf 1269899)) (node (lf 1450033) (lf 125357413204068) (lf 1450033) (lf 1450033)) (node (lf 1925259) (lf 774711505353768988) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 1466496) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 1080971125435793466) (lf 1515699) (lf 1515699)) (node (lf 1745107) (lf 9371810767442782191646) (lf 1745107) (lf 1745107)) (node (lf 8121131093) (lf 108860778528776) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361557) (lf 107213927677976) (lf 10537361557) (lf 10537361557)) (node (lf 11658900736126696718364) (lf 1135024766928781398) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846119067) (lf 9371846805035894243374) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 8707745985290935238668) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 107762474844186) (lf 11074084997)) (node (lf 10920724719606218145800) (lf 1116999920575774750) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 56630687948871) (lf 139649520631934) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175128805) (lf 114361222430734) (lf 16175128805) (lf 16175128805))) (node (node (lf 43433863667727) (lf 3244369) (lf 8707755005684329529380) (lf 43433863667727)) (node (lf 132503030849681) (lf 954870335063883822) (lf 132503030849681) (lf 132503030849681)) (node (lf 6375989319) (lf 1144008873822109724) (lf 6375989319) (lf 6375989319)) (node (lf 17114456239) (lf 882808885621522483) (lf 17114456239) (lf 17114456239))) (node (node (lf 14429642887) (lf 11543863363) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1026927930309902400) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672326) (lf 9150593959243499175976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547829) (lf 8707754990291166740488) (lf 16443547829) (lf 16443547829))) (node (node (lf 122056462254230) (lf 1080947482781679640) (lf 122056462254230) (lf 122056462254230)) (node (lf 139100905906333) (lf 1080989264223535204) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690034719) (lf 8486367067296275890234) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023743073) (lf 11006148622) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4765048839) (lf 3309873) (lf 882790197950447642) (lf 4765048839)) (node (lf 7181033507) (lf 954855489308098600) (lf 7181033507) (lf 7181033507)) (node (lf 13490512069) (lf 963875883037933632) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 792718200235491354) (lf 16712081577) (lf 16712081577))) (node (node (lf 1812111379) (lf 3318163) (lf 8191246189211708604484) (lf 1812111379)) (node (lf 434227) (lf 864790093830291508) (lf 434227) (lf 434227)) (node (lf 1513271053890756680) (lf 8265096193911231774748) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175177905) (lf 630578715562180616) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393353) (lf 98965711314996) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 1035937878545055816) (lf 16711688377) (lf 16711688377)) (node (lf 15101255833) (lf 1144016571477246010) (lf 15101255833) (lf 15101255833)) (node (lf 2040053) (lf 81373255860236) (lf 2040053) (lf 2040053))) (node (node (lf 29139809902597) (lf 878300893853155356) (lf 29139809902597) (lf 29139809902597)) (node (lf 8523341871) (lf 1135039056821846128) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161129118) (lf 9371972915721065496640) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227907) (lf 999895880608120846) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 90169885884436) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1116999920441557020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 1080949682140479516) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 9127780360) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 84122371432581) (lf 3244349) (lf 108864268189756) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 107214464712756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679555) (lf 7084360455804573614104) (lf 1679555) (lf 1679555)) (node (lf 68727060930661) (lf 13289021510) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702859460757) (lf 1144021519816441908) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 954857689606422558) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 7305577260705321746440) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 136349106659448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1135023667417153620) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 1117015864433901664) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 7674584201973245181964) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 872488965) (lf 3162395) (lf 7305757411287486660628) (lf 872488965)) (node (lf 15503515783) (lf 900806791725080606) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 95669055520814) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 12013633548) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 17985404941) (lf 3211591) (lf 13959692368) (lf 17985404941)) (node (lf 62126769446953) (lf 136350985707640) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 9150341751067296202780) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 882803944261713956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677910035) (lf 3539321) (lf 1677910035) (lf 1677910035)) (node (lf 2023609) (lf 1135014320964337722) (lf 2023609) (lf 2023609)) (node (lf 14295916693) (lf 954857690277511208) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 9127854088) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386137229) (lf 837753102903230488) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 1026943873429831776) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980385997) (lf 8265006135112823734324) (lf 16980385997) (lf 16980385997)) (node (lf 14093889002893308837950) (lf 8707754992490189996044) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13221601413) (lf 3408169) (lf 129752707727386) (lf 13221601413)) (node (lf 11879653543) (lf 1144021518340046878) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 1080959577745129518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081639) (lf 12013699092) (lf 16712081639) (lf 16712081639))) (node (node (lf 9961593105864873598982) (lf 3391829) (lf 7231970450385677025328) (lf 9961593105864873598982)) (node (lf 106114751766673) (lf 1026916381881040942) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 7822230220953321111580) (lf 14966989007) (lf 14966989007)) (node (lf 1144046262452601006) (lf 891816092325429308) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 10330428896601853558792) (lf 85771571781660) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 1080971125838446656) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 864790096044884020) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 936823497874341896) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459926) (lf 1134990678310223896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 1135032459752079460) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 52232909938719) (lf 9371846811632964010042) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889590881) (lf 13288128526) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 96768029491236) (lf 13355901063)) (node (lf 163834346553378) (lf 1008898684836642856) (lf 163834346553378) (lf 163834346553378)) (node (lf 1646791) (lf 1135012668878323776) (lf 1646791) (lf 1646791)) (node (lf 1117024664420122792) (lf 84670986248218) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10403094675) (lf 3375461) (lf 999906878006476868) (lf 10403094675)) (node (lf 1482931) (lf 954862086377865268) (lf 1482931) (lf 1482931)) (node (lf 123709085524113) (lf 8855401011470265925660) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175177937) (lf 7305541231908302716936) (lf 16175177937) (lf 16175177937))) (node (node (lf 32437673631771) (lf 105562781081664) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1117002671837872200) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 1026926279700283456) (lf 15101239497) (lf 15101239497)) (node (lf 8389615707) (lf 84671790792716) (lf 8389615707) (lf 8389615707))) (node (node (lf 10773348921001831055364) (lf 878307490923020316) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114341567) (lf 1135043454868357240) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 9371909869724328706120) (lf 70925010329681) (lf 70925010329681)) (node (lf 3318163) (lf 891820483057057806) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 108861583835156) (lf 1138823)) (node (lf 1368103) (lf 1144021518205829148) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 864777999537930270) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134568224772871192612) (lf 792708304630841352) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 110512261177481) (lf 3375425) (lf 12617515068) (lf 110512261177481)) (node (lf 26941189316623) (lf 109962706640968) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 8855446045267516456984) (lf 1695939) (lf 1695939)) (node (lf 1639378441600868452) (lf 13960110160) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 954865384912748602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1116987276192055326) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 84671522357256) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 139647641542782) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 1008923977362178134) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 1117024660526923888) (lf 8255135771) (lf 8255135771)) (node (lf 16980599021) (lf 7231970430594467725324) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409392645) (lf 3293467) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 26940786663433) (lf 963877533244899358) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 109962706681928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1612353544697692198) (lf 891789700019830796) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 95118293082253) (lf 3162443) (lf 7674638258362913259556) (lf 95118293082253)) (node (lf 97318524526761) (lf 139649520590974) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758931085) (lf 864785696924631068) (lf 13758931085) (lf 13758931085)) (node (lf 16175128783) (lf 98417297588260) (lf 16175128783) (lf 16175128783))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 900827140743299136) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 1116987276863143976) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 7305703361494888349704) (lf 16980582645) (lf 16980582645))) (node (node (lf 846763051944411276) (lf 900827138058944536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557138589) (lf 1080987068958376032) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135030266031145164) (lf 9371846808334429126708) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 1148555360443547838) (lf 936825696897597452) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3522857) (lf 738675009874329626) (lf 1105927)) (node (lf 11879653541) (lf 878297596123529256) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 1008905282241953844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999657) (lf 882803943187972116) (lf 16711999657) (lf 16711999657))) (node (node (lf 114910844559497) (lf 3539285) (lf 7674737344151785357360) (lf 114910844559497)) (node (lf 132504104607913) (lf 1080959577409585198) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827023) (lf 9150395794262824747036) (lf 1827023) (lf 1827023)) (node (lf 70926084186193) (lf 936856486645727300) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1261038683667218440) (lf 107212988088350) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639529) (lf 1135014321366990912) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 1116991675178090548) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 693631310173945868) (lf 2089207) (lf 2089207))) (node (node (lf 319523) (lf 711654512359882780) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 1080990367493259366) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162911) (lf 9371846814931498893376) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889394241) (lf 1048590) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 22541666164743) (lf 3408183) (lf 114360215797796) (lf 22541666164743)) (node (lf 130304007577765) (lf 1035920282600914984) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 1135017066924834888) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664285675688) (lf 11811577904) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 936857582734803014) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1008913530995081268) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 8855446047466539712540) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958563) (lf 630578723212591112) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 116557897359444) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 1144024269602144328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14295834777) (lf 1135017068803883080) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 693631317019148300) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517145063587) (lf 954870333855924252) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819226783) (lf 1144052853146370172) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 9371981927318366765128) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 107760730013710) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 999913472794427406) (lf 548869)) (node (lf 125905692598437) (lf 1026906486276390940) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567481) (lf 783712106733486108) (lf 70922862567481) (lf 70922862567481)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152082650513412) (lf 3359035) (lf 107763951239216) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 1116999921246863400) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 1144046256412147824) (lf 14027399305) (lf 14027399305)) (node (lf 1941739) (lf 12617441340) (lf 1941739) (lf 1941739))) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 1080962875944468532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 9150611967044938924060) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 882780298318823432) (lf 811059) (lf 811059))) (node (node (lf 10404369013426366930962) (lf 123158389719136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261234) (lf 1026937276360065108) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711753881) (lf 1144030865128407124) (lf 16711753881) (lf 16711753881)) (node (lf 16846250171) (lf 108861046964236) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3227925) (lf 6936714443421567451156) (lf 1335435)) (node (lf 11745435815) (lf 783713205909569566) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 783718703803252776) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 936847137911209992) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 13154385988) (lf 7379454317793767399558)) (node (lf 11879702695) (lf 123156846174304) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 8264852999531353325596) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 15839158380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 319511) (lf 1026927929907249210) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 7379535385880762466334) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 96766150443016) (lf 2007157) (lf 2007157))) (node (node (lf 1279055281468375052) (lf 756688309610414104) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11658900736126696767540) (lf 1117010364661170262) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 14967070931) (lf 1144052855360962684) (lf 14967070931) (lf 14967070931)) (node (lf 16980549821) (lf 7305793435686459179020) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 90170288537626) (lf 4630814725)) (node (lf 10920724719606218145828) (lf 1080950781316562974) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172895966150788) (lf 131952939237488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892551) (lf 98417296834574) (lf 1892551) (lf 1892551))) (node (node (lf 7527046286980976582794) (lf 3342667) (lf 8707745998485074772004) (lf 7527046286980976582794)) (node (lf 97318524493969) (lf 864786795295408174) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465223) (lf 1080958479038808092) (lf 5436465223) (lf 5436465223)) (node (lf 17114685615) (lf 891809491229130800) (lf 17114685615) (lf 17114685615))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 1008911878976176192) (lf 2023575) (lf 2023575)) (node (lf 16443416725) (lf 8265042157312772997160) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 7674728314962298044424) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777399830) (lf 1026904287253135384) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103915996946589) (lf 1144037459983581280) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135030265628426396) (lf 9372026952319524274228) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70927023808625) (lf 846761396367736846) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 7305793443383040573466) (lf 1543626759)) (node (lf 11879653513) (lf 878307491728326696) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 1026922979286351930) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 10335739930) (lf 16711983305) (lf 16711983305))) (node (node (lf 114361021636744) (lf 3490135) (lf 8707746011679214305340) (lf 114361021636744)) (node (lf 8855301943827497287824) (lf 1135014320159031342) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1513262256791076936) (lf 9150449837458353291292) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1657386792527724592) (lf 108860241657907) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 101715094446217) (lf 13087637648) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1008916277022687304) (lf 16711622837) (lf 16711622837)) (node (lf 14430150809) (lf 1080966176693944378) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 999876089398542348) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1351717) (lf 783712106397941788) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 1144040762276560998) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 8412724209487914467392) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 116061638510497148122693696) (lf 90168543707150) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 84672327663636) (lf 548899)) (node (lf 125906229436549) (lf 1080949681804935196) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705601592) (lf 954848892573876252) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930162520101) (lf 693629112828510216) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 84122371432583) (lf 3522875) (lf 129754184122416) (lf 84122371432583)) (node (lf 1062952877965025444) (lf 1144021519011135528) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 7822122132363240767512) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 13154312260) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1135006071473012788) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 9372062967922403770396) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 5682263782215928414216) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 126456924602470) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 1117009265149542484) (lf 1548349) (lf 1548349)) (node (lf 1117010369560772760) (lf 1144031964640034902) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889607277) (lf 9396289548) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1597603) (lf 3424537) (lf 8707601874500905631764) (lf 1597603)) (node (lf 15503515811) (lf 864777999202385950) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 900812294115098664) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 74775381041160) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3293509) (lf 13288603718) (lf 1155085)) (node (lf 35737416622121) (lf 126456924831846) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 7084306414808068325404) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 1048695) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 1116994971498381370) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 9371846796239801221150) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 114358336749576) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186381) (lf 783709907374686232) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 1144031962425442390) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980386011) (lf 7084387492795500675124) (lf 16980386011) (lf 16980386011)) (node (lf 70927023595583) (lf 882782501369053196) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 108861986488346) (lf 13221568645)) (node (lf 10920724719606218129416) (lf 1134993976845107230) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98531217821735768226848834) (lf 810743600102408238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999717) (lf 135803645329422) (lf 16711999717) (lf 16711999717))) (node (node (lf 1216014782356905990) (lf 3293521) (lf 8707800041680603316260) (lf 1216014782356905990)) (node (lf 106114751766697) (lf 963865987097739310) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302181903) (lf 8264925057125391384604) (lf 5302181903) (lf 5302181903)) (node (lf 1144046262452797646) (lf 882808893070671932) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 7895918115861830975622) (lf 125353654517827) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 1035933476740448320) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672278) (lf 1008901985586118702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 891787501600555016) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459926) (lf 1080971123154092056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 1080989267981631588) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701911) (lf 8855301948771138011194) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743041) (lf 11811553294) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 8191246166121964421146) (lf 10134560903)) (node (lf 163831125229602) (lf 954870334661230632) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512069) (lf 1008911879311720512) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 846761396367941658) (lf 16174882985) (lf 16174882985))) (node (node (lf 1812127763) (lf 3440993) (lf 8707755023276515573828) (lf 1812127763)) (node (lf 483379) (lf 878307492533633076) (lf 483379) (lf 483379)) (node (lf 114912858284177) (lf 9150539909450900865052) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974481) (lf 5682227753418909384712) (lf 1974481) (lf 1974481))) (node (node (lf 828746454143238280) (lf 107214464483380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 1080973871060746312) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 900825490133680192) (lf 16711868617) (lf 16711868617)) (node (lf 2039993) (lf 6936642381429482881036) (lf 2039993) (lf 2039993))) (node (node (lf 55528894308389) (lf 837755301926486044) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 1135039060579942512) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918370892693662) (lf 9372026958916594040896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3252619) (lf 882808885621522446) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 96766955749396) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1134992877333479452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 1116978479159509020) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328208785445) (lf 16577003528) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 92919001325701) (lf 3277117) (lf 114361826410556) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 107214867365946) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794253) (lf 7822284261949826400280) (lf 1794253) (lf 1794253)) (node (lf 1639371844329750628) (lf 13288529990) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 864793392365174842) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 963864888861179934) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 7674512142180183867400) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 136352529252472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 1144030862913814612) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255168603) (lf 1144037462198173792) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419772) (lf 8707601870102859120652) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 8191201126827155750932) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 954849991749959710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 98967590404148) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 9396215820) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 147336437276676) (lf 3227975) (lf 129757271130206) (lf 147336437276676)) (node (lf 1369129474381430824) (lf 136352529481848) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14027432077) (lf 783720903631814684) (lf 14027432077) (lf 14027432077)) (node (lf 16175161575) (lf 1112496871106445348) (lf 16175161575) (lf 16175161575))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 1144016569262653498) (lf 1564851) (lf 1564851)) (node (lf 1745093) (lf 963864889532268584) (lf 1745093) (lf 1745093)) (node (lf 7852564565) (lf 7305649318299359805448) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537312397) (lf 878304192119652376) (lf 10537312397) (lf 10537312397)) (node (lf 103916399599773) (lf 1035951068926492768) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980385949) (lf 9150449850652492824628) (lf 16980385949) (lf 16980385949)) (node (lf 17114816735) (lf 891789700623810572) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 10335813658) (lf 11074183301)) (node (lf 11342766217) (lf 94569275416616) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768159698950) (lf 1116988374764159022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128777) (lf 16577101844) (lf 16175128777) (lf 16175128777))) (node (node (lf 97316510998665) (lf 3424597) (lf 7305793455477668479024) (lf 97316510998665)) (node (lf 132504104607917) (lf 1026927929101942830) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712335) (lf 8264952078723155656732) (lf 1712335) (lf 1712335)) (node (lf 1144046262184165550) (lf 1062952878165819452) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 1261021641035644936) (lf 107212853870620) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 1116998270033264704) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 954862088592457780) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 8707863076682223829000) (lf 974951) (lf 974951))) (node (node (lf 1335331) (lf 1135014318682636312) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 1135032463510175844) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825364418591) (lf 9372026955618059157562) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 13959299086) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 103365099356196) (lf 13356032135)) (node (lf 1342130966965370914) (lf 1008913530189774888) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 1144019868133081152) (lf 13490512009) (lf 13490512009)) (node (lf 1080990369708572840) (lf 11006271524) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14161191059) (lf 3391845) (lf 1062957272789778500) (lf 14161191059)) (node (lf 1532083) (lf 954870335466537012) (lf 1532083) (lf 1532083)) (node (lf 132505178546321) (lf 9150548916650155622428) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177905) (lf 7674476113383164837896) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029859676187) (lf 107215269789760) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124059) (lf 1135017066589290568) (lf 4094124059) (lf 4094124059)) (node (lf 16711950549) (lf 1144019870012129344) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 7231817308207136849932) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348927598900822020) (lf 900805696709787676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819325103) (lf 1135043458626453624) (lf 12819325103) (lf 12819325103)) (node (lf 193522637217886) (lf 8412724213885960978504) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326211) (lf 936856480001851406) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 114359142055956) (lf 1204359)) (node (lf 3154452519) (lf 756691608145297438) (lf 3154452519) (lf 3154452519)) (node (lf 106115624304816) (lf 954849992085504030) (lf 106115624304816) (lf 106115624304816)) (node (lf 13134604253569890156580) (lf 846775145363636232) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 108864805060676) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 109964250415176) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794255) (lf 9150593950447406153752) (lf 1794255) (lf 1794255)) (node (lf 139104396091627) (lf 13959618640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 954870335869190202) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1135001674701570078) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056371) (lf 7674539163777948139528) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 139651064135806) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 1026938372113596502) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1135039059036438640) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 7305757406889440149516) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 8191237155624174780436) (lf 2483134469)) (node (lf 26940786647049) (lf 1008893187278503966) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 116559776448596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400238163494748198) (lf 936847138179645452) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112711552868493) (lf 3195211) (lf 7231970443788607258660) (lf 112711552868493)) (node (lf 106114751783085) (lf 139651064365182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1941709) (lf 900814493943660572) (lf 1941709) (lf 1941709)) (node (lf 16175128751) (lf 135800692932644) (lf 16175128751) (lf 16175128751))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 954868683447631936) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 1135001675372658728) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 7674638242969750470664) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 954870333587488792) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 1117015862219309152) (lf 139101174472885) (lf 139101174472885)) (node (lf 1008926177527169180) (lf 8265096207105371308084) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841401) (lf 9932275726) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 7231916395095520575514) (lf 1006706695)) (node (lf 101716168319113) (lf 810740301231980584) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 1080962876280012852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 1112496870032703508) (lf 15503794345) (lf 15503794345))) (node (node (lf 96766755176584) (lf 3359063) (lf 8191246178216592326704) (lf 96766755176584)) (node (lf 132503030800529) (lf 1080971124630487086) (lf 132503030800529) (lf 132503030800529)) (node (lf 1712209) (lf 7379562406379015110684) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 1062957276212330564) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1261038683667202056) (lf 92368641548328) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639513) (lf 1144019867797536832) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 864793394579767354) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 9395355660) (lf 2023655) (lf 2023655))) (node (node (lf 811043) (lf 756690508633669660) (lf 811043) (lf 811043)) (node (lf 4362592303) (lf 1117019164512288870) (lf 4362592303) (lf 4362592303)) (node (lf 123710025097375) (lf 8265096213702441074752) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926621089889) (lf 792723697592205326) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 122056797306916) (lf 40133852209159)) (node (lf 103915728511117) (lf 1035935127954047016) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646789) (lf 1144024266179592264) (lf 1646789) (lf 1646789)) (node (lf 1925227) (lf 12013928496) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3359079) (lf 1062958372301406278) (lf 1220629)) (node (lf 33538930286629) (lf 1026919680415924276) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855378520966094717072) (lf 9150593952646429409308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 666607512983814152) (lf 958547) (lf 958547))) (node (node (lf 50031738707987) (lf 116561319952468) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 963886881576763476) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711852185) (lf 1144024268058640456) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 90169349013516) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413499043) (lf 963856091493089308) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 1144052856904466556) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 9298239987019668127816) (lf 1843409) (lf 1843409)) (node (lf 3547567) (lf 936857579513495566) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7400a91889dff2b848c083f512d21b6c00e801506d6461c77f81650146108416a82c9238246fc55a51c18eba12b425187bd0e3e470c369518787ea1d742c38571177e04fc3ec87bd0ef62fd277fd1b723022e6c57083f50eba25a44ca8573027e1ef43bd89850fb226625cdc0ab01c12d9e5cd8bb708962d9a09fc4ab094602b40148027003a00542f4813f03952b868c083f5236e25a436d80ab1dfe160c1b585850af215b433d867d08422e9c5c782ad0d962b8410f918701c226528c3c7590eba02b403d918702ca072c525813d2382214c40088df223617243de871f238719241a451c1849a09241a781e7161646f63a6919a9dff007400a9189230246dc4b486db0bf23bfa8dcc0ab01c2254277fc0ab01c20fd405681d1132a1dbc2b58eff084210748d683c105c93bfe01280150aee1604094895112f225f44ac89550102042c77f4f0f913a102a77fc0ad1dfe3c640e18f0ea3232a643f28aa6a3031d748db896923020ffc8c891bb237a1dec3de91b9237f12ac25180ad003a005424580a502ca15cc0e585e8a37302ac07091b9015603844ba5191a30246dc4b49191237e1dbc2c2856b0bf246b61ff875d0f7a1c7c8d651bf87fe1d744b48b570fb62fd43bd91978bf21ef28c8c0ab01ca46428c0d1b712d21b6c8c082e7237e46464ca86db0946126c014801d002a16142bb856b232e16044ba844108b625e415a91911e7e3cf42318f3aa37f25d48dcc7e5130946064b486db0156007400a80e101ca122c052918705c646e48dd857f230146f68de87e50fb22d6a8decb470fb62f0a8ddcb570fca2efa8dcc9690db6126c01480150b0a15e433d867d16ae110430387db17ea1dec3a286a90f5609e431c51b792d21b6c8dac4a3093612148d351b3895a128c8d8c2c90da946be1088638a35b02b4012801d07fe0744153814f069146ae0858f10a3531d648bfc44b0c8125a6251849b12d245fc24286f9234f17fc27d517f92d245fc25684a30156007400a86f117d21b4c32d8ab1234e0b9c07080a5230e15fc2c29180a34f0b544c851a58ffa20ca0eac5e503a9445617b9114a34714dc22051a185ee1d743c28724a33f14242904a9d85b22a728cec2f50635466e17a831ea333461c8c0c4ab093602b405585bd0b7e06f41e683c505c525a68bf89692301465e251849b003a005424580a3014a460c2c284fa92d31bbc4b451958ace16fa8c9c979232302044a8518f8936170a8c6c4ab093617128c5c3bd0b85461e00e8015230b05a405251158f0a44524b4c9690caa4632783c48b014525a68c380ab003a00548c2918b0946126c014801d002a027c4b48995131a19843358443131211744bc918f089626042b2897d086e3c1c14d8f3aa31f3c2414d8f3ca30b128c24d8029003a00548c189950cc219ac2b9857f088611748c251878946126c0558029003a005403d80e3132a257c4b486610caa19ac2218989131a11744bc808112a215cc2bf898112fa112c21b8ff50536435a8bfc0ab22fe460437486bf0d861bbc8c3807b01c6257c8c7899512a219ac0408978a31f02ac03d80e3131a267425584a3093600a400e8015231e11744ca86610ae615fc2c284430bce25e44c4898112fa26142e7844b086e43b28c7c0ab00f6038c3358994a30f461c8c6d1831329462e0719189891602928c3c0ab003a0054330866b230e0294071895f131226343ab80ab01c6088488288ff1002214c8c4835b12a1462605580e30496079c1488964a30f0074251845d0936005401484430ae615fc8c19185814625e44c4898d130225f421b844b1e89460e05580e4a303128c24d80ab003a00545f4918123060294051858509f603928c1c0ab01be26428c0c0ab091612140718990a2ff1bc44c882c1156145f647f894710a545ee3e88b52a2f31a0434c5177928e237a8bac1e1046d20a64898828a2e716940c8431985ea0c628b8c2f70f020e2a211c2f70709107e211832f083d45be6b987cb1b2d45b61fa87bca2d702ac02880c2a2d3156c22d516781560a2426180530189243648688ab924e22aa2a9c7590aa545962608051036e030a888c05522211176217845ca2c702ac02a84bd018945865fc8bbf0fa22d5a8afc27b0189219e48d8866827f050409f85e9095600c28aec03f01660ae4407893910d5456e1b79116a23f02ac88f5159926e217a3f7c0b310221fbc455843aa2af0d8420e5155884e185421d4865884e1854023843a8feb1fd44325153808e109c21d81f722a322bc427c8ed109d453e2d3872490c324e4430514d81a2448e8918860a29716ac257484d807e2134059514989ae451e37784fea28b011c11f84652287019404351418042006489fc267014544f61b58420916724dc459513b8d021a5a89cc94710f544de03580d0a26b098c0515133896a1bac898c4d709fd44be200877b223144b6068912b891a09c2894c80d224f24dc40c4835926e20d2892c837224724e440d5121921e23b440a511f896e0312426c1f50a0b2044493884c8a07140c2498504a23b1ccc3cc48f191e623c288dc5090a9d44663ae85e10f79445e3af822b069144561fd838ca2270fec3c28388a22312f4221510f8ac2050c2c9510d8c06186a885c2d1221302f414b510784ca09541a44e038eae1d6470151058c0618f2881c1fb040a00c23b2c7530ec9) (ReplayFast.packedGroup 6 0x17fc2fc920d22da1c748c986c30d7607543948707134e26944d789cb136a0d7410f83e505de1da4494880110f623fc1958641026604f4224856113811c1e3a98707143e289c5228a2d149e087c1f282ef10022b6447f81332402190422485608e0f1d4c09b8a5b14c62b145948a4f043e0fac4008ad911fe1c1c31e4a5b826e0d7c3a982ef07ce2b6452d8a7d0446481256cc35f0ea6293c400887b0656088410f8ad8949f0d7c481c753240507563a98a8913aa075490d8b33149e2f841ae82ef07ce0cac43d888110021fec494890323e1464e4b480ab243e483c03d9192a41f2fb44cc8969150207b4055801d002a483c070821f056202948f185750e5a484290fc0ab0fa6264407282d5156148564b49215243b48743eb87d316a548765f687e116b548564b4921524252a165428158a437088435d8be0a3c70d743a991e2a42b25a490a921993321f5c4ba52179236216290ac1ed015613e416c80e4a4272a643eb8ab895032a243e98a80a4232e4c3e98b8aa41f02ac9078add09f2473a907c2c908420cc4155520d815a17840e6520b815a482617b87850719481e58787d3160d4816195887b1002480e4948768a40304e409b8a3a95bb2b743e98ae4a3ff02ac16b82930156009c00a82d70d4a47f610b828c83ab04e409b8bab03aa293a8fdcb5f0fc62f1a8fcc8a1125b24bc4964bc3a3f22f1c3df8bc2a3f31f543e48bfca3e31da437e863ca3d30b844cc51bf97761f1c5e341ed92d212ac24d8025002a07b42df91f1037204b424d84ab0b7a1d248df91eb23e62a9c5a38bc70fc21dec8f48bbaa37f107c1b0841d07ea46fc8fbc7df0f922fc48fac2d7157947c64b481ed093612ac2de85bf015a02ac8f881bca3e702ac01380150fc62a4c54c87490e8a1e8c10b8294a3e30f141e691e0a3df4694499432185ea0c820f6c9690a7614dc29c81eca3d71f243e58b46a38b02b417b91c4a3cb1dec3d551e3849a1da48ecc859123624c251fc0ab17e228fc55e4a93a3d6476251fc6a7052507b6255849b015a02ac0f681bd0b8628fc8f287df23d6107c54991ed23c6283c16b89e2a3db26ac16b89cc95272a4c16b8b06a3cb02b405581bd15f6270c8f18a02947f02b48b880ab037a0bd418e832f06660d840e591eb14062c845a38a3f072647928f5c7df0f921f8c5af8a9916a61dec8f4c6a70f55479e35187aaa3cb05d482551e3821202b40558f6d201e067c80c41ed8a3a475c2dc87a903da29d43f18a650786295a0f6c38f0ea60d748f181ed15f6270c50182ed0e5e042458bc307129b21c43fc892b0ed107b61ae878d004e00543ef87c90fc62c5c1e189e31356253454982110212405480d902303da07bc3408699121a10f258bc38f015a2bb454c8b5f137227cc176872f0772042458b8307201e21c40ba87f9145e20b420081cb026605628f1c3bf0792478654c87e3154d477e8cd86270429475e255849b0b86476c1e091d6a3bb1da418291ab1255476e8ec8bc30fae2d1a8ecc7d50fc62d6a8ebcaa70faa2ae28eac4010395074629d812e839b073419f81d0827f1d7409f51d38a121ff446d852483ab10040ea51d1977e12ac25180ad06c210741fa83f317f217b452585d321320ddc82951cf85c203928e6c3f50841472e2ff85bea39312ac24d80ad015606f407083cb238f17fc2de482f925e20ba8e2c3ef07090756056814b03a9470e1b0874f05ea0efc29d831ca38323948dbc91b120546b68d68158a36b24fc416491d9002247438551b3a2ee20aa8d6c82d235724fc43851998f0a1ef28c4c80110f60caa8c3c8a110af24bc42b5181928e23fa5cdc15915c30cac89c882a950b20bc49788a0931b02ac2fe80e092d325a44c68a8515c246045cd895e9233246c48c51818eb616142b98a750fca1f645328a89027f0fd43bd813f0f792e6e36d91b501564602570c0ab151a1f3453a8585230e257c2ff80e0931b25a436d91b7131a2b845fc87cf16ae265405591b301c92b860558ae11dfe2e6c8cc87cf23122d1a8ccc0ab178e46262c29181a30e038277fc7e50f9a2d7a5cdc9750f9e2672570cae10b0a161c2bf8b9b133a1f344c24b9b8db6460c5cd82c923312b86055918701c225444ce87cd0f8226144cc85770b0225e404085b712fa2544012801512aa04a48d5498da36e25a4255849b015646041fa8ae11dfe461c4c6918901c626544c2876f0af61f6420d8999078a16fa8c4c98d1dfe2b848c091b712d246244ca82d5156946268c383f50db612b425580ab0052009c012876f0eda196c333857b0ade182428d91c10fb2107407091890eba12ac25180ad235a17a40e5833b0f6e1c928e0c6db095a128c4c282c90da546e61ad824d02ba2fd642c891b1061263677f918715c246048db896917ea26348dc91bf930a0b5455351b98156038c4c2498da30e02ac3ec898d0ef6464e0708998931b1f643b7918707ea1d7436d84ad094602ac3de91bf0da6263427189790592038a4c6c4ad09461b6c369801d005245a48c991c105920a9c1a4855d237225e40408f49131a112c4c051c18156106c0718999078625928c9c3391c4e0aac1649192a37f0fd43b791870d961f6436d80ab08421074070918985ca0f0c4cc4bf5a30e1d7436d8bbf0b2227442c9867b0cfa2dcc3ec874b0a2a181c271808117ea389c3bd8724a30f)) (q (ReplayFast.packedGroup 6 0x26044a6838f162d253617687530b6e26844a6830893431d4c0f381ef13e602ac5d58aa5173e1f4c14a86a517452606176875301561da449587f910e20c1c184838f03ce07bc5508b850b6e0a54352921090f31d4c4a647ff8ffe21e24afc35d06a6297a18fc2ed060d07b64b481330af207b44fd872d0ada27fc284831f13be0d743a989dc8a9b1fe450b41ed863e04cc2b685830af225a40f6895f141605a42a685ff015603844c08015093600a4220897d12f2263609e8753015a1cb4284852511a6200446f8551135626d4826846320a1153609989690af2160c2b68a0b02d226842fe898d143e25642f08a2d0a9a2d0c3e58bae945b2e5c3e58b3e943f287c53285e10f962a322a6c5c912b217842a68b7b0f962cea2a6c35d0a121cb43a98769125224ac40087f911be23542a68527144f11942318f2e93431d4c05681cd143e28dc5198a3b145e26841ae872d0f961da452989290eba1dec40087bd11fe0ffc35d8a27148a087c8bf4a0b8ea602b42fc81cd134e287c51b8a3b06ba1cb44f9495f863e04cc2b6857912d21d4c0568a0b0bf207344af835d134e28dc3968769125624fc51d8509142f2354292495f8bfe257c8c182d514ad282e099836b03da15e400a849b0052160c220856d0946007422d84ab015a00940b4812f077e471420e83f507e617c45058a6914e2298c5468a1f02ea175c835906f08ca3c82505c025002a04cc2bc812f05ea0dac3a483bf0636079c20e83f1083e0ab40b4831f0ada25a405585ff01c225f41ae87530e5a1da449589310ff21fec46a88590a4a091c284821f159d27de05582e101bd27ce28489dd8ed22756292892b133324fc46a431f826615e4255849b1332277c18f85c4933304cc2b685830af225a43a9835d03da0c7c4fd89f713fe1cb43b489291002237c28487531332112c505875f13aa277409e911b0b92175c50d877b22da1aec4f987e1141d275605681cd028217840e58a1b07e61f2c4f949b5827a070c88d49ab9fae118c7e94999815a15442a6813d0b9207344ee48339f0e3e142318f88863f15e400a849b0052160c220856d0946007422d80ad015617fc2fc81cd063e066c7af8f871f0a3e2c7c481c310650c7e05680ab063e3dd2419c46314650c7e2c1856d09460074014845b0af2005424d84410bfe0c7c05681a120964134828904f1e3a1ea423180a320aa460c36e8a9d16dd0c7e05680ab00f60384419904d063e413a419c0ab00f603840cd8f871f0a0c7e232897883db04cc2bc918c826725a4055801d002a07b4099831f13560d7c4da88330f8e1f2c3df8bed16b62a244ea8a17145a15d42b180a516ee2eac04081391e220424587815d06c21d3c418919b0ff6079c42c824f055a266427c80e4945b46344eac0ad015606f41e08ab8906726ac1af8753151a2ff43eb872916be27542ba856316f62ebc04081390ed224cc3fe883302b9275605680ab231a06f41e08abc939702b405583bd037926d64b48133063e26ac0f68025002a03fc4da8a8d17fa1f5c3e9872916be2fc44e589d502520ef48fa841e93ab0d7c3a985750ac62dec5d7808102721da48f7815a9397009400a89ca936b25a4099831f135607b401280150f8e1f2c3df8bed16b626d44e5c1270b6604b24dac025002a26d409483bd23d2107a4daca8901fe0d7c3a985750ac62ddc5d580810272056c415883310021ff446f89330ed21bfc395855117aa112c3268be0935727543df89d8863f04cc4b4831f136a27643e389cb078626aa4e5d1ed083d26d618f89cb138226d403d81ed0b6e04cc4b480ad015628b42ff85f901c207344b68109134e2562516c07b0156286c3e38a0f12aa13e407049cb83da16dc0128015024e0c7c0f68025002a16dc8e18128936b25a41af831f03da009400a89b50b6e272c07f81270252056c1df83610ac610741f99200939707b418f896906be26d44e089cb02b602b400e80151e2217e405281cd0ad248024e5c1ed12d226d42db80ad139627be2fc81cc93970d7c4e589eb021a16c44fd49cb821228a409b815c936b25a41af875310661ff449989b50e5a1da24dac31f026607b44b489b5172e1f1c5c585b70156009400e8015025227ec4e08af5021217fc78891cf013d270617a83bf06c21d2418e49b58b6207b24d7cb7b0f8e2dba18fc13303da25a40568025002a17e42db85b1039a04a418f87cb13b2286c5cb89a514a50c7e0128015025202b40e689f3167e26e44d28a2e826707b44b48025002a1d74099877b063e17e42db85b1241a45b409489a1135e27cc59f89a5137126be012801502521f844e68a0f1716269608589a6934328bc3f08a4690f70b64148431f90f61c9c395872d0e5e1dec3ae8025002a17e42db85b10f7a04a45c28af5065e0cdc18f820d154121ee383920d0ef61d740568025002a17e42db85b10f7a04a41ed83fb07fe21ec4e089b9134a26bc4da89a1055e05d43789048938327045178a27146e2774157810b0de2405a4e0c137134e27bc17789cb1382042c59f49ef93de042c58e49cb826e02b417789c1072605d4085810920962bd41e48aa093830d743a989e7043e48124d3c0ad1f7e40840e1900e90f7009400a8129015a269c5318a1f13be29b40ba810b201d1c1e3bd875d0bf245b20eac947125104ce3ae81ed12d21d4c90a83f52416) (ReplayFast.packedGroup 6 0x197425686d307fe089c15582bd058e46444c8413f83da04cc09f8669132a2fa44d08968932b04cc09f866903da26844b48994934312b425183f513fe267611382c5055504fe09f83c303da2ac409f83c3133a26824f9c48509f5268655a87df154d2676099813f03da126c1e183bf078a128c33884fb133a0054013821902660da4255849b0156007421080e5067a09ac050857f0b7d2676251865d095a0b14369499597f21f345df47fb85da1cbc3fd49818ab617a246fc52d0e4907b609f87a703d91fee3a9835323b907b6099866d03da0da41b188df130107b6099866d03da0d043ae898105ba10820f6c1330cda04fc3fd81ed13012536135833d084107b61e282dd0cca00a432c84ad004e18242108337129a12ac24d81ec929b1e8439248ff85561b623fdc7fb0de2473446fc133005212b401386650cb21824336813f01561bc437486ef11be16e429691a1079e0a4413180e31329237e255849b0b7e460c1e6898512ea1f8c55a47fb805212b401381330cca1964304866d027e12ac24d82f5077e0f2c4c0877b0e4a07b629685be827f04cc3fd866d0ff604cc09f82f506c61d2418e81ed0a7626723fdc133027e0bd41b187490636082410180ad22e212b424d86af0f561dec4b487fb1386474459747fb8946126c33884fb0ff504fe09984ad0956128c24d8029004e009409f88ff06e21cf4338866d0cd213ec46f89a1177625344f98ab09343128c24d84fb134227cc4a68b470f9e2f1a46fc73d0eb61974336877b0f56237c28d855514171ef4501c3ff0da527ce05582cf051a106c1fa87fa9343126c25686af0f562a9c3bd87cd157923fe09989a113860da450189f3177e1f3447f8bf893e704cc4d089c306d227ca501c1331342270c1b48be913e725a41fa841b059e27ca4e1c9c317762fa43f18b52938746ec4e187df168d27ce4d089f293ff194c36949f3956a2a9c3ef8ab093871f843f18bba934304cc4d089b513860b4c8f08ab493bb1d148f349c3827e12ac24d85bf134204cc4da813f138602ac06f8995932a26143f18974938702b40558025002a06f40b4812c936b0da41fa82dd08352686099898105ba107a4cec66f0b2526064c09160827f16e409f4969a37e1f7c3e48bf0900325345a38801178d253677f917b17e11fee055826304ba038c4c2899d0f9a264209fc747015a45c409984ad0946126c0148027027e1fec3bd87ab0a5a237c4a686a7156925365f491bb06d223fe1fa841b05b6265246fc75d0cda197433486090d5e1c9419b83390da60af415547fb826612ac2518025002a1fec8b0857b0afe159409385e70cda197447f88df168e20063e78bba8ff704cc25584a3005200743fd88010af615fc2b2845b0bce19b432e88ff11be2c8457d8a0313862d9c1cb8109206923fe251801d0052116c59b8b1314362ebc5bd89d917ca0e5c084844b2069237e3e689cd17462c1c5078b2b0212173c1cb903690030da425584a3015a2efc5978b0b14262fe41cb87cd17d20b7420d83f3149617b42e9817520c51fee0998025002a049c2bf8bbf17f2107c3e682dd17d104fe09987470ff602ac09f877b0f3a20045e387c717760b741498aa6900302ac3ef87c917e20b741498abc827f1d1c3fd81330f56200409f87df0f922fc416e8a3e827f2f1c3e3813e900304cc1b484ad0946126c1fa841b058a1bb416786d30ca61aba3fdc9810ef61eac5498b470fc204fe5dd86a7154d04ce4b4894d0ff604fc09991f283db12ac24d82f50e920d9447f831c826725344b481ed027e26043bd875d0ff61f8c53287df16a604cc255849b004e00544008aed05ea1d241b283cb079216fc296853b23be1c92400c38f06ba1d4c05582ed0e5e1da454c892b0d4e1fe4438830503ce0a4416c8974827f25a43fd894d03da04cc09f87c910020f0c55e48598ea61cb488d876903ab075446f413f86d60fd409f83c5083904fe255849b027d20061b5841f083a0fd48fb47fb929a07b409989690ff621645e387c7177620040f68133129a1fec255849b1382470c08f85be900320048ff8aa690b30dac1fa841d10030f0c55347fb92d207b453a835d129a04cc3a980ab13022d1c3ae877b0fc22eec4d089b510021da449887fb10b2091c0f38aa70d4e0a4416c898491ff047c09185be90030d743a986fd0e4e1cac396872f17662e0457d85670afa0bd41b281231356079c29682470e4a214c3038801176e2d9c47f863e9397091c195913910a526d615786c315a126ae3a4919a9343088435d8bb6930347ac8fd495f9626043c5cb413fa32a04fa4a6c96903da476c5e183f502660dac8eb841c83db04cc4b4801d002a15e42c181ed129a17fc2db895f139648744c089a100f6028c8c182cd055a26ac8f1821f158e1f5c57249ab8e521cb45c949a1a39248624afc95f0156038405681bd24320f044b2498195121f5c532495f803a005403d80a323060ab44af872f13022a0490e82c923c6087c56e498185c20b64909496d87f6482a4afcb0f240e1f5c1708aec929b02b42fc81cd0ada160c2bc80ff023e05a44a6872d0e5e2bd24a6c95f0ea6253453689f314e125364af8753015625345148af515e22be409e85090ed224a449588010ff2237c46a911b0aa2149c2eb846508962c4c58186cb1582087c8f182ad01be25b24a6c75305da))) (q (q (ReplayFast.packedGroup 6 0x2dca5c7c0410c2a1fba407c80f01652e060378b809717168c3d54b8180e20d225bdc4e911962dde49c880f01692dce538808513970d6c4e54b6fa2fa091a5b3c90d0d2d202e44d880a96bf15240a8858a921f119c27440a991da243c34e40a7814e004c0544b5b8e8a1eaa5abc42d097214dc02d844096a70194538421b84c20d22109c21b0032084a5a7c5a10e492d1e00681869687122c050426984d20d2259fcf89033e4142442c32b114a221241bc939106d2cee015812c966f164c33e915b0ce52cce39e87aa965f10b425c8483009e468a595c805165324e44074b21886212ba58ec42d00b6110a58bc2f722252b665a48b610f922d623c1c7830f79217e56c885e87130bdc1fc8388962702f44bb4b0f85ee0e22585c72515a210cc2574b078f2a3f72581c409075121ce2fc887295f72cf4257491f923e1c2a57cc05103522bd607a812e95e3008410a4aed881242d2423c8f3108d242e48589391195023628e85c481170234000808a95cb12142c94827924e209a56ec0ed030d2b6649b88a691df23bc471c92f11c50e1e17b838695a31a3c3468724959f0a4c61d48d5a36a2352563c9090d312b1601684ae958305440944abd8f7617b255ac781070d2ac62198724954f0a6c15d48939272224a552c36b08312a861c881f0953b0da420d4913a2b2242244bc913112d205e44d8816953314dc2df4a93885a12f402a863308852a3605680f522e52a2601a80b2950321b446745f18ec21d742f84a7d8ec21d742f34a758932124c32386f10da529c601a80869077244c41d4a6da24202d2534c4950936299617d82f90061298e323846f08b921b6476886c900301044004a5f804a005c26180c894b709a40b380a494af016425c85450881294e1109104949f23b448745ef897a03222f5c5ef093e17aa360c6c10d7212ba525c75d07f646623dec75d0f7912061dc83858f021eaa18dc2f707660c7418d838500ae07fc07a8030888b013c2408444948f1dcc3aa87c10f61291617a811f06ca0c72505c0ad05ee282a51fc1db1099206640c8937100528ee255849b0a76171251bc649046d28ce37486aa918f231c2484a2f9152232a516c041145302cc2738a1b902e226c4684a0b87f20e124ecc36d07ea106a4e8c0b31022021c403c927100d273615582330d9d26e640d89af9272242a3b5c0ad0ed526ae3368590934f0fd41b6842086fb0bbc0ba837c934b0bbc1be497581ca25d24cec333065e072a4a2c947128926362cc81c3030525f619f842092d31fe4059495f903622a649c88a892b31bbc27d4951901a02c2443c183106a2032400c801016121ce29d85be900310e43fcc817113622c23b5c3fd05560d0c0e54707925e21ca279c10d063d0c1e4a3888685bf1d4c3b5413f8ff20c1c09f82df09e613e44bc42df827e17e40558133060e0b7c05681cd12b204fc2db80ab02660c1c16f87f90e0e009400a895512fa25e42c18129134a25423fcc707060e04fc099849b015a02ac014801508c211042ff85f9039a0b7c40087f912b1200609f8133060e17fc38380ab05be200421b897c85bf0b7c07248018cca20044c447f98ff2428a438c3b522e1200616f84f923051fe60568fd303864132383c5b1027d0c1e09f85b1060e04cc09f849b015a00a40128015171617fc2fc85b7039a283c523870701fe04a42c285830ada2fa42208b6f131a2e8a383c0ad039a291c5c584a3093602ac014801d002a269c085810f139a2c1c1b785830ada26ac220845b16de08244198bcd033610dc8264307827e16c4183450787e22672183c507027e1c1c09984ad09460c1c32986ce860f04cc2838369027e16dc24d8029004a005422388010f8e286c5cb8bd9060e160c4d784370ff204bc17a8749077e0c6c12e841e8ff327044af901a860f2e5c3968a1b0ea602b40128015025227644e0835f02162c4c3b482ed12561fe44388307071e0e5c8b88b36900312b425188010d9e00a424d8015088e16dc05680250cba197c5c78bd114262dcc21b8969025227442fc810b207e40440e18fc092d32fe40df84ab094615b45d385f10bae428a400c0ad12d219744004969895a128c367480193de292a283c801027e04cc25684a30a0e28bc8978b5f0f8e07b45ab4507900204fc09984ad0956128c24d8029004e009400e8015037e141c5ab86710cba15dc2b586691676116c2208b4f167e2d0c4b48b4b08962d7c2f884370bae43b2283c801027e04cc3e38b5f0b6217e428349958c461c92283cb3f0a0e2d0c2848029004a12ac28d872d0ea6282c4ca86530cbe1d245a58b3b15da10dc1a98769145224aa283c72d0ef61d743a985690ada176c59d89b90f7a282c1af833f0c8e194c3b48561169624ac283843714531fe446a8520938704f42848550900304fc09987e11002270c3298a289387270c32f8a298bf2282e3bd875d095a128c50549c3895a12ac0148027004a25a432e8b730936005401484431385287e3ae85db0f7a0cfc2b04a1790ee1ff63fe88db0a41270e2d889c293ff46b418f49c397a21dec3ae80ad171e10dc2fc87bd0802292c4d0cfd3209a070c85149958ef61d743de83370c861c924b4c77b0eba1824339873d0aee15ac28d8725066e465a400c7cf0fc204cc25684a317f207b632e86ce827f07b409f8801094604cc0f6813f1386) (ReplayFast.packedGroup 6 0x49268c488530499491e568914aa48b1b5432686d8a48705ac0b18348a48302b42d28bb3885e2eca8c2c04b23092fe60d68bf8a47f01dc1a4523d897214dc220801314c548ee07a9239809648de29d8169025148d605684bf0d0e1ba426e914b086647ca919c5550a35475e8eb80cea46312fc3d185470b8948be343914b815a452a916c5c5032a48ae1fc88d6a45347fc39246358c6a418a913c05f01091fe63fc80b0a44b01040594a6389b6298a896c29b03b644b2911c7f50fe54886323867697671a1c5d9521f8082252a90ec5490a3a163a443c1c3110d477e25d91de975f2ebc5f4521b8dee18b413e867504261d0c18e521989a2070c06941fd83fa00c290ac1270e9e04a2909c3f10835484605987f98ff210ea907c68b0d131a24392520d824e04a43a7919ca4171d34190520781da066c4c6520588a60a6431d86d29297252c05951f78dd21a1c8fb52038c1610ea900c239010d2c7625d8b1c9f831a1c26d86e91f812e8e2688ba2a3ff03dc28d4b1d8c6a2c728f3c23f23ce2d4a8fdc537087d2e4e5c9831c82631524228412b8262005c0954a7195122cac53851f78c5a18248f951f580ca00d440688111166201c455845316a610ec21c8603044218f439b890111d6186a8f9c4bf0d5647c63d18b218f3a2d3c5908724a3df12fc3148623169e170c2df879d11bd47b61fb88d6a3d71a1c13e91a2a3d345148f3cb2b1511478640d8b2915112e8e0e180ce9297252c406405b80b62e8a4e1c815101a1fd489389c2a3bf18ac5f24b77928e2ddc40d51dd8fd225428bdc62b22f5476e2378442a3af44a405b49958c5226528e8c4751241472634386e9097e1aba895d12b1c05470e24984a10d5d46fe8db887ca3772d3c25751b5897618ac29e4ba3897618d45d151ad8d0e468e37686aea333109c03284650fee22c421c453d8d0e1ba4357452f8a5e14f439251979162205c05851958c5a08528c9c6f70c5a1aba8c8c051025d460e029827b018122f630a80ed084e1a040ed8491118e22f441d88511156060c0fb810f08791e263c48388a2ff449c067517d8c8e19ca8bdc05509822e8a050c01f014145ce0ed8270a2db191c22c514b89ba452a8b4c0730061459614d9165103603428b2c8610d020a6c441800f04e1458634081db0fee231a8afc68111052ede5db843aa29b0a6c8a68b8e9227076c30a827112261a5a8adc4bd00aa030a304c1e30c1144e62458592a26f23dc48051218eda2b4288dc54908ad444e32486d2838b0714442511188fe10fa887c63b08ad44161ba8274a0df03d40c8506b806a02c2831c4b900b21514223503f8d0221fa81bc4db1f83191c3694f2180be033a77fc4db08b5182631386430c11380e02f80d097fb175443f4bf981ea04a25f8ca3706912fb6059800101a12e3e340829b04e52af613180a48f0b1e141fd8386956b070c4c68009019d298e323845c94b7017c406912701a1294e340829b1387034400582709297449c4a3c29b17d124fe02f893d853603423f7c0410fdd24e63b0910e910f00f4443490f898e243a49bc427171d24be0258a5a924f137455e49258eb2270a491c75714a5248626c9168923f02ac8af491b8eae441231fc7570c7d19063ab86408c7b1d5c31e4439884e10e221ec427087910ee213843a8a9f1d642a748f38eb2446a3b3c7530ecd1da63a987688aa31d642a847b38eaa1eca3dac7550f691ec63aa87b088af10a422b444f8852113a22ac42908a9114e214845286170bb4185430585da0c12184c2ed06111146214845091af0bdc55a48a589b6298a447c8a5111d2176452885c917f24bc45f4825925e209244dc92f11ad1fde44d87f690a3226c428482191362082441c93911051fae49c87ea909724e442548e791e6239a46dc8f311b522ee47988ba908323cc42048f9923623e247bc93f123d1fc649f87f091db24fc49e48eb927e23da444c93f111120fe49f883e81e3251c0784843928e210a462c8ed1295226647688988fdb249c3f648b7924e22da43fc93710fd1fa649b87e8918724dc475470b924a1c2a460c9230e1522fe490870a8923230c24848bd91821242441c8bf09212206462849090ff22f4248432b91060caa43ec8810655209643f832a904721f419540f1904603c23f8c82501e100463f880108fd71fac00847f78fee00423f9c7f300211fb63f680108fd31fa40084be9899e44da5f2c04f0885111621684448bdf02ac2f74a4787da291a5f0c75d22d92f1e0569172832702b40c9418f815a063a0cac0ad0329065e056819688bf10bc22f4459885e11621c6c2f707190e2e17b838a832302b40c8451b8862146a063c0ab018d032605580c8818302ac0604441885a110207ec2fb01f90c7617a831c88b710bc22d46098866182221fc42d087d111e2168446888710b422141e585f20792062c0ab0189030e05580c28ac31d842b04543885a150a52bc42d14ad2f0e0559164977f1d4c7014bbb885a4442443c19b01da221c05b4bb7915220125cbc427172e10e231bc25d0429150e02d84b90a8618dc2234bb389b612ba5a7c5a3169d2ebe407881a953312e454c498189b226025d5c493093e16fa5d3c6250c5e1c925d1c42d0a6e111a407c939101d2e5e08580849727015c10a4b7380d610a4402881b116a021404380cf01a2114409c83eb043e)) (q (ReplayFast.packedGroup 6 0x4c3e02f8086a61b01d422e530b80ae049a3f7c4270fdd4c2637092ae92bf257c5f45307a24a2632982cb8101494c0e40680b2a6031b8427552ff837e17a297ec811165222ac465843909ce14742f985c08b8f01ac22945c18b82125c2e3418b8f02062a934c04924d14bee0dd827f018d4be60358450a5ef286c27552f58d0209d2979c06508a14bc65178438a5df010405852ed8026007c2d281b1032a2f1c06485c307f20ee446b477f86aa1dfa934c4c324d14bae110824a8d6b198410a46ad8d5a126435a52e98102478a973c77b230f176c5f0482b82720d440ac882b105a45dc8d5854f0dfe0c7a2d5c5ab032508b60188a65045a0d223bfc24d230e10423bec77d0efe12ba1f6c3ed0f614b9623184e6a5c710b425c84aea5c3109c23487eea5bf1cbc3b452dd8ef22692587c3ef161d4b6e1de841ca5af1dcc3d8440f8e660d5c1cf84f287130f84207418b83160e228fcc7d706b21d9c8fc840ea5ab123446684e8a5831b8448752af899613a441080d0a5331a1c358526b8ef61ef2927c6f5096a13ea90dc1c30b324a640674e5b90222ca445591551cb610ea8f7c59f09ba12ba8ccc03f01653d8624686969d134acc48740f1a12e4b040788f2891df09ec06446838a361a0a078c0f1255e23bc84a4ac790fe2b1a48fc053123d07760ee822304e123be842803b084e11844778f6100a206dc064828304f6426c8aa907691df019423088a7116222ac459880b119a114404284e7121e152409c81510be61b6c477921b0cce16348cc909b1d123a148f751998b72426c34382830d6123be34086dd10fe143c2e585f711de153a7b0c0650076109c21d84391ec2232c46488cd1166201c2298451010a021c3ab86030442493c8cc9018a49f0d6c09c84390a1210ec39b84270d024554441824710a621548bb899911e614942cb810311ee0bc43f54f61807610ec3058f612437426c141853ca3331cdc042808706b6040c7d0c7eb1f23076c7b7c1df03ba14427b0c4e70be600ec21c851d0876182c03284270d02455472d88830b2a16fc0d8901920ee412c029827b04ba03b4344c6890429396e0328805116a0214043845306b6493a72cc6870d552e5e89b89229063160c2df4709a42e21d2380d26b20dd144612392d70c3503c684292af212a11842888f8301fe00ec40780650076109c40288b5010a021c229845102720d6c0ac8757105a03c44cc82f10e020bcc38485252331144601d842708c22e5c72d8f6f1cb2203c078437989521aba078c065100a22d4042808708a6114409c835b02b208844158831242e091c0ed80b3101a0de43f4851101e12e5e032803b084e4b547b088cb119223345cb88a91166201c7d1843b0872114c04280870dee182c31d8103047219d43f5876f03b6486c7c84f61a5aa3d847d08f82a5b316942df4fa196524ab27b0c90f09ce019401d8805103622d4042808708a6054c31d8f6125b2042c21c88b1102e4ab27b0cfa31f4a1b6c2fa8fa10d0e13747b086d305322fa296cc221084e02c440088110a3e040c45591dd0876091c88692d791d6215296ac06525aa2e5c7c152d58076243c36e92d5165202cc7d252d580ca00ec40288b5010a021c22981531f4a0884213893716de1fba969c4a90b7d4b462bd85be972f00ec46588cd165222a44038b9701614b3e3f580eb178d4b1e37b8055050618ac96352cd835241ba965c78d0be616f2964d2b509cd4b1e06484470b721ad2962c375258716940ca52c188fe424a8bfd17f100544164308b290d02220c0598595000a44140ca52bf90c22ca43408883016a02cc0bc800504e90de601a8065102a203440887f51166201c228845316a60de404252bd8eb619d2344c1d70fd51a0e35a86af0efa1a221bcc13904420d6c0ac882b106246048c4921706f2091c0ed82750d0618f295dc62b20c547760ed91dca5731fb440852b79196139a488d17f1191208641088d090a307d44288910a56b202c46847f18fe2208a957c4cb255d07d60ed81f4a56722dc46652b1943602ca957c4c71fe14ab601e80b2a557449c43452a9801649fa42fc04710be4552953d127250d4a9600f80a4a54716ac0e952a181ae460a94fc14900f14a76267914ca5371a1c36a52999042231a94bc03b099e1194790895f08754a163a69284a52b002c043528d88ca00ec9464b4382d22d0a949d15103e94a4611c82e4a51f182c29e528da28a18545db528b8c0e1c92944c5a9095d4a1e03584cf019d2b0601d8439010a147456048738b3e06dc4395285841a46728efc48323bd14fe23f853ea50711fc52b5281853609ba93fc68104e148ae0ca922b032111de039842f08ee2482930c07324c149e62609278a4fb0d4c3b3527b809249e60d880c2a4ef11d4531527588c2298a939c59f0ab617e422f86c50bcd474621791d0a4e3147421c526f8db619f2936c40305cd49ae1fc8194a4d3035c933c2830189499629b846d0881498e02a84bd0a6e11fc220526188f2298a134c5f90b79095e12b826882db05b40b28348a4bf0d9418e525d886e2d3292dc1ad24b303d40ca5257895e06543c383868a5f110422186250a5d49561008030a4a7114c22a84cd0a9d166e2cd859d0a4a230646d88c0a4a323e446c524f84422dbe5b78922a49b14242a7852513322382925c7430ede467229fc53f0881) (q (ReplayFast.packedGroup 6 0x2c3e16882d9269a420458781ef1b861f846e04b0f9a9a1f846a545af993e16bc64c8c8b0fc2327416c8c928b5f4d4464942ff85fe06b481142ff85fe06dc81142ff8b5e0bfc0cc8f8d25de203485b9055156a3f6a2d7c5af037a275683190a48b5f02e40db935320810bfe84d85af0332408c0db8f8d25de2044594880711960bfc26a8f8d008205447ed8789083e037c6ef8de7013610dc6ec478981ba1e2479945af82a206642049023211e06dc7c6804125de204440385af01ba13547998fdb0f13017c04284610d7b1be427d45af9f1a4bbc59488cb05ff42cc0708fdb0132026c265867d0db613aa0e0c04f1aa61d243d187470e8a1e9c2d786bd0b7e167c2d2902320c6429484d87490e8e1d1439e82ff038227543c48b0f1b6a4d446ac4b0f88121f848478dc105b235623c4c70f0e4e0e741cb8b0f1bbe379c6e484370f12292c6ec8d291bd615c48be8de2961f4d445878d6493ab370c1ce8de926a236520e0c7490e7a1c3c0e089d5191e36dc3f284091b8a423c16c8d5c991f4d446ae49d5873a0e5c4ea9351161e35a24eacdd10f12292c6958df10ba642da0e0c7490e8e1d1438787e30f921f7c4ea82ed072e0d4c647841f038237846f68dd3086e1e246ee8d2d0ae237942e890b683831d4c9358a4b07b60ffc2008dcf1b9636a469286bb1b9a42dc82a8223123607048df4c8f991e325c5258dcf05b2357a64bcdef05b235da647cafb161e0b841fa8dd693ab275420f8afb05c20fd46e349d59b7249ac52584011b5e348c0ba905485ff1d2439e89d505fe33743f187df19a2324466d42ff8e8e1d1439e82ff191e1f943f184091a12423c16c8cc8991f1cf43938c8f19ce4d446644c8f86a60c245f2d1ab191d0bfe65a81ef05fe32c423084370fc6325c5f24cb59a0e1f8c3ef8ce51a0a3246170841e85ff0bfc39381ef19621f8c65a8571192132d666f9351197d32c66648cb526a20b446458ce699231f8c3e487df0ed224ac4cc8c91192a338464bd351198132562848524992332c46718cf9136a33d24eac7490e8e1d1439e872719fe33ec6768cd706a610dc674857119e614244ea4c8f92564b7a646c3f315f51af63a387a30e9216bc81184c1096605a407045b58e120c222d7c12b2045013e6a987490f461d1c3a287a70e7a16dc2da85af02561af40279023214a323420f86b72136322e204908e8d6f4d1435b810b191532362f980d7191e323484d4c8f81ba035c1338045191e42cc7c68fdb0996324499e8cd519b22ca421b92b699230c0484080b704262ca416c88cb0cfa11842734c8fa12e3e8c7f980b109962ca446584e709d611849374c8d83423e3235ec7470e9216bc6a987a30e8a1e9c39e87270d79322e0848db28d6f1adc64546bd8b6e16d435e843f088e13d402a80e08d7b04ac2f986bd20463ccc852803b084e32340a985ff0bf242cc85b84690992139c46588c9119a22a44039321087604340818cd319ba22cc3b48475126242b447c806508a6021c3f4860303d2186a646c03b0be6323c6488437191a17fc2fc90b3216e132427388cd100e0214032847521591af609590a50d7a408a57ac4f501cd1af62f9909b1e6606847c686bd0812423c06d90b31fb611a402f84cb09ce232c46688a9100e4c8408593348d7b1af408581091b664d446ab46bda13606847c686b7083e036c8598fdb08d2017c26592c926691ade64a810f192d16be2d785b50b6e354c3a487a30e8e1d143d3873d0f1a1c9c35b8af50d7945f62eb916d827a49327cbc4db22d932be16d841e93ab275496f4be599be338421b8ce495f70dac20e46bda14a1af42ff90b295eb160c21f46bd9e66160c23481510be61af433e82390116201c46684e7098e45f485646bd82a21b6c7cb88cd100e4cd402f8fda8d6f026404d8095213619f436d84f921663e5c4658b29112632bc35b8f8d033e068482a8af520451ade859867d17ca429484d80ab01ae423c20f840924c219e485686b70d7a118c57d4caf97ca429484d92ef195e3e3420480d7211d3e5e2f984eb099217e485b4cc5842e0a3a553c86d154d32be6628caf083e0b8433e4cc59f2e33949a88cc49f2f4d6c1d6834f1f2e4d4466f8ce719c210dc310876911d624aa7cbc0c904263e5c97790c6a6b707bc1d64ac5958a06529acc04901854d5e23484e6a6ab1be433e53538972111a9a8c2d5083d4d3e4948766a69b015c096934b8056085a027c04f088d4d2626792f8a68f498487f5345991633440868ce0a687132c273534183863c8299fc4df01cd4cf60d080b6a67712e421f4d538f4642ea65ec4c103760322115c33d0456108417080a298d3317c638839118d132e66a9933b19720e4465e533b9aa60e4c1cb8d54a2ff017c8bf80869a4f070c1bb8d26a6730bd417d81d09aa732ec6a9839d1abd219e43388a2a66f00ec5db9334a64f048c993533588d200ec042533389960342998ce4700be386a8c8c2f505f64642997c8c909d12ad641a912709a22ad2996cb29119613a28a8c43b22a207e23fcc0410ff14cae0a38030a653190c36953278e9e466a992c77325ae1e644a4c8ed12911dfe1ef82af043e1dfa06ac06b099e0352991c4cb09d14c860228438a63f1cbc93e531d860e24ea98dc04112d210e298cc4c709d14c5e2658feaa62b12a424f93138ebe1d7436753118072) (ReplayFast.packedGroup 6 0x228442b82ed1556253c4c482d105820b6453c8ad5179a087c4a487b51fce394c41280ef23ba01841264949806a00fc12247b5816e203455a87b517b225b45928dc50dc9009e013801515fe085c6e682cf16951e5e3618bd907c61dcc96b89490f2d37361c88dcc9bcb24643724de3810209326f0c3f70555377e39487669bbb1cd418f4dd9855a0b44206835514f1375e592896d17b1374e39783049ba30d846e7c749233937361cf8b25168e2f526e5cfd106ee3f126e4c25b042936460568d909b8f1ddc4d244138fb6104a6e2c68101662054527869b0eee370e39a8798968f02b41dc917084e7456441a827304de123c5a34dc18ece1e64282c8ed1255123603388a084db02cc0bbc50503ed05ce39491f881a74ae405940cd82ee05cc0ba8427008202cc40a880d0fea449c06680d3091a09ca066c0cb019a1fa4136887e8f671de43d94db986c61d34104919a80d311cc531406780ce01a44124db787e61072542ca85082136ce4069127102a1fd48954daf86ce0c72440c4cf1101225e1e485c49027225c4094dab895a126c055836304060a3414a919d05a61d343a486aa9b53108c1c5832f0e1e46726cac3af2389020e40380829b230fdc2114d778f521ac2069c0d301a2002c0ba826e930b261c4c280309aeb11c42814ce381b2338a6b9c1c3131a449406a4d718782107a6b7c04b254a48da6b2c1bb1a55357e958890e80c71e9c392406180c2018a6aed127127935660d4916a9aaf06c40644d4f927a3536893932e9a9713449a04d45853634e649e92ab057134ae0298d2a9a5b129c36c4d2b850a0322672c06508ce33944874d2986ca0c62325c64b08b934962ad89389a4701cc0514d05894e00c267dc7ed10c609d267ac169014d33a63a18a4495e3004c5784ce78996017c2748ce5a56a021a671c049223d33863fa827499bf130493d4cdd862208421bcc49706f1336e17783e711092b16110863f8c0618fa1c0c0ad0b5a0e045624c8b899e322a66bc6f5096a13fa669c5490b15334634384bf23de1e0c2574cbf8c5a130c144853c910301ac89388b3240a03420f1c2150426078c189872489231a041bb8491110220ec3fa8187001a4bd265ac04722aa22bc3fa8a4f0c2a076c340915325ea1a6c17e83750f1a0f5a658c4c30516031a64fc4b701b6247a64cc03b08d210e264bc47f0a6e4cea645c8b3224e01ac97c80cf0a924bfa0eec1dd12352cde25991a68d3f12fc254869f0b8913f626985ff08e213f2572c06508a5248628e931a8dff18b4356452b885e11b44904523885e248212cc41704b20ba2192c52b0dfe148a0afc13d11e5055e0af832502ad2a7603a923e917312f422045af807a02c450d931889df42dc2fa90b286df10040cb41c183624b620a1c09906de05ba05cc4d309aa1582027c7a30e8e1d1402785af2149013e57281c1009e1e8c3a387450f4e1cf405c8a9d1e66426c06b9139013602640a184c90996131c80584772005050e0228f8d0cfa4cf436d932c826311c47a640b981722cdc57281c1009e1e8c3a3873d008a42cc06d8f8d1fb64cf402f880d102222cc403808502a216342c9854908e242b4267845081730704572804f1aa61d243d187470e8a1cf438a8fdb09be01ec02280ff0996017c070813102a2163405c90b70bea139c46588c91152449c21c80cf021604340e18cd70362415205cc54909820114213859f0ab616fc85680bd036202e42289055116a22e407688a910161fac21d808703ae08e40f48211210104c602f84cb09de02142fa8803100e42dc89388b3119a167c06784e9037e1b6c0a184dd08ea17a409890ac97cb24d43b44b378f461e9c84d4ae58e7a1d143a3804f0382118407f87150de2050e2c9858902862cdc33e832f013205ba54ed0b301ba3cca4eac1a1213524e62cf84d90bcd1e2616d8a9c8b7711a402f84cb101a2044893880701a2033c0439335026e0fac10f835b173516be25c911089df017c26582ffa59202120e0c7a303820bfc81181b71f190bfe3a287a305fe275481142ff8f46354c0e082ff03324bbc40888070b5e13bc0a89023216605a42fa8f33216e4cd402e806523a242b2277c5af02a207040cc92ef1022201c020873d0f4e1d143a387a31aa6013c2dd871315ca1e2427784d309aa24e42c44ae595ca426a587c06508ca0212572cc8b083e2b92031c06323112b9605782931aea35c421b84851add1e263c48fda8b5f070439e87470f46013c0cc8ae525de2034459859308c216342a490b3091611d479990ad098e4bca17fc1c10b76013c6a987a30e8e1d143d3873d05fe16bc81c9063036e439c7d1819925de2ca4465859308c2121423a909721d2131c27345af8e7a1e9c3a287470f461d246a9804f038216ec17f87270b5e2c3c64b841f1b6a37a41a88be50612079c8848d72992f1cf43d387450e8e1e8c3a48d53009e07042dd82ff161e1c9c2d782ad19324d4416882c11b6a37a46f38d451b560d4464b4c998e7a1e9c3a287470f461d246a9804f038216ec17f8b0f0e4e32642d74c9d84ba084a00cc02b003204b259dc0571676086264cc2ad1ae635646ca8d9105920b6c1a88d4f1a72325e10f81ef1927091c647d1d90ed12c3e0cc8c8b2046418c0db81ad214a3e3464782d105b22c3c33e84610ff1323e2018d591b2a45bc1c88b171ac9))))) (q (q (q (ReplayFast.packedGroup 6 0x32c1d387a9011a234435686db0dea019c6bb43a7811a0e9a5c9c7a90d590236020842705e60bc404680b3101a1fa4035926117252346305862d11a2019c759408d81960a0437b8e0f093212a43d490410d5a182c046806b11a23ae2046c041084e0bcc17887e91cea229c0cc808d0879383e37b80cb1c130a040694d779c3a1fdc76442eba24a06220c3c2eb09d1034e25f8d768197019c06580d3172612fc0c392411cd92e4e0338ec491872e4c10942eb945e10ea065c1870082109c17982f101a6032c05982eb101a1fa402f8e0f0bb312fc92043a7897e402c1d3862d23590e9e020842705e60bc47d18e1885d7010421382f305e23e8c71240cb81a61bdc133903904fa032c175848901ba44ca175d2611dc1032e73781870082109c17982f101663ae440a880d165223443fa889911861fa4465860b05d611e470480ca85d7109c02082f305e202cc40687e91cde3ae4468860b1652232c461881511321fd40c386770ebe4984065c4cb097e0bac17782f105da39cc13782750196123c33f86ab246a1e3477283a71dce17d42ec87cf09d540e681c9041897e18b48f5503981a640e475cd2611d7140e625f900b9b22234602088d09d070fc457d4e6f830e39bc25f80ad0b4a034c7414ed3835a48ea741cbb31da509de0a081d2830f3a0c21382f305de0bc473a92ef102a20343fa88350302061c06582769d07067c7414277891e09da7f9c78d0b8937b630591a280cf01040338dec9fcf039405140d38082109c17982f101a53e963fa92f491a302cc40a884f11a13e8e02f87e9101a2a227ccc0dd22813df63f6881c9687012c5a14f7381ba44fa73ac2f305e2010495c92ee9407280c3674dc9809a372266ec05719b9234617882ed007e07da400c42710011fde265842705e60bc402f8469007613a43fb88d09ca70abc1d245ef80aa17ba6f7c051036e13040644a8d835a2a32033c7f500cd034e03580d29bdb0bbc17892809bcf019499a4de5898e119c57242698b3e09a26ecc5a50366171227ec4b309f9375e2448dcd89ae22826e2c63b223617a26e1c48901ba1be42ff85029b5705b40524d6f82d235ba6d4d2b109d5365695893229b23182c8d64d739196139267dc69310fd2f66496888a97ab118c4324a539192449c465886114a52f468af88ca979b046c0184b9f807648425c2c55b08ea3e5a5a5c485166d2d1e3778b25890a2b5257fc4af156310c45584ad589ae2cda4acc4d712b12aae26081b701ea169491692cc95330a243594a85807208fc6724a7989a62cda536c8a51487004c4a44a0b85324a42503c23f1849271e2b184589313182c21f496d89ba322a4a7c62b192d252625c92649233229c45888ab224e202c46680d1010e0ac427441c189820702451d29308751c1e11f805f00721c1a450c6ef166d227623292f8905f015429b88b88f3311ec52b479789a2033a3b5c23f00be1c1e04386fb9006449c402886122591b5e06c8489096e4522368c0ed1ae51b1e1dc91ec881b1b5c25086d087c7130c064438981ea063a1bdc55d0bd10c0e36386cd095d0b7e3bb879884db1ce418f41738ba2057a082c74f0246497a077c223123503361ae82de80c314ec18e4027804e04cc09f8bd500c203345ec4061804e04cc030836907ea1084013813300c20b6c4c44061804e04fc5ea813316961f6c3eb8060819b1f043df8061979a19b45e8402780c20e3c0139091015a3f7482b829b06ee2b546c88b2480c33f740308199004e424425580ad01560a6c56a876b14863e3c82b81c31312033485c80e5214e17f454c4061a13a009c8488aab095a126c0558a07078e0f346b88aff17aa2d2c1a6873500c20a6c56a876b148603bc18281e705221a443cb86aa81df0f1c57f834d2356227c1c44061804e126c05580151ed6262406f80e5090e110c7fe804125de2044455843d0a3a12ac24d91c6804f2aac0308279213a2aac0308279055a02b4013820314f203bc5928b471b2a108c1c58a0b17aa2d2c19783db0e1e290c1d08355063a281c07f811f138e04dc54240ef9556018413e80ad01560ddc7be90730d02262416a8b4b072a0e4c536869a80c30ab455580ab00c20e3c14a80ef1696373457f924b17a205cc592839517aa1a9c0824173815a36a2082c38f155636ac53c835d0d222f3416f8de5126103be0778aaa80c32aac0308b4b01df0b544c4406180c20f741f18dd680c304140308aff155609b4450889f105e23b484e83c907662f54592837b223a2e143a7817317a20d9c2bf85652336271c5cf80ff06ae03ba136cdd91311041603080ad015641747be803f03b609b2033c8150165018620182ad1556253c05680ab05da0d3420688a1113a1c1c18380611cea419482e8f7d1f960a0401f81db00ce41cc3408303140e228c5ea869b168e242459287e9134a041437d831e91470bf43c6873507a60c7c1ba810519f50c0e1db83cd164a371c5ea4061855a0d34206889f11da22844968707155602ac0308fa51f320c0c50383b7079a2c945ea837b1b850c0e0cc8303063e49f4087810917a22e142bf89c686070bf40558015004a1cbc39d830317a22e147b987b58afe049a030c2ad069a1034450882f0e0e01840cd831f0e5e1cec5e88b850afe15944e38b9f01df04e40ac4061855a0d34206889f11da228c48c889d128a) (ReplayFast.packedGroup 6 0x17c5448811100e021c11c87ef0c1624dc156896c80db17dc49b8693099628b42f9806d1e491a4e78085f7855a01042138937175e132c02f8a5b25c24dd45448d9526d628b44e8835b101a205c349821f048e449c463885b019e23c42e685f6975f0ab402080b3267a3f545d7825d25c2182c67d4baf926e3f32161c04105320b0c978932f1e162ebc7a4532f85323f5c544880d224e2fa485452f185860a64020937d25e23c2499786dd1e194df61618299055a010452d80b3267a3f52161c475015e03849c58691086a30f416182bd26f94e2e12e87ef187a182c161937694b701042658a5b01654e269c490fd08ca3d529c4c46308d23d3a649c35d19254e1e30a890ca70b17d4272538389a221fa9c0c64724ee136c7cb93770cf6155c318876f15a24dea9bfc27905c54df67cb876109b649dc32393770cf61dbc3b686390e421a349bdca0315394de66d98a88a5b718e433c5241803e116a7acc6dd264538c63ae840c9c5f0c4496d4cfb8de24dda4b6c6f126ee396c865406d808202cc378825d1652232c40687ef0c164c6c21392411eaa38c471784cb1b2a33ec2ca93771e9e01b44b68f58a4830974059880d1166449c40a87f50c164dac34093771e92133c94385c7269221fc0ee813d0baa4904482522188e6488296dd2db19b9396e0208e5aa6d71b746ca43a9833e0ea2054c61501522192936d32f1fc50ea605b881511324dac1bb829924da0ea29bbc4752441396e2678e5aa6eb2a2459592269dcf09e477353738c1648429b8c39f186d270e4e180b2a5e3132c691c0b3102a20343fa91271a454aa697884e89a474aa4068447988f2348a9b7c6070e8a19f267dc4cb19f64c8a9b6c6310e92084a303c67d0cf6181c31c533d80824cf29b5c377033e09cc4a84501893a125428048df8a72237a0d5c31103554da6859861520f94d9e1bb8272a6cb06e42e05363891644d29b0c169157920b629d812a8a9b05642a6882c822710dc08943738ede0dca9afc46516a516362a4858ca59b4b34042535d86c230ea9a9c3bb083d4d1617a812ca6832d3c0cb45cb8e8a18e2227c1690a76164a036c041084e1fbc059931b145a184c3068693101a21fc459850b0b2e172c47b8451089e2404036863ca67b131c72d533b86c20d2299bc60b0fdd44d60269134a65f0104958d2b126314cb63b7867aa64f067424853218a820c5c096530b8d861b2c33a4d73a2be35ca96bc06525ad4bfe5688a02a5af00ec04392f308a6379c09c92d697a32f4427452fb820a0c743a485c0a5f31d6c2c8490d8876243434d52f78f1a170296dc02b26154a5601d88650c2a08fc45888a310164a52298c53125b54bb68c0891a9fe713040d885a51fe61a6257cc68115f14b7e14c840ca5bb155439247878f0e0e2a96dc0f70b4d4b6637190baa5af23cc8e0892291d3336c4744e6f885e39ba89bc78d22f1143e2879136918314244608c949e332e1478c52d5898206dc2e24e6f9cde47ba966c1030fd14b2647c861aa4b306a492c52c78c622b4295ed1b7126122e637088b89207460448152b98e6e4436886891b230223d295bc59909214a7655588ae90bf217c91952938f5a1b62187c167061d48b6432922d115d4a461e38216957b01342458abc815302a445752818c2a228a93ec1d724fd1d9e8ec8766a4f70bd417c8216a4e7160c2be85bc82c306ec14740f3809605840798128a4df19b436a5265891619f212fc25f04a20d2292dcad10da949562459184a483239c479430f861e4c2a6d5c48b1b5548fe0b080f3029d48de022843aa4671a048b948b990ca011c30a88ab25aa22e2902c04d04be4812428c851227548b602386151557293c3408aab22752be63ca869895571fd442781f5056245ca44bcaf9035213042d28def112e2aaa6abc4c11aad244e3408912a43717e4260859f037616fa10dc253043545d63249174a40b0c3c10851f99112208a0dac1b5025d06ae07a81ab261547b62d28192a3bb47142df87a7169d47162e185c10a722d3a8d4c5a524b5469e0d0901ea347083c92a51939e9e17d47a5517d892e12a4358469f897e1ab434f86b297270a045c9516f8082455695884e8a29317842f2858ca28312fc35584a90b7944e6264859910fd2cee1888b3b0426054411c808a8dff1bdc37f513385ea0bdc1eb512d85f60bdc0ca4e41828a0504985406780ce3902895c46309d1446e15a911188c64c62409c0b710260e92884cb4f238d28be51784eca1d3125c25486b2a1cf12fc8d650738dee2e4a438c74910e22a3418e5065a5ee02c282ec01b005e084281cc49309421aca805c74d23393e8e3b0814b06913e663af92bc92d325a421e4f73882e0ba2773c3110425228e02388a29dcb00fc8ee4ee189a2486a297c47f0a5d2fb62658bec9d7313049764eb388d24cda443c599110d39ce035929c9cdf13649394e6d89123dca44ec4cf1139377e3e98dde9c3b1cac3b44e1989864b1a707c36125b5374e13e91929ba3088c8d44d7789123e626b2c3531ba5171e26785c68f670fa43d9453f89824bea02cc0590a7d2d9e1a992de91a30fa496e45a78b4e48ca439c4c110e522e65b3843a8c1313046b243a7877e3742178c0551171032e1b29326811b1a3430440678196010421382f305e202341d382810166019c406805f0fd1019e0338e1c874f)) (q (ReplayFast.packedGroup 6 0x22ac21d860b091a0a0483944d98e6e02cc408880709b22032277c1a11fa112362468dc3091a3ac403690b300da132c5168683215a11dc27790ba891b01b479981311d6201b40208427055a017c9ba8a892636203440888071156021c21d835b0e6e123481144d9a6ea017c987835b091b3e4496643a982a63dba098c3a918fa04c21d4c1310c360ea21fcc041261e133c44e875907f10af69bb82bd206d0fe61ad805f1c06033c10f877e86534c6c02080b3102222ac21d8737100e4dd4987848d06b60ca4381854c875313640988041015e03849b989210dee03fc1fc85bb212e372440888071e5e12fc37b8041261e396411c90970dee1e3402083a920a116ee37b8067008202cc2658683101a2044516931b1166201c2f9851d22821e342dd8e87047209949878e171e5a384c3438b2509b64dec93b4e879d0e01041d48f1c9d0f010424683a91ccd16ee7948e870b7539d684e85f5213137260208a89016e067c78f4d77897e48c42e2879d2451248625f86f7050206e43d4917d1242171226cc13109b231f602080b32636204428e88ab0876182c63e82670dee012c245816924aa19f400f8021025a492c13e8dc898fb4c6c28e804101662044455843b0c16099c37b82810d5a012c0b49255003e04b41e5812889b304c430d84d8966f121426a85fd249d186e25a8c7c89b304c402080b31652232c26c8d77166d0fe625f91a9151a0fe430d4b379fae3c047ea8fd9098e2cda6bbc04101662044455843b100e2034459931b0b923f5c7808fd5098e4b5a26cc0af01c21364780804101662ca44658fd7187b3f642648b37a6ae1a2e2fa8fdc89b310bc37b804101662044455843b0c164c6c28e84bf0b3e136423a85f912f230f48a086a1095d186e5c9838711ae1a2c355452589521712098c1310a4a099c6bb861b26351a0e02080b3102222ac21d8b291196203445991272636231c9a1461b84ce01b402090b3091649546b780b3099601cc0cc880d145a42b43fc8605a24e22cc46345258262099c6bb806d2012149413380410166203440888b3115610ec378860b0916495433b805d00e618ec22990028a4b131c9309002826304c4758852500da3cca292c06d055a01049ba931b084e2a24406805f03ce2044403930f115610ec1ad87371ede1fa428688150fea03fc292835b1ede236447c92170c36091c302821f04e1123654480410b7504c6758848d0d061be40368041016620340988b371eae06640d68ab51e4504c625984d50bf6167c645813109f51a0e37c806d00824dd4544880d224e20444558807261e10ec305805f01fe109c74f8e7506b608e402f90811d521a0c11d80d1019e1dfe09b83eb17351236758806d1e6603fc036804115122044455843b1d4a4da475485ba882307bc9ad83ab0efe0f741aa8411091a0342898c1350fe13ac60368fda9d3f066459b4cf5a6264e2a59bc4850a7628be2ff8bab166d1a0e267922121590de61bc8682941728bc21d4451a6461b6c228469f8f5212fc3594451a61e282c70142598dee470a0b3c7a90d3d01b6036826702ce037437c84890a06029c2c2933726a9059e0b3806d04ce09640208451234e02dc4068811116622ac21d860b0de2498467a8e9ba152171c31d848b0ced33d62288fd68b5f18ec96f445180da11440b39261008202cc3f7931b101a2ca489388b3119616bc9b59343215e231e2e39349250e2fa4423c223123647040b945afa4c23efc7ea81a1265e16ba228c25900823f449b5909c82cf3ac4036826702ce114456a459d87ea1b52228c06d0082109c06e80b30fde4c6c74f8e9b1fae205440688170c261834267806b0d02270c3fa91271166231c228845305460774943850b0baa2404482813d11ee211c2ce81c695ab122c67a41679d6201b456a804d04ce1bc493090a91d2a3a6406e84891cda135c89880a700e201bc24c816727170d243dcccfb0daa0b9c3dd87b917c13ac6036926115aa1bc4133804101661fbc406860b11663ac433b863b27164dac2e390aea7170104059880d11663f54263845300ba4d829bec3f903a5469e8d390969aef03746bb5345808202cc59488cb145a4d0c2638fe2a4ff492c0964eb1891601b267dc2a719f5396e17d93449af3121c27f425995aa35e499b806d04f20964036804d04b609e410a81e103ae2bc49708041016620543fa927f05323ac475086f11cb53ac6036825b04f2013410a81e115e24b840208d9526d61b6c7588e5b85c610546d54d7980da2b5413c82591fae01b4378848b265e35e256ac06d25e2037434884350df212241338503014e396c56a533d882a2e0299dc75f0eb619ea56ac7ef15aa31ea997c6dd1fb94bc602089371f9a41f49b59082a5c30bd417c8210a4b706fc9434d77890e33d212cc25b009a037437c84891aee39b417482590a06029c108807100de105417a83490b0a1d7c33d4e5b8b0a4dba67dc2a9069131f62428baf8bfe2562592c63b0c8e171c7964ad58d2a31f253cc6f915a9296e2428a7880db01b44b6c6f9164923c617a933a90b70c5418682c306911a4e2c185c08bef1b7479a42c38f7614c492d406d80da3cbc0368fd705862a241568e5b21510b0e03680af01c20b0c7eb85f70082017c5448811100e021c11c87ef0c161bc432382e505ce103433a827907ea0db420e45f78082) (q (ReplayFast.packedGroup 6 0x54c15684df01ce0312714d1232465356e14d8c5299b30bdc17a8c5918c20e6463a4c678536309a521d22325e9147e055851e9293118c03e452b948614aa490c1db0a9b010c490451f80923ac2228d2a71019054e73f845112923a9c0a9917b1d19054e2288e7f12923a9c14181531bde39520a9c4511cfe252475392691c2600ec2348e4300be0a0c26184cb066e0cb40a980d105321a1c37691ad0c16153421d82e3116208e4405930e82a700ec234842700be206c40e88a9100e326421d9335261e147c08181531f41252672184cb12923c2472a8c671d1a3a8c70984690026014c73c8865115649dc4668e951e0a44aa633ce8d19b206c40dd8e651d0a319c6ad8e291cf1356e34887210e2a0bd40f383010c2a18e46ad4c679d1a1a44390871505ee09ec05e8e790c720ddc6334cd989823a3434887210e2a0bd40648e9f04fe09ec7328e851cf218e40ce83010c2a3362784c051036e4ce2751cc5d1d1a02ac0248eb11d2a118c06b82f51caa122c62d84c10a7e247c74283011cf1252621680ab00aa299419c833b165e01e402a894888a339fc7848e8d165e39fc71a8e431c2611442338e951512017c265880d224e380c06782990de206fc17b82fb206e2e142548ea3032e070c7324f1b84ba085a228ce351c2600d472184df01c239fc2658337065a2a2440688111652114489388071196380c9879323053208e436d82e71e360a0420e4f1b9d4e3d647564451806a132c40688111652449c40388cb08a13c66234807c9e133c2423484631c26498474a4f0980fa38d2782c6dd1d593c0e0cc819b1d3e3992633c61518cd3ac617c82fb085e45a272dc1b11d3d317629d8c5c98cb06dc8c84c5d809605a472d4c0b98ca31741c88c6e9813302c604839118193abe14583e29d3f16948964e9b83761ea414591329d0f137c0724e75817a039272cc46900d9393e231806c9c9b127c2e24e2984ba4b822cdc59b22bd385e230882e9bef09fc65a4de78982247a194c0fb0651165e1b292fa8a9f165c2a74dc98c66325a6ddc06508c6232c46488cd115222cc403843b1bca021c305863b047219d26d9c60b2281364613485a700c5351e3058c969a87130c9334c7d86ee41a25c9c4850df213fa592c35d048d2bfe01f80b693ab2a540f78aac93a3443c33b4921860207da44ec2811ee51dfe3818f7100863e4a381c03f007a40a20bbc1a1060205dc05b46a184ce3c1a2ddc27f05c91536069841c8a07050490644ef8f3a1e8c3508afe89c306e491c44d98db64552031c7a100c512363ad875f0e1a1c6496d447783de1fea208d04f0336407213ace75212d061629a80f7025106060c08185001a123c13a4407a54606521fcc3c702590ea64ea9022865314b428d42598b3e2602098c53b239501f6020848d0dee01f4133813101ba122428180a726e616149aa413184b201f424681310652410413386f700820ab40598811115610ec3058b93075201040598811115610ec305880d1166498474d43a9808202cc40888ab0876182c59488cb101a449c40a88992636147403386831b2a4d0c2f991410f1a1e8c190848b099601ec1d481a107f20c041d68d430fca3abc20843f9a4c241ea1d4d09508ee39d2194c07d04b204c480f868324c2407215ec4c725c9096603e848d026201049b9904104ce122c15e82590be63f5c51684c9098e498480042598dee2e4c7eb8fcd1fba3f642fa8258857b1bdc5c98267097e3efc02084ef016e204445584390a3a02bc2cf85f90b7e06f47cc8e432469096633e8d471bee492c0f78dba80fb123430d848d0dee019c0988041016620544068811109e226489388b3115610ec305807d04b20ca478b8e29097e2e4c84b81a10d0e14f48f586ab057a3ce43c68f490602076c7aa85c726922fa494383ab075a07c4110891b027a0f9420391be8653096403e804101662044455843b0c16201c40688b3224e4c6c2468067026201b421382ad26ea13641fc9043097e010405986f70d0e47ac81b902b0532076c6d9425980fa01040598811115610ec3058827100e2054427931b0a3a203424686f7026201b421382ad1f863c2c7278e4d1726425c0d083a91ffe096413e89211fc9096625f86f704b21ab43d1832887531cdc0328b53259a02140ed83a886531abc90784750aae49041bc407d891a019c098806d055a153403e8683065201040598b2911964d0c2f98d95102222ac21d860b102a226498d851d0dee45043c684e121ce09f435085bb03421c0c18083ad0fca0af47a74703857a3cda2ddc2bd1e85138678a8f1b0bea3c62194c04101662044455843b2636109c26c832880fb16ec2a6804101662044455843b0c162054427848d0dee12fc03e8f050342439c13e8f030602076c0f882391e1a01040598811115610ec305881511321a1c9bb86ab1e121e3426392b1075a1f94516407d891a1c0c246931b008202cc4088807115610ec305854d0b761dfc4138815109e2034213889d09c20c0403e800b03d22742270c48d0d0e09f402080b3102222ac21d860b0dee01b415e934524da3f8c27091f49243076c180807da59a07c4004807d0221227613e86f71fc21a1c0ed82bd259a01947f8477f897e066c0d0810b1f8e379c05685a517663fc2381c4bf008202cc40888ab1b2210ea2ddc1311f7d153602080b31022) (ReplayFast.packedGroup 6 0x42e402890910a8a37bc6158289213a3f7484184d100be0a6c0ed823f007224f403f881b109621840f8839104dd151643990b9212242ec7ee84d100be39ac841823f175e00e48538a570a8a118482b8e79838645fa5d7cfdd00be39ac84184b7252a11845d74e6b8c1242748a683752352365a400ccbf21051fe640087f9165239447354821a50e208415e4e6b91960af207cca8d235206b407c937c9a47481c8928d4a8a5f015469184bd09ba14ba17fc06505fd396e25488808bf717ec26a84fa9ca318144064e498ede4c12723c0a7014601c40b6452f885a4a242974d238932348a71ac3631b9d01861b380609b2f0ddc82b4d8f87e6074a6c4c2032495128624f84a10f15346668e8da50bae362a68bcd171b1234642eb8d969a2f363c68b85cf1a41363e2e885d31b1d1e663cc816e9c5b039c8b34e1f807208fc8a14c67896e319a70dc0572641384e12991748e0303d43804c018e763002194c5a106511c0e02087029c1b01bc91f46ff84fa1bfa6efc35d1bbd381e0198e9c9be300cc7744b73899e2dca115c235045535160569256917b011445e41e3a4f6078a35ec23f1a8917f626a85fd0d79020e2fe8958801708fc01a9199109a2044005808296bf14dc5af49118996017c48893569bd7118c3414de98082118c9584de789062a4a6ddc0d71bcd35e611f93109ab713a495a92269aab22943788a75002640dc691c68f0a5d336626586e114a613a20a9c8a50026054a17fc4c708ce0bfa635c2890d5d319e06c8d7898af280c1554c518d9e280c3c142c794c6191c81b8075058e4cb467d4c3588e62562619c05f244a3574406482f88e6373222dc47b105d03e603a80f908b6052c5e340a1802e0282618d2910429225e00b801f014510f60209197087901fe14d807f127915162a28896985f00dc9664c2d8536348a615c28b1979309e0558def036e309a614c03b0875309e27785c297cb04dc66d8be48e130c14384824a98030d440868308972f1d5c3018b9697db2fb46008de90f9e381a600c7cd0fca37c25f6c7e10fbe1f1c6f54b3b8dba42720a3c519028e03f2477c05311dd1e5e02f879694d330cc61682b3184d25d60198edc92c33a246f2486b87ea02d61f7878a800f2ca426580b3016a001c0cc910490d32ca40598007257d060e41b81828e4311d4323867a8a3f132c02f8d4e85f31a1c25f91ee8573318c62d839118d5054e25d862b23b501668db88748067390c0a9829b02a60164615803310d2449c4358b290a3e38d45f68e428067054c156851f09be039419c83370556315415d82b904721c840a982ad09be016428f80e506720cdc1558c3505220be417a8e351d4e390c756868109961f8c4e18c570066198410b472180b2054c7538e430996294c27542fb812e024401842b78dd22d52109c6cb0cf507ae02087f90166066497e4101866e0aaa04ec03b1b75022e25d862b0d5501fe95582b680e7010423192b10dc6427202cc51f1c6a0164746804101662ca4465815300e6498474a84c714d101ce28f8e3500b23a3402080b3102222ac403807302a60ab426f82f501d2384c2348c990876147430586e900fe0a1c1098b3b186e08e472a810d011501fe70982ad06720cb473c826b23d24ddc74a40598a3e38d40a982ad09be0ce4196833b05ea12ec02c8e55007a4ab4406862b23be11fc0748e1302de2c7473c826b047e30bc6188c2912c230040f5810100fe1fa2039ce8502a601cc2048eac80e7147c7428153055a0cdc196841909be0bd4039809d01d2012c0268e551cf20c041468d54813b3a140a982ad066e0cb420c8cd918761a9c3908c7080e7137c0a982ad0a3e0cdc196841912ea0be417d809d0062147c71a8e8500e60bdc781819f1caa46a4732407382a60ab419b832d0832147c26f833918a23a5403980e90556356c7214c518a3e38d40a98b771c85027628f81531d0a0ab419b832d0832137c17c82f705ea10bc2168a9b12ee2bbc58c8e951d1a03a41cc846316ba2cf4354809d23f9311623188b898571b8c3708eea8e2b118c0358e1e8a3f054c93187151d1a147c74a8e43098e251c89388c914d344ac390c6e31d591c56931815314d230ac38a828b0e42386c7108e2d0dc23834503c29b12251c860a9926314d230ac38a828b0e423ad475d84691c8d1c869318a6902a630ac38a828b18a20cb419c82ad04d63a340ed823f055a0ce419b846925020aac6338e508e2b30ac628832d0672054c1568a6904d6498c390871505ea281c70d8c25186e07bc6228e9b0c71281e6158c51065a0ce40a982ad14d209ac9318a071d6a11a474d8ebb1c8f391c9988e1f8dc2318614d92ae98573a140a98a6918a2384c1968339055a09ac17b82f518c239e411f8c29072230aa630c15314d2314470982ad066e0cb420c833904d60bdc6308c2d06ee08fc72d8e6a98a3054c156933e989f4a3c21d4a6982a60ab426f80e724c63a340a982ad06720cdc15580ab00a629a4532916700ba182462784691c25313e0a982ad066e0cb420c8e1f05ee0bd46278c5118a60e4476b93091c91387e14d8e4294d3054c1568337065a182420c926309be0ce4217802314d20a2473f82ab1d4610bc17b82f512e625bc4bb896b07220abc1598e1f1daa00ec6724ea39c963b6476f8e210996294c9604e7f855a039a534c05314d2)))) (q (q (ReplayFast.packedGroup 6 0x64c2fc8d8e83cb02442fc8093077e02442bc83bd0b8a0eec065844500f608c42c185850ada0794156841504ce19f433c82e10ebe1aec0fe88f10e4e0874246cc4b189231343df848d1b0635ec68c8d99086e43d2246c76523c624a46888d351a8234dc8bb8ed683cb12cc04880930776032c0f180e5046212541df83bd0af246341b281690b0616142b68c610842466c19e83f50e261c4407e81e505f60b3e0728c49183231046268c251a0630fa128c5a50b4203f20fec36502d2160c64641e3809232f2065c093077e0ef40488579062e0ebc1b282f502de160c08d8311062a16142b680cb03c610841a083f503fa190c33c41fd969e33e20f1c2f506ca024c04883bf077a15e42c1816f02360c4483185850ada28ec1d780cb062a0c5c64784150cfa19e424686bb11e208bc32284a519f1032e4a6841505ba445c339409181260ef41df83650b82048c0b78093077a0efc2e080cb077601340488251059d024604983bd077e1704065804d02460eec296857f0afa07f425584a50b4a168c07e809103c507f604983bd077e1704091857d0afe14b42b3876701960ebc2e184930932179c3c581fd1b1e064a0fec04d01260eec07e81fd03c714940f141fd892a126c048c04d012207f2578d1cf15e1323e04983bb077a0efc8748167097e15e42e14c8d95e2466a630c26315e32bc489a46b3892a129c35944bb8976111a60bc193028d303e234916e86fb0f9c1be4c0380d6118c6304b8b87360b7a013ca09004e00c259dc49d1a5928be49680cc9427303c3968c16941b1cb43998d0c93f725143d949e7a3b220c61ae821f0495189e84b8f4108ce43922cbd2170495024e049841e8ae30fcc8f6440789861aaa1c4c4931c9909f604c8678846b17d452942338e220792118c3f3039d08a61f8823111e1024e04983a70712323a0a1c7d51a1504163e98d00812708d413e81430ec6079c08d838901260ab4082825d0ae208cc203822903fe165a119c2c9059608cc33a8955234508d612e81430ec6079c1c48093055a04143138af105aa08d2313ce8306ca4a140a181e70712024c15681050b2d15c64f089fd0ae21cb41198c93044228322cbccad19821ee465b457193d227843dc89fc828709f41c48093028604141b2858719de15c439b8d07250a33222b8c3890126050c2c3858319fe15c467b85970ece343c2e7810519de03fc57d83f322da32a22cbc33d15f5101e4fd8a1313be1ee44f343898712050c08f8407037a34a4260809b123d101e1b28406871332ac13e811f191a0e2213ec14306ca2e2a11ac2bf145d024e0cc809304fa0b8431381430cc632342cb90630dee11840828afb07ea300c2e08bab0e921eac2d185ed0ae208d468b8f8a8e2f067c82645978b06165a313d1830182048469442cf83c2085213ec365059e09f4805874d0c4e300c38b862d033204143d585c08d27125425285be8c4f0d94167827d0e9a0c7480586270402024c59d81990286041417a8b4f0d260b941f888f1046208a424a88308d270b3c13e81430ca2066408282c90b062eac0fc86d2859f06640a1810504ba38d4349427d828609f42c3867484fb024c0a1823305ca12141b2814301363b540b7409384fa125416b82cf167606640a1810506ca300c2e085971b9e08340ff82290126161c23a8675045e01e213ec27d0332323e0a181050d252e2e245816e84fb06641b28dcf180609f43a48105171616fa601c58302852cee0a185830956126c08281990b7d2c9610f8c92945f300c6078c07182e1ee610f8b2506ba1cb464745258ebe19e20a1c6f102850c5e24c8524828732ac08282f50f721c343a487430e9a050c694811f23523aec18b867d05b60b3c60243178b8219f418b82db059e0fcc1fa86ad145e17e42b68edd189a34c47028b3b21353816625839b187134c66988d9f0736359a698d099213a3b7c69885d71c093b7e3df8d9c9dbb2cfc84b4ed78bae057a75dcbc305aa37ba18bd1070cf9050e3dc874d0e860c5c76b81430cf91ee61b2919d1d763b5c2c287b89daf097433e867b041a08cc17247b986ca46740828a4503f22eac12e933b05ea1ee457d4ebb86ca04145228ebb145e0c7476ac2d51bde038275dc36502d20c72681c35d027a175c42c4ca7995a32dc664821f194d340668687df1a0117ae1f985ea99f3146c3c587248ecf1d741fa88f0848b0d743b3824484670fc43af823311e117ae0c781ca880f047c0b742358bd601f468b90a2831f101c0c7422f845e08d41144cf3806a4dd2655c3ef15f5329e592872923b21d92652cca5194e33cc2eb8d02994f174c2e88cf8994b329c65285cf19553ac61ae8858979b15c422e8560845304845e64225845208921f6c779128a0fb2297c0ab0a5d27ce25a86f513e513f606f84fc810712140414ead940649aa529c4cb14a64c0252fc687098206c42d282830dda297c91586b09d4f132c45388ab224e22cc4669287269217442734ea39496103249cc2031c69089611280308ab71b7484845238bf2167c2ad8523130224e474ec07523a907e624c92d2828b292c20081cd03a61e0c0a2819483e707e400281f281ab0354891826e9d37036c5e14e95a17e0ddc82c4e8986ee4132742c047270d1c6e387871b0c7139fe0a08e6b8bc2073a5d7c33d065e09aa2a2c5451e6a03645e1454590e6) (ReplayFast.packedGroup 6 0xbec1dd83bf1f123e3c36e8d931b3a1f546cf41058c5a3e3204ac0cb03c6024c20a823106ca08a40488201091a02543ae87670c9208b207ec04112d1025606581e305c2024c20a83af04620d94114808f0136041418880910402123406683bd077e02540e585eb03a6063407d933b048a08743c58567062d025610080fd031e094404a40fd859e03f429685c0859f03ec0c985ad267609163a682f5251608b20f1c0cb011e0d9404982310622033404883bd075e0efc210834107ea02542e080978a2e15c407e4095841e080404b8095231d032e04980cd05f60eec1de83af077e0e3c0f183f50b82159c06541e381260ef41dd823105be04141888091041e123406683af077e0bd40f1818f003e4d8a0f1c5c10afa391c1288e38820b024c1dd83bd180a0d94049823103c602441078201091a033417d83bb077a0efc0478105012a050c4f191a2828712542e14105875e08a418881e7077a0efc28b80fd0ae210841708245028633fc0828cfc8287050c68687d91a11091615683bb077a0efc6538cca843b12842f341e386ca024c11883110122083c06682fb07760ef41d781e301560b3c06492a10136023c24a8497084216248d183f3182d078e1b2809304620c440f3848d019a0bec048874d07760ef41d783bf05ea0f9c04d808f0b121d840f183f307ea10544f18097028e14642d581930b5a039405c928b1799025e10782010e9a0bd48d18097012a08220f1c22900f60ef421088f1055a0b8410e81e319fe33b465987b9199d078e1dd83bd19920ef41df83bb03c6050c1228cac82871f7c0a143e781260eec1de8c04846302441b28169237908b617a88f1170208da104c78b1561033604880cd1b7205a404880cd06ca08244a6825506ca033404980910412253420a8db90b0608b43a688f10e3208c2116c093077e0ef41dd857901220334332822c84a339a40cd8e568463295c31c422f885a12543588638845b0c5c06941e3941a1ca4678411b925208ca066c2fb01260eec1de83af077e0d9408d8cc9199632ec656875306ba30141148cb7019a0b84663844503c624a2066c229196e32b465d8ccb199210841fa8ccd0f7e0fb4066422987e20b2421041e3928a0bbc52383e5043e33348c4856d0452330c09e8ca082430fc41658420823715e417d809307760ebc1df838f06ca046c0908d9f1a7e368c6c28d6b18961cb41708421239a0fcc6d38d1f0ef20942090c11b05f6024c1dd822d024236740f1856d1b15078e17d809307760d941d78d690eee08bc1c7823107e6078c21042319b4a34741be888b11c63b5a117d1cd03c70b846244121845a046c04983bb075e0d940f18d671a6604846b691cd05c230e2090c093071e1efc3b9812083c708b4399811b01260eec1d7838f06ca1ddc1178d3b07ce35043df81e3223a24ec183894504610f9e8e682e1184908be3bb873301260e3c117825186fa222c496823386ba1da2117c09307760e3c1b28251046608ba128c09307760d941fa82290842346c1708c18845f368469083f308420b84626412182424472116c57905f6024c1dd83af1a6a360c6b0835d0eee08bc6c387bf045908be2bc8093075e0eec6b082ef05f6360c3a9838f0ece15b4114821d1b0234541f3837d027a47e2116c57901260ebc1dd8d6105f6360c3948b8b024328bc4a0411b8af20bec04983bb075e046c0908d351b0635846ef87290fa614145c5412186ca024c1c783af0776046c048873302420fd43b3856d084208741568229045a1f4c0f18ddf06ba24c44959217133223b41238b8b03ce358c8de80ff1929078e69981e31a2108b60908767043a1ccc17d809101260eec1d7838f06ca34f46b48d8b05de1ddc3ac85091a3a0df4445888f10ae226c45f89430c021e6c348822d237a05bc0f3807b049108b63a680ff062214a421a8638845317846c741218e660bec04983bb075e0e3c0908d691b4a1f041f4932482431f4c1168941127624b418389451bbe3504699877304620df4688411b8af20bec04983bb075e0efc69f8da31b0a35ac1ae872d0236369c3e38251269d046e04983bf0af20eec6c282fb1b461cb41ae8abb15720d943ae83f50ece15b4210821d1b1a0ab48f1876900f624a40b785832302048408d822f1afa08a46cd8dd11aa1123604881691b7109464a28250888b33246ef8cca84a30fa43bc87b0819b24a4066423191a21ecc0b885c9046108b6399825084530fc4114822c83fb039c0fe80de85f7024c1de83bf0afe16142e042df80a60302167c049018109465c5911d0ee635b2119c7330eee0d743df8dc0845724ac3b44225926224ac47c89990c3e1c1429041e38eee0df498e8b8a819731046258c391886078c0658c4d1276173c4fd41fd896e03220f2c4cb1ab5078e3ea87c31b49032e6258c3918921ca416f4097895a341204ac4ab094a00c2048c0cb02d20d9404983bb0122160c2c283bf077a15e4065918d03ca129412880970cfa078c2ff85a50b3e08c433c8af123361c9c2d18be10ada111403d8225012a07f410e833d08420ab424641fd8ebe0eec0fe422586ca024c1dd80910b0616141df83bd0af2032c8c681e5094a094404b867d03c617fc2d2859f046219e43af85a317c215b411581fd91e21054167409786ca025c131822505f608cc8cd41e58122024c1de83af03ca)) (q (ReplayFast.packedGroup 6 0x86e02080b3101a449c03f904f038e41244a38fc480ff498403f82f1043611d478e81c72092414482a86e10016411c549904d08d2147c7e2421b8016411c17884b709a611cc7348e650dde191c7cb8959261a4e042ab856b043619cc9638a0285e33dd4178847300fe41540e390490016411c7348e6501be415c37786471f2e4e0436f8c471aea15ac103867285e33c7403f9055006a002c823905105e211a422ecdc920990bc60e390490dc236547e2407f9e3a071c03f905108ba03a423a800b208e0bc47348e6512f2136c8fb445d801632fc82342f188c211a458e904c80ff1bd452d400b838e002c82a86e90d0e01fc82884d705e2413c7e084730c8e1174501807705550bc603f905109ae002c82a86870dd20bc423791df18ce41347ba8fc5008e2204981446f88de0bc603f90510016415423c8f1d08ca0bc223cc07f20a2135c00590550dd2071c82491df18ce41347ba8fc5008e252a03fc00b20aa01fc7ba803f233220444038479209e11f423384631e3a477c826447d8016415403f8f75007e071c82491991022201c23c904f0e264ac223cc1c72092054c9309277209a3c7402e823f08d2021a03fc00b20aa071c824807f209e3f040a992610532413478e84691f8a017c6bc8819266501fe005905500fe45ec826407f9f8a118c02384c70852002c82a84c30d0e1ba40e390491cc601ac23c84390876182c30b853d0516412c0ed89470536206c40e884b10c21fac45b917304de14342298685172e2a8403f447988c61c72178d04d096a18ac23e91fa8017071c824800b1eea0bc423085cd1e3a00e411f8479209a2eec305845b20a216ee3708850897b256432389c688f3071c82485cd1e3a08fc01c861520ae1b7c42842f180163dd40e3904905e2413423c8f1d11721b5c8284479838e4a54824446f9e3a01940e39049047e00e404386fb1f890bc623c800b1eea11bc5dd82f1097a02ac312874b085a39a4732814709b646ea005c1c7209200fc2e68f1d151208fc408880700164a540438b53209a0174452904e8017071c82485cd1e3a2a2459488cb1022201c40a884f047e11842dd904d26be185407e904f001607cc28e8a6302a20bf4086801f002604b480745bb88c23c742dd8461038e4124370890f247a413a2e6d26108f3413c0e38479209116ee6e6905088f306347e241c78ece413423c8f75038e3c744b6905100fa118c3b24479838e3c74133804901ae11e48278767209a25b482884630b9a411c93490550de2217c28282990b76412a3b3c1c7165e3c72241c48316ad17360e38f1d0b9a2cbc82645cd838e3c742e68765a4c2413a2e6c96d20a217344a48f748b9b071c6dd8f1c838f1d947ba81c724c641320e3cfc50ece41544b6905108d200ec3b28f7500be071c999881b103a2184454880710ca10ec98790470c1608e4029827b24fa08520e3c96d20a21d9c82a87651eea398c7338299038e182c30a904700a609ec12e8c9d042a075c15182a10de20b8c2e684c111dd173620182fd1cc600ec2658e6700be11a42138199077a412c3bc8c990b9a201c3f6930f244e1434081835b2261173644a85cc8ef322bc45588990b9b23341d6869509d1071e265805f08d200ec213843b1d66229c45888ab224e202c46680cf261e4d0c1f58137043e0d6c4128845038e1a042e693828ecf1d947ba8283098625b482886f71f8a11a401d805f0ece4ccc40d88a9189d1d9e14c86871f8214f4827860b08761c764538ea70e3a22023b2c765209a25b478c90508ecb1d944a790548ecb00d40598b2912da41447e284cb1036380c14c8e59209a39a473287651aaa413a3b2cb29119625b4828890f0dba415a391c6870dda382238ec4dd20a51c4e37190568e23014c061470587ea1e0a322c41d1b6e0fbc0c946018e5a142447b45e58e6a0e7c18245b586ce1d0c461924a8b5b142408685268b5716a42f3415d827205720aac08102a9168e3a18dae8b431d0c1b3919a829b05349954589823e0ef43a1925e82b704e40ad457d8272142408685512366056a2b8c73903de16d41254161a2c605848ad4529837632c2292c60b01f9145e2328ae48937126c70345158c2a28fa282c1db0c2a1a044328e8522a622bc1cc8fa481732cbc70380b9065a0cec3cc40b99c0e11f40f18723067617fc5a585370172162a256d1290f2d12ae0ed93788943004c93b417d81da076c8b080cd0fda206c43180cf02fa4bd2118c05f0461126e26b848d83c62d2a243c7bf16c1110601a844101651116110870888832cac9af44358d4e1efc5ae43ed88d2339a1f3c40905750bee05e80e885bf44ec4dc893c859f267c128c7cb132d091624391468463449c999422d899634e210ec4cb1859083e6a3913a8403119c01a92b083c71bbc703418f92164c020c6c29b1c52251a0bfc81501fa293c28e92f70d3905be2f2840102961ef438e8560828f2294009846f1f2e12643478441088614545d3410587d604dc8c440cd90c2076c8af87eb019705fc97a409b88d2079204bc05f1d6502561a0842081272f643b44091811e033404983bd077e0d942e0812302dd023e06682fb0122024c1dd83bd075e0d941188311041e032c04d808f012a02ac06492a1092a125c21091a307e6025c0c981470b1102561188091012a041404a80cb03c603741708093019a) (q (ReplayFast.packedGroup 6 0x199405140fd885a3f4c2528495086610c47228e4301f9066e0da842d1fa610bc7ea84a5092a10cc2188e451c86066c30583130b1a3f3c3bc8f5f0f62118c7eb8fdd08123f4407ec0fd0a3a018c8e347b1885a4cdc7e947798b1a1de47e7458d84f61ee47af43138336182c2168fd306263d7c0209211033610b47e9842f1faa118c3c18fd71f9e18b47ee8fdb0dbe1bbc5594313885a3f4c2178fd50626118c2328fd719c63c02189c01b092a03143168fdb06263c0467180d71fae3f3c3708a9f0cc62aca189c01b092a10b47e980c90332182c2178fd5005e00ec032843b115a22c4414880b010e08e410882fd1bde3efc189851d022e355c076800a862710b47e9803b085e3f54032860b087622c4405808502a222ac46688a711662a7c33384851fae131c15e92f30be616320cdc1b503363d7c1898fcf09121de614287788c6f48ac8b84489885a3f4c189842f1faa1254017801b018a08541318f0101ce11942428a9e862700bc00d827b0c6d066e017801b0336149410b83130e92121a0cdc4a7092a10cc2188e451c861c940cd87b11fa2374c2448fce8f631d9414386b28337066c7df87b10f7310b47e9878300f91ec6017801b1f9e149410b83110ef33f44244c4091fb9066e7ed8489015e066c7e8806d052514962168fd3085e1ee47ea4489885a3f4c2178fd5005e006c3dc8214833709e47e78825094e129424a849d078e0ecc1e4820307021e2c005819b143228244f08695055e284436189e8836b129c24a8433086212747228e430ef206d47af87b11f7e1224292882506261c9454d83c713ea0e04422c19b0015149624481b51ebe1de42168fd3085e3f542528495086610c40168e451c86182c31885250e4a14743d085bd1b2217fc7ec8fd7099a118c0f544898f623efc2448fdb085a3f4c2178fd5094a12542198fcd0c2a2d3431c874b0e9a1d142de8b4115de04344dd85ff24e63f5c2318b3c8f631de40dc87b0904b10b47e9842f1faa00bc00d88248f6306d47af8779085a3f4c2178fd5005e006c01687b1062204bc28e8525104b085c3dcc23904c611047804525885a3f4c0da85251ebd1ec62448fdb085a3f4c219801b005a3f3430a8b4d0c721d2c3a6812e836b1de42448fdb085a3f4c219801b005a1ec47e68615169a18e43a5874d0f7206d47df47b989123f6c2168fd30f623f3430a8b4d086618e43a68aef0e962d043bc810f037627d23d8c6090ef312247ed8fd1153601b4149842d1fa610bc7ea8495093a1de423184651fae3c0406c82448ef312247ed8fd1153601b47e78b3d0ef21ec43318b4c8f6312247ed8a9b00da3f3c59e8779085a3f4c309866b0cde195c5ac8a6716a20d74110879f9206246a3bcc4891fb62d5436f8fdc80db10b47e9878300d9122654d842d1fa612247e787830f31122624484a5092a00a424e8e451c8613ba244c487085a3f4c2178fd5094e12547228e4305160a1c3b28f5f1f9a2d748f48f010dd21aac5aa801b00463f7437187d30fb23f5c5ac8b49091219a43b3c5850149121e7e88fdd0ece1e547ed87791f9e107c204879f090e0e8c4fa87b1051206dc7e683011f7d1ec67e88fdd083e1e547ed8029093a391472187b123ee3f323d9c58116791ec62168fd31ebe3f447e7840907322c641d189f50f2a3f6c2178fd50036008c8f483011e023efc0d68b1716c21f043df8b5516b21bd4336866b1fcd121e7ee8fd10ece1e547ed879f0ef23f3c204841f090e2c641cd89f50f622bbc2538495051a083451947b18362372a3d2c4a7094a1e2c5b08ab10f7e1d0c5ac44879fa23f743bc8fcf0812107c577879f0ece1e547ed842d1fa6129424a843308620dd43d28f5f0082204c0cc81a10b8a3efc2a380612342121a3d2c28924961e14243479f9fa23f743bc8fcf0812107c54d4487890e2d623bccfdd1fa21d9c3ca8fdb085a3f4c25384950f061e643bc47679fa210b47e9876715761e0c0368fdb0f330a0c3cbc07d1ebd1e0e2168fd3085e3f5400d802308c611947eb8e6d1e011de637b86b08ecf3f747e88fcf083e10245ae47658f3e1e94558406d80da3d7c13d871d8a0a3f321f1c7490639059e0dd81668353130c02881a91ab20f8c0734713823e34a2325c5f90a463ae48e8461b84ce2b521f1c28307c505f6021817c8b9b3a9c84c851f89ba229c72d845c89ab14744c444d3835a1694546870103a5001e07a8006896f119c8f344b580be132c01d84691231120e3bb837c88fb135427884ae88f30f0420e42eb8386352c2cc82ea88df4c1c6a541839a96070c2cc80ed0306206a22ec463114e22ac64588cd0be60af2178c03b176e4c3a10dc0770c95071e37586d480ff0a246f7400b8016411c22e807f209e086c78e800b038e412401d846505e23dd498d8441016608f44068811116622ac21d873708de11f423c905088fb44346f2447988de186c82a446f85e23dd410d8f1d007602cc40688b3102222ac4038b29119611e47e242f19f8a002c823807f209e0bc440d881d224e22a440388b7119211bc23cc21b1e3a01fc82784cf08ca2b9431d81c7209200ec032808704724b04828843b0c16121437786768437002c823821b00fe413c36b8de7209a071c8249051098e3f141789127119244ac370846f997e4152178c1c7128e412210dc00b208e3dd410d84832099) (ReplayFast.packedGroup 6 0xe4c1ce8db0861f2b9c3eb8ae286134814015830e82ab0d4439c81ef061215c443b8327234a05522f1c72d0ed1149e09b83e12311056e284815b11aa149a0b9cd7f0f0605cc64d836d0bc60f0c1e083b1077638046758dd51b7a042423e886f060e120c69783f318fe1c1421042c587e20b1421047838ef21c1463f4779871e107a2c4c35102121cd41d189fe89ef088c88641738b0a05cc6de8589012215fc0b189c10b8105ce0b984f71a920d3c3bc836d0afe10742b98df3071e37d439d831f0d83474c43b417389ee35241a785851bf20fc41f983ef1b5a34bc6ea821f0afe15cc3608df31bea05cc3ac88e889ef16146fc836d0afe19a432e85731be637ec6fe8df50f0613dc210478387e20fcc6d688471a5d1de62bf8df3021e33ac63f8705083e0f046bf470585aa35fa360c137027a326c2b98df48d730f2449c45e3a6a231fa27bc2db18fd068e0d18dc689e3020435641a3911a21040d1447d86a237720d2c88d1082069442281a2817f043c08589b2802b005405d80bf0dde1ae4055847d094a47bc382447d87ea0b84210836906621d740f186c1004636ac073401587ea0b842108369227a13c48e784f7002a11f438286c10046006c05280de88fb0b841fa935107820f0c89e842106d20db427891cf09ee005423e85e309f2164223ec47d094e1b0200ac01d002a02944fb447d89f2050c23e44f185c213c40724761a03621147c246ad8e7207bc3844651a35624ac5b3461d8eae088c082454787be087c1aa92488a6b1a1c37486ce8967164c2c5876d25b909c629a8547161504c62598130800b0a6c6168681000a000413891231279163630e86fd0c4107d602381f48a670d448df45258ec24be226cc2870d5912262658da8841f1b8410743fb87f60e32243c4c90bea10660598a1b2601104e374929887f347148ee852d00c50e1614d915c86271d843af8458854b1bb494c4297969e14cc56892e2850b0ccc19781d2836b043c18f419b871e0e1465c409f87f204a2036c42d1fa6023c04f860b036a0a5c7e7806d013e182c047842d1fa6066c7ed82a5050a3f34023929d10c90a96036801b19790a5e036801b0f723d7c07ec27f197901b604f808f03363f6c07e84a7092a006c24e8fd1052e1ee40368f5f018a0b241708a9f0ca21b4a14bc41f01f90596180823f22a1027e0cd8fdb01fa006c011802d054a05947e684131fa20c4c556806d1f9e1064552829706c20da45808a7b060208fc7df8f01024e02f404f4413854a104c7e787b91ebe09fc5564413885a3f4c0cd8fdb011e05947e68865115e011c1528aaa86270a9407e84a5005a0fbc1f98b27032e372a152c42d1fa6066c7ed86151f9a059607e816504ba107c2928f5f050a12220b2c0fd005e006c10a82170b1a4d4a047c19b1fb603f42168fd3085e3f54017801b0046119478082a5062618547e68abd04c60594047821686270a940cd8fdb0f063f3c7ee86df085e3f542168fd308c63f5c3778bce854b10bc7ea842d1fa6118c7eb878308ca3c0407e841f08c20a920cdc0fd085a3f4c2178fd5094e12547228e430336118423184650f063f5c780841f0dea1d9435582a58c160c4a0cdc42d1fa6066c7af804124220a9437a8412854b10b47e9819b1ebe01042178fd51fae131c15284d90827182c0cd8f5f01fa10b47e984a7092a1abc35583c300fa107a152c42d1fa6066c0dac7ef1ebd066e07e819b05060a2c20f419b803632f400d8495018a03f42538433086212747228e43090e107c17082c90d5e1d14392877b248903f63bc80fd085a3f4c0cd8fcd036a1ec44128fcf0f2e10b47e981b503363f3407e877908261ec44128fcf05060a92412c1db056a228a152c01b054a3f5c20987b10db61de407e84a7092a10cc2188e451c862ab454f86b1223e1d1433384f50e4a3f743bd8bec902f129c24a828b10171d9435847b183363f340ed8413054a3f5c3bc80fd036a10b47e991530dd62f3c55986a917de0e7c7e8828b0f623d7a209c77901fa066c7e6842d1fa63f6c43288af149e104c89d4799873e2c22209c6db085a3f4c07e819b1f9a3f6c43288af109e1de40238aab03ea217c7e782390a0a0a643dc8fd105c609fc7af42a58ef203f42168fd303363f3402381b5087622bc527884f0f32202c7ed81f50d02217c1aa8e850d2e14141ef821f054a219c209480b8f323f3c3bc80fd085a3f4c0cd8fcd008e10ec45588cd085e3f5426381b510163d7c9348f0126ae243c3f28fdc9017066c7e681db0f323f3c3bc80fd085a3f4c023843b1162205c0da8e451c8602dc8a9819905fa0e747e882810eca0f623ccc42f1faa10b47e981b50ef203f40cd8fcd008e10ec45588cd223622bc42781f48ef303f42168fd303363f3402381b5085e3f547228e430c1618547ed87790db61bdc37a8fdd1f9e3f5c20484c71fa21d94359828b22aa3d7a3bcc19b1f9a10b47e986151fb6182c07e81b5094e12547228e430d5e1aac3b28fd11fba10243cc8fce81fb066c7e681b5085a3f4c2178fd5094e12547228e4308c61e0c7eb8fcf1fba10247e880fd0c1618547ed86f50eca1aaa07ec7831f9e06d47ee84091fa210bc7ea842d1fa6119478084631fae1184189877901fa3d7a3bcc42f1faa10b47e984651e02118c7eb80d913150c4e00d8023093a03f47af80d918ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec55845e5869a1792485c4a7093a1e0c1b481210db123c64cd89970fae25da476cb7516f21efc5be48e9861e2b22458c4ef151522b63348210911b2b7c57187d315cd1e6616a8636853f0a7c5f144ef94ce1f5c543429f97be1f5c5a841f7967a2dd43eb8b788147129c37b8e09014503664058bf317d61f2c5aa40a38dee129c24e9313085a13bc4ba86f7094e12542198029093a07dc0518fa905060362051c1f709de1bdc25384951ba601b4216829f05063e7444686ab01461e64426c2d513251e665f788d516aa492c3cc40a3885a10bc7d384a70036008c24e884d11aa199c32786690da60b040518ef308ce25ea426c4a7093a0afc16a86d30c9e18da14fc42d12ea129c24a86f70d6210c435789950ef6127429a864f109107de277806d053e10b4253849512ea10cc014849d23e210b484b842f21ca131c25384951ba642fc01f86f7055a1aac30581f70c4e03c445688b083ef076c01f842d085e43947688ecd055a109403d8fef00d602cc4268815101a213c89387e903ee2fa4943813b069e0a84151924891a300d42338280902f129c24a8816853f10b4277849d092a25d421984a7005247c414f4849894e125421886af10921dec4ca429f815e10b427789750dee129c24a8dd300da10c435886ab0c522654474832111da234443580e1053d238e252849511c523b603684a5092a006c011826711da235433380a511c715fc47148ed84ce006c01182d51e0d23a601188c300da23442528495003600b429d809f11c716142de486b894e12941b6886b083923563b58bef17d61f5c5aa48d181c218dc4c948c384ce495245cc8b917822f143e98bbc917f286450887d3142922e645c8bef0fbe2fda45cc7d90faa2faa458cb6916f21f645b848ad8be628a2446c42d09de127424a89750866129c01491f09117202c5f987cb17d5214657e87d11629212655f8ab30f8e2ada40bc433005212748f8480b90161f3c3f08bfa901f203c3e787db17fd203e5f987c517dd202e5b087c716b1202604089d68ed71dac5ae87d316b11dae3f087db17ed1a0e3f08bc08c6f265c3e9899a89df1bdc06d445d81d2259a122c4cf00090596072896681b712745a54089894a2142036c08900da059406d842d0036008c7368245214e119479a424580fa429a044c0891f1d01b60448f8f2122059421690a70082252c0364165885e42ba06dc0db2169040e3a4821681b70224216842f1f1e42bc853888d0d0601b2044c45d011242d206cc88b0d5d022625384950036059404484ef01b2036c20f828b1d5e0f1440740d9892a006c06280c31a8635c2044c16501b2202c212842f0c6e0a0c144828b212242748578f35048a420c032803b08ca08fc18081db03e2212442787e9101222bc0448103087118de0b280d9092a006c06280db212218dc37a8ab305660ad45488a59044e2ebc155463782ca1bd440b44ef953613bc0b286f516aa205c3b584a7093a0a0c84887850c6e2bbc4568a6705622b241fb89cc915b38d41b19285080d22865898b1913ea07fc1cb893915dd13be0b28b1915360a0c3b5909d094a1254014849d12ee02f44fa81ff112a0e5c57782f509dd203e37a86b08ed705941458a9a8c6f427458983f9894a00b44fa83a30c6e2d720b2d0bb02ca0fe4304909c87f3202c64f909101b23cd41fc842f215e1194242897a87f310bc85780d91e6a202c23284a5005a01b4739848506ea365c54f80bd0329059606c880b085e203c1fc909d212242bc85d8f352106091401d84650c2a05921fcc80f21220fe4230849d11410fe606c880b07f2011c9168f5b0ed640321fcc49508663af475f81bb0bfe0fe2407c495093a036c5c94545a4ba2d02122c5452049036606c8495093a0912405c42d214d117621690a7101e4244405828324d210bc26f9389094e125479a806d007611746f6843a88bb10bc85784a5093a3a9c22e90b8914b480c10a489b95360e4454a480ba1763f7421690a7085e42bc263888d101e4244253849d113644ac40588c8913710b4853888d085e42bc4079091094e1254017801b093a1b6c44088a710ca420c48f825d04f6085406b860b18523cd2407c42d214e10bc85784c7101e1b6c89588c9224e251c7ee4895894e12743af8341068a1d7447f488f892a006c06283c10185203e4078fdd085a429c21790af098e2234253849d22562204464480f901e2236216842f215e118c853480f885a429c21790af0dc2203c40090ba902f129c24a862d18d5203e1218033094e12542198029093a205c8f9880f11174a643148b20902f1b8485d480f808e079c12182ad0066129c2198029093a205c8f9909d083e182c21d88ab119a125424e8029094a13bc15e85f30b7a170c613874b017a0c8414fc97713360e7c4b74243894e127498941c5847a090c01d84b5087210ec03584cb0dc24b043fb8961255e2324466875712460a7c89388b3100e4b5c48381c51e411fe623187f925dd202e37888808503203c5b9420b894e1254140880a83ff27d458c839b16b900c60ff820b0061219e199897c90bf068457f4851805a06441db8196838f1a1c26b81c6908f00b491548258b7a04942e147b989924e122d3c8df0b4d027e096809f24951ec63bd8b328f2f043423e478386d20b748e6470588061b6c15a8a688ae3406c0d08f84864f) (ReplayFast.packedGroup 6 0x47c08080a316aa0ac4564858d0eca0cdc19c82aa8b1b047c5aa815f08d60a1c49c8101047201b42538495085a006c011842f16ba1aac3ec88090cce2d244a685852182029411f8f4488d7047c54d415f823e057c54d4289805e006c8ca415f81460a24146811f08d62d740af82890202028c348806d094e12540f3820d169a1aac2c688fd10ba22ec56489770d962d643ea8831169201ec27c88f08d97129c235849502be083435586550d9522ee0af820d094e11ac24a86ab0d7e1b2e08f815f041a2d3408081e70d22163447a918112462d4232dc23316b111ae0af8939023e0404348806d0d521a9c5a68b5505621b8c4ac8ac903ce163447a88fb230222ec4918b510d9610d45b0865b0f9a2cf45a4846b0b0a02044dd415f820208e40af828901460a324b4c8090cce26ec4a680a501023d12144c939023e040403684a7092a10b421782890dd22d541588ac912ee02f44fa895915de25a43558b5d10120e8c4a690e492d31294216802d0d521b1c9158b4d163207bc74a495980da129c2198029093a0bd492588d510161aa43ae91f2864731f484b424f82ea4182124c24f064609224a6cb5d00da23545aa864f0fb22d444a5cb49128b112c2b58b449273028c216908690132cf4404866711a9228640488d50cce2dc2404c6630cc207da08fc42d0146047c84341c790122de208fc1c70806040411c806d086610b400d84310046102415a9093114224e4316862920f2468411f8f2b023e23545f786670fba02942c28bbc823f18a4316801b0046198c35280a507a20f541b2811f233524e6253849514652286374880e902f0adc5ff87d117890ade3ee87c51791089e4a28bf70fc62f120e3c42d038e3a447468764831710b40c587651d86388c11f8eb6838f028c036842d044e424c051806d094e1254219842d0052127420489c683173b04710823f1d69057e017801b0c5a085a080c0a300da10b424e818b038e22840af81010aee15ec92789750d65040615b875b102e0404537866d0ce219745c68b6317121f942258b830ad62dfa15bc73d0eb600bc17a87651562492c3bd862d056e16d454786a70f9e2a0a15bcd8912d104063ad873d085a127415b865d0202089c558877b0a69089e76084091d9d040611381010ec9205e216842f1db21d9440b42b78eb610b400d802d14c224e453b8585135204b408682b7081240c249cc7e50fa22a0c3618a8e856f10b48198e5d0ec90ace1c8810d2065057e45081c703161a4403684a7092a0acc15b86c30d960ffc35786750ce649ac35c85c902be0d643f187e1177a44bc2ed8a49174a04f442c888b8aea2e320afc5c917a62fac5ef8b0d0fca180c39c8bc10c3244bc2ed88f5149a2ea48bb857502be2e4215bc2b31142252c036880b0dd2129c24a86af056e2faa159c8a1038e252c03686a31116071c0c5842d08621d741ff877b24d60acc4ca48a19296228454d491986be3872450c94b14ce071c036849d0d4e2d54450880b0cba14d2450c94b038e299c35c8aef0d522d3439c818b0d2210b43ae86cb07fe1dec5a8926b0c061864475892b16ce2d6439e8ab105672cdc4ba41c7929601b415981c70dd22352438cbfb0f8a2fda40bc42d085e435c20490e48567252c036881714cd062e4a5806d0316299c159881795161f6c40b42b380da028c4a5818b14ce21c43ad8a5d085a1cf44508a830f9e0acc5478ec1123122860c5894c90e3299c54387e1102f1ba454146b38eb6205a21acb5910162d8421a8b54856f1f5c3e58bff0d4e2fca0c5c94b00da062c15b8ac90d66071c47446b380da1acc574875d094e12743b281e315be1b4c3f0865d15c51ace3e787cb15be19b457142b78316252c03684a7093a2564359926f056d1ace051842d0eba1d94760829b1c950ade40582b710161acc3e58beb0d4e2ada359cbf30d4e2afa0c5c18b12b1071e25384950cda19a4355418b80da028c4a5842d03160bdc3c288d70f020d04558873d10160e144c482b68317062c71a806d0146252c0e3842d0d66424c216889b13122c62359c0a300da129c24a8433085a00a424e8385139a22821c2c42d2125071e252842d005a0a344b486b315362adc71a87e30f961f845548abf0f0a44bc54b819711363a5486a8fef070a3e720c5c94b014624e43c281c70c5a09840c5826300da129c24a887112f21aaa438c2f7094e12542198029093a235c1a091f08317129c24a802f00360a240648a990432062c438493984c218b44a580a300da00bc00d897d12720a2410c87491bde0c7249cc97d04c618b425384950dd21abc49c896b094e098c24e86d30cbe037c66b49cd88123b044e3cec323e126e684989898812421a4b5c42d01c625dc4c9896b12e625bc159839121a925f6131862d094e125454c86ab0dea25e633688f181c623c24b6c99b0fae265a4acc4a7092a127437486d30ca61aaa359c4a7092a1ac433286b29297252c1b480a312b210824b4c4a7092a19b433486ae92b312741f883f50dd24a6a4a5c94b129a25a44ac849d12da0fc494d496d814610824b4c9591296028c1fa841b078629624acc94b01460cd41968765083d25363538a589297028c03686e915162a0c3e987c1150e269c547493b929624ec545494b95060da45aa49458fae1f745e0494193a61f5c4dd493b8fa62a1a496c75d1233)) (q (ReplayFast.packedGroup 6 0x252e336865d0ce22d545a88b3d0fb2252a4e6c1ef15360f1c57749c788c202d4051842d086210bc31d844b0cf22d1438d8a1e931328c45f289ba92fb00bc00d86610cda30c24bcc66d042d25ae225856b174125663a68638927301b405a88d50146266c43dc0bd10f523d646a83c7085a424c4c482d9133521361e3924a8f4b0434225903a8b5b10cc21687a482af01b4219842d003610c40118157041a19a439f8b1115161984333880f17de46843f282b5166a2f141c88585038e02947a082791e75055e0f3802f00362f5c0ab8b11042e1ce44268bc50aee2e542c289d7180221dc46d856b0b5a2eb2426c06d10931f943368bee82af079c03683c70406168c6748a8b01fe04944eb8355172a1cdc4248bc50fca2fbc3358655038e2f8c0ab8bf525d521264eb85810ad6071c0ad8bac8f4b1cfc31c4645886610b431c866920b90ace05a89f500da1294219842d086200b432282b3142a1f8c3e587e1140a2874508875d225e1dec0f1819100c62ac458b874913e227b41c89092856702d44fa8645014601b421984310eb60acc50287e50fa2284450e879983c6018c3d842b3816a27d4322873d0eb610cc216801b086200b42d88585025227f44d185ff12ea018c55885a30f0227b415989f08c8b01b425284950b8628642e287d70aee28522fdcbeb17e61efc5f7459d8f922faa1d9c64f0da5050e25281428423397403141658aee04a205ac0b502ca2acc05a87a502ca2132081c02f00361d14081414f96b619d205ac5fb016a05942538433085a10c424e8975262621240a7836d00c610720a7c0b502ca10b424e84a7262625d4219843100c605940368849093a129c05a87a5005e006c011802d029e0b5415f86d524d617e44cb87df1309053e3d2816500da212457d80b5029e08442db824395521f7c55b4211894a10b400d802d11e248ac093876113c9053e1df9156816b02d41b08165029e212420e83bb12ce12541b08165109210741de801b0776032424e84a726260bd43d2802f004608a416d8a371b5603820a7c0b506c20bd43d28165094a12540178023093a00b447a875b0e862ac42428243076621ac27d822905b610541d783bd0b0a15ac0ca81cd029e2fc205ac06d016a1e943cc816500da1bd405ac0b50f4a0594051842d06da17ec2ce90a500da1b74108459d894e127423c82bf0b3908460b287a506da129c216802f003612744b3822905b61b4c108864f0316430a2fdc16501b50ece24285fa816b0ecc05a88f487671e94478806d02ca191400d802d127204bc2bf88bf076622e249cc7a511e201b421688f50ec228643ec8585140919163d288f100da129424a842d003600b409388f5016a1d8450c87d9140a0e062bb85c4816b0db43ad84a7094a125424e912d0c8a0e0405a48f58f4a059403686f50f3201b2478c4950036030c16a80c88f4b0594051806d085a107c3d28d7107760f0c424842106da0dac45f908711e21b7c85248f1803600b4093842d139e2c24084901a9093129c24e88488f4b0594253849d0f4a1084424c3f10b391e9620f816500da0cd4196836d08d61bd655d8629956e1f4c55941658036059430c82e1083e32f40b2861905c2107c31481e300da129c252801b004612741dd83b107860054080878b09f21bd409084210db249141a086590cae2ac43a880e70af2029237ac3c3002a040427c82e1094e006c011849d06620cbc1b4836b05561b6432b80a501cd1b2e2fc81ce8d4f05d4005446b886610c403141658c52140420f806d094a00b40b28d7107760ec41e1819508d6039400a84f90201059637781648a030b5c28046298d4e18a416b89668c530db409086550c511a9e1b681210caa0b84314d1cd1675186624a801b111e031416b841e8b1b484c59d450185c2259a235c42d003600b44cb899b12ae1efc3b0899f024e0dac8e644358bc2292a1d9c42d0ec20a2600d802d024e15e40974243892a1274280858109fd062e4ea8a5882bf0f5c1f7842081471ba4051411f997a03a2080c101023e2f243df8bc4823f1f243ea8bfe82032fdc5fd87c3178102d63b68ab08147047c051815f06da0ecc253849502021aac314815f023e1d6c35880a31562062c1b684a7094a276405a841a83170db4253818a82bf129c24a81010d5618a408f80a30862057c21a828904862652144c289083d10d608f80a307670cdc2104289894e1254358818b876212948e6878a82bf129c24a86b1023e028c036842d003612740168335065a0dac1b08ab1083e0f041458381024e1d8445f410180da057c0c58101066a0cb44244101823e24e40808ab305622a4411489668317129c24a815f0d5e040411c8289023e24e4051801b004612741b6864f0cce2acc1588a911406484c89e80a50315057e051811f0786040411c86a91f32129c24a8433005212741d9929b02be484a1d9c10104721aa47cc811f0786028c2538495086600a424e83f50836057e19691f0823f24e408f8101047201b4235815f086a1ba45aa88d505621aa49858ac882bf057c2358287071e047c080869100da10bc3ad858d03c61a9c35286f50cd619545ae8b4d167a2d4411086030d961cc430c8aef11ea0ecc1e387a523020c1c58c89f5158a120c22588bb946205bc5a246cb885a10bc1a7873503de430486184670e1116363ad815f1272) (ReplayFast.packedGroup 6 0x23d455d43cb80da16dc1e5840e85a70a5410382b3014601b41e882d30b6e103e3a491e50ff90f461e38ab685a701b405180b511aa18841594295840e0acc05a80a300da10b414a840f0a42235485283d117ee2c343ca8ab705a642fc0f7887511610b4e21681bb05a61e9427743d1881e0a543058521056601b410382270b661d4405a88d5086610c43eb87cb16222ffc8d08b350722214449c83d085a70b4c1484851885a42fc0f78a8b10ea2aea290c40f040e0acc03685b70a421a0e4268683177921363f287e317d514860368207081e0acc2db87fd0eba0a54219842d0862078c031884d0fc62c3442881ef0a422adc43ac2d3137121462169078909b078c03687fd0eba1dec55887270d862bf45e08ad3109a29dc0f782af164921363618ad303c61d743bd8ab10e4e19645dc82230cb22ee41a6879e8ffb1ff45e487cb17811ff63f187d117f5148653b87e3150d103e10382b3014601b420785b70a421c7c3d881ed0cda29dc3e88a8e83db028c38f87b1056616dc103806d094e12740f687fc90932fcc3e88bbc8ffb2a0c3f28a768e3f1d6c219842d0862127432dc063091b12344ba4521881e1cf415985b7052a182c10380a300da10b4290871f1d6a1eac1e689d48a431cf43ad8433085a10c40318ab10f621e0442881ef217e0e4459187d11671103e14a840f1622148421687a51515148639c8207069a0acc03684330862196c2d98b950cda203c2b58bad0a12148446e87ff0eda238c8d089d7166a0e44279465b80da21245e2440f852a081c159806d081e196c051829505661ff454a887b12dd1ff621687a583de41e232dc7310fba1f6c5848bbd0ad607bc2d98ba50bca2e342848a16881f0a54398820700da1f743ed82b30cb62c245de856b0b662e945c685090a4223743ff840f0b0a273a32dc2950e62081c03687dd0566028c21690a50f1e19b45308a7705da16cc2b58a6f14e61d64284852111a6237448e87ff0c1e179214ac207056602d4051806d085a006c016842f0cb60a543cc85ad17ae2c0453d87db0fba2f3c5da86590b6616042b58bcb0b0a2e1c5b58ba1139204b43d2479991aa22c43328bd70fae2f4a32dc433085a16dc32d85cb0d2b2ed43f18bd28cb710cc218875b0b5a2ed43f287d1179e1e645ed4295840e0acc051806d052a2f5c58087db0fae1f7439a8bcf17a62ed42d9856b170e2e84284898b0a4221ec46e89d50ffe179214ac2b3016a028c03685ad11aa0a54310cab710f6265a14ac06d0146081c2d682b30fae24e455d4207816a028c03684a5092a10cc2168207052a18e42d687450e9a1d2c4048b5916ba235457785bd0f7e19943268b6716c2299c5a889290442271c1dbd1810c810a5610382b3016a01b42198431169a0edc0f1862116ba16dc5a4829514ce19643368b5116b21f245b0875d0d86018c564869504462bbc5b392ed12510a5605a8b4d0c422d7421683b703c6081c159843308620a541e6879300c6275475b4295816a0acc3108b5d0b722d0439b85b71692081c34a8aef03de0a5432d8b58852b10b410380b50c422d7415985b716921a5457781ef217e028c39e87ab0f022c6444d842d00360a5474a80bd24f11a5605a80a300da1d2492587ab16b21dec3e48b608c43028c21683b7214a081c15980b500da10bc39887950f1e2a6c34a8b590ea61efc3ea8b61169216cc5a087fd14ce1b0c1ae8ac9043e188485f8ecd0c1e07bc577871313761da4494892b020a180445d47fd840e0acc05182d30ffa06ec14847fd840e0acc05a80a3221625da34ac0b5014610b41db90a500da1e5410382b30d2a19b453346958c4210b485f924b03de2bba310c42d139a41e21dbc207056602d4051806d085a10bc5aa83b716ba235434a90ef218e188453381ef15de213454d4621816a252c03643b78b6e2d243e687df16c22d643d883cd1535081e159802f0036081c1db87fd0c420f2c1e682188ffb0acc10383b7071e02d45a6879315de1ce43fe897d16b11e4e1e38a9a876f02d41038b4d03ce0acc051806d085a0edc5ae87310c4242943ca8a9b0f262d643ea8b490b662d043fe820314ce089411947fd969a079c017801b15de085c6b2865910ea2d4447c879b8c06187a3c9c3b70c42081c2528495005e006c3c985bd0e8201844bc4793885a10bc03680b5076e2d740518621214a1e5487286550cd62d444a28b3c8c4302d41038b4d16ba1cc40f382b300da2d5446a87d90d2a2d242b585b3168a2d0428486210ffa23ea1dbc207056602d4051806d0b6e16e45a48b41076e2d543e687df16c21ec45ac465b844a2d9a1dbc0b5169a1cdc0f380a300da0edc5ac87c916c208943bd8b670f561d2457743b7969a1cdc0f3802f003619b432a821716a2168c30180ff0c3e49441924207856602d4051806d040e0edc2db87450f562d243bd8b610f9a1f245aa866116b10ede05a806d085a006c011842f076e235433488e312d2299a1dbc0b516ba028c0368433085a10c421790a50f2a1e4c8728ed10c62202433286610c9a299c5ac8b510f7e1f541ae822108962d845a48b45234205bc2b689891631081e0f382b3016a0e3c4ec83cd078e0edc13c820716ba2bbc58c8a670e6a1ddc1a7830523561ffc49589430f36278c4be865a93c702d4036842d085e2d5436f8809129a435a4ecc0b51535))) (q (q (ReplayFast.packedGroup 6 0x2354852878f0f2a1dac2528495085e2c641698a3102de1bbc35d8b4516a217140e8842d084a10bc83090e5212e05e4225844d1ae507460818199016a055c1e9822516ba01b45ac87bf16c2028c21690a50f2a1e3c3ea8b49031e0b4c51884010bc21ef43878199092a14ec0e881cf1a560c52169cb19034b05d40d2837c844b01b405a815711aa040c0cc84950036089406480c305b20b4c21689b885a701b40ab815b02060664113818f044a125400d80c9222a02d446a80c305b2028c36186bb053e02bc1c783d31a560b4c38787b7061d0c56199919a861f0c3c111842d214a0c5415787991162246c1b18901233620fc07f81a6862b10b4212842f20be436c86b8fe905f71a040358ee085a7040c0cc80b507a601b446a875d03c6129424a8ab1052b1d3c2e24225820606640368157044e056c0c79115052a055c0818199016a0f4c1124295820606640368157044e056c0c780b511aa028c0e881ed044a0f541888294856f12540cc84a50b890a563788290844b01b40ab80b511aa10b437889b883db10cc2188b17062a46820c7c4a5005a065421a819082b721c43eb87cb17fd055e0818199016a028c03684a5085a00b40ab815b05ea1d240f68195125a202c0c782250f962fcc3b08199092a10b400d80c901860f2416c89b8844b0bd43a4892d0206066405a806d092a006c5b087c916920a5406486b90792299c190835d0b62079c1068b41169a178c3968224852b00b40818199094a028c0f6819503a310b43b0418f814607b408180b500da0bd43a4892d101600b40cc84a5032a1e34216801b03a22d8458c87c9214a2d242d88129031e0f2454d418f86ca2d245aa8199092a10b400d842f233a0a54064916b04f613e419182b720ce417c263818f22f10ade2168425085e05e474490e5098e1a045634295885a0e1438b8f8483a30bd43a4892d085a1f2c59c839321260bd43a4892d07922afa0adc1030332006c01681d102b508463ae877b03c62ac20adc0b504222bbc03680b50206126c0cc842d052a2d843e48b490b622d04087815b20660e5c1fc8b18852b1dec3ae8199094a1254219842d086200b40318ab10e8e2d042df810f225e40cc0c88397162e2c62108c06d08661f8c3e587e1042216c43fe8bbd0eba1dec0f188de8423040c0cc84a5092a10b42df829520360664252842d005a08448978191162e0acc1278aeb021e2c7a127c393049d0ace515810f14710a562528495033216fc219842d086200b43d3815b04221d7489791a100c606440f18e71149205d459642119732043c58a415b886610b42188e5f0421055e0818199016a01b4219842d003610c40168b5902ae16c45c8815b161a04bc1ce810f1cbe3974103415b820602d45ac80a303da056a103c063206507b63a48781076a1eaa0adc42d16620e4c84983c9156d055e0cc84a5092a1ff45e0875d0ef621340f18ab10e8e16fa081c0b5014601b4219842d08620acc103829502ae056c0f685b70ffa1d743bd82b7178221340f180631562040c12e89b8856f01b405180b50566081c14a815702b607b42db87fd0ef61d742dc81e7086610c41ac87e30fc22ef45c181e30e5a018c4ee8695044a1da20f6c1e7085a00bc00d88d5044e42942d981ed1162085c82e83550c9a0a7c11082b70fae2e54588872d192610243fd42b791aa2c345c88bf70e661e54384807b132e13e416c82fa83db23543328659053e07b447e88eb0ffe24ac15b8b0d0bca2fda15bc7d716ce2c420f6c1ed0fae2e545eb86030e5a187a0f6cbd317ee1cc43cd415b82b6028c03681570566081c1e58295040607b20adc0a300da055c05a82b3040e0f2c14a815b041a07b655d87d7156d056e46a802f003630c410a842d13720b644b64157852a081c15980a300da10b4017801b05a607b40ad90a50d6a198410b82b70f62055c3ca9092856f056c15b8581040e01b4159802f052a07b400d86b505a616dc0ab87c516fa028c21690a50f2a16cc0f1875b092a10cc011842f0e8633a455e91090c4d0ade017829503da006c0ad86b505a6079c10382b300da10b415b81570b72198410b85a319d219ac32a80ff13720b6419287d1133d0c965c18a7706aa27145b48bb9064a0204110859711b1056e16982070566028c036815b0b6e1ec41cfc8490fca1f3c5e4415b83da0a540f38207056602d4036802f0036056c174821702ae193c3ed88e317ba2c244e78a83114208841a6839f0e6a0204384415b80da081c0f682d3052a0acc25284950e86168c674806101fe20942b58581078e08340ab87db179e273c5c68a83174a2dc439883570102056a1e3cabb0fb62aca0f6c2d3052a1294011849d047219b40f683c71b121d0c2d1806126c209745a592d508b90f1e036866d040e08e40f68669052a079c15982e902ae1f6c3ee83c685a70f44103806d05661c7c14a82d305d2055c3ed838f03ce02d4017801b1862193c471897d1142273c5848a8317ba02041ab873508890f4614a82b312fa19a4103806d05661c7c14a82d305d2055c3ee87db03ce0f1e5848bbd179e1ce42f285b30ad621dc5c68ba511b6467a174c02f003622b410c42d38e3e0acc0dd8295016a008c24e83c711c625f45a58abd08ba097407082e8852b0acc14a82d3249606e42d042d3852a081c15980b5014601b416987d70796) (ReplayFast.packedGroup 6 0x241c38580ef05da0bbc5658af316360b2c1d79212816b1eb401380a300da2d7405a87c10aee2d545a0815b8cc216045a68125886e2cf2013c0a300da100c01387ad0f8a02d40ad880f0b0215dc3308b7902472e5421b8bd6804f009c5ff806d0246100c5fb8359024a2f5c395890302b3235436186bb11d203bc14f4125824a01b42018123004e2ffc36188d4824b01b42018123004e2354326829f044e2fdc1ac812502b222c40ae81f7014623a41578abb0346093442e893510a6460431e86fd0ed1068e217846908ca266c27c82d921b9057646a8221043e0a7c35f88e882b301b433288d4824b048c03684030cc62352091c02717fe01b42198431024619a439f864f0cc22a2c8d08be3044a2fbc1aa82b504422cd43ab856b0b0a0bbc1ee8bad13ae04e48c48853049a16040e34123804e028c0368bd7024608942c08b79086e15dc5ca4123804e2ffc32a8be317ae028c21984310cda19ac5458b79086e2e543a091a1166a08843ab83dd05de15fc4eb8357010215945d6813915c20572081c7410245009e03680270206205c361822482470d9c092831d12fa466a081c0270206056405185770346048c2c086c3040d048e0d1806d0fb6028c1278122834701b43ed8403086610c4334873f0c9e1614330880f171a2a0c4e78bdd0ad646841aa875704422e94596850902720bbc1ee832b11ce154422588a0804f040c0ac806d0fb6028c01381ed0aee0a740d1880f0b02198410341a380da1f6c05184a7093a15ac21a81570ee216142c081a30c9e198436941a383462dc45358b6316d62d9458d86bb0e66142417782b3972e2db20d1c24f0d760acc21b8ad714f62f2c4e48ba103462c9a159cacd14de2e244df8b7f163e068e1578757010204e40d1429d8b0219b41598b70840f2df45ed8437173107b603687dd085e205c1128ad302de2e74336806d044a29dc1aa821f055e1954330866b17722ed45b4830f089615fc31f89c5120e21746f140278206056403687dd004e08945698a410cda29dc157806d044a205c21984310caa19ac5dc8b690eae0c3c2bf8741138a468409b80811646068e1778546804f040c013815900da1f6c2198431101e2b7c52485770ad60f7c5c68ba50eb2068c5e786690e7e2a0c2c291a106aa087c15789cf165a0bbc1ca85271e1d068e03687db014610dc091c58116e1009e0818159014600bc00d8023005a160409189f90cc2009c21b857713f9048e08181590b02048c33681a282472a7c091897a834715dc05181a312fe10dc330898a8347160405184f903460b64330857703932ab421b8aa28347006c011876701cd05d65b6865914d5056603687d70806285446a8227156e265c091c4f905b239d2081c06d0fba1f5c201801b005a066408180ff02b22354113815b031e048c09389d3025207b41ab8b3105de0f742b186bb0d862ea414f8bbf056d048e0cc806d0fba0564113815b031e100c46a80ff07421f5c0d38a4d02ea0f840918567161a081c5d482ed069a37745988759027a21bc8d58a4b2312210c44f86c30b920724205829d11d105d607f83a10332006c016812f03da2cc41ee8175034505660ac857f0b0a161c1878b6882b303fc0cc806d0866006c218802d242a04a42bb857b0aca205c11289c513562e748d0865506ae29dc3ac813916462ee4110815905de0f7457042b791d204e41118b9a840f03fc1d08199003600b45868127069a37744378307090629340d3c4011cfd055e20091188207040c19282b700da1f5c0ab82071619055e03682270806055c1d0834d1bba21dc420806d0fae089c0cc815b031e069c21785f90ac6162420890210a962ea218ac4a5092a1712187c0a300da08945c1866105a710dc5da42b3814619a4336824f979e10dc5c641038332040c169806d0fae081e0cc806d044e056c0c784a5092a10cc21885c50e9e468459885f9001605d40e68a4c82af15e44a04103833201b43ee8157020602fc2c28afd021e2e0a0abc7d70806089c5868109021e25042bc8b90817f02fc57b8109137d040e2bb81428147040c0cc815701460b4a05ac81716c22d743e18b4881470ccc187831502ae1d6c0818199016a028c03684a5092a10cc216802f003610c4016873d049e081c24d8ab100c61e040ca82b30192030c1b2866d0cc20b64662438196c22c6457789bb168a0e5c08485cf10550d961cf8b610f9a2d52127c1570eb610cc2168431093a196c2d881570b0a1cf4199830f0206066405a80a3094a10b401687ab0f02065480d89ef049d0ace15988451f3a06747bb42b3a06640440cf8f70840f0ccc187831502ae1d6c0818199016a01b42528495086610b421885bf16922bf42bf839f073a27140f18109040d093e0cc802d094a064421686b70566093c5758109136d0cce18781570206066400d802d0665059600d802d0b0a0592187c30f02ae1d0c17a875b0206066425284950866006c218802d00c6168c030812906c716142df43338f6a04ba18ac315061d0c960cc82d2862b055c216849d0e7a1234496430f820606640ab82d3894a12541c085c2844b08945f787e5178908963ed87dd177907463a4892c82f31ff456c41578206066405a806d02ae08945ac8b5d0f7e1f545b08b49031e44540818199016a0894036815716ba2d643ea8b490f7e2d840c780a3085a)) (q (ReplayFast.packedGroup 6 0x9c5ac806d016a2d840818aef0e6a23541a987d5169204945258b19073205640fb80a3146215e45a08437169a193414f844b124a07543b4415d80da009c05a8b6102062bbc39a8b5906a61f545a4812514962c641cc815903ee028c4dd921d02ba2d020d1c1c300150576577842f0bfe16cc29d89f507a6042481a8463212d05662b48b450b0615d44dd8b41021a1b042794125804e01b45ac87d51692040c57783530e6a0bb405a8b610b92176c2f08b45146204f40ac8b19073204944dd815d03ee08ac47981a28457009c5ac835311c246ac27981a38aea2d020aec02716b20574473893316cd0576013813d00da235405a8b610aa6112c35d8b5082b304f40138b590ea601b446a80b516c210cc21891a10d861aec474829f07d6088c43e832b236e239c48d88f3169a1d2c5a04125804e02d45b0806d16b21f545a485db168a1784518813d0b92040c57783530af221645a04103816a009c5b0806d086610c40818b590e521f545a4812502b246840ae85e10345057601380b516c2040c5ac872900da1f545a48125031e05740e68a3082bb10c421980b5004e2d840ac91a102062d64394806d0faa2d2409281bf03450566013810316b21ca403687d5169204942528495052904960138b5900da02d45b085b3168204940fb815d0e9a2d342c189bb06be178c494918102b105765ac81f70ad22d143a988d505ea1d742198431156246843b88b1905de20243378657169a22c414f860306ba18041154125804e16cc5a0802716b201b446a82f5016a2d843ae80a3086e2d343a68665156222c41198931242e04944dd87931489049603688d50cca22c40ae802716b20d7421680810496079c374871a8207009c051806d062a040c5aa87d9169215dc2b585850b022d045a289bb167a10dc2848139169a19a4327894d14ce2d442a8822111ca46dc3204103814619843358103024a2d3218ac02700da07fc5a487d916aa19ac59e80270146129424a8661169a10dc5a085770b8504960928b40856f19845a680a30afe2d0421b858716790556040815483ff15dc18a41c795521f6455941a597e61f645e441a3805a12940cb802714622c643bb89f503fe0692080c3f5241102d6013806d0f5a02d408081a30bf6071c3df8b59056e01b43df831d063e107c1d88ab6863f01b43df8b0d0ee61d54252802d16620fa418e841f063e0f0450a8195064a2a1c32c890a864b219c1cc834f06662b8c10f832508420fcc3538a4c864b0bb4197836b13a604246ee886f020a0c948c44333869e0e6417683f10d7e04845ef836b0442274c0848ddd10de0c1c8c4837d064b04e45268ba90bba073a18fc06d0f7e2ada15bc0b5004e01b40e387bf16b21eb40d185fb056e0ef418e841e856f0d84187806d0f7e2cc4252802d142a065418e842107e60adc526431d85c2265a187c36107de0ebc20e42b78ee60e6c0d241c780da02d43d681a30bf6009c5ae81c7056e0ef4187841e856f0c5405a802716ba01b43d681a30bf60adc187c2e113350ade3d6806d016a068c2fd81e3004e2d740e3874f053a0d84210429d894e12941a083ef0411071e05a8bf7004e2d7403687ad034617ec5888353038e0da432c8be30cca2f5c70e8929230203bc1628ae6838f2a2c05a8b11004e2d740e38a8b17ae07bc5fb872f06a6387449591ab060a2aec4cd838f26a1071e0e38b95016a2fdc588872f06a601b43d681a30bf60404326866317c623b411085630ed22eb4494844b076d071e05a8bf716221cbc1a9806d0f5a068c2fd810101460a745f187691252460415b8a8b04420c3c33188ed038e1194320430f95162fdc1a9872f0ed224ac8d58bd70cf207bc2c18c0113ad0ade03680b50f5a068c2fd80a30cca19bc5eb843711d90a7605a806d0f5a068c2fd80a30c9a2f5c21b865716f1071e05a8bf70e5e08cc49591ab04420d4c0138b5d23c60ab455d81c70ef20c7a0e3c02716ba043c6b88a1883471f1c3e08bf6816b1eb403680b50346071c2bb829d03da0adc58880a30ad616042c28bad16f2275c21b835117ae19a43278a8b056a2f8a0f6c57705ea07b215bc06d0f82068c0e38577053a028c584856b0b0216145d28b71139e093c1a886690c9e2a0c5ee82b58102112c2be429d972a1f045c641c7838e1f043e18bbc838f2fbc3e68bc4834719ac33081a317ae1eb405184a50036008c24e842f16f210dc5ca829d0caa19b42bf8565178a2f8c54580a5038e2eb42f385cf08963d2a0d1c66103c602d43d6806d0f86068c5da857703da16143308b010b022dac2bb8b870036008c016842f139204b408686550cda2f2c0528a7b010225ac78a41a38cd601b43e187ad0eaa129400d8023093a10bc0d18225053a2e0c2bf8565138a19b45ce85e70caa29dc0528139177202041ad844b04422b147128f4b120e1ebc442429d83c602d43d6857703da16142bb8af7053a07bc15a429d8aee15ac5bf8661053a0ad63368a6e853b26fc017801b004610bc11c8081042e029479b844b0caa2e22112cb690aee2d8a0d1c06d0f86078c05a836d0f5a028c28e843716d219543368b6d14d607b457981a30ad62d920d1c1ef069e088405184370e621dcc28481a30ffe21741828247071e0ab420f41ed8eb6129c252801b005a16143a18ab10f160fbc1d78e0f0252168a0d1c6030eaa) (q (ReplayFast.packedGroup 6 0x2f6a080c103012602d40808a5507e605cc43386ca8203040c04981010de20fd44338d711cd62892080c0930206040437891cd083e0d841eb8015133a2572081c125012602d4036810307ea046c3e9811f16120c3c7078b2d117e063c3538a490bc2051208fc11b012201b43e9811f0b06273a08fc11b012201b405a812502061f4c04983f5023e10741c786510241047e08d806d024a1f4c08f8093082e1bd49a8899282431e5c445411b80da04945f5815b111a048408d8091024a01b403d8af50c6d0486092812082b70494049815b0592265a0adc125012601b405a810307ea10841b08b0d06d6274c20f838f10ce00b437a8d710762285459881090eee11f4437830706fa17ac5264091824a024c05a802700da024408183f502b62dd40ae842106d20dac49d89d30102046c1098ae282370494049806d016a040c1fa842106c22c341b589d3004e0da449d834b083e0e3c5f582b1043e093437a88551ae246ac08d8a1482bb0494048815b024301b40498121024a265a0adc09300da049404887d3023e01b44c9812185aa18a208fc06d0fa6024c05a812502060fd420f8421071e0dac1b089cf16122d9c37a892b078246ac45f811b821211f2081cbfb0fa62fca048c125012602d405181e301220da416e87830cb20b142108bfb17ce2ba41f983ef053a1d4c394822314aa2ce433282070e9e2c541a98be503490246092809302ba02443268103150e29fc0ad87290ea60fd48e68867083e1b0c1a5836b06c20e3c52e89a914c2088c1768769125224ac08291ab144211f42f08109039e06cc4f04103820625ec00a8a9e820719341fa875d03c6028c0178023023e0dac2b68121239a08dc15682e1069205044cb87290af2040c0b79177023505be8f1846513062574492897e823f193408f89d306b6020418e864d17be08848e6841f06c20e3c58687350e122adc0f380150d4a1864148411f8036008c052872906ba05bc10f8171239a107c1b081a70ed224ac8d581c7002a13e408f41c7871e25bc4b3847d078204244ab41a7935a00544a94171855a0b84974895282df1ca40b782ad059626c456d822125d105be1ae8729239a107c1b0838f0d862b0c4d8876912562a448d583c108fa04244f4409182ba049404980b500da2fec4768a8f0e520d740488b1502de2ba41658121083e0dac1c789db0ed224ac55f91ab078211f40848a1c82df02d4036812511da2a3c5fd87290126087c0b7836b02e210840b9c2d7157d05c61ae875307e60fbc52a8b390ada2ec4119813d19b624d20b7ca8f043e006c01189db014a4ba41568173133d024605a812517f61ca40f18093094e12941b0830f0e9a04843c5829d15d22ac4210821f068e0ab404892e913b505760f18125012602d4051806d02ba2fec1038bdb11da2a3c394816f02422ba410f8171162a1d3c2bc829d13b6108415692e882e307bc0b881a58af2276a0b8c9190102279a0b7cbdb17f62a3c1b5836113b62c5448c808103de24c433c92170d7e20c4574415d82de006c0118093024a05741b580a502e205ce27c80e682e3107c1c7815d06c2265c4b1898b08ee25ba0b7c5010125057628091cc824b024c05a80a306da04942bb815d0cc2160410391cd05c2050a0aec1250aee024c1b6875b016a028c0ae886b083a0cdc1fa8ab10e7e1604103415d824a16040928577012602d4051815d03da05cc1038b99162a19a4327856b0b0a2a3c5f38bb113b60d3c15a415d824a15dc049836d0eb6028c1fa91cd0936082c0ae88f1111e02f470782e90b5a05ba0aec093024a0db48e684a7092a12740ae84ff04520b541d9857702de028a0aec093024a0db48e6875b0146126c105815d02e215dc07081a5057e050c092809307ea1cfc3228e0f03fd06963ad849b04160b9413c85ad028505c600d80230ecd05be5518aad086e2a7a0aec577014619a416d8143931625ec21b897e824b024c1b6806d016a04940d283f5028611e40e3415985a62e0a092c093016a129424a812502ba05640b9415d86da4734170866b12f50496049836d08c204940ae866103c61d6c04980b50146129c2528207162a1d04187820882bb024c252849507ea473420e82e1231625ba092c46101260db433080b50146049428e843702de081a092c46101260db433080b5014604942bf8207239a0b5c551412581260db405a815d024a276c8e682d713590576230866103c61d6c05184330e1e1d0410384b317c10496049836d024219840f1875b016a19b4558865510d60e3c0ae812517b605be8e682d71559057654791cd02b70b844b1412586a202043568103843e088456d4093816a009c051806d086610c45b0810315de024c0928b490fb22d543308655056e2d345a889bb06a2056c21b8b410e8246843368b1914ce0e6411084f082b7009c0498125094a125459e81598af616f2092c093004e040c57787b3004e04942b58b450aee2d040518437169a19a44a68a670b0a0d3c4dd80810af904962bb8b4102b6028a049c02702062bbc39a82ed016a2d84036842f11aa2d643ea8353169204945258b190732024c5a2816f0ada28c42b189bb16821aec27986c3053e21bc30e88e8812701b401380b516c2040c577873511aa2d641a987d5169204945258b1907321ddc0ae8159034e1b0c0b888e907ca024c4d2415982ba) (ReplayFast.packedGroup 6 0x2df43e8806c82cb043c59e80ef16d208cc5b8410f81de2da40ff816504120fd489e820d16e2043c1968420841b078c49687470e7a164a104c16503fe03bc5b48b7d041201b43e48b7506da19542c683c3153d08265be80ef16d208245b841d1819203920b2c1d100b1043e496806d0e7a1f7c5ba40ef821e2dc40778b7502ca2df40e7c7c700d905960878b71039e03bc5ba805900da1f8459e82db06d24732077c0ef16fa02240a18b7881df073c32e8b6d0eae0dc40878b7100b202245bc8585137a01b4334856b0f9e2dac5b28b3d02720b6c283816508422b2c57983db044603bc1768532839f073c0ffc08916f1073e0e78b75021e2dc402c84a7093a01b40a18b7d0f9e2cf41b682290da9074616a8a9e82871cf40a141cf821e1d8c33e810f16e201b404487c716f22df40bac7450287126c496410f828605d45ba805900da02245bc810f153e19e435d8b7d0f962cf40e3c3c326a105d653585f30cc215ac1128b6b16ca1cdc284808916f21d6c0f1843308621cf4392878116360bbc3b8866116d6195415940e980b213e424a801b05c2107c07483c502970f0c0644143828619b45ba41438cb202245bc810f16d6050c4858b3c82871cac036823902ea0d643e5876916fa24a4361918101de2b2a087c05909f2078c24a874503da01b44968b7d0f962cf417085b701ca34ac20f409182862e4202cc0590296071c087897f00b2078c0488747125a07fc167806c838f15dc0e3414396ea10dc5e9410f8a3a028c087814b03a216140e7814283a3043c0a581d10ad608340e7851d03fe028c036898b040e10dc3e58b74841b052c0488431085e1dec50f41cf83fe01b4128805901221d140e741d1821e147402c814b038e163a087c1ff029616042b48583021e0d5c1ac89d2821f024408781d10e8a262a0e8c1ff00b201b40e887cb0cc62f4a0e8c05903c60244496866317b505763a287491601043e0a5809102ba0744087810d0b6e268a0e8c15d029602440e889d3021616dc50a41d183fe01b43e5820d00b2078c04889b303a2276a106c14b0122042c2db895682bb01640f1809102ba265c125820d1259092e03681ff0f96267a0aec9970e6e07fc0a580910ed224ac8d5899904da0e740ae85b714010166036814b00b2024400d802d049a25dc4c9896f04961f844cb85770e7a16144bf892d12a604b40868e54849b024417a8749125a092e036805912ee264c3e7899e846f0bd43a4872484671f9403642138fc601b20a5c14b00d907b6219842d0d4618e20a5c05903da25dc0a5898684231a0c5a48b590fbe2d520f6c0910e7a07b44c3417182e20e7c5a4420d8e9225ba0ffc05912ed07b602c897701221f943e88993039f08444cf414b8fc6265a02cc1cf012201644bf81ed0296125400d80c3094e10cc01780290046127401685b1130a07fc1a0833723e20a4c4b341ff839e024402c897f0e8e052c036841b065a0db449689970f92267a0e7c1cf0121052e048849b03fe1d1c496899f0466127410682dd05ae126c04881ff0e8e24b4109806d003607b4219802f086200b43e489970eb619842bf85650d6a1c942d583a70316049c4a9814b12de255c084902c8467084c4c3422b84561f343e38bc0845716745de420d8456084c036820d130d08ae24d809103fe1d1c496899e84371cf4496421380b225fc2d88090841b1f344c942098f9a01b20ffc05912fd07de3a3892c83db024402c85b912fd05964e085b702c9069e3e387df1791016602c8091086600bc00d8431004600b403681a70eba1dec0f6898503ee264c24d87df0e4a1cf44cb41f781221dec3ae84330862078c35d8725131e1d1439e87491316265c4b78923257a2d9a0f6c091034e44bc4ae92e7130604f41fa926b0b921dec3ae8059086610c424d87250e7a3ac44cb41cf8786259a0d3c0a300da1474253849d133e069c4c381cf13261f1c4cb85810286075632786ce839f02444b382d70786107a0e3c0a30cc216040a141a7814601b43e487cd132e264c330866b0285052e0a581a680b3258c04881c703c619643368997039e016449641cf8a0e2cea0e3c9630a3a129c24e80a30a0e1b4c329865f0285016604887490e8a19644da86c3071e0f141e18aaf152a2a444f28aad06a6088c0a28059123506d623281b4829717242e7814b1305069610681a4836b118c79f41a78ba625720d2c433085a25620a5c431085e052c2b04027804e02245ae40b5811202d45ff41778ba22ec20b9c04302ed05c62f9836482df1cfc322416780762c3a0aec72d1929056e1458166828b1cec0da412586a213ca030c74f00c104862fc8258823f136c10d40898f1a022208dc2f510b5040e37882c682030d041614093a6764e02048c99b01130244036812501122adc3ea8aa88123024c0368125011222e4252849505ae35c42e140898206024c05a8101012205cc55f841f037e35c41d88089143a1a9c59c4091820206fc08180930a02107c0488d71002a0ec404489730d4e255a048c125156e024c08185010d8647341b0878306961ca4049841f071e024408186570cc61da45568929125646048d5811b14fe03bc52e411b93aa248c1828b048203040c0498101023614040c781b3083d046e0488103024a024c05a8bfb14aa05cc1f9841f08420e3c1b48361151e2c5433187fb03de))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c5f58b090c2a1fea0a1c14300da03740d282431565078e219842d0b95069606e875d0ef6084c01180590cde198c82e818b034a1e14648907703a3226c54b41cf87f60f3a06ec1230eba1dec109802300b200bc00d80dd0cde198c16c8217051e06963ae819b83c611aa0a2c0f113da0e4c57540f1873a0e444f840dd8246008c06e87b1079a15ec2c0869281bb008c24580dd01ce016206ec0230936122c016875d0ef6084c0fb801b00da016416a82110b0604b455882ad092a10cc218842f00c6013c2db85f901ba292c05f80f1028a1b7480f4145864e2d52091c75d0053129c24a84330052127424d91f081bb284450a87e113e902462458023811e022401181231575008e011808f00b2129c24e873d01ba0db4114849b078a24b4048841e81bb03740cd8023028a16e4011419b8046023c3308143033601b20bbc06d011e01641e693510b7205dc35486610f62066e2db817082ef023c39e849b125a05162db80988247016405a802705aa269a06ec08f0286009a04cc0b500da03bc02c820702b21f343e8824f0a8a0f1464840238936023c04c873d0eb610cc21887250f42023c04c873d125a0164253849d00460db420f822901230b8436a4023805a129404c808f0eb61cf421984310e4a1e040ca892d024601b404880ef0036008c0a2817101ba16142bb8127017e05bc2d681770cd202920bbc059092a10bc07388ef1dba118c2348f1482df03bc2a2824f0f9e081a0a2c0990246023c39e809101de0164017801b0cda198410b814503360b641474145885e425c23190948247126c04786b30131037650889f50f9e287204cc08f0eb6016404c80b5004e0fd41b689a709360b84105841c8133024404780ef00b210cc2188089016a009c1fa836d134e107416a816f07ae048c3a091a08123023c02c8089012202d401389a7012b0b5455d4091811e0bd43ad8433003610c4016809100c6168c03081288123023c25284950afe0d8a047c091028a0164219842d003601b405a8745011e036424d809505b60da4210841f06820f141e1876503fa098c31c4095828a023c24d809100da016406c80b5094e127499d8095083e0b2492240958e8a10cc216802f00360f0c1df8765235d023e04a8091028a02d43a281ed00da02642db80dd0de2107c0748091028a02d43a286a3012a07b437880990b6e00b406e89dd0f024b0c2d880ef00b2125400d80e501920694097817708c6425c047800b2166422c1bb8e7282ef10bc0abc00b203a067484a40e9943a28543e589f481bb016430486f101c902660a281e300da01640bc82e1112a03a204ac091028a02d43a2866503da078c036805909f21be40bc80e9066a0d0420d83c3077e4172048c49d013212540a2809102ee13ec0f1805902ae037403680e902f20cd404a4157813202440a28495093a055c27d81778b6202d20abc099028a0164017801b03c613e403680b502f20b84074875f066a0d041a28679083609ac1e183bf043103a60a2806d02f202d4219843102ed02660a28099039e074204cc09902ae0514253849d044603a433e85070da9088e04c814500b201b40d382e101cd069e1158bfb034e2fca10dc1e305c205de031841e813302440ab80990b6205dc02c4099828a073c04c81d182f201b204cc1570122016424a801b03a216e404c867d02970b84072814b083d07460e78157086610c424d814500b2129400d8023093a10bc052859100c61e2419f83f30bda15820e7c0910b62055a0bbc75f04fa14920aec15d179205dc52a415d82ba29042e78a3c82bb174c2eb8b9c82af051405a4091828a02d40778157028a081c0488059092a006c0ae854505c201b43e4815909f2107c1e283c303a105763e5806c82af02440778145040e073c127414582ae05140ae867d00b2009c10d83f505b6108210dc02706d219f2104c20908ca118c7a942099e9a11a487d417584ae19f20aec1750b6201b40ae8157028a03bc12787e1012105d60ae8403028a0844036415d8eba1dec1098157028a03bc0ba815d160210dc57b85b1041201b2109c433086208da104cb090fbe2bf20bac1570122126c0fb415d8ef6055c0a280ef093607dc127854507ea01b43ef8159230e016417e858f15f644f41c783c305b6062c3fd415782ea05140ae8209004e01640448bf702ae4d4455d415781120fd417e84a7092a0e3c10686b104362f840ab821314a1086e216871b20ba098412e842084270d4c25384330b92176c5d6813d0ff621640f38b950e9608ba106c08900b20fd416a8d710762219c50c818f166a1a9c7358a50841305140e4c8b900d905760448b11004e0d841fa814500da10741dd86f4828b05140ae81e303fe016400a816581122aea0aec1450112016400a8abb00b2051400a81e301de07dc0e4414583c603bc0b280270d8624b40fb81ff0e4e02442a28359028a2e1c56686bb1712088c3cf414581de08341ac8727086e05743b4892b23560514104420d8e92084c21b820d15ed084e0ae820d873a08262db89fd086e28220b2c1e302ca07fc0134165841203bc0f18b4d086e05945a0420983c603bc0368227125a07dc3a28695086e2e0c3f18b9083ff1d14496416583ee009a087c1e3041903be0b281e3021e03bc0ff8209041b086c013420981de043c59e8b6904262dd20ffcb3d16d2) (ReplayFast.packedGroup 6 0x3db2091c097021a045409186e300b6420a091c4672562016c7bf41158d2204543718f8f214e04666f58fdc822b02d4263846712c2339411e92b102123e12086c09722f601fc086810f8dc6200203fc03b006e41e403f901a821b119c263896119ca08f43488109197e41e2084c18725724aa2078c55b22a903be7538187211a1b6c28f40e98072131c233801b047e2014401880719ca22a446686e109ce429421d84390c0a3f6a06ecfcf0ab600ec7408e7d01b7119c051890e81b31b8496c40cf88ce41e484081c51f99032e3718f8e816b00d401d8f8481371b8c8414097816a427c04b809b1f0e41ec64b860b0c5642b48cc8099902a293c34080990d2d02d604b8f871e3202d204bc09724c6427a05fc05f099600e467381e509d24abc11d8241119623244d78861224e033c09b83eb1046076c34092f50d321a5c3bb87310c1e23dc21587eb0a26457a04bc0bf215a026c83d80391d2e3a4c21384690c2a219445788a70fea449c7ea84cb00be0bc404b80cf01a208ec120813707d6208c44481db0d024bd4282808f1b8e243205fc015015602d437882ad013641ec01c8e971d261a44261868705061abc8da860b1faa427c04b84cb00be11a40c3843b05e2229c455823b0482449c46680cf01a24d0c08289150dca17d417c90aa816b026c83d80391d3200cc84480b508d2427c05f8f8723322054527894f215a1b8425c8c970a6e182c31786251ec21a745a792cb083102fe05a8469213e118404d907b211208fc01c917b177642b430585ba816b026c83d90890e0e3f5204ec6e3215d026e04e8dc9213e11a404d807d1f0d02768448dc9213e11a404d8f8700763f5485786e31b29026e65f809d04ba42b47ea84cb0132026a051c05f099623244669127100e0344067930f244e0a8c15081371395026e6e4909f08d213a4340827b00a6372484f84690076109c74b8e931196232446688611152449c40384390876182c10a81d71faa132c02f92af0136339c44187eb019e30bc15182a106b64bd4285813502f61fc204ed0ad1b92427c234908919b23f5204cc6dd215d02560708c0481230f246e74089836e37bc05585a50111023e34081db10ca22bc45387f510fe032c3f44089802a03d4028925903221c040e982850282052490a831b024d01b60da90dd08d23cf2030c1190006045202cc015035a169407a922b0e022a3426080511a8a170c2ef82850a06074a017c3a31895009e00a82f91495006e2338e1e802b028c00d8015004d00b626382bd2566114a014c4c7013a139a011c03b0135005600d8023005e00540148164802b00b400d8015039100be00d805905aa0592016c01b004602244d3809500b100560118059002a022400d8aba8053083420f4023816a006e00d8023090a023a011c059086610c43ad80230436036c00d402380361274011810f1695008e00d8059094e1274036802302e213d42bb80908047008c3ad819a8047008c03687b101b2006c25284950bfe05c4242866d0cc200a401780610b7e15fc2b284a5005a065424e85e7039a057484c8145070227d2030c5b9013100be00d8485094a00bc2d185b502ee04c2014c01b00461ec4036848501de05c4330866d14ee05645da857f00c216e44e28afd140a04240aa40238036016401184f5011e1d6c014409183aa05ba011c01b093a27ca00dc02301ba024400d80bf00d9036617b87810285006e06c8059078a03a4648801a81d303641e28caf00b1006e06c83c5083e126c06c83c500b2024406e8023094a1254017801b093a00b416a806d034e1d6c39e836d0ade15ec3338db70bce0de410a815d20fe079c0f183a70315036606c809101ba008c252849500da4b440d340d9804619ac04880dd00b2125400d806d029605e205fc1710cd605e2048c091004602fc1e485750b06006c01680d907c616dc09440d980da02440118581017e037402c84a7093a0cc4197836101b20b6432b88fe817f024401685b70046160c00d85750252270406e802f00da160406c80bf0cc619bc10a40bf8e920bd421984310642466c19a8062812316dc011858301ba048c04880bf0f0215d44fe89ed13ea268c39d80f1024a46ac4958581142a03a498f40bf804600b400d81270aea02fc0488781024603742c0806d039e04340a287a1203104365ac8aef163226ec3968353072e21e409240918046006c01680910b06049c2ba810d017e00cc730410d805a006c09389fd13da268c019810d1cc102460d2812301ba008c02c814300da03a406c80910b0615d4144866f0cc602fc0e382d901cd071e1e781c6839f2e645c887cb1681071e017801b042e07440c59026834b0bdc0d2843308620e341c5834100c50696252802d032a06941dc922a834b125400d80c9094a44b401681950f02050c02c812301ba01b406c81a501ca1d7c06e8059094e127416686d8834b129489684330862018c252884682871d6c39e8ab0824701640e3805901ba129c24a801b093a032407282e123610376011846100b21254017801b0eba1dec10980dd0286048c2db849b019207fc072821905b6062c0c7c07d1efd048e0a1912f01ba1d743bd8213005a048c1c781d1162e16dc5e3412382861dec06e875d0426048c0d2818f039d06962db8142824701b4091877b034a1d7410987ab2136425c3a287b10dba)) (q (ReplayFast.packedGroup 6 0x257a04bc00d04dd02161bb81db11962324425889304e6394c0f8404fa4c63caa014cead0a69006e02780290072006c04b8065098e119c084810b01d202148cc40e988ce38dc7198f5f01d202fa078cf8501e22f52085c03908ce04342638467021504362638f850c2a03a40c3410b9cb203748aa41098036025c014804f24c600e403284c708ce10a4086827f0212042c08a410d8de2119c06d810d0a0a04567478e8b01ba02fa086d0930b9a2f5206dc0db1fa1042e3788039098e119c5ea86150a3e3a9c0c386dd217104267e9808f196a06bc00540db8a0a3f4a043c75f1c61013e02780290072006c04b84c708ce021c7c68fdb00fa42945448a2919e620342f9815111664bcc23f853719a50216514880d102217cc459880725e6021423f8b5e810f013c014801b012e119c37b80db00fa021c4a786870072131c23391991452203409484a31101021e233808681b7013c00d86f71ebe253c02780290072025c2338f8501b6182c21d80f18a3e3a9c7c540db802a013c7c28687097e00a404b806508ce10a43558f8f01b63e2c09f82f881b717d49a1891101b606fc0e18f6d151a002a043c94f00ff3d7c03e8fd2809f498c26080290072006c04b8065098e119c214807f214a1bc47ed81db0216139c0278109216e17d485d404f8de210a40328fdb01e2076c23384c70216139c2f980870de23aac2608033036e2f0c160853b0b82013c2df81f917564ca45a7410b8072232c46680db11521fac403902301d601440db8ac081e3130401c8065098e119c2148def2046036c27385f301e2042485b8ea7087214740e085c1001606640c141098a3e49c413440f19bde021e81190bb002a1e3423384c70852019406d84e70be613a475584c1015600e401985f50fca42dc26e851f0b3e47bc645877d087610e434688031122237c0438085243607bc08583ad2135036e01c88cb119223344548807087610e404381e9185d02d60ce818280ff005400d86f70506130405580290072025c2638467082646b434382f90f3a182c06d84e701de049c233843b05e2229c11c807f11021b3405a40ef8d163f6206dc283235a182c34384130dee02ac23388cb01b622a421d8fd281b70054032846711922334440807f100e127c26e83030ef6021c11c80b597c20b8a014c0291b9202d400d82ad012e39dc73d8f7f11a23f3205ad263005101fe032912711664ccc2d78de4805301fc06d90a501ba01fc0148f85016a357c04b40db80fe036c83c407f805201fc00d80b5012e03bc7278e371c6603a426384670852243c4b081872552339446588c9119a180c309892322be22cc4038901120a142c979816711ee239c09c854e81df119c03e8f8c81d31b747c7407f80fe036e316801b097e47aa03fc0290036025c233818e805301fc00d82ad012e03a413d8def005242947478e8b20363f4c01b80dd01b500a600d80e904f6014c6ab800b098223bc0cc891f1bde0974304807f01560ab404b80290db603bc36e803b0016019423384291fba42748128d9701da0bac52190b903ae147c45240ef80663aac8118fdb01da11bc85b8015011a47bc34788df04d2013c3d540298076014c26384670852243c4b081872552045401488cb0eae184c30682f301da166a074c07f0036025c8409079019e00ec15684c708ce243c4b0818719ca2334110880702ce0d6c5b740dd8dba429a067c6dd210501fe00d8097197e01fc2339079002a130c14180ab05f246b483f8fcd0c163a9c21d4029898e119c0c392a92222258467286030e6e233411088070a220d6c0b3401b812e131c233801b0052423c0678f81006a03c2067c01b0052025c06780dd211e00e4263846717aa18540778fce819f006c0148097019e03769319086819f0374847402980521b8400d92d88053025c54280970402006c01480cf1b923dfa067c0970036498c014c0cf01d200a2067c467016a4ac47c68f8519ca07147af40298052131c2338429019e42947478e8b2582258446588c9135e2184459868122f244ec8af81dd25e61dd439886030a1d033e263846700762584672823d021207147ee40298052429483c92c10c12232c84989af15f100a62608065098e119c03d84df0076039c0c392a9222233944b089231196233411e80cf1202224c403810900a61c4430491ab010a071493c819918023f446e584090749006e00d8097021a00a44a79086805300a47c080919bd63f3a014c02922f6421a014d091002a02ac17c908d024a1b6c3438e811cfa00e40f384bf00ca131c23385f526ae00b417f802911962324466863b115222cc403843b08724bcc043876f0c1607bc28e8139047208ec12089230d5e101c0ad8677120e0244842841f0b0222142028db4824b00e403284c708ce10a4487896119ca061c95488c9119a248c30b81e91166201c48092f3133230bc64a401b821a025c23384b70036201c46681250262032c2768f8f002a17cc25f85f51f160be42cf8537027e16f2098d17b024b043409280968253005417c8127a14617d485341258036200c4598807119a449c40288a9047e00e4263846719ca139c37190a7087610e44638fdc821b025c08681231f023a0473e88d11f9d048e65f9074822b019426384670852243c6728187119608e43058688821b043404b8115024600d401b8f7f0c6a) (q (ReplayFast.packedGroup 6 0x4ec088407f95fe204441388151132213c18082ad00fe182c0b981f3001a07648dc811080ff3a2c74782ad0d561e340ed83ad0a8e07c2016c04f005e000400d802d00fe41dc80a81a1013500b67788f8d005a3dfa039c015097e0be491781bd141d00b600a8f5f00d63e0c7b6830108c612fc0ed86ed0d0e454c30582670d563e3c245813f0cee0be431d8f8b0bea00b2027c02f098e000426f804f1f0a421c83c90a5212615c43bf901b0602021423086e901ca01cc8328c150196317a042d079098e0212027c02f098e0004231808f0e06013c05283a90ff23f6a065c5f30211029625f870308c64ac436d868723322044455843b0c160a34357404f809e4552047cf8d1f023dfc02386e91ebe0a34065808e805f0054000801b005e02947c28f2b20f2429401f8fd300d602cc4069127250e06fc546800b1746428c17c801d118502960178949014901fe0208463098e4664516931b102222ac21d8e5100fd033e3fc819f1da6002a052c02f0002006c7788f8d1efe3d7c02384bf1f06118c376868704ce02947c58ea70876182c769848b0d56002c0e691711a4d029600a82f9003a495204dc7f91f99023e3438463098e44440c388c90c16470c440404f813641d2017c001051a013c04780a50b4a03d40d691a90e0230149158387005e312c3878c3707424d748ce40a580160ddc61c838b22e2108c1f7870f18960cbc61d919d26e1023e0008e86810b3e14843803f22aa01ce37190a6809f3e0c8428073212501163718f348023011c0474001809e006c0008011008a2cbc796404580aa49e40058d430982247c5e18b2f098e10a47808f111e4a3ccc035817c8023013c000853f0982247c5e1801b00223cb484f8fd5212a407483d804919be49a421384cb001642b4282817d08c2017489f40118a7e130448f8bc30852131c0428cdf26b249a400581990022011403580a508c603642828e771cf6033c08340d9a03205f483b40a5a03605f483c40459fa63f3423180da802310a48528fdb2136408c840846300d6076c022830101da00448a987eb1052206c45a88cb022e231c15e40859e023cac0898f2880030004597804f0002015493c800b22b606ec00d8f011e4e385c794808519b23cca042c0151e4e3c0405582f9012e3cc2000c04f098202949ac81bb010a00048444085809e029404280d9002a13049ac81bb0d22042c035842919be002c055868106ee3b84739908d210e47bc23187870916318a085c10d2109036604284c1009e02949ac81bb1f9e04a47e940858982013c05293590376066466f800b010a042c85280d9211d043e9838ba2821700540358429178602ac8b382f90216043c0ed8115008603b400887ed107620744c689472119045680b80972041043e83a907f012f0a6c04b410ba10a406484c829b0da1021626093590376066466f800b17863efc7e78fd31fa23f6c022846322ce3f341808085057a122c2f9810918b5029600d8f011e5a3c9c795810b1e690166490901c809f006c02c80d71e023cb4027827f0c1206ec79285ef1e56043c0528f32809f016406b801b1e023cb4794804f0227043c7998e111c2a17dc083410f88c6130414186ed235a37bc087860b246e3c42052c46317aa0494052410f88c6147c052cea71e61016626f80e7009201648448fcf014a18246159075211e049c08740a580b2137c07380a5021f2cbc84340a580b242147e79089014a423c02c90891f9e3a0473e855b020f118c340806b098e10a488892af1196232415089af22be22cc34b86990b8e4d24306861312361e4428740a582460054231806b08521304055804703b60be48468ea70876182c29e80bd212217d441082bd037e070c46592cf0015016626f80e7009201643048c2b165e029484f8fd520f642b43708a06814b0294083818d20f2118c087410780d610a47548ea5214a4204231804703b60a6c4a380e91036207430b86111096218445487eb116e45cc21c850d0b8e4d243428b9703e2041c46040a59fa63f346228fda80b3137c0738b2f09be039c02c8001a13e00547ea84cb212a3a6426080330536045485686e119b2294c48985f320f6098c00081c10a7214b48579247001317d4855400188c2425414d804900160ddc04b8b8f229a42ac431915900ba00040048873104e2424052901d02ae44ec0a88112822b00547ea829b099602ac17c90ab215e1b8c2fa83e7150213aa04bc3770b32070c90c881b106e218404b818882130c8492587130a72164a02cc10900b2043408a90a50dc201ac26384c1128e39cc529916510363a242f98595135e06c489b85c2822b042402c80d981b2300a087ccd9210101660878cbf212641e403584290536251c0ed881b10c209bc1ba8e890362169402c8195022a406a087c13103ce043c6014131802a118c05582f9098e137c098804718061b8c14d894703b6206c893886111522324137843909ce14742f982750382365a098c947224e232404d911082133f4c0848fdb02531b8488888cb135e1b847e88b0722f1042623184df01ce1ba40848fd1083e3f74204848b1bb5049e2318bd5024a3a9c846412588c6131c5ea8615008e147c36d8186822b03ac02187ea8217131c23186e30215043684987152135042e6a6894681d3131c231804701d104263718fdc81d3228c0c3843b0562) (ReplayFast.packedGroup 6 0x3e2205dc04d1da6253c09c81091f1206c483e81090176011c021903c817701ac21480bb250e206c0ed829b0fd6035407592c4817701ac21481bf178e03ac086404d827202ec08490b1027202ec026894f01ce04240698529212e428404b806b02123c7c083905a81a704247d484cf02123e5477b8f7b007208fc2328e788177253c37484bf02121a1c04880ab1f2a3ea44a38fbd103604cc09f884b04721aac30581f4809b0424858868702721ba4084844903460134069828b1f11013684b81cd0292107c60e8d1301ca02ec05e804d1946002c0ce901e827304e40a68109165e42820a6c14d0212487c7eb414d8212422a09cc1092116042409c815123d2053209cc1090272053479c805b1e8d04e609c81518212253c850413988ca01942148691244a11045cf931b101a204411e87371166201c886816708aa2b9409c8509099a494c92688e5185e077c964414da43e3c2a0a2d127250e06fc5f4829900d6133c45986e90d0e1374369929b110218ec32487bb08c2115c49785490289049e093893c8297315c3694149a12e2bb4845410189ba0402067c7951605029e07280a7112e15cc2bf851a811f1a1c25f808f019d05062d3872481eb1ea426c40cf8d0e12fc05685a5035a2a3407a804f0e02074c0a481411c8206ac00a80cf245640e20a2ce0d0691050e00b934a82773c4c8ef902e826f371436940618602068403041358aba162a098c0eb1dc904a62fa8488824f2a9c40f41258a8602343198297088d048e34688de82330ab426f8e2c822f1fcc2478ce0822b1b845e84113833a03b40ed83770fda20e456e410f80d6043a086c94703b63df2085c6811dc104262248000820f1bec8a2409f89ba027a052c6e321ed027e2d4868f009d02661a38341039617c202cc75b0cda19745018256809b14ec245816901e620b40c285612496163a018c1b71add0036006854c8037137498a8a7c8013005c952400789ba029426e9313229e013a000c00700363cb401880010c160262000c001000e3e1c00d8f2d00123f542658059215a010404f868113860a640269225102a293c03e84610de2099c74c80330cfa19dc857876f0c921b748bc8795212a4dfc20a816d2609027e0038059215a41ec30a8099800e00047c38059215a026491240598012001c378801b1e5a099c0008f871faa00cc8ef90410d0e427c83d8e0900fa42549128815101a213c89390af0266036485585f5013e182c02c8ed324aa002c02e8ba2813f118437886871c124254820907b23be427c25f82671d3219f433b91ad0d561db492586430f3a237c392809f203a248418081a1086e36fc2db8cd4813f012c0b480f7013d027634384dd0a624a6c36987b70f76190c4ca87250eda05d2004c0071faa132c0008f87211202740048106813b001c04e9088801300040038f8700363cb4597909f00823f5424484df01ca1ba434384bf1322024400490ae820f001485640f180ba24f2018cb2f213d00b60ce800a800f001c59780071b92001c016801b1e4a00fc0598815149e00c43408c970c1617dc34b4031929e3cca00ac015006103a600a814c81b7005491740d9802a0be2067c0152345032e00a8cd08153005453240a5802a1df2048c01523dd023e00a914a809f00542574045802a440a016c01b00023bc45978007898e006c0168045009e393c7958fd30122096c0038e4f10362fa414c9287037e232c45a806b098e023a003cb29000e4ab480d40919c9e3f4c03584c720f246644068b29224e22cc465928717d206fc14c8267011f023c230809101ba13aa04dc63b08ae1a045fe40918de2429c2f98e91098e00cc2fa90a309ba167c2f485490aaa115c31d867b22421b4a047c8cb01ba4c62027c02d008a013c84382451fa5001e43480070015013e6f486e10121011601680010036137c7788833008a013c0478f8f0dba1bc412d804d1ebe01ac71c8033255e0a649bf8415082e2e047098daa811f01147af8f7f0de203c2027c001005a137c419801b1de2011402786f10d02096c7af8f8f1f061a4426384290dba1e5434c8909149e22cc43f88cf0b8e4d242ca84e50f7218ec2a485f31f16122c26e867b1bfe1ec42f3404f9f063e147af8f7f01e21b6c05487951f1d01167af8cd91f0100b60278045005a2524852402d808a1c8c0164045809e131c02290a5244a118c98d8a2d1fb639443f74045803600b40278045098e023c23190870d0e1ba4052408f898e1ea404790870d0e026c36d80a581a60a1c83c91991fa620340358d5c81372dec8aa8199007e00f483c901b050e0c44184815f07b1023e2638de9263628b40f586db0a3a17cc6d940459e4e3cac23180410089013e01680011f1a1c8c000804f1efe01fe14386870c5a1a7a027c6871f023e1437484bf0f521aac30581db01d23d7a016c001003600b40278f2b214a424c8208f85210e3f4c5bb81990e2e48ec2b8404f8036013c4a4807f0136023c842901703421fe47e7409b811e42140678fce811f010423192b10dc60462042c26301ca2b5203fc04108c63c9c022c0452561013e01680011f1a41040008f811f06137c37480e51f1e107c371840918e100be0109204805b131c000801b005e013c0168f8520f2429484985710efe406c57f83011fa62034408806b224e209c8eb8be9097e1bdc343807f026e)))) (q (q (ReplayFast.packedGroup 6 0x8e400a40b78522311a053c03b08d2061a04bc8c90f71024e0208488811f12b4544407f8aae116200eca69003a1c14094401d98e20abc62a400380061ba400e862d0d0e12fc07a8dd3083d01d623a864a80b7005c06a404788d20bc2022c53b26c900ce26e811a805311d4081401588ea024a001c00300b60072001c01d002a18b4374826324ca00740468003005200cc31686e904c63e6434384bf0d561e8c3ce8725169e410465f848b014d010e02190f909a23ffa00ac01d011a18b43748003005200cc343801509ba4c4c25f80d90d560094068401580fe007465f810f01c6000c014808d0c5a1ba4348803303ce1a1c00a84bf0a7a1aac3d1879d00ea02dc93583ff011e1d74525833f067a1c9403c88df027e47dc02380450d9203dc0de80db00023b72047c01d0c5a1a1c37484bf0d56000c01480331f3219d409f86c923ed01d687e8fb7200a43c47a79091008630ca023c72501f6011494f9340802b01fc00e8cbf021e038c0018029011a18b437480330d0e1d6c089801504a6197433882030296124c24f84a30d561cf43ce872511be023c03a856b0b6e0ca48ff8047057230243b0809700d901d60718203019608140fd811d24d601d419f8079008a035407b80fb008e31a415c8c0b0fca138c60e8c6d0ba243e2023cf9f212e3fc484290e52132010402340cba13a43c49c482b8811f041c46b4015803a000c0148cbf021e038c03f8113022e032c857801d011a000c01480330eb61db43ce872511be2d3c65f80e30c5a1ba409f91f701d204342db8015011e065c2d18075023903a63ad8bab0ad635dc28d85a30285005608681bd0a3615bc2b985590cee4d3432480790029032e00e808d000600a4019875b0eda1e7439281130dd21b1c5259171065215ac85780cb04ea03a42048a6918e204a61588c52823b032c13a80e918d210243e68c76822f007431686e90d0e12fc3554113803a18b48e4407f80fe0072087d041003904360a1811d0b45041e52583f7081900ce0198ee281d7000485440e9a1ba17d486f409781d23ecc7b280971ef103a60cf81a12025036e6088c071826284c27b40d58a32034e07485608053034c5c286e909b61a1c323802881a71ba4343801d0c5a1bfc26d86470296094c9bb40d18f461e740a040cb98de32043e78c82816f02dc06587e10f9e3222065cc850f96321a026c11f009902de6388c730f8e31da026cfa3153a3bfa00ec01d016e013205dc05f09a24c3c40c80d0816f000400ec01d015603642618bb309b61a1c374864718a102763ee8395213901de2048126803b022c00e907c80eb1004935401d8116007402640658c1628fa00ec6e909b61a1c3238a031f8201dc00e808b1c7e1ba426d86870c8e280c9898072803b0074045806500ea1ba426d86870c8e280c7e08077855601dc93b40759f820a640a9807508c201f47a384ab1fed01d624d86e909b61a1c3238a032626298c9868a9d220e040c44e401d8dd2136c3438647140614d4032801d01c60274065401d89b6191c29a85d9162e1ba43438a0302a63f04045849b019601d400e82c114c625c4230807d064502d65448a7122aa2034158823080eb191c26d85350dd21a1c50180cb003a117c98984bf0a7a104c3ce807524d5027614689648117000432384db0a6a1ba43438a030196007493b40758abe2652039d27700ea2a74883876f0e41019e930800080cb4984000804d800642a2023c04720e2221c82240478dc604a2021c4c909964002003c04303b60ddc08980ed022d000e0018cbf009a1bb4084868700ce3f947048109212e0134001926909363c2c0328e191fee011c2618283054a02ac37691ad0e8a1a1c3118007200e10a46f78a5f1f863f242cc811280cf013437686871c12042484b80030986013414182a501561bb48d6874509361a1c311800724d237bc52f800b1e5e42c405a901e8007000c820804c804f0c341b94003809a1a1c3768e0902123e240848fd70006042401391a725762a3485081bf08a24892013c06b000602b434384bf0b4a013c262804d0dda1a4403392bb0c56022c069880d224e22cc9438be9037e0a64039846108a618ec206802723da065c2dc8017097501ce2d28443087e005c2dc922a80cf01ac0018109212e01340398815101a213c44c912711664a1c5f490a1037e0104033807d08ca2a3480f804d037e0a640568687097e169402784c5055a1bb4084842920fa04c4180819706ea009c40983ab081a1e3431d86ab08ae182c3ac813d0a8e07ca039c69101a64aec05b4003801601cc00181091f124aec34384bf012200742cf84dd009a1bb49898109212e126c0cf80b7102a20343fa883501763fdc1bb9367030201f423285f9053206fc2308f0b06f6027205bd225016e00fc86140bb809a1bb434384dd2626126c084814511023cbc23290a080e71a1c25f80030122167c0849097009a1bb41568691167e06f4039895501761b9c07089eb122e01ec133885713be0924180901e81a7489405b906b0efe00fc01e813a8007042484b8b3f1f1204247eb81092162043c55a800312a101360268cbf01a502ee25f83210e9e1e8c2e2404d809a04247eb404d8212422c25f804d01b6169408480bb01a606c40d480e724f232c400b90970292107c5e38c0d24560a1463a831907463162069c1390212) (ReplayFast.packedGroup 6 0x325a00bc08b1e6629b400080170046429400081190029008e000801501163eb47fd829b00be478499940178002005404590c71ff60a6c11f805f014a08b2000c0b50002042400b802301d200a48c98a52805300a42608001055a137c93b8013007206ec07380c2807349dc02e801300020ab426f80e90052008c37080b50996039c93c8a53024e453413a84091b2d00a600080230dc202d40848017005200e477a9193012500e605a80010052008c01c84cb01e249da01cc0b50002132c00b881b224e2ca4464922526023bf42fa8ef88053000401180b50212005c5c280c68047005c0458f32800300a401c8047002e0004051827f01fa18240dd801300463c92014c49b0072011c00b808b02123d3401480a2818f031c77a40b5802e3c02011d2751969005e04584df08d2008c15680d90996017c073801701de017c26584691a9e130405584b51932147437086e3013e486c1348d530f55005e05a805f0206005c08b800109b6191c23a80f708b1040e05a84690996042408186e109d223248938f21037e04840004103970a3ed2077c0171a9d02d602f84cb007611a405a40d989be008c15680e701b21b84074800108ea49dc3238f9700ba03bc07bc03b08d213b45058c79119a182c2b58807240219e2074cb850001036626f8106814f1e54204869905761f9c33f8112802f0ab426f86db0dc6005a051c04700460054213849b170a022c0518e0b1df63be4776868124ee030402e8ee11ddd028e045807d08c2109c7808f331e620324531800b00ba042a01cc0010072011c24d80c88073011c01180150936028c0538f290002002c26f8003084e3c047988f330996166401c93271e2100e626f80030071029e05184c101560362051c023002a029c7948ef101464bbc074880c814f00040238023002a029c77840e99e02002c55a8f30814f01f423085228147067c0054075838622f2023cf270047011c00a8469011601d407b908f022a029c27486151192449c0818f810146017c3fb80e900463c84957821f06b6091c4298e810209028e07b8469211e045427488cb135e029c30a80a32121040e00a8047011601d407b908f022a303a051cfdf0c122be48424075808e424400a808b021200ec234849b0b3e043405584c1211e1b742fc84dd14fa01d404b8feb02063b1c76280a309d1043600a808b008e424408786dd170a042401d84690219043e0848b8521c104367cd8d951fd503de26584c91fd903763af870d0e321d6c31c8674819b203491240478116033406e8047002a11a407b827f04f6043207bc4c1084e3f6c7ec84c9021e014c30488ef1aae03dc7e8410f9fb611a47e688651156233461e410d9fb61c747e840dd808e126c2cf84c1015617e426e8a7d00ea036600080978bf2167c4c08e6f1d3a0472023c01508d201f406c80150936011c06e8f6708d2109c0848f650d0203247ae8f6b22721b7404b40478116042406c8015007611a4023811b1c7a38ec7d98fb70dba028c3dc40d9802a11a403e80d881bb022c7b440d9821203345c28f64819b0004023c49b008e005205fc49b0219011e32384db0de211d4023831300fe1db497f8072814702fc051401581b2421c09480151e5502ee0848f4c802b00540004075898202ac048809f0bf21a3446f81c0802b043c00a84df0006429200ac10f002a3f4a01bc6091fdd005624d80bb021e032400a402984fe06ec01440158016137c00180390c8e1bc426d801508c20c4c03a807f00e626840e68a0315a21db439086730c62132c790881b00be00dc83c80cd14460b444ad40158de2137c0018039002a41e401b805f099611d403a89a1039a3c8451a80cd103500e632386f10982136c0558bc300a206dc6f780fd05a20b0481b8087081a12a43478271062e1ec40a74037807200dc81440bb893604a400084df0006429426f80e10de203245c280dd017504a60878000823b17e4692411b82123ed208bcf8b0bea3e3a08ac4df0db61b7406d411385324a4a088c2791c5d043e24d84db08da0c4c3788647028e280c039410780063f6a064cb8509b6030423a831281831bc432384db24ee01cc00f82a9020e280c20684a906dd00a626d927708ea004c18980c901821264014401584ba0052086c25d0de20052081c4c7262d03ee18081a1022103d64328c8b114d035630a80d481973fd426580ca815306b405440db802e424206ac17f244900760d985a50039032e0028ff4802f005c06a90a6817707344d08c22802f005c80690b5002e036c0848df121723d6c87f803b08d20a6c38380bb0196434a074c03b07d9036e85a8109268e005e85a90b901ea03a400b86e10992109c786803b08d21a0408a84e925521664465851d1f9626bc7f9401781d203d485a86e12172039c00b80da81ef002c0cc92b681eb42e485a80e91f1e1b842648041181e087478040e980ce42d2063c0410439005e0738016803b00745464017a4f2014c00b401d8e0209dc0d54017898249e40d88017018e4b0c5e3828501d20d0c135828f0762378400e40e983a6363c5d783fd003902a6837870101e6074a03cc33b067201e405440e394a63fd206dc1a3039a308a06ac0d501b329b400040d5a4c637245978c970c163d547de90d1047e28fa068c4d10009016e015805a808f11d432387210ce608e430580468197)) (q (ReplayFast.packedGroup 6 0x31946f780ab00621ae41c4831724c20164069858e80b7035c033404f800a14ec027811701c6044c08c805b084e0bea02dd26100f1013e04480a9022d00160028017968e000a008c2450169001e2cf912724b6001a007c80d12ea2e1400b80b4800b00145a380a6800b2d1c0818b4701462d1c0028011001e2e1402780eb00a70914014404f970a01f4023c46501d500465a38011001e001408a8b8501d6017c2678029251a027401c86df0c12011a008cb47001e001408a80910d1a1304055809f09361bc426e85f9170a006c02788df243609a408d87ab0e921d1401d842700be03ac00584cf08ca03b40088377148600e40eb80531e35012631d8516801f2d1c0518005001e0364068849b00920364691800b01d6032401440498076119403e893701de03a4140400f968e00140078049022a0ab403d80e701d6128426080c324f203140dd803f039a35c40008c1c8093045494682ad00721824024400f968e028c02d849b0052036408a806501d649dc00980fd001d019606480ea80b72d1c0518005022a00a406c84650982016c0dd81b1001f046c007800a80b723bc01c85051bee046a027c04f03821a3c091400789ba17e400b892706f6441a002cb4700ce016c00280070272001c0568f8480b7001c6e180a6802f13742cf85f9191611843788016800f375c0518007000a016c014921f01d5016e081800700fa1184020800501d6016c13386f10936005c981405b81d601ac26786f10082109c06c805b0332211434080b31386203414c9127116640fc94385d5037e115c8f6863b1d45016e03e846101d6016c06c809d00d6133c13386f10936010421392ef23ae205440681bf007e293c89388b317d20a6403281b302361e54340903f0d36175430589d080cb169499d8bc70326007c01580250012292c51b8ca502da15e42c2837f070617145ad867c80b71bc424c849301b201ac2678041084e4bbc8eb880d224e22cc5f4829901361b4a00bd127250e06fc99d84dd0b3e17e42f680170bd21edc34686c50aaa1c943b6867a805b126424b84930bf2005a003cdd7000d005e03584cf224e22cc9438be9037e0a6409b4007800a001c08180a3002e00a401c818d01d5005e08a80eb0c12046c00b8cdf005a00a400580cf0139005e304808d04c61304055810f0052381c024809f11be005a024c06b099e036c023c001024d005e2fc859f0c12130413485bf0f5602f49b64007884e045402480d70d4201740034005905e0014930810d018e0294023801700ca2e1406d8a06802f011c0928121018e04345c2805b019602642688016800b02fc04b800524c204ee05784fc800b025c05f9261021a019400284d10275025e41780bf24c2045c0528053021a182408d84c10156039c93c8099012e003c065413b970a032a067c37702762244067409181561304048413b85364d9a06dc6db0dbe036a007c3770b321344076819d131a124441e800f1f4902b605386d71e55013e05685a5009d04e684390a5048a427a099c1190176487c083410189ae11cc25e40c181ce2f0a02dcb8501810096012805a810f1bac0014033810e00ca039c6f100e503ee19b810080c306fc54681a2807f068c06c400d90be2054408884f104e018426a800d007e03ea054c5a50151001e0248dbb01ae03f401c8cdf1786046c00580070145000600081488263000476e41298002469a092c0011c4d04860008e2a8237000484b411980023eea08bc0011ded04560008f88822700047bd410f80023a82086c0011ea5042600090ce820f000487d410580024402081c001216503de00090e281e3000486c40ef80023b2a074c0011d91038e0008fb881b3000485840cb80023d42063c0011e8d02ee00090f2816b000487540a780024282052c0011e2d028e000901e813b000485a409980023c7a049c0011e91022e00090ca80f300047d840778002437203ac00121f9019e0008f2e80cb000479f4055800242f2023c0011e7100e6000907c806f00047eb40298002422a011c1690012138200bc59900e900060338000802b105c99e4001800200547958015021229b47964015821200a400a802314da3e1a00ac03900020054084801724c600dc87690f10bea038a01bd2630072011c32384db24ee01740008015002e1b8401b84cb0c120154265805d0002005400b84df14a645342f985f504ea0ddc75c906c80ab43d403b9098806f005c00080150dc23fe47fe84c90bea4c0446588cf135e21b446280a7006d011e931803924ee01740238055002e000400a86e100ba132c35e8001002a005c11a90c880ab132c0008015002e1b8435e90c4808f00047e94039970a00a400080150212005c370803900463d9402f84cb1a8e0b7a01cc59f09ba000400a8109002e1b84156869109be02ac260809f009e1a3401c8ff51db63b64071805f099624fc093914d1036237c4d7921b013a45e201cc0ab00aa01e402a859f09ba130405580e702c249e404c8124805302bc01a80b30046205452780170002083c00a40238002005408480170046032c7d340238002005400b80231ec62e147d582351f5d008e00b8001002a00d45c2821d1ff2121c7fe4017802e008c04580ba804700040848017011643bc93180230116000408480171b9243ba011c08b0002005408480171f6a433411f90ef00ca) (q (ReplayFast.packedGroup 5 0x8a004c0af01ca133c00d80af01ca01ac26780410a76008451392f100ae003c0218bf902c6134a000c017168e00240158001017600440784001802a002401580af01ca00140108019000214ec2fc859f09ba06e42df801d00624894406802d011601d436f80d4803b14ec0fc8c5d15aa122c22780f300b1006626e85f90b3e29f42988057011a0064000c0af01ca107c000801c804302bc09980f6803b02bc56740198372011499c8062802b00240158005014e006401080af01ca006c00a846125e20434083810923d203da00ac015020a043408380610075005605780e5002a31ec49b80db00a9005605780e5002a02da00dc04116863b4c00f805d09c2010a00cc0af01ca0064007c53b001d006605780e5083e0004638810301b600a200ac06d01b60822007c05703ce03fc1c78311003a06e40e6803f025e307c60d80250e763084360830a8013029c007802b000a01f4230801900120824912880d002a08e424d85f90036001c28a808a802b00ac03e8005015e003c230801900120054070849b01ba14c42cf85f90a76009c0b1816b19f60b9c57d8db7124d009e26e85930b161dbc3b6855d15a233ec8898cf4802b00ac03e800508c2006424d802704ca095429884dd0b3e17e429d81b9008a29f40fc80630c861b4c5018014804f00ac03e8005001e118400c849b01ba14c426e85f90a7606e402281f926de018c3b786430da6280c153801599f6490c09a4009893605a41338009002a008e0b4804b0bf214ec93f844e802b099c92a806f01ba05a400a8023004e33ea011d25500de01c406e81690012012c019812d0a8203ec7248606803300ac03e804f004200ac020800504ce495402e804900fa1184011400f84ba126c01580050032011c01780c7001e2a22017c48b005d011e00c825d093600ac002807d08c24cec0179225101a011c24d8007012500be12e933b0a62137404681690c364d84004806f1c361c9456887b70daa0aa4160802e803300ac00280a700fa0064027c04700cd006612e807d08c24cec00c804100424d8402e80499da6010e057803f0262475a010c4cf0085006612e849b015e0c4413c8ee719ba182c01081e126c2038417282a92486044400c81990a3a10f2018c07700aa01b407a402b968e00ac053402f82d2015c12f9185005e4c12015c02b006221cc002402b802e00ac018807b000a0144027804880a30224002404f8016017c2138e9b01b2042c0814049968e0304002403b88ca133c01d8f21252e45fc40e860b047222dc024867680632d1c08a402b802e2d1c002804f1786016c073848b036e48e4015805102d2061429d812b01e6) (ReplayFast.packedGroup 4 0xb47006e0004004800b000a000c081800700a5002e5c280ea800b0014000c009000212c4041400780020024005810f001a02e4597852b00ce03ac01a80b3000e2032006c0010012002c08a800b0172043c297400b896211ec2fe40098002002426b800b08b611ec2588b2f01be451a005c00108f629e2004c0012506001400180010012028c03380d9020600f4691800b001a04a425c85371bb21e340598681102a293c6a3869a801b0364002800900ce028c01e80b1102a213c02f84d123ae06fc691800b015e038400084b90a6e003c23f811b0a6e12e40518b57087e00e4905860b001a0c040f9808118b5003e0578003036637648f687a709020252004cb2f000100160009263022900060078001001200ac09d800f0002001424d86f309b611c418980690c8e3e5c039801f002601fc1548a0314ea2b4461a81010eda15b4339874d0259003e0008475001e0004291803f001200ac033808f01b1003e002800108ea06b42d287011d3e2a3429d84db0626047c07c804d248604748a4836710590026930800180021bbc0158001010e002485280b50de20914078400980021bbc07580010dde0004043802b000a1bc400484dd000a00ac00080870de2002405780e5001e167c2fc8a2719160332007c6f102d2021424580a109c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35971 : (runProg 6 (evenMask 217) (s35971,get4 s35971 0) p35971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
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
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h71 h80 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z7140 u71 71),(R u1 Z3 1)⟩,⟨Z918,Z4160,Z918,Z918⟩,⟨(R u91 Z1598 91),(R Z4735 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,Z5788,Z2488,Z2488⟩⟩,⟨⟨Z161,Z3577,(R (R Z7408 u16 16) u80 80),Z161⟩,⟨Z1136,Z4298,Z1136,Z1136⟩,⟨(R u108 Z1859 108),(R Z4885 u8 8),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6303 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z462,Z3786,Z7809,Z462⟩,⟨Z1324,Z4448,Z1324,Z1324⟩,⟨Z2061,Z5176,Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R (R (R Z6733 u16 16) u71 71) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4018 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,Z4594,Z1483,Z1483⟩,⟨(R u108 Z2266 108),(R Z5473 u22 22),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R (R Z6934 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R (R Z7197 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4192,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4776 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2567 u52 52),Z5990,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z189,Z3616,(R (R Z7445 u16 16) u80 80),Z189⟩,⟨(R u21 Z1160 21),(R Z4334 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1896 101),(R Z5058 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,(R (R Z6320 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨Z499,Z3837,Z499,Z499⟩,⟨Z1358,Z4486,Z1358,Z1358⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z5221 u22 22),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2943 121),Z6774,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z688,Z4050,Z688,Z688⟩,⟨Z1516,Z4628,Z1516,Z1516⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z5505 u22 22),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u110 Z3194 110),Z6987,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7254,(R u1 Z42 1)⟩,⟨Z1003,Z4228,Z1003,Z1003⟩,⟨Z1760,(R (R Z4805 u8 8) u22 22),Z1760,Z1760⟩,⟨(R (R Z2619 u52 52) u55 55),(R (R (R Z6109 u16 16) u71 71) u80 80),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨Z294,Z3665,Z7522,Z294⟩,⟨Z1230,Z4370,Z1230,Z1230⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z5093 u22 22),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u119 Z2840 119),Z6454,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z4520,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2159 108),(R Z5326 u22 22),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z6829,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z737,Z4090,Z737,Z737⟩,⟨Z1540,Z4664,Z1540,Z1540⟩,⟨(R u110 Z2378 110),Z5634,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3266,(R Z7043 u71 71),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,Z7343,(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z4264,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,(R Z4838 u8 8),Z1818,Z1818⟩,⟨(R u116 Z2684 116),Z6202,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3718,Z7657,(R (R Z401 u71 71) u80 80)⟩,⟨Z1247,Z4410,Z1247,Z1247⟩,⟨Z2019,Z5139,Z2019,Z2019⟩,⟨Z2875,Z6569,Z2875,Z2875⟩⟩,⟨⟨Z593,(R Z3987 u8 8),Z593,Z593⟩,⟨(R u91 Z1421 91),Z4552,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2222,(R Z5445 u22 22),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6890 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4128,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z4702,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z5724,Z2418,Z2418⟩,⟨Z3282,(R Z7084 u71 71),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7149 u71 71),(R u1 Z9 1)⟩,⟨Z924,Z4168,Z924,Z924⟩,⟨Z1621,(R Z4755 u8 8),Z1621,Z1621⟩,⟨Z2537,Z5918,Z2537,Z2537⟩⟩,⟨⟨Z165,Z3591,(R (R Z7425 u16 16) u80 80),Z165⟩,⟨Z1140,Z4306,Z1140,Z1140⟩,⟨(R u116 Z1863 116),(R Z4902 u8 8),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u101 Z2732 101),(R (R Z6308 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨Z1331,Z4456,Z1331,Z1331⟩,⟨(R u57 Z2067 57),Z5187,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2928 57),(R Z6739 u71 71),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4026 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1496,Z4604,Z1496,Z1496⟩,⟨(R u108 Z2270 108),(R Z5481 u22 22),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3150 121),(R (R Z6938 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7205,(R u65 Z30 65)⟩,⟨(R u91 Z970 91),Z4202,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4786 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2578 116),Z5999,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z193,Z3633,(R (R Z7453 u16 16) u80 80),Z193⟩,⟨(R u119 Z1183 119),(R Z4344 u22 22),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1901 101),Z5070,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z6339 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,⟨(R u27 Z1376 27),Z4494,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2142 u46 46),Z5261,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨(R u57 Z2947 57),(R (R Z6782 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z702,Z4060,Z702,Z702⟩,⟨(R Z1524 u22 22),Z4640,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2316 101),Z5521,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3204 110),Z6993,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R (R Z7295 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z1012 u52 52),Z4240,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1765,(R (R Z4810 u8 8) u22 22),Z1765,Z1765⟩,⟨(R u119 (R u116 Z2627 116) 119),(R Z6126 u71 71),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z298,Z3689,(R Z7530 u128 128),Z298⟩,⟨Z1235,Z4380,Z1235,Z1235⟩,⟨(R u37 Z1960 37),(R Z5099 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2849 119),Z6461,(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨(R u91 Z555 91),Z3882,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z4528,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z5381,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z6848,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4100,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1544,Z4672,Z1544,Z1544⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨Z3270,(R Z7060 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7354,(R u1 Z100 1)⟩,⟨(R u116 Z1035 116),Z4274,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,(R Z4845 u8 8),Z1831,Z1831⟩,⟨(R u116 Z2688 116),(R (R Z6236 u16 16) u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z405 u80 80),Z3724,Z7702,(R Z405 u80 80)⟩,⟨Z1253,Z4420,Z1253,Z1253⟩,⟨(R (R Z2034 u8 8) u38 38),Z5150,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u119 (R u116 Z2886 116) 119),Z6618,(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3994 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1425 91),Z4564,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2254 108),(R Z5451 u22 22),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6898 u71 71),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z887,Z4136,Z887,Z887⟩,⟨(R u27 Z1566 27),Z4710,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,Z5735,Z2430,Z2430⟩,⟨Z3317,(R Z7108 u71 71),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,Z7178,(R (R u1 Z18 1) u5 5)⟩,⟨Z930,Z4176,Z930,Z930⟩,⟨(R Z1631 u16 16),(R Z4762 u8 8),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2551,(R (R Z5969 u16 16) u80 80),Z2551,Z2551⟩⟩,⟨⟨Z175,Z3598,(R (R (R Z7433 u16 16) u80 80) u128 128),Z175⟩,⟨(R Z1144 u85 85),(R Z4316 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z4915,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2753,(R (R Z6312 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z480,Z3817,Z480,Z480⟩,⟨Z1350,Z4464,Z1350,Z1350⟩,⟨(R u57 Z2080 57),(R Z5193 u22 22),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2932 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R Z4034 u8 8),Z666,Z666⟩,⟨Z1501,Z4612,Z1501,Z1501⟩,⟨(R u108 Z2274 108),(R Z5488 u22 22),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3167,Z6948,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,Z7228,(R u65 Z34 65)⟩,⟨(R u91 Z979 91),Z4212,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4793 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2582 116),(R Z6027 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3641,(R (R Z7463 u16 16) u80 80),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1208,(R Z4354 u22 22),Z1208,Z1208⟩,⟨(R u101 Z1932 101),Z5080,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2803,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z511,Z3862,Z511,Z511⟩,⟨(R u91 Z1380 91),Z4504,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2147 108),Z5308,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R (R Z6788 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4068,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1528,Z4648,Z1528,Z1528⟩,⟨(R u110 Z2367 110),Z5594,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R Z3233 u55 55),Z7001,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R (R Z7299 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1018,Z4248,Z1018,Z1018⟩,⟨Z1787,(R Z4814 u8 8),Z1787,Z1787⟩,⟨(R u116 Z2676 116),(R Z6158 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3696,(R Z7545 u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨Z1239,Z4394,Z1239,Z1239⟩,⟨(R u37 Z1973 37),Z5116,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 Z2854 119),Z6495,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z565,(R Z3974 u8 8),Z565,Z565⟩,⟨(R u27 Z1397 27),Z4536,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2194 u44 44),(R Z5429 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2998,Z6858,Z2998,Z2998⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4110,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1548,Z4682,Z1548,Z1548⟩,⟨Z2389,Z5660,Z2389,Z2389⟩,⟨Z3274,(R (R (R Z7071 u16 16) u71 71) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7369 u128 128),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4282,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1849 108),(R Z4855 u8 8),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2693 116),Z6254,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z429,Z3762,(R Z7740 u128 128),Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4430,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2053,Z5163,Z2053,Z2053⟩,⟨(R u119 (R u116 Z2892 116) 119),(R (R Z6716 u16 16) u80 80),(R u119 (R u116 Z2892 116) 119),(R u119 (R u116 Z2892 116) 119)⟩⟩,⟨⟨Z618,(R Z4002 u8 8),Z618,Z618⟩,⟨(R u91 Z1429 91),Z4576,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),(R Z5455 u22 22),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,Z6907,Z3105,Z3105⟩⟩,⟨⟨(R Z904 u22 22),Z4144,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1584 91),Z4718,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2434,Z5751,Z2434,Z2434⟩,⟨Z3323,(R Z7119 u71 71),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R (R Z7191 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z934,Z4184,Z934,Z934⟩,⟨(R Z1653 u80 80),(R (R Z4769 u8 8) u22 22),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2562 u52 52),Z5973,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z184,Z3603,(R (R Z7439 u16 16) u80 80),Z184⟩,⟨Z1148,(R Z4326 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z5005,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6316 u16 16) u80 80),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,⟨Z1354,Z4472,Z1354,Z1354⟩,⟨(R u121 Z2106 121),(R Z5215 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6759,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,(R Z4042 u8 8),Z671,Z671⟩,⟨Z1507,Z4620,Z1507,Z1507⟩,⟨(R u37 Z2291 37),(R Z5496 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3181 u46 46),(R Z6958 u128 128),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7245,(R u1 Z38 1)⟩,⟨Z989,Z4220,Z989,Z989⟩,⟨(R Z1734 u38 38),(R (R Z4801 u8 8) u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2592,(R (R Z6044 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨Z284,Z3651,(R (R (R Z7482 u16 16) u80 80) u128 128),Z284⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4362 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5089 u22 22),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u119 Z2834 119),Z6365,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z4512,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z5320 u22 22),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z2955 57),Z6798,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 Z716 110),Z4078,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1535,Z4656,Z1535,Z1535⟩,⟨(R u110 Z2374 110),Z5607,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u119 Z3252 119),Z7011,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,Z7310,(R u65 Z70 65)⟩,⟨Z1026,(R Z4256 u22 22),Z1026,Z1026⟩,⟨Z1812,(R Z4827 u8 8),Z1812,Z1812⟩,⟨(R u116 Z2680 116),Z6189,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z392,Z3712,Z7644,Z392⟩,⟨Z1243,Z4402,Z1243,Z1243⟩,⟨(R u101 Z1995 101),Z5121,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u119 Z2858 119),Z6534,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z3982 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z4544,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2200 108),(R Z5436 u22 22),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6877 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4118,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1552,Z4690,Z1552,Z1552⟩,⟨Z2406,Z5710,Z2406,Z2406⟩,⟨Z3278,(R (R (R Z7077 u16 16) u71 71) u80 80),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3570,(R (R Z7401 u16 16) u80 80),(R Z139 u71 71)⟩,⟨Z1132,Z4290,Z1132,Z1132⟩,⟨(R u116 Z1854 116),(R Z4861 u8 8),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2697 116),(R (R Z6294 u16 16) u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7771,(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4438,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2057,Z5171,Z2057,Z2057⟩,⟨(R u116 Z2904 116),Z6726,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z628,(R Z4010 u8 8),Z628,Z628⟩,⟨(R u21 Z1461 21),Z4584,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2262 108),(R Z5469 u22 22),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),Z6923,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z909 u22 22),Z4152,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1591 91),Z4726,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z5773,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3331,(R Z7132 u71 71),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7142 u71 71),(R u1 Z5 1)⟩,⟨Z920,Z4162,Z920,Z920⟩,⟨Z1606,(R Z4752 u8 8),Z1606,Z1606⟩,⟨(R u57 Z2490 57),Z5829,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z162 u8 8),Z3578,(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z162 u8 8)⟩,⟨Z1137,Z4300,Z1137,Z1137⟩,⟨(R u116 Z1860 116),(R Z4888 u8 8),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6305 u16 16) u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z463,Z3789,Z463,Z463⟩,⟨Z1327,Z4450,Z1327,Z1327⟩,⟨Z2062,Z5177,Z2062,Z2062⟩,⟨(R u57 Z2921 57),(R Z6734 u71 71),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4020 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1489,Z4596,Z1489,Z1489⟩,⟨(R u108 Z2267 108),(R Z5478 u22 22),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3143 121),(R (R Z6935 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3401,(R (R Z7199 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),(R Z4195 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4780 u8 8),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2568 116),Z5992,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z190,Z3617,(R (R Z7448 u16 16) u80 80),Z190⟩,⟨(R u21 Z1162 21),(R Z4336 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1897 101),Z5062,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,(R (R Z6330 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,⟨(R u27 Z1364 27),Z4488,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2139 u44 44) u46 46),Z5236,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2944 121),Z6776,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4052,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1519,Z4634,Z1519,Z1519⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5506 u22 22),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u110 Z3201 110),Z6989,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7257,(R u1 Z43 1)⟩,⟨Z1006,Z4230,Z1006,Z1006⟩,⟨Z1761,(R (R Z4806 u8 8) u22 22),Z1761,Z1761⟩,⟨(R u119 (R u116 Z2621 116) 119),(R (R (R Z6110 u16 16) u71 71) u80 80),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨Z295,Z3666,Z7523,Z295⟩,⟨Z1231,Z4372,Z1231,Z1231⟩,⟨(R u101 Z1941 101),(R Z5094 u22 22),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u119 Z2841 119),Z6456,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z4522,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2160 110),Z5342,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2976 121),Z6830,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z739,Z4094,Z739,Z739⟩,⟨Z1541,Z4666,Z1541,Z1541⟩,⟨(R u110 Z2379 110),Z5635,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3267,(R Z7045 u71 71),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7348,(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),Z4266,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,(R Z4839 u8 8),Z1819,Z1819⟩,⟨(R u116 Z2685 116),(R (R Z6233 u16 16) u80 80),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z402 u71 71),Z3719,Z7664,(R Z402 u71 71)⟩,⟨Z1249,Z4412,Z1249,Z1249⟩,⟨Z2028,Z5140,Z2028,Z2028⟩,⟨Z2879,Z6570,Z2879,Z2879⟩⟩,⟨⟨(R u108 Z595 108),(R Z3988 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),Z4556,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2250 108),(R Z5446 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R Z6891 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z866 65),(R Z4130 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z4704,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2420,Z5725,Z2420,Z2420⟩,⟨Z3283,(R Z7086 u71 71),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R Z7164 u71 71),(R u1 Z10 1)⟩,⟨Z926,Z4170,Z926,Z926⟩,⟨(R Z1627 u16 16),(R Z4756 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2541,Z5956,Z2541,Z2541⟩⟩,⟨⟨(R Z166 u8 8),Z3593,(R (R Z7426 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1141,Z4308,Z1141,Z1141⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4910,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 Z2734 101),(R (R Z6309 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z3811,Z472,Z472⟩,⟨Z1332,Z4458,Z1332,Z1332⟩,⟨(R u57 Z2070 57),Z5188,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2929 57),(R Z6740 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,(R Z4028 u8 8),Z647,Z647⟩,⟨(R Z1498 u85 85),Z4606,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2271 108),(R Z5485 u22 22),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3155,(R (R Z6941 u16 16) u80 80),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z7207,(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4204,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4787 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2579 116),Z6000,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3635,(R (R Z7456 u16 16) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4346 u22 22),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1902 101),Z5072,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,(R (R Z6340 u16 16) u80 80),Z2800,Z2800⟩⟩,⟨⟨Z508,Z3859,Z508,Z508⟩,⟨(R u27 Z1377 27),Z4498,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5265,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2948 57),(R (R Z6783 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z703,(R Z4062 u22 22),Z703,Z703⟩,⟨(R Z1525 u22 22),Z4642,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u101 Z2317 101),Z5535,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3206 u128 128),Z6996,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7296 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1013 u52 52),Z4242,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1773,(R (R Z4811 u8 8) u22 22),Z1773,Z1773⟩,⟨(R u116 Z2630 116),(R Z6130 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z317,Z3690,Z7531,Z317⟩,⟨Z1236,Z4384,Z1236,Z1236⟩,⟨(R u37 Z1962 37),(R Z5100 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2850 119),Z6463,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u91 Z557 91),Z3891,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z4530,Z1394,Z1394⟩,⟨Z2188,Z5399,Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z6851,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4102,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1545,Z4676,Z1545,Z1545⟩,⟨Z2383,Z5657,Z2383,Z2383⟩,⟨Z3271,(R (R Z7067 u71 71) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7357,(R u1 Z101 1)⟩,⟨Z1036,Z4276,Z1036,Z1036⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z4849 u8 8),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2690 116),Z6238,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z406,Z3750,Z7733,Z406⟩,⟨Z1254,Z4424,Z1254,Z1254⟩,⟨(R (R Z2035 u8 8) u38 38),Z5156,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u119 Z2888 119),(R Z6706 u128 128),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3996 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1426 91),Z4568,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2255 108),(R Z5452 u22 22),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6900 u71 71) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z892,Z4138,Z892,Z892⟩,⟨(R u27 Z1570 27),Z4712,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,Z5737,Z2431,Z2431⟩,⟨Z3319,(R Z7109 u71 71),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,Z7179,(R u65 Z19 65)⟩,⟨Z931,Z4178,Z931,Z931⟩,⟨(R Z1632 u16 16),(R Z4763 u8 8),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2558,(R (R Z5970 u16 16) u80 80),Z2558,Z2558⟩⟩,⟨⟨Z176,Z3599,(R (R Z7434 u16 16) u80 80),Z176⟩,⟨(R Z1145 u85 85),(R Z4318 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1889 101),(R Z4959 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2754,(R (R Z6313 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨Z1351,Z4466,Z1351,Z1351⟩,⟨(R u57 Z2083 57),(R Z5211 u22 22),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2933 121),Z6750,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R Z4036 u8 8),Z668,Z668⟩,⟨Z1503,Z4614,Z1503,Z1503⟩,⟨(R u108 Z2275 108),(R Z5490 u22 22),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3169,Z6949,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7238,Z35⟩,⟨(R u91 Z980 91),Z4214,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4795 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2583 116),(R (R Z6041 u16 16) u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3642,(R (R Z7465 u16 16) u80 80),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1210,(R Z4356 u22 22),Z1210,Z1210⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5081,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2804,Z6353,Z2804,Z2804⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R u91 Z1381 91),Z4506,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2148 110),(R Z5315 u22 22),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2952 57),(R (R Z6790 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4072,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1531,Z4650,Z1531,Z1531⟩,⟨(R u110 Z2368 110),Z5599,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3234,Z7004,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R (R Z7302 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z4250,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1788,(R Z4815 u8 8),Z1788,Z1788⟩,⟨(R u116 Z2677 116),(R (R Z6167 u71 71) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3707,(R Z7565 u128 128),(R (R Z324 u5 5) u8 8)⟩,⟨Z1240,Z4396,Z1240,Z1240⟩,⟨(R u101 Z1985 101),Z5117,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u119 Z2855 119),Z6497,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z579,(R Z3976 u8 8),Z579,Z579⟩,⟨(R u27 Z1398 27),Z4538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2195 u44 44),(R Z5431 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6860,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4112,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1549,Z4684,Z1549,Z1549⟩,⟨Z2392,Z5662,Z2392,Z2392⟩,⟨Z3275,(R (R (R Z7072 u16 16) u71 71) u80 80),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R Z7396 u128 128),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4284,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u116 Z1850 116),(R Z4856 u8 8),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2694 116),Z6257,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7745,(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4432,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2054,Z5165,Z2054,Z2054⟩,⟨(R u119 Z2895 119),Z6721,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z619,(R Z4004 u8 8),Z619,Z619⟩,⟨Z1446,Z4578,Z1446,Z1446⟩,⟨(R u108 Z2259 108),(R Z5457 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),(R Z6916 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z905 u22 22),Z4146,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1585 91),Z4720,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2435,Z5760,Z2435,Z2435⟩,⟨Z3325,(R Z7125 u71 71),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R Z7192 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z935,Z4186,Z935,Z935⟩,⟨(R Z1654 u128 128),(R Z4771 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2563 u52 52),Z5974,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z185,Z3613,(R (R Z7441 u16 16) u80 80),Z185⟩,⟨(R u21 Z1151 21),(R Z4328 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1893 101),Z5020,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6317 u16 16) u80 80),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨Z1355,Z4476,Z1355,Z1355⟩,⟨Z2112,(R Z5218 u22 22),Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R Z6763 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,(R Z4044 u8 8),Z676,Z676⟩,⟨Z1510,Z4622,Z1510,Z1510⟩,⟨(R u37 Z2294 37),(R Z5501 u22 22),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3183 u46 46),Z6973,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,Z7248,(R u1 Z39 1)⟩,⟨Z992,Z4222,Z992,Z992⟩,⟨(R Z1735 u38 38),(R (R Z4802 u8 8) u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z6065,Z2594,Z2594⟩⟩,⟨⟨Z285,Z3658,(R (R (R Z7487 u16 16) u80 80) u128 128),Z285⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4364 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1937 101),(R Z5090 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u119 Z2837 119),Z6390,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u27 Z524 27),Z3873,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1385 91),Z4514,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z5323 u22 22),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 Z2956 57),Z6819,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4080,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1537,Z4658,Z1537,Z1537⟩,⟨(R u110 Z2375 110),Z5610,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u119 Z3257 119),Z7013,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3514,Z7312,(R u65 Z71 65)⟩,⟨Z1027,Z4258,Z1027,Z1027⟩,⟨Z1813,(R Z4828 u8 8),Z1813,Z1813⟩,⟨(R u116 Z2681 116),Z6191,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z395,Z3713,Z7647,Z395⟩,⟨Z1244,Z4404,Z1244,Z1244⟩,⟨(R u119 (R u101 Z1996 101) 119),Z5123,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨Z2859,Z6536,Z2859,Z2859⟩⟩,⟨⟨(R Z589 u44 44),(R Z3983 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z4546,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2201 108),(R Z5437 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6882 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4120,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,Z4692,Z1553,Z1553⟩,⟨Z2414,Z5713,Z2414,Z2414⟩,⟨Z3279,(R (R (R Z7079 u16 16) u71 71) u80 80),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R Z7402 u16 16) u80 80),Z141⟩,⟨Z1133,Z4292,Z1133,Z1133⟩,⟨(R u108 Z1855 108),(R Z4864 u8 8),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2698 116),(R (R Z6295 u16 16) u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3782,Z7773,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4442,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2058,Z5172,Z2058,Z2058⟩,⟨(R u57 Z2915 57),Z6728,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z630,(R Z4012 u8 8),Z630,Z630⟩,⟨(R u21 Z1467 21),Z4586,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2263 108),(R Z5470 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z6924,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z910,Z4154,Z910,Z910⟩,⟨(R u91 Z1592 91),Z4728,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u110 Z2463 110),Z5778,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3335,(R Z7134 u71 71),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R (R Z7144 u71 71) u128 128),(R u1 Z6 1)⟩,⟨Z921,Z4164,Z921,Z921⟩,⟨Z1610,(R (R Z4753 u8 8) u22 22),Z1610,Z1610⟩,⟨(R u57 Z2493 57),Z5833,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z163 u8 8),Z3579,(R (R Z7423 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1138,Z4302,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z4898 u8 8),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6306 u16 16) u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z465,Z3791,Z465,Z465⟩,⟨Z1329,Z4452,Z1329,Z1329⟩,⟨Z2063,Z5179,Z2063,Z2063⟩,⟨(R u57 Z2926 57),(R Z6737 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4022 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),Z4598,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2268 108),(R Z5479 u22 22),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),(R (R Z6936 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),(R Z4196 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1659,(R (R Z4784 u8 8) u22 22),Z1659,Z1659⟩,⟨(R u116 Z2570 116),Z5993,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z191,Z3620,(R (R Z7450 u16 16) u80 80),Z191⟩,⟨(R Z1173 u55 55),(R Z4338 u22 22),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1898 101),Z5065,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,(R (R Z6337 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,⟨(R u27 Z1365 27),Z4490,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5247,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4054,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1521 u22 22),Z4636,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z5507 u22 22),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3202,(R Z6991 u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7264 u128 128),(R u1 Z44 1)⟩,⟨Z1010,Z4234,Z1010,Z1010⟩,⟨Z1762,(R (R Z4807 u8 8) u22 22),Z1762,Z1762⟩,⟨(R u116 Z2624 116),(R (R (R Z6112 u16 16) u71 71) u80 80),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z296,Z3668,Z7526,Z296⟩,⟨Z1232,Z4374,Z1232,Z1232⟩,⟨Z1958,(R Z5096 u22 22),Z1958,Z1958⟩,⟨(R u119 Z2843 119),Z6457,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z4524,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2161 110),Z5366,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2977 121),Z6839,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z742,Z4096,Z742,Z742⟩,⟨Z1542,Z4668,Z1542,Z1542⟩,⟨(R u110 Z2380 110),Z5647,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3268,(R (R (R Z7053 u16 16) u71 71) u80 80),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7352 u128 128),(R u1 Z92 1)⟩,⟨(R u116 Z1033 116),Z4270,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,(R Z4842 u8 8),Z1822,Z1822⟩,⟨(R u116 Z2686 116),(R (R Z6234 u16 16) u80 80),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z3721,Z7688,(R (R Z403 u71 71) u80 80)⟩,⟨Z1250,Z4414,Z1250,Z1250⟩,⟨(R Z2032 u38 38),Z5142,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2881 u52 52) u55 55),Z6581,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3990 u8 8) u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),Z4560,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2252 108),(R Z5447 u22 22),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6892 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4132 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),Z4706,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,Z5731,Z2427,Z2427⟩,⟨Z3284,(R Z7087 u71 71),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R (R Z7171 u71 71) u128 128),(R u1 Z15 1)⟩,⟨Z927,Z4172,Z927,Z927⟩,⟨Z1628,(R Z4757 u8 8),Z1628,Z1628⟩,⟨Z2547,(R Z5958 u71 71),Z2547,Z2547⟩⟩,⟨⟨(R Z167 u8 8),Z3595,(R (R Z7429 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R Z1142 u85 85),Z4310,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1880 37),Z4911,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R (R Z6310 u16 16) u80 80),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z475,Z3813,Z475,Z475⟩,⟨Z1345,Z4460,Z1345,Z1345⟩,⟨(R u57 Z2074 57),Z5190,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2930 121),(R (R Z6747 u71 71) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z657,(R Z4030 u8 8),Z657,Z657⟩,⟨(R Z1499 u85 85),Z4608,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2272 108),(R Z5486 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3158,(R (R Z6943 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,Z7210,(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4206,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4788 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2580 116),Z6018,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3637,(R (R Z7458 u16 16) u80 80),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,(R Z4348 u22 22),Z1201,Z1201⟩,⟨(R u101 Z1903 101),(R Z5073 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨(R u91 Z1378 91),Z4500,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5267,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2949 57),(R (R Z6784 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4064 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1526 u22 22),Z4644,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u101 Z2322 101),Z5550,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,Z6998,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7297 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z1014 u52 52),Z4244,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1782,(R (R Z4812 u8 8) u22 22),Z1782,Z1782⟩,⟨(R u116 Z2674 116),(R Z6138 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z320,Z3691,Z7536,Z320⟩,⟨Z1237,Z4388,Z1237,Z1237⟩,⟨(R u37 Z1969 37),(R Z5101 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2852 119),Z6493,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3915 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z4532,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2191 u44 44),Z5400,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2981 121),Z6853,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4106,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1546,Z4678,Z1546,Z1546⟩,⟨Z2386,Z5658,Z2386,Z2386⟩,⟨Z3272,(R (R (R Z7068 u16 16) u71 71) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R Z7361 u128 128),(R u1 Z104 1)⟩,⟨(R u21 Z1055 21),Z4278,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z1846 108),(R Z4851 u8 8),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2691 116),Z6245,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3756,Z7736,(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4426,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5158,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u119 Z2889 119),(R Z6713 u71 71),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3998 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),Z4572,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2256 108),(R Z5453 u22 22),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6902 u16 16) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,⟨(R u27 Z1571 27),Z4714,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2432,Z5742,Z2432,Z2432⟩,⟨Z3321,(R Z7113 u71 71),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R (R Z7188 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z932,Z4180,Z932,Z932⟩,⟨Z1634,(R Z4764 u8 8),Z1634,Z1634⟩,⟨Z2560,(R (R Z5971 u16 16) u80 80),Z2560,Z2560⟩⟩,⟨⟨Z178,Z3601,(R (R Z7435 u16 16) u80 80),Z178⟩,⟨(R Z1146 u85 85),(R Z4320 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1890 101),Z4980,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2764,(R (R Z6314 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,⟨Z1352,Z4468,Z1352,Z1352⟩,⟨(R u121 Z2093 121),(R Z5213 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z6755,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,(R Z4038 u8 8),Z669,Z669⟩,⟨Z1504,Z4616,Z1504,Z1504⟩,⟨Z2276,(R Z5491 u22 22),Z2276,Z2276⟩,⟨Z3173,Z6951,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z7239,(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4215,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,(R (R Z4799 u8 8) u22 22),Z1712,Z1712⟩,⟨Z2586,(R (R Z6042 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3644,(R (R (R Z7467 u16 16) u80 80) u128 128),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1219,(R Z4358 u22 22),Z1219,Z1219⟩,⟨(R u101 Z1934 101),Z5085,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,Z6362,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z515 27),Z3864,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1382 91),Z4508,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2150 110),(R Z5318 u22 22),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2953 57),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z714,Z4074,Z714,Z714⟩,⟨Z1533,Z4652,Z1533,Z1533⟩,⟨(R u110 Z2369 110),Z5601,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R Z3236 u55 55),Z7006,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R (R Z7304 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),Z4252,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1789,(R Z4822 u8 8),Z1789,Z1789⟩,⟨(R u116 Z2678 116),(R (R Z6174 u16 16) u80 80),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3708,Z7633,(R Z326 u5 5)⟩,⟨Z1241,Z4398,Z1241,Z1241⟩,⟨(R u101 Z1986 101),Z5118,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u119 Z2856 119),Z6498,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3978 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1399 27),Z4540,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),(R Z5432 u22 22),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6862 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4114,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1550,Z4686,Z1550,Z1550⟩,⟨Z2395,Z5671,Z2395,Z2395⟩,⟨Z3276,(R (R (R Z7073 u16 16) u71 71) u80 80),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R (R Z7399 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4286,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z4857 u8 8),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2695 116),(R Z6291 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R Z7762 u128 128),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4434,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2055,Z5168,Z2055,Z2055⟩,⟨(R u116 Z2897 116),Z6722,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z621,(R Z4006 u8 8),Z621,Z621⟩,⟨Z1447,Z4580,Z1447,Z1447⟩,⟨(R u108 Z2260 108),(R Z5458 u22 22),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3111 57),(R (R Z6917 u16 16) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z906 u22 22),Z4148,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1586 91),Z4722,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,Z5767,Z2443,Z2443⟩,⟨Z3326,(R Z7128 u71 71),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R (R Z7193 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z936,Z4188,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4773 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2564 u52 52),Z5981,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z186,Z3614,(R (R (R Z7443 u16 16) u80 80) u128 128),Z186⟩,⟨Z1154,(R Z4330 u22 22),Z1154,Z1154⟩,⟨(R u101 Z1894 101),Z5038,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6318 u16 16) u80 80),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z491,Z3833,Z491,Z491⟩,⟨Z1356,Z4478,Z1356,Z1356⟩,⟨Z2117,(R Z5219 u22 22),Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R (R Z6764 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,(R Z4046 u8 8),Z677,Z677⟩,⟨Z1512,Z4624,Z1512,Z1512⟩,⟨(R u37 Z2296 37),(R Z5503 u22 22),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u110 Z3192 110),Z6982,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3447,Z7249,(R u1 Z40 1)⟩,⟨Z995,Z4224,Z995,Z995⟩,⟨(R Z1737 u38 38),(R (R Z4803 u8 8) u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2616 u52 52) u55 55),Z6067,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z287,Z3661,Z7504,Z287⟩,⟨Z1228,(R Z4366 u22 22),Z1228,Z1228⟩,⟨(R u101 Z1938 101),(R Z5091 u22 22),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u119 Z2838 119),(R Z6398 u128 128),(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z4516,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2157 108),(R Z5324 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z6820,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4084,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1538,Z4660,Z1538,Z1538⟩,⟨(R u110 Z2376 110),Z5616,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3260 u128 128),(R Z7015 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3515,(R Z7319 u128 128),Z88⟩,⟨(R u116 Z1028 116),Z4260,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1814,(R Z4831 u8 8),Z1814,Z1814⟩,⟨(R u116 Z2682 116),Z6194,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z398,Z3715,Z7652,Z398⟩,⟨Z1245,Z4406,Z1245,Z1245⟩,⟨(R u119 (R u101 Z1998 101) 119),Z5124,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨Z2873,Z6538,Z2873,Z2873⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z3984 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z4548,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2203 108),(R Z5440 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6885 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4122,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),Z4696,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2415,Z5716,Z2415,Z2415⟩,⟨Z3280,(R (R (R (R Z7081 u16 16) u71 71) u80 80) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z149,Z3574,(R (R Z7403 u16 16) u80 80),Z149⟩,⟨Z1134,Z4294,Z1134,Z1134⟩,⟨(R u116 Z1856 116),(R Z4866 u8 8),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2699 116),(R (R Z6301 u16 16) u80 80),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z455,Z3783,(R Z7775 u128 128),Z455⟩,⟨Z1307,Z4444,Z1307,Z1307⟩,⟨Z2059,Z5174,Z2059,Z2059⟩,⟨(R u57 Z2916 57),(R Z6730 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z634,(R Z4014 u8 8),Z634,Z634⟩,⟨Z1470,Z4588,Z1470,Z1470⟩,⟨(R u108 Z2264 108),(R Z5471 u22 22),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z6931 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z911,Z4156,Z911,Z911⟩,⟨(R u91 Z1596 91),Z4730,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2466 108),Z5782,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3337,(R (R Z7136 u71 71) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R Z7147 u71 71),(R u1 Z7 1)⟩,⟨Z922,Z4166,Z922,Z922⟩,⟨Z1619,(R Z4754 u8 8),Z1619,Z1619⟩,⟨(R u121 Z2516 121),Z5851,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3589,(R (R Z7424 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1139,Z4304,Z1139,Z1139⟩,⟨(R u108 Z1862 108),(R Z4900 u8 8),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R (R Z6307 u16 16) u80 80),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,⟨Z1330,Z4454,Z1330,Z1330⟩,⟨Z2064,Z5180,Z2064,Z2064⟩,⟨(R u57 Z2927 57),(R Z6738 u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4024 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1495 u85 85),Z4600,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2269 108),(R Z5480 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3149 121),(R (R Z6937 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7204,(R u65 Z29 65)⟩,⟨(R u91 Z967 91),Z4198,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4785 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2571 116),Z5998,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z192,Z3632,(R (R (R Z7452 u16 16) u80 80) u128 128),Z192⟩,⟨(R u119 Z1181 119),(R Z4342 u22 22),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1899 101),Z5066,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R (R Z6338 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨(R u27 Z1374 27),Z4492,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z5248,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2946,(R (R Z6781 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4058,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨(R Z1522 u22 22),Z4638,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u101 Z2313 101),(R Z5508 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u110 Z3203 110),Z6992,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R (R Z7293 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z1011 u52 52),Z4238,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1763,(R (R Z4809 u8 8) u22 22),Z1763,Z1763⟩,⟨(R u119 (R u116 Z2626 116) 119),(R Z6114 u71 71),(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z297,Z3670,Z7528,Z297⟩,⟨Z1233,Z4378,Z1233,Z1233⟩,⟨(R u37 Z1959 37),(R Z5098 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2847 119),Z6459,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z4526,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2162 110),Z5375,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2978 121),Z6840,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4098,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1543,Z4670,Z1543,Z1543⟩,⟨(R u110 Z2381 110),Z5649,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3269,(R Z7057 u71 71),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7353,(R u1 Z99 1)⟩,⟨(R u116 Z1034 116),Z4272,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,(R Z4843 u8 8),Z1825,Z1825⟩,⟨(R u116 Z2687 116),(R (R Z6235 u16 16) u80 80),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z3722,Z7694,(R (R Z404 u71 71) u80 80)⟩,⟨Z1252,Z4416,Z1252,Z1252⟩,⟨(R (R Z2033 u8 8) u38 38),Z5145,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2882 u52 52) u55 55),(R Z6597 u128 128),(R (R Z2882 u52 52) u55 55),(R (R Z2882 u52 52) u55 55)⟩⟩,⟨⟨Z605,(R (R Z3992 u8 8) u22 22),Z605,Z605⟩,⟨(R u91 Z1424 91),Z4562,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2253 108),(R Z5450 u22 22),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3074 u52 52),(R Z6896 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,⟨(R u27 Z1565 27),Z4708,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z5732,Z2429,Z2429⟩,⟨Z3288,(R (R Z7094 u71 71) u128 128),Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R (R Z7173 u16 16) u80 80),(R u1 Z17 1)⟩,⟨Z929,Z4174,Z929,Z929⟩,⟨(R Z1629 u16 16),(R Z4759 u8 8),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2548,Z5965,Z2548,Z2548⟩⟩,⟨⟨Z172,Z3596,(R (R Z7431 u16 16) u80 80),Z172⟩,⟨(R Z1143 u85 85),Z4312,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),Z4912,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R (R Z6311 u16 16) u80 80),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨Z1347,Z4462,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z5191,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),Z6748,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R Z4032 u8 8),Z665,Z665⟩,⟨Z1500,Z4610,Z1500,Z1500⟩,⟨(R u108 Z2273 108),(R Z5487 u22 22),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3160,(R (R (R Z6945 u16 16) u80 80) u128 128),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,Z7212,(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4210,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4789 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2581 116),(R Z6025 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z247,Z3639,(R (R (R Z7460 u16 16) u80 80) u128 128),Z247⟩,⟨Z1206,(R Z4352 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1904 101),Z5077,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨(R u91 Z1379 91),Z4502,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z5276,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R (R Z6785 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,Z4066,Z705,Z705⟩,⟨Z1527,Z4646,Z1527,Z1527⟩,⟨(R u110 Z2358 110),Z5587,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3221,(R Z7000 u128 128),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R (R Z7298 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z1015 u52 52),Z4246,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1786,(R Z4813 u8 8),Z1786,Z1786⟩,⟨(R u116 Z2675 116),(R Z6140 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3694,Z7543,(R (R Z322 u5 5) u8 8)⟩,⟨Z1238,Z4390,Z1238,Z1238⟩,⟨(R u37 Z1971 37),Z5108,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 Z2853 119),Z6494,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z560,Z3951,Z560,Z560⟩,⟨(R u27 Z1396 27),Z4534,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2193 u44 44),(R Z5424 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R Z6855 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4108,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1547,Z4680,Z1547,Z1547⟩,⟨Z2388,Z5659,Z2388,Z2388⟩,⟨Z3273,(R (R (R Z7070 u16 16) u71 71) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,Z7365,(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4280,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 Z1847 116),(R Z4852 u8 8),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2692 116),Z6249,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3760,Z7738,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4428,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2044,Z5162,Z2044,Z2044⟩,⟨(R u119 (R u116 Z2891 116) 119),Z6715,(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4000 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1428 91),Z4574,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),(R Z5454 u22 22),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6906,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,⟨(R u91 Z1580 91),Z4716,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2433,Z5749,Z2433,Z2433⟩,⟨Z3322,(R Z7118 u71 71),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z7190 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z933,Z4182,Z933,Z933⟩,⟨Z1643,(R Z4765 u8 8),Z1643,Z1643⟩,⟨Z2561,(R (R Z5972 u16 16) u80 80),Z2561,Z2561⟩⟩,⟨⟨Z181,Z3602,(R (R Z7436 u16 16) u80 80),Z181⟩,⟨Z1147,(R Z4324 u22 22),Z1147,Z1147⟩,⟨(R u101 Z1891 101),Z5003,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6315 u16 16) u80 80),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,⟨Z1353,Z4470,Z1353,Z1353⟩,⟨(R u121 Z2100 121),(R Z5214 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),Z6756,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,(R Z4040 u8 8),Z670,Z670⟩,⟨Z1506,Z4618,Z1506,Z1506⟩,⟨(R u37 Z2290 37),(R Z5493 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3180,Z6956,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z7243,(R u1 Z37 1)⟩,⟨Z985,Z4218,Z985,Z985⟩,⟨Z1726,(R (R Z4800 u8 8) u22 22),Z1726,Z1726⟩,⟨Z2587,(R (R Z6043 u16 16) u80 80),Z2587,Z2587⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3645,(R (R Z7480 u16 16) u80 80),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4360 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1935 101),(R Z5088 u22 22),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u119 Z2833 119),Z6364,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z4510,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z5319 u22 22),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2954 57),Z6797,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u110 Z715 110),Z4076,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1534,Z4654,Z1534,Z1534⟩,⟨(R u110 Z2371 110),Z5605,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u119 Z3251 119),(R Z7008 u128 128),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨(R u116 Z1025 116),(R Z4254 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1791,(R Z4823 u8 8),Z1791,Z1791⟩,⟨(R u116 Z2679 116),(R (R Z6176 u16 16) u80 80),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z391,Z3710,Z7643,Z391⟩,⟨Z1242,Z4400,Z1242,Z1242⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5120,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u119 Z2857 119),Z6522,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z3980 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z4542,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),(R Z5434 u22 22),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6875,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z830,Z4116,Z830,Z830⟩,⟨Z1551,Z4688,Z1551,Z1551⟩,⟨Z2401,Z5704,Z2401,Z2401⟩,⟨Z3277,(R (R (R Z7074 u16 16) u71 71) u80 80),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R (R Z7400 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4288,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),(R Z4858 u8 8),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2696 116),(R (R Z6293 u16 16) u80 80),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R Z7767 u128 128),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4436,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2056,Z5169,Z2056,Z2056⟩,⟨(R u116 Z2898 116),Z6723,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z622,(R Z4008 u8 8),Z622,Z622⟩,⟨(R u21 Z1455 21),Z4582,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2261 108),(R Z5463 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3112 57),Z6922,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z908 u22 22),Z4150,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1590 91),Z4724,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z5768,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3327,(R Z7129 u71 71),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R (R Z7194 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4190,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4775 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2565 u52 52),Z5986,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z188,Z3615,(R (R Z7444 u16 16) u80 80),Z188⟩,⟨Z1156,(R Z4332 u22 22),Z1156,Z1156⟩,⟨(R u101 Z1895 101),Z5039,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2781,(R (R Z6319 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨Z1357,Z4480,Z1357,Z1357⟩,⟨Z2137,(R Z5220 u22 22),Z2137,Z2137⟩,⟨(R u121 Z2941 121),Z6771,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,(R Z4048 u8 8),Z679,Z679⟩,⟨Z1513,Z4626,Z1513,Z1513⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z5504 u22 22),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3193,Z6983,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7252,(R u1 Z41 1)⟩,⟨Z1001,Z4226,Z1001,Z1001⟩,⟨Z1759,(R (R Z4804 u8 8) u22 22),Z1759,Z1759⟩,⟨(R Z2618 u52 52),Z6070,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z289,Z3663,Z7512,Z289⟩,⟨Z1229,(R Z4368 u22 22),Z1229,Z1229⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5092 u22 22),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u119 Z2839 119),(R Z6400 u128 128),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z4518,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2158 108),(R Z5325 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z6821,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,⟨Z1539,Z4662,Z1539,Z1539⟩,⟨(R u110 Z2377 110),Z5618,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3265,(R (R (R Z7038 u16 16) u71 71) u80 80),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7333,(R u1 Z89 1)⟩,⟨Z1029,Z4262,Z1029,Z1029⟩,⟨Z1817,(R Z4834 u8 8),Z1817,Z1817⟩,⟨(R u116 Z2683 116),Z6196,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z3716,Z7655,(R (R Z400 u71 71) u80 80)⟩,⟨Z1246,Z4408,Z1246,Z1246⟩,⟨Z2011,Z5138,Z2011,Z2011⟩,⟨Z2874,Z6558,Z2874,Z2874⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z3986 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z4550,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,(R Z5443 u22 22),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6886 u16 16) u71 71) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1558 27),Z4700,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2417,Z5718,Z2417,Z2417⟩,⟨Z3281,(R Z7083 u71 71),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z150,Z3575,(R (R Z7406 u16 16) u80 80),Z150⟩,⟨Z1135,Z4296,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z4867 u8 8),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2700,(R (R Z6302 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨Z459,Z3784,(R Z7795 u128 128),Z459⟩,⟨Z1318,Z4446,Z1318,Z1318⟩,⟨Z2060,Z5175,Z2060,Z2060⟩,⟨(R u57 Z2917 57),(R Z6731 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z637,(R Z4016 u8 8),Z637,Z637⟩,⟨Z1476,Z4592,Z1476,Z1476⟩,⟨(R u108 Z2265 108),(R Z5472 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R (R Z6932 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z914,Z4158,Z914,Z914⟩,⟨(R u91 Z1597 91),Z4732,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),Z5784,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3339,(R Z7137 u71 71),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35971 ok35971)
