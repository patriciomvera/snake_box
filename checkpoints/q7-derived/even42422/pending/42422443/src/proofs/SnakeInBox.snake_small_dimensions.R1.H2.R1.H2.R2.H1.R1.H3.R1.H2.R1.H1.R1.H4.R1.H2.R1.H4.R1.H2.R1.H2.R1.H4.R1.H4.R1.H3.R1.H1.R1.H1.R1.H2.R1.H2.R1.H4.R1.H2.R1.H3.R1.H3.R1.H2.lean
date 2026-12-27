import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s46094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 12885688384) (lf 88521357615255) (lf 88521357615255)) (node (lf 8254890043) (lf 1112503467505221658) (lf 8254890043) (lf 8254890043)) (node (lf 139652608147614) (lf 8117360110635189665818) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 92919001325701) (lf 3162451) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229502117) (lf 9372080982320913285148) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 990895280101228604) (lf 12953575611) (lf 12953575611)) (lf 13503521126143398363182)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 103365905588364) (lf 630578722608611336) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695949) (lf 8781442887394336833544) (lf 1695949) (lf 1695949)) (lf 1040503)) (node (node (lf 10404369013426366930962) (lf 95667712540696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 31339638464533) (lf 1112519959240359948) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482325) (lf 8117261024846317568014) (lf 16443482325) (lf 16443482325)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3506485) (lf 1204363) (lf 1204363)) (node (lf 7010483411371519295630) (lf 16912449656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 1112492472791433248) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 8781442900588476366880) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3277149) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11342766215) (lf 9298023796645367906344) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 5239505895649074839560) (lf 35738221944865) (lf 35738221944865)) (lf 1657386792661942320)) (node (node (lf 5838659603) (lf 1597612) (lf 5838659603) (lf 5838659603)) (node (lf 61027123585039) (lf 806241099449761800) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027432077) (lf 5682263784414951669772) (lf 14027432077) (lf 14027432077)) (lf 8255135803)) (node (node (lf 33537051025421) (lf 138548935098396) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759956) (lf 936826793187762190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661972889752) (lf 8781442890692871716878) (lf 117661972889752) (lf 117661972889752)) (lf 3178765))) (node (node (node (lf 172037) (lf 3309885) (lf 172037) (lf 172037)) (node (lf 106113677910169) (lf 7084306414808068325404) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 936838887815667748) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023753) (lf 7674692308155511570480) (lf 15504023753) (lf 15504023753))) (node (node (lf 7600842271574514024582) (lf 3178861) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10920724715757726105608) (lf 1135012670757371968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559201) (lf 7674485120582419595272) (lf 12953559201) (lf 12953559201)) (lf 2056437)) (node (node (lf 31337759285257) (lf 16107724912) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737416622121) (lf 806222408020246540) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 6493974566855176880140) (lf 1712209) (lf 1712209)) (lf 16980599005)) (node (node (lf 121506840682651) (lf 12483657786) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 806234503185203220) (lf 1564851) (lf 1564851)) (node (lf 1794259) (lf 6936696429023057936404) (lf 1794259) (lf 1794259)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 29139809902627) (lf 7084360458003596869660) (lf 29139809902627) (lf 29139809902627)) (node (lf 7084401006900703232156) (lf 936845484885434416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16846282987)) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416589993) (lf 102262635233338) (lf 12416589993) (lf 12416589993)) (node (lf 1468229559387799624) (lf 8117261021547782684680) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 8121131061)) (node (node (lf 10268876937) (lf 954870333855924252) (lf 10268876937) (lf 10268876937)) (node (lf 8855301943827497320616) (lf 806241099718197260) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107619411) (lf 8117504218126684389388) (lf 6107619411) (lf 6107619411)) (lf 2089199)) (node (node (lf 121508719730829) (lf 11677925422) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362543129) (lf 1071938082557026324) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 8117504222524730900500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3490079)))) (node (node (node (node (lf 286727) (lf 3260715) (lf 286727) (lf 286727)) (node (lf 88521357582479) (lf 139650862661696) (lf 88521357582479) (lf 88521357582479)) (node (lf 8254873627) (lf 1071955127940530202) (lf 8254873627) (lf 8254873627)) (node (lf 193520556802128) (lf 8781496940485470027802) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412490009117514285188) (lf 954849990474891294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 990906273405468723) (lf 12819325103) (lf 12819325103)) (lf 131407411994799)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 1112467182413004808) (lf 3288719399) (lf 3288719399)) (node (lf 1679499) (lf 8117504215927661133832) (lf 1679499) (lf 1679499)) (lf 2023655)) (node (node (lf 8043492070650799079562) (lf 138548666662936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93091568025198314593337364) (lf 693632411363393550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 6936696425724523053070) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 35736342749209) (lf 6641530511643681980440) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 1112503467907874848) (lf 68723570860085) (lf 68723570860085)) (node (lf 827429) (lf 8117504229121800667168) (lf 827429) (lf 827429))) (node (node (lf 7527046286980775231620) (lf 3375457) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745419399) (lf 954858790057574446) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238511067168) (lf 6051162634893771505672) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16175194321)) (node (node (lf 14429659287) (lf 13087752250) (lf 14429659287) (lf 14429659287)) (node (lf 105015240155279) (lf 936823494652878856) (lf 105015240155279) (lf 105015240155279)) (node (lf 663631) (lf 6936642381429482881036) (lf 663631) (lf 663631)) (lf 16980598971)) (node (node (lf 33537319477269) (lf 98966650126366) (lf 33537319477269) (lf 33537319477269)) (node (lf 466983) (lf 990869989521514510) (lf 466983) (lf 466983)) (node (lf 14228717720) (lf 8117504219226196017166) (lf 14228717720) (lf 14228717720)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745649816) (lf 837764099160358940) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021037) (lf 990882084149420068) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503794345) (lf 8781587024572645507120) (lf 15503794345) (lf 15503794345))) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (node (lf 92919941079177) (lf 138550008840288) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953460897) (lf 5903624711100845686792) (lf 12953460897) (lf 12953460897)) (lf 2056439)) (node (node (lf 10330428900450345598984) (lf 16913031292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369129474381430824) (lf 1112470481216372748) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513271052884099144) (lf 8781370831999322030092) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549821)) (node (node (lf 103914386186381) (lf 1409120) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564823) (lf 792714906264010772) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 6493992585651732906004) (lf 16846119067) (lf 16846119067)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599102173218) (lf 8855337961075482624028) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9298023808193998979228) (lf 990888681219186736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 24428544100)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959808035) (lf 105561170116672) (lf 3959808035) (lf 3959808035)) (node (lf 1468229559387799558) (lf 6936696422425988169736) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 7852564565)) (node (node (lf 12416458905) (lf 107212853674012) (lf 12416458905) (lf 12416458905)) (node (lf 1080969475564863656) (lf 846775145632071692) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 5903624714399380570126) (lf 14430134419) (lf 14430134419)) (lf 17114718399)) (node (node (lf 8117414157133615939724) (lf 12080382004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120639513) (lf 720660610760835098) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 6493974574551758274586) (lf 139103053717661) (lf 139103053717661)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 14227865684) (lf 12819112095) (lf 12819112095)) (node (lf 138001394393243) (lf 738678307805233184) (lf 138001394393243) (lf 138001394393243)) (node (lf 1859683) (lf 6493992592248802672672) (lf 1859683) (lf 1859683))) (node (node (lf 1171595) (lf 3473751) (lf 1171595) (lf 1171595)) (node (lf 1368103) (lf 837764099965665320) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1071971067906097203) (lf 17114325167) (lf 17114325167)) (lf 9372026984762365821102)) (node (node (lf 7822230218758660702340) (lf 10201686040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61027123601455) (lf 1112470480947937288) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695883) (lf 5682236762817187397644) (lf 1695883) (lf 1695883)) (lf 1693419988264583224)) (node (node (lf 1286173) (lf 95667980976156) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 1112477078420455438) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 6493992582353198022670) (lf 1761491) (lf 1761491)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 1026915283241828376) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 1071955128343183392) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155788370084) (lf 8117360116132747804708) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1216014783430647814) (lf 3514795) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1384489) (lf 864790096044884020) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 8117197971152999383048) (lf 106115691323553) (lf 106115691323553)) (lf 1974449)) (node (node (lf 14429708439) (lf 13423370312) (lf 14429708439) (lf 14429708439)) (node (lf 131404458745999) (lf 990866690986631176) (lf 131404458745999) (lf 131404458745999)) (node (lf 647183) (lf 5903651734897633214476) (lf 647183) (lf 647183)) (lf 9372081034554964132026)) (node (node (lf 51131384602653) (lf 10604183582) (lf 51131384602653) (lf 51131384602653)) (node (lf 516119) (lf 1071934784022142990) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 6051225691885624573972) (lf 6241869851) (lf 6241869851)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 1026915283510263836) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 1071946878650048548) (lf 139101174472885) (lf 139101174472885)) (node (lf 16174882985) (lf 8781641074365243818044) (lf 16174882985) (lf 16174882985))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 11342766217) (lf 1080959575597514798) (lf 11342766217) (lf 11342766217)) (node (lf 6778691657) (lf 7674512142180183867400) (lf 6778691657) (lf 6778691657)) (lf 1859795)) (node (node (lf 10268893333) (lf 756690508633669660) (lf 10268893333) (lf 10268893333)) (node (lf 97318524526761) (lf 806232303625043980) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791199944) (lf 8781388846397831544844) (lf 114912791199944) (lf 114912791199944)) (lf 2089087)) (node (node (lf 103914654638229) (lf 16912842876) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023575) (lf 846758101792555028) (lf 2023575) (lf 2023575)) (node (lf 53332555816989) (lf 8781388850795878055956) (lf 53332555816989) (lf 53332555816989)) (lf 3162395))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119098552483) (lf 963856090218020892) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592287) (lf 1071953475719815216) (lf 4362592287) (lf 4362592287)) (lf 1957999)) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 19998916642) (lf 138546787582048) (lf 19998916642) (lf 19998916642)) (node (lf 5436416009) (lf 6493992579054663139336) (lf 5436416009) (lf 5436416009)) (lf 16980549845)) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 936847138179645452) (lf 417827) (lf 417827)) (node (lf 5704933397) (lf 7674512145478718750734) (lf 5704933397) (lf 5704933397)) (lf 16980517057)) (node (node (lf 18144022454295) (lf 109963645616186) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526441) (lf 806241100657721370) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763637916) (lf 8781370839695903424538) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 1138823) (lf 1138823)) (node (lf 10671579279) (lf 983136) (lf 10671579279) (lf 10671579279)) (node (lf 9224227824150620029082) (lf 792721503333777440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1594330349893869602) (lf 8781388857392947822624) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 17985282052) (lf 3539291) (lf 17985282052) (lf 17985282052)) (node (lf 6912532515) (lf 9297969753449839362088) (lf 6912532515) (lf 6912532515)) (node (lf 35738356260913) (lf 1071977664975962163) (lf 35738356260913) (lf 35738356260913)) (lf 7584211025)) (node (node (lf 1677910035) (lf 10604339230) (lf 1677910035) (lf 1677910035)) (node (lf 4228243471) (lf 720650715156185096) (lf 4228243471) (lf 4228243471)) (node (lf 1794187) (lf 6936615359831718608908) (lf 1794187) (lf 1794187)) (lf 8389615707)) (node (node (lf 51129505521691) (lf 116558702215196) (lf 51129505521691) (lf 51129505521691)) (node (lf 134702859460757) (lf 806241099852414990) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 8781388847497343172622) (lf 14430150809) (lf 14430150809)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516225564) (lf 6862900449926877265948) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11658900734477227950108) (lf 1112485875990003748) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 13208400242012121219110) (lf 8781496945983028166692) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 783713206178758790) (lf 3408231) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31338833158153) (lf 1135006073687605300) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171361) (lf 5903597689503081414664) (lf 106115557171361) (lf 106115557171361)) (lf 958547)) (node (node (lf 13745439023113) (lf 1138784) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071961176731410574) (lf 1071931485487259656) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448463) (lf 7674539165976971395084) (lf 14027448463) (lf 14027448463)) (lf 8389566557)) (node (node (lf 51131384569869) (lf 102265856147496) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564857) (lf 693635714461679636) (lf 1564857) (lf 1564857)) (node (lf 1810651) (lf 8117261028144852451348) (lf 1810651) (lf 1810651)) (lf 3391763))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 811043) (lf 1144008873822109724) (lf 811043) (lf 811043)) (node (lf 103915996946589) (lf 846773490995847216) (lf 103915996946589) (lf 103915996946589)) (lf 126459139653800)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 101716168319113) (lf 1135006070466150452) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459221260487163908) (lf 6051225685288554807304) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 2007157)) (node (node (lf 88520954912905) (lf 878297595318222876) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 806234502648332300) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422757064) (lf 8781442889593360089100) (lf 131955422757064) (lf 131955422757064)) (lf 1720444884563640382)) (node (node (lf 121508719763613) (lf 11677728814) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825639465) (lf 936830094340128788) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8781442893991406600212) (lf 68725987057749) (lf 68725987057749)) (lf 3293467))) (node (node (node (lf 9740205152083657170950) (lf 3244369) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 99517413531813) (lf 1035913684256079900) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 936852084572684348) (lf 8523341883) (lf 8523341883)) (lf 62129856700463)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915728511117) (lf 98417029079072) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 8781388844198808289288) (lf 14027399305) (lf 14027399305)) (lf 16443416757)) (node (node (lf 50031738707987) (lf 138551552344184) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466531) (lf 1112510063635562508) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879316) (lf 6051225688587089690638) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139654890127552)) (node (node (lf 34636831121423) (lf 126456320278586) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 846775146571595802) (lf 1531963) (lf 1531963)) (node (lf 17114521759) (lf 8117306067439661121562) (lf 17114521759) (lf 17114521759)) (lf 3408169))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 131954281152576) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624059232283) (lf 990890334647713818) (lf 67624059232283) (lf 67624059232283)) (node (lf 139652339712158) (lf 8781442897289941483546) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 756688309476966532) (lf 3375445) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436549) (lf 7822176178857304195102) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 1112510066856788028) (lf 12953575599) (lf 12953575599)) (lf 13503584177088541343790)) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (node (lf 103365704188044) (lf 1112466082901360648) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679555) (lf 7674692286165279014920) (lf 1679555) (lf 1679555)) (lf 974951)) (node (node (lf 102815008792731) (lf 98966247473176) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661720085) (lf 666610813599121422) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832803989) (lf 8781343811501069385742) (lf 14832803989) (lf 14832803989)) (lf 3227907))) (node (node (node (lf 1335435) (lf 3522869) (lf 1335435) (lf 1335435)) (node (lf 1318945) (lf 17046683768) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 936836688792412192) (lf 35738222026781) (lf 35738222026781)) (node (lf 827491) (lf 7674692299359418548256) (lf 827491) (lf 827491))) (node (node (lf 918820095354028164) (lf 3293533) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 15503532199) (lf 1134999473396580392) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 5460866824533992112136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1974511)) (node (node (lf 5838725143) (lf 13087653934) (lf 5838725143) (lf 5838725143)) (node (lf 91277957943850287122137102) (lf 1112485874110955528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 5903624713299868942348) (lf 14832738445) (lf 14832738445)) (lf 17114833147)) (node (node (lf 51129237069837) (lf 139648446742556) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002839869819446395028) (lf 936847138313863182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14363033752) (lf 7674692289463813898254) (lf 14363033752) (lf 14363033752)) (lf 3195149))) (node (node (node (lf 303109) (lf 3326269) (lf 303109) (lf 303109)) (node (lf 106113677893785) (lf 756690507358601244) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 936847139790258212) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023721) (lf 8117414165925346115632) (lf 15504023721) (lf 15504023721))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 10920724719606218145800) (lf 1080973873275338824) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115288670369) (lf 8117206978352254140424) (lf 106115288670369) (lf 106115288670369)) (lf 2007267)) (node (node (lf 31338296188937) (lf 1138808) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695688745) (lf 1112467182681440268) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 6936696424625011425292) (lf 62128917192777) (lf 62128917192777)) (lf 16980598973)) (node (node (lf 86322065875085) (lf 12886310976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466535) (lf 738671710735466516) (lf 1466535) (lf 1466535)) (node (lf 2056411) (lf 7674566191972782178324) (lf 2056411) (lf 2056411)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 55528088969251) (lf 8412526031313100505116) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401697964) (lf 936847140595564592) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 137454927306978)) (node (node (lf 29139004497941) (lf 3473779) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653513) (lf 1135009369001033786) (lf 11879653513) (lf 11879653513)) (node (lf 1468220762757857286) (lf 8781343808202534502408) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 8389566565)) (node (node (lf 12416393365) (lf 1026927927893983260) (lf 12416393365) (lf 12416393365)) (node (lf 1080961229026328744) (lf 792710508217499660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839151123) (lf 8781587004781436207116) (lf 5839151123) (lf 5839151123)) (lf 17114718399)) (node (node (lf 6936696433977169445004) (lf 102266661453876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120705081) (lf 1071955127537877012) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 8781587009179482718228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522847)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665754) (lf 1112519960179884058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556802080) (lf 8117504225823265783834) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 900812294652502150) (lf 3359063) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8412526037914533249156) (lf 1080950779504492574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 990906279244038224) (lf 12819325087) (lf 12819325087)) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 666607515064238088) (lf 4228259887) (lf 4228259887)) (node (lf 1695939) (lf 8781587002582412951560) (lf 1695939) (lf 1695939)) (lf 2023639)) (node (node (lf 8043618172539944263818) (lf 86871887822876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93091568007182266614972436) (lf 806229005224329230) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 7674566188674247294990) (lf 1761367) (lf 1761367)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 53328528793625) (lf 7379400274593406222360) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 990890335050367008) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 8781587015776552484896) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 15503581351) (lf 1026916384095633454) (lf 15503581351) (lf 15503581351)) (node (lf 11806208974138999439392) (lf 6493884492663606050824) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16175194289)) (node (node (lf 10671546515) (lf 12886040640) (lf 10671546515) (lf 10671546515)) (node (lf 131404458762415) (lf 936847137911209992) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 7674512144379207122956) (lf 7449747535) (lf 7449747535)) (lf 17114816699)) (node (node (lf 51129505521685) (lf 102265185058846) (lf 51129505521685) (lf 51129505521685)) (node (lf 466967) (lf 990890333842407438) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 8781587005880947834894) (lf 1794139) (lf 1794139)) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 105563922088092) (lf 864785696924631068) (lf 105563922088092) (lf 105563922088092)) (node (lf 139100906021021) (lf 990890335318802468) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175112393) (lf 8781641067768174051376) (lf 16175112393) (lf 16175112393))) (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (node (lf 11342766245) (lf 131952939040880) (lf 11342766245) (lf 11342766245)) (node (lf 7121298999747529801888) (lf 6051198663690790535176) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023651)) (node (node (lf 10330428900450345582600) (lf 17046790270) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1369155862660497448) (lf 806229005090111500) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1513271053890756686) (lf 6493992581253686394892) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980353213)) (node (node (lf 121506572230797) (lf 15302230116) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023615) (lf 1112485874916261908) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 6936714443421567451156) (lf 1810525) (lf 1810525)) (lf 3473689))) (node (node (node (lf 747680011046158471) (lf 3195211) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 10773348921001831055364) (lf 8855392004271011168284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1564735) (lf 990890336124108848) (lf 1564735) (lf 1564735)) (lf 24428642416)) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 163831125229602) (lf 1135012667535917120) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646665) (lf 7674566185375712411656) (lf 1646665) (lf 1646665)) (lf 7852564533)) (node (node (lf 12416393353) (lf 95669055479854) (lf 12416393353) (lf 12416393353)) (node (lf 1466419) (lf 846753703746043916) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 6051198666989325418510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833137)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 1112477079225761818) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 6936696432321592819738) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 138552693194836) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001528610971) (lf 1112479278651703328) (lf 138001528610971) (lf 138001528610971)) (node (lf 6913040483) (lf 6936714450018637217824) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3490135) (lf 1269899) (lf 1269899)) (node (lf 3154452519) (lf 864785697729937448) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 1071971072536854608) (lf 17114325151) (lf 17114325151)) (lf 9372026984762097385646)) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 806229004821676040) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 5903597691702104670220) (lf 1794243) (lf 1794243)) (lf 206716307161144)) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702591025317) (lf 806234502782550030) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761431) (lf 6936714440123032567822) (lf 1761431) (lf 1761431)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 8855220865286147522584) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810909) (lf 1071944680231256096) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 8781442902787499622436) (lf 1892455) (lf 1892455))) (node (node (lf 1216014783430770703) (lf 3539297) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 22542605918217) (lf 1026919682630516788) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575601) (lf 8781280757807751200776) (lf 12953575601) (lf 12953575601)) (lf 16174948529)) (node (node (lf 7895918115861830975622) (lf 14228217940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855780697969049742) (lf 990890333439754248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731087) (lf 6051225687487578062860) (lf 7449731087) (lf 7449731087)) (lf 2072701)) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (node (lf 319511) (lf 1071955127135223822) (lf 319511) (lf 319511)) (node (lf 6107586587) (lf 6493947549655459119124) (lf 6107586587) (lf 6107586587)) (lf 3260687))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 1080958479038808092) (lf 303139) (lf 303139)) (node (lf 106115557073053) (lf 1071955128611618852) (lf 106115557073053) (lf 106115557073053)) (node (lf 131956832239816) (lf 8781641085360360095824) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 101716705222821) (lf 837768493180338228) (lf 101716705222821) (lf 101716705222821)) (node (lf 178127595274312) (lf 8117233999950018412552) (lf 178127595274312) (lf 178127595274312)) (lf 1859763)) (node (node (lf 88520954929289) (lf 878294296783290396) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 720652914179440652) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118984) (lf 6936768482219049484300) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 69827243663423)) (node (node (lf 121506840682645) (lf 17047060606) (lf 121506840682645) (lf 121506840682645)) (node (lf 9076653869361316282518) (lf 1112492471986126868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 6936768486617095995412) (lf 68725718605909) (lf 68725718605909)) (lf 3195163))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517145063587) (lf 1080949679992864796) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523358271) (lf 1071955129416925232) (lf 8523358271) (lf 8523358271)) (lf 69826572574823)) (node (node (lf 83418980840616371656237060) (lf 3473785) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 163831125229602) (lf 135798813253640) (lf 163831125229602) (lf 163831125229602)) (node (lf 5436416009) (lf 6936714436824497684488) (lf 5436416009) (lf 5436416009)) (lf 16980549813)) (node (node (lf 50031738724379) (lf 1026930679290298440) (lf 50031738724379) (lf 50031738724379)) (node (lf 417811) (lf 936825696293617676) (lf 417811) (lf 417811)) (node (lf 7852499029) (lf 8117234003248553295886) (lf 7852499029) (lf 7852499029)) (lf 17047716080)) (node (node (lf 18144022454287) (lf 116560715481146) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 792718204798894106) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 6493992588950267789338) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 16912449632) (lf 12819095707) (lf 12819095707)) (node (lf 1126003273486450842) (lf 1112485875721568288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 6936768493214165762080) (lf 15504023779) (lf 15504023779))) (node (node (lf 17985404941) (lf 3178845) (lf 17985404941) (lf 17985404941)) (node (lf 6912598055) (lf 7084387486198430908456) (lf 6912598055) (lf 6912598055)) (node (lf 35738356260897) (lf 1071977669606621276) (lf 35738356260897) (lf 35738356260897)) (lf 7584210993)) (node (node (lf 2080579607) (lf 13087522846) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 1112477078017802248) (lf 7449600047) (lf 7449600047)) (node (lf 1925259) (lf 7674485122781442850828) (lf 1925259) (lf 1925259)) (lf 8389615675)) (node (node (lf 15944730714125) (lf 10469769244) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702322458773) (lf 792711607729127438) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430052505) (lf 6936768483318561112078) (lf 14430052505) (lf 14430052505)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3195197) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516209176) (lf 711654511084814364) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11658900736126696718364) (lf 846766893926080548) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911075) (lf 8117504231320823922724) (lf 16040911075) (lf 16040911075))) (node (node (lf 927828394254614662) (lf 3424615) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339370061833) (lf 1144013272942362676) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 6051171642093026263048) (lf 12953559225) (lf 12953559225)) (lf 811091)) (node (node (lf 18143619768329) (lf 1597536) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715618958) (lf 1071955126732570632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958095) (lf 8117261023746805940236) (lf 1958095) (lf 1958095)) (lf 8389566525)) (node (node (lf 88521223397525) (lf 109962437656616) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515687) (lf 1112473780288176148) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8781343814799604269076) (lf 14832853203) (lf 14832853203)) (lf 3522835))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 11208532131) (lf 6862972507520915324956) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 846775148047990832) (lf 139100905971885) (lf 139100905971885)) (lf 131956832010408)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524453) (lf 8855464075059188760628) (lf 12416524453) (lf 12416524453)) (node (lf 178127595274244) (lf 6493947543058389352456) (lf 178127595274244) (lf 178127595274244)) (lf 8389599349)) (node (node (lf 101715631349909) (lf 878300893853155356) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 738667312688955404) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 7674692288364302270476) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086)) (node (node (lf 103914386137229) (lf 125356003328046) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825639449) (lf 1112503467102568468) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 7674692292762348781588) (lf 53332555767837) (lf 53332555767837)) (lf 3326235))) (node (node (node (lf 9740205152083657170948) (lf 3260753) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 95119098552453) (lf 1080949680529866780) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 1112503469786923068) (lf 4228243487) (lf 4228243487)) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915460010125) (lf 98418102820912) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646729) (lf 6936768480020026228744) (lf 1646729) (lf 1646729)) (lf 1135041811574325428)) (node (node (lf 10404224882845128286226) (lf 85772107743256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466515) (lf 1071933684510515212) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 6493947546356924235790) (lf 14832804051) (lf 14832804051)) (lf 17047617728)) (node (node (lf 10551816850933027127318) (lf 12483231802) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228358203) (lf 936833390257528858) (lf 4228358203) (lf 4228358203)) (node (lf 139652608213198) (lf 8781388854094412939290) (lf 139652608213198) (lf 139652608213198)) (lf 3424553))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 105014166282395) (lf 12885884992) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341787) (lf 1112510064575086618) (lf 4228341787) (lf 4228341787)) (node (lf 1144034166482518174) (lf 7674692296060883664922) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 900803497552822404) (lf 3391829) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6641602578041397330052) (lf 1026915283644481566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 1071960072789655603) (lf 12953575583) (lf 12953575583)) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 3539325) (lf 117108257235077) (lf 117108257235077)) (node (lf 846773498580074636) (lf 806222407751811080) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794253) (lf 8117414143935113560072) (lf 1794253) (lf 1794253)) (lf 974935)) (node (node (lf 102814874558611) (lf 102264782405656) (lf 102814874558611) (lf 102814874558611)) (node (lf 64325524299797) (lf 806225706689396750) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443416725) (lf 6051252710184853962766) (lf 16443416725) (lf 16443416725)) (lf 3252619))) (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311931) (lf 936847139521822752) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778806309) (lf 8117414157129253093408) (lf 6778806309) (lf 6778806309))) (node (node (lf 918828891447050372) (lf 3342685) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745419427) (lf 9372080988917983051816) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568160) (lf 5682227753418909384712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175194321)) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 97318524477583) (lf 846775145363636232) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960239378572) (lf 6051198665889813790732) (lf 120960239378572) (lf 120960239378572)) (lf 16980599019)) (node (node (lf 51131384569883) (lf 92369580261406) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857884217955877012) (lf 936826795805245454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117661972889752) (lf 8117414147233648443406) (lf 117661972889752) (lf 117661972889752)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745649816) (lf 783720903631814684) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665325) (lf 936838890433151012) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175128777) (lf 8781496952580097933360) (lf 16175128777) (lf 16175128777))) (node (node (lf 1543675923) (lf 3244397) (lf 1543675923) (lf 1543675923)) (node (lf 10920724719606218129416) (lf 116559776055380) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12953526449) (lf 8781289765007005958152) (lf 12953526449) (lf 12953526449)) (lf 2007251)) (node (node (lf 10330320810210796666888) (lf 1597560) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62126769446959) (lf 806225706555179020) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078771784) (lf 7674566187574735667212) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 139105067049149)) (node (node (lf 103914386186389) (lf 13423181896) (lf 103914386186389) (lf 103914386186389)) (node (lf 1466519) (lf 792714901700608020) (lf 1466519) (lf 1466519)) (node (lf 1794203) (lf 8117288049742616723476) (lf 1794203) (lf 1794203)) (lf 3326229))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 55528894275619) (lf 8855274910680699322396) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697948) (lf 936845487502917680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8389533797)) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524425) (lf 8855464078357723643962) (lf 12416524425) (lf 12416524425)) (node (lf 1468229558850879494) (lf 6051252706886319079432) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 8389566549)) (node (node (lf 101715631349897) (lf 1035935127148740636) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 1112485874379390988) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12470404365078758055954) (lf 8781641047976964751372) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2089151)) (node (node (lf 8117288054694580748428) (lf 105565196386356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3825541145) (lf 720660606197432346) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 8781641052375011262484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178785)))) (node (node (node (node (lf 1161947396767268868) (lf 3326251) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 105014166282383) (lf 13422559304) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 738678303241830432) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556703776) (lf 8781587012478017601562) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 900812294652502148) (lf 3408215) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8412526040113556504708) (lf 86869472444446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 990906275217506384) (lf 17114325179) (lf 17114325179)) (lf 9372026984762366017742)) (node (node (lf 7822122132367603810436) (lf 3441023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719375) (lf 806225706286743560) (lf 3288719375) (lf 3288719375)) (node (lf 1794255) (lf 8781641045777941495816) (lf 1794255) (lf 1794255)) (lf 206716307161204)) (node (node (lf 8043618171440365453450) (lf 92369446043676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916265447589) (lf 1112473779885522958) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151127) (lf 8117288046444081840142) (lf 5839151127) (lf 5839151127)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 8855139800492854706200) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 1112510064977739808) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789605) (lf 8781641058972081029152) (lf 15369789605) (lf 15369789605))) (node (node (lf 1215997190170861574) (lf 3440993) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15503515783) (lf 1080959579624177710) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 6936606350433440595976) (lf 106115691421873) (lf 106115691421873)) (lf 132507191877809)) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 131403519221903) (lf 936823497270362120) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 8117234002149041668108) (lf 5436465167) (lf 5436465167)) (lf 16846250171)) (node (node (lf 33537319477261) (lf 109961766567966) (lf 33537319477261) (lf 33537319477261)) (node (lf 417831) (lf 990869991333789710) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 8781641049076476379150) (lf 6241869907) (lf 6241869907)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 105563922088088) (lf 954857689472204828) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115557138605) (lf 990882085961695268) (lf 106115557138605) (lf 106115557138605)) (node (lf 16175112361) (lf 8117504244514963456060) (lf 16175112361) (lf 16175112361))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318121824393) (lf 8855274920576303972398) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 6493920521460625080328) (lf 1728707) (lf 1728707)) (lf 2056419)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (node (lf 1369155863667154990) (lf 1112473779751305228) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756680) (lf 7674584201973245181964) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 139104664395965)) (node (node (lf 121508719730843) (lf 16107536496) (lf 121508719730843) (lf 121508719730843)) (node (lf 1368215) (lf 846758097833058324) (lf 1368215) (lf 1368215)) (node (lf 53332555817045) (lf 7674584206371291693076) (lf 53332555817045) (lf 53332555817045)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 954848890963263516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592315) (lf 990888683031461936) (lf 4362592315) (lf 4362592315)) (lf 24428642404)) (node (node (lf 83418980840616371656237074) (lf 3408249) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 19998818338) (lf 9298185950421209350228) (lf 19998818338) (lf 19998818338)) (node (lf 663625) (lf 8117288043145546956808) (lf 663625) (lf 663625)) (lf 7852433461)) (node (node (lf 6789122479188201341064) (lf 1026927929504596020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 434227) (lf 1112492471449255948) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 6493920524759159963662) (lf 1744981) (lf 1744981)) (lf 17114833089)) (node (node (lf 8117414157133615890572) (lf 12080578612) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416622761) (lf 806234503587856410) (lf 12416622761) (lf 12416622761)) (node (lf 995415378645057692) (lf 7674566195271317061658) (lf 995415378645057692) (lf 995415378645057692)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 15301640288) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221082) (lf 792721498770374688) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6778806307) (lf 7674584212968361459744) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 6862999535715749363752) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1071971068510322768) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9372022478413690945710)) (node (node (lf 7822230220957885309060) (lf 10470121500) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154436111) (lf 720650710592782344) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 6051171644292049518604) (lf 1925315) (lf 1925315)) (lf 2056315)) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996881045) (lf 1112479277443743758) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 7674584203072756809742) (lf 14430134423) (lf 14430134423)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 10625612834976808796184) (lf 900803494800850968) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658630518499585720348) (lf 1112519960582537248) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7449927779) (lf 7674692301558441803812) (lf 7449927779) (lf 7449927779))) (node (node (lf 9961593105864873598982) (lf 3342691) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 26940786663433) (lf 1080962878159061044) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575585) (lf 5460875831733246869512) (lf 12953575585) (lf 12953575585)) (lf 16174948529)) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 1071961176731410598) (lf 990866692798906376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712335) (lf 6493947545257412608012) (lf 1712335) (lf 1712335)) (lf 8389615709)) (node (node (lf 51129237020685) (lf 11544100904) (lf 51129237020685) (lf 51129237020685)) (node (lf 93696104730989123072213014) (lf 693635709898276884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 6936669407425293664276) (lf 8255135771) (lf 8255135771)) (lf 3293455))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1543577607) (lf 1543577607)) (node (lf 6644080675) (lf 94568469954588) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472877) (lf 1071946879254511652) (lf 139101174472877) (lf 139101174472877)) (lf 131956832239784)) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (node (lf 97318121808009) (lf 8855274923874838855732) (lf 97318121808009) (lf 97318121808009)) (node (lf 178126521434116) (lf 8781316786604770230280) (lf 178126521434116) (lf 178126521434116)) (lf 1728691)) (node (node (lf 10805780631) (lf 107213927710748) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849709) (lf 1112477078286237708) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422773452) (lf 7674638245168773726220) (lf 131955422773452) (lf 131955422773452)) (lf 14093884496544902529086)) (node (node (lf 103914654638221) (lf 98967723868206) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515577) (lf 936830091722645524) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 7674638249566820237332) (lf 51133398294557) (lf 51133398294557)) (lf 3244315))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517413499043) (lf 85769960816668) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 936852081955274803) (lf 4228341807) (lf 4228341807)) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915728511141) (lf 135799081689100) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 7674584199774221926408) (lf 1712329) (lf 1712329)) (lf 16443547861)) (node (node (lf 50029859659795) (lf 125357412778084) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482931) (lf 1112503466565697548) (lf 1482931) (lf 1482931)) (node (lf 6241820693) (lf 8781316789903305113614) (lf 6241820693) (lf 6241820693)) (lf 139654890127552)) (node (node (lf 34636831121435) (lf 12483035194) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416524441) (lf 1112485875318915098) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616360984732) (lf 6936714446720102334490) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 10671546511) (lf 16107110512) (lf 10671546511) (lf 10671546511)) (node (lf 1126004372998078618) (lf 846764694902824992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 7674638256163890004000) (lf 15504007331) (lf 15504007331))) (node (node (lf 147336437276676) (lf 3195229) (lf 147336437276676) (lf 147336437276676)) (node (lf 11342766243) (lf 7822257249148155150376) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010417) (lf 1071977665580089436) (lf 35738222010417) (lf 35738222010417)) (lf 62129856716849)) (node (node (lf 5838675991) (lf 13087604776) (lf 5838675991) (lf 5838675991)) (node (lf 7449468943) (lf 806234502379896840) (lf 7449468943) (lf 7449468943)) (node (lf 8634058124478226382986) (lf 8117206980551277395980) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8523833435)) (node (node (lf 33537051025429) (lf 131951865233436) (lf 33537051025429) (lf 33537051025429)) (node (lf 6936804533563976614036) (lf 1112485874513608718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295834777) (lf 7674638246268285353998) (lf 14295834777) (lf 14295834777)) (lf 3293449))) (node (node (node (lf 106501) (lf 3244349) (lf 106501) (lf 106501)) (node (lf 88521357631641) (lf 6641584557038233780252) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187765) (lf 846775147242684452) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040911015) (lf 8781587017975575740452) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837190347636870) (lf 3457383) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 10920724719606218145828) (lf 864793394579767354) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557105825) (lf 6493893499862860808200) (lf 106115557105825) (lf 106115557105825)) (lf 111830139851395718072385586)) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176664227982) (lf 1071931486091722760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695887) (lf 8781343810401557757964) (lf 1695887) (lf 1695887)) (lf 8389369917)) (node (node (lf 88521223397517) (lf 11678351406) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 806232304161914900) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 6051252713483388846100) (lf 16846135515) (lf 16846135515)) (lf 3178773))) (node (node (node (lf 122887) (lf 3342661) (lf 122887) (lf 122887)) (node (lf 15235063971) (lf 8855220867485170778140) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 846773494955343920) (lf 139100905971869) (lf 139100905971869)) (lf 131956697792680)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 11342749833) (lf 864793389479493690) (lf 11342749833) (lf 11342749833)) (node (lf 5302198279) (lf 6936669400828223897608) (lf 5302198279) (lf 5302198279)) (lf 8121131109)) (node (node (lf 10805780629) (lf 900827138327379996) (lf 10805780629) (lf 10805780629)) (node (lf 132504104607917) (lf 1112479277309526028) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 8117414146134136815628) (lf 6107603027) (lf 6107603027)) (lf 17114816751)) (node (node (lf 121506572181645) (lf 126455514972206) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 990890334245060628) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8117414150532183326740) (lf 68725987057693) (lf 68725987057693)) (lf 3408159))) (node (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905692598437) (lf 1134992876326813724) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 990895278289027123) (lf 8523341871) (lf 8523341871)) (lf 13503584177088541540430)) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (node (lf 103365905588388) (lf 630578718045208584) (lf 103365905588388) (lf 103365905588388)) (node (lf 745551) (lf 7674638242969750470664) (lf 745551) (lf 745551)) (lf 2023543)) (node (node (lf 10404368998033204142098) (lf 86871619387416) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 1071955127001006092) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 6936669404126758780942) (lf 14295916693) (lf 14295916693)) (lf 16913400000)) (node (node (lf 10551816850933027127310) (lf 138550948364346) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638710399003) (lf 936847139119169562) (lf 34638710399003) (lf 34638710399003)) (node (lf 119861130412190) (lf 6936768489915630878746) (lf 119861130412190) (lf 119861130412190)) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (node (lf 8254906427) (lf 1071941381091909658) (lf 8254906427) (lf 8254906427)) (node (lf 53332555735073) (lf 8117414153830718210074) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900812293645844612) (lf 3473749) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8412526040113757855906) (lf 6862999530218191224862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 1071960077420576828) (lf 17114341567) (lf 17114341567)) (lf 140203773485287)) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 639585921863368712) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 8781496930589865377800) (lf 1925325) (lf 1925325)) (lf 2089207)) (node (node (lf 6862900449933387776138) (lf 109961363914776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93091568025198314593337380) (lf 666610818162524174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 6493974567954688507918) (lf 134705007206549) (lf 134705007206549)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 774704908015468568) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504349) (lf 936836691409895456) (lf 33539064504349) (lf 33539064504349)) (node (lf 958565) (lf 8781496943784004911136) (lf 958565) (lf 958565))) (node (node (lf 918828892453707914) (lf 3318163) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15503515811) (lf 900815594529030190) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779502624) (lf 5903588682303826657288) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16175194289)) (node (node (lf 10671562903) (lf 12483387450) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221927) (lf 1112492471180820488) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 6493920523659648335884) (lf 1695823) (lf 1695823)) (lf 16980599003)) (node (node (lf 18143888187405) (lf 11544018974) (lf 18143888187405) (lf 18143888187405)) (node (lf 516153) (lf 1112503466699915278) (lf 516153) (lf 516153)) (node (lf 14362935448) (lf 8781496933888400261134) (lf 14362935448) (lf 14362935448)) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 88521290514584) (lf 810742501396086812) (lf 88521290514584) (lf 88521290514584)) (node (lf 103916399599773) (lf 1112503468176310308) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175128745) (lf 8117504237917893689392) (lf 16175128745) (lf 16175128745))) (node (node (lf 1812111379) (lf 3260781) (lf 1812111379) (lf 1812111379)) (node (lf 97318121824421) (lf 1135023665873649748) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526433) (lf 5682263782215928414216) (lf 12953526433) (lf 12953526433)) (lf 2007219)) (node (node (lf 10330428900450345598996) (lf 16912572540) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 666609718650896396) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513262256791076936) (lf 8117288045344570212364) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549853)) (node (node (lf 121506572230805) (lf 14228488276) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564839) (lf 806241100255068180) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 8781370836397368541204) (lf 14698569883) (lf 14698569883)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 55528894308389) (lf 837755300651417628) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 1112503468981616688) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 200119438671972)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 6789194545579406164104) (lf 1080969471202164800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468229559387750406) (lf 6493974564656153624584) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 8389566517)) (node (node (lf 10805780617) (lf 85771236081692) (lf 10805780617) (lf 10805780617)) (node (lf 1080969475564880040) (lf 846753699786547212) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150867) (lf 5682263785514463297550) (lf 14430150867) (lf 14430150867)) (lf 17114816751)) (node (node (lf 8117414157133615939732) (lf 109963242962996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639529) (lf 806232304564568090) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 6051252716781923729434) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3211553)))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 1106053) (lf 1106053)) (node (lf 10805829775) (lf 125357748158536) (lf 10805829775) (lf 10805829775)) (node (lf 138001528627387) (lf 806234503990509600) (lf 138001528627387) (lf 138001528627387)) (node (lf 1585320401323032608) (lf 8781641055673546145818) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 1155211) (lf 3424599) (lf 1155211) (lf 1155211)) (node (lf 8412526040113757855876) (lf 810742502201393192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 1112510068198965328) (lf 12819226783) (lf 12819226783)) (lf 8855513644349823500462)) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449485359) (lf 666607519627640840) (lf 7449485359) (lf 7449485359)) (node (lf 1925327) (lf 5460875833932270125068) (lf 1925327) (lf 1925327)) (lf 1693419988264583224)) (node (node (lf 8043618172539877081226) (lf 11544002588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916265447573) (lf 806232303759261710) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540295949585891350) (lf 8781370833098833657870) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 7379409281792660979736) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 1071944679626792992) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 7674638258362913259556) (lf 16443547813) (lf 16443547813))) (node (node (lf 1216014782356905990) (lf 3490145) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8486285992611741450374) (lf 837768498280611892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575613) (lf 7674476113383164837896) (lf 12953575613) (lf 12953575613)) (lf 1974481)) (node (node (lf 10671546503) (lf 13422911560) (lf 10671546503) (lf 10671546503)) (node (lf 131403384938639) (lf 1112503466297262088) (lf 131403384938639) (lf 131403384938639)) (node (lf 909391) (lf 8781316788803793485836) (lf 909391) (lf 909391)) (lf 16846119099)) (node (node (lf 51129505521677) (lf 131951999451166) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 1112510063769780238) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 5903651739295679725588) (lf 8255152219) (lf 8255152219)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 105563922071704) (lf 94568469757980) (lf 105563922071704) (lf 105563922071704)) (node (lf 106115557138589) (lf 1112510065246175268) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369576617) (lf 8781587031169715273788) (lf 15369576617) (lf 15369576617))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 11879653543) (lf 8855301942174068244526) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 6936642379230459625480) (lf 1859779) (lf 1859779)) (lf 2056371)) (node (node (lf 84122774184073) (lf 878287699444989976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1369155863667154984) (lf 720652909616037900) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1080978823360118984) (lf 8117306059743079727116) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1139548161054572732)) (node (node (lf 88521223348365) (lf 1409144) (lf 88521223348365) (lf 88521223348365)) (node (lf 2023591) (lf 846775146168942612) (lf 2023591) (lf 2023591)) (node (lf 68725987057755) (lf 8117306064141126238228) (lf 68725987057755) (lf 68725987057755)) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3260747) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773348927599102173188) (lf 9298113862040845713436) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362592303) (lf 1112510066051481648) (lf 4362592303) (lf 4362592303)) (lf 200119438671972)) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 19998916654) (lf 131949449314400) (lf 19998916654) (lf 19998916654)) (node (lf 598025) (lf 8781370829800298774536) (lf 598025) (lf 598025)) (lf 16980549861)) (node (node (lf 1269787) (lf 107214464286772) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 936825693676134412) (lf 483379) (lf 483379)) (node (lf 6241820755) (lf 6936642382528994508814) (lf 6241820755) (lf 6241820755)) (lf 17114734785)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 792718200235491354) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 8117288053041151606810) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 16107044960) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004373065261234) (lf 806241101060374560) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913024035) (lf 8117306070738196004896) (lf 6913024035) (lf 6913024035))) (node (node (lf 147336437276676) (lf 3490139) (lf 147336437276676) (lf 147336437276676)) (node (lf 3154436131) (lf 7084360464600666636328) (lf 3154436131) (lf 3154436131)) (node (lf 1581121) (lf 1112519963803762768) (lf 1581121) (lf 1581121)) (lf 1974385)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 806232303356608520) (lf 7449468967) (lf 7449468967)) (node (lf 1925339) (lf 6493893502061884063756) (lf 1925339) (lf 1925339)) (lf 8523849851)) (node (node (lf 33537319477275) (lf 105563585773596) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702859460773) (lf 792711603165724686) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 8117306060842591354894) (lf 14430150857) (lf 14430150857)) (lf 3211529))) (node (node (node (lf 73733) (lf 3522875) (lf 73733) (lf 73733)) (node (lf 10625756950164884652056) (lf 774706007795548188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11658900736126696767516) (lf 806241101328810020) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7449927719) (lf 8117414159328276348964) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3359079) (lf 96217938911367) (lf 96217938911367)) (node (lf 26940786647049) (lf 98967590207540) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 5682236760618164142088) (lf 106115557171377) (lf 106115557171377)) (lf 958563)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (node (lf 1071953480082833550) (lf 1112510063367127048) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040730831) (lf 6936669403027247153164) (lf 16040730831) (lf 16040730831)) (lf 8389615677)) (node (node (lf 51131384569877) (lf 95668786282536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515699) (lf 806229005626982420) (lf 1515699) (lf 1515699)) (node (lf 12765696388745191374874) (lf 7674539170375017906196) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326223))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 319523) (lf 1135001674567352348) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 1112519960850972708) (lf 139101174472861) (lf 139101174472861)) (lf 1080990369708572840)) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 11879653541) (lf 864790090944610356) (lf 11879653541) (lf 11879653541)) (node (lf 178127595175940) (lf 5903651732698609958920) (lf 178127595175940) (lf 178127595175940)) (lf 9224480056518695862450)) (node (node (lf 10268893321) (lf 783712106397941788) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783081) (lf 738667308125552652) (lf 106114751783081) (lf 106114751783081)) (node (lf 131955422773448) (lf 8117360102938608271372) (lf 131955422773448) (lf 131955422773448)) (lf 1720444884832141374)) (node (node (lf 121506840682637) (lf 109962840309806) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543157) (lf 936847138716516372) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 8117360107336654782484) (lf 68725718605853) (lf 68725718605853)) (lf 3277083))) (node (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229436579) (lf 1026906485001322524) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 936852088599216188) (lf 4228341791) (lf 4228341791)) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390243469) (lf 98416626425882) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 8117306057544056471560) (lf 14027399305) (lf 14027399305)) (lf 16443547829)) (node (node (lf 50031738740763) (lf 1135032463510175844) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 990890333708189708) (lf 1532083) (lf 1532083)) (node (lf 7852433429) (lf 5903651735997144842254) (lf 7852433429) (lf 7852433429)) (lf 17047716032)) (node (node (lf 18144022421519) (lf 125356808634426) (lf 18144022421519) (lf 18144022421519)) (node (lf 864792845361676440) (lf 846761396367941658) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17114554583) (lf 7674584209669826576410) (lf 17114554583) (lf 17114554583)) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 12819095695) (lf 138554572243056) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 846775146974248992) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 8117360113933724549152) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 3244381) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745435815) (lf 9297996775047603634216) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 1112519964609069148) (lf 35738222010401) (lf 35738222010401)) (lf 7583965233)) (node (node (lf 2080563219) (lf 1409163) (lf 2080563219) (lf 2080563219)) (node (lf 61026049777679) (lf 1112479277041090568) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771277) (lf 8781289767206029213708) (lf 14832771277) (lf 14832771277)) (lf 8523833403)) (node (node (lf 51129237069845) (lf 10469965852) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002857885867424759972) (lf 846775145766289422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14363033800) (lf 8117360104038119899150) (lf 14363033800) (lf 14363033800)) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 6862945485923151052828) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187757) (lf 1112492473059868708) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846502) (lf 8781641061171104284708) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927837191354310794) (lf 3506535) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 10920688686960707141640) (lf 1135009372222488634) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953559217) (lf 6936615357632695353352) (lf 12953559217) (lf 12953559217)) (lf 2023669)) (node (node (lf 31338296188949) (lf 15436636262) (lf 31338296188949) (lf 31338296188949)) (node (lf 1450033) (lf 639588116323221516) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 6051252709085342334988) (lf 16040714383) (lf 16040714383)) (lf 14020088513050675216444)) (node (node (lf 103914654638235) (lf 12081004596) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 738671706172063764) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 6493974571253223391252) (lf 14832853147) (lf 14832853147)) (lf 3195157))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 9297942725255005323292) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 1112492473865175088) (lf 139100905906333) (lf 139100905906333)) (lf 16040943843)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716705222793) (lf 954865383637680186) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912925769) (lf 7674539163777948139528) (lf 6912925769) (lf 6912925769)) (lf 8121131093)) (node (node (lf 101715094446217) (lf 954848892238331932) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 792710503654096908) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5704933395) (lf 8781496932788888633356) (lf 5704933395) (lf 5704933395)) (lf 2089211)) (node (node (lf 121508719730837) (lf 131953073193006) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543145) (lf 1112510064172433428) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 8781496937186935144468) (lf 68725718556701) (lf 68725718556701)) (lf 3440927))) (node (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229469349) (lf 1144000075715772444) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 990895284127760444) (lf 8523341855) (lf 8523341855)) (lf 13503584177088541540398)) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (node (lf 96768634421388) (lf 806221308240166920) (lf 96768634421388) (lf 96768634421388)) (node (lf 22146662478) (lf 8117360100739585015816) (lf 22146662478) (lf 22146662478)) (lf 991351)) (node (node (lf 10404369013426501156891) (lf 11543969816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538930286613) (lf 1071933685114978316) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 7674539167076483022862) (lf 121510330785941) (lf 121510330785941)) (lf 3162371)) (node (node (lf 10551816850933027094542) (lf 109964048269376) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094124059) (lf 936833392875012122) (lf 4094124059) (lf 4094124059)) (node (lf 139652608213150) (lf 7674638252865355120666) (lf 139652608213150) (lf 139652608213150)) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p46094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc404c4fa38e161c1c3024fa18ada3d627cfc5050a023e7638587070bf53e6e1be828a9f3300c403a4f97860e0bba7cac4c10eed3e4e0ca8f57018e3cda3ebc8d10fad3e462c181df0bdd3e3e04d8f8d8f423e2e47c87d11f130ffc0bf4f8787260a2a7c2c20f040e360275ec6ab0d21047e0bf8181023e3af40ff4f83841e3e063b086008e871d0c3a486d69eff097c17f4f3b9182232447c88a70fa21ea479d4f7d9eda02627bcc73d1ef13dee351877c9ef306e47bbc66b1cda026a7bacf4f11453dce25a84c707a53dc628185091edf0dec1bc802c9edb39b43354f6b892e1dda7b4c2b1069d3d9e399866a9ecb160c2d14f638efa1a143bb4f61914e20527afc7610ee53d7610785fc9eb721fc452854709fa17827acc03d109d3d5e01c81a7012d3d56104820d07a53d4e14a827a9ea300e404e8e6d0cd13d3e45388c88bff180c28685fe9e930dd407f83ef074110561bb84149e8b1aa42aa47ad8f5a23e43ca4f018c7a0aba4a5c7ab108a251e43984fe9287215443b492b807a02642a389118f56211443f4415891610523ccc4f50aa11c4e04c87a500ea1446474879888d715b42f540119222251c00882230eda24ba008c92b0022088c78080930122146428885fb02620884245846b1296249c4a187010e3e0f8c3ab87131e273c4c4834f318f5e3cae47d88c29e03004428c85110c0124ce0988220922324443578f2a80230044495492f8a32024c28880910c0217ec2c98f009233160c0f14911844624e47a78f45125e244411589191e9212142658453123d24be7a28f4f011e088c49c87330a3214240498eeb0b32166c2f58933125e07942ec8f311c8e13cc67f4eeb8a32144477584870bf53d1639985190a1224542f88f449e9f1ccc49580110eed3d3616e82849e8b024c0478f451a6a06bc700440b86de05c42054f4b86de102a7a4c09301223d1e1de83b904413d160ca81991aad3d0e4238f419212241a79fc0c702f93cf609280989e77025c001817c9e731ebc42ac8fb10a93cde0be8f359ce21e82427c84f012d3cce2c185ec909f1354092c7ab108a2172012c86311d21ec2011c53100ba026c73a80ae8033213c42889048023088c04980250046004400c851101223ccc2fc84930442049449c823312213cce48c822d12713cc6008801902c2021240ec8f1103920c648488309e5f1bfc3894f2d891e0cca445c12311153c1678283889e5714442848f2989ea153a793c16701093c1e1b686e11e0d3c960b382489e4715ec36b4f078dfe0f74783402180420044790c15d02153c7e248868e9e3b041c2f6488b8dfe1b7c07e87111e26222a73fc2bd076a39fc3fb4f1b83f63af61da8ebd0fbd208e0db8d3a8f231e44411438986da0e2278cc90111093c5e2768d449e2b0dd422883eb0de60e82789c90911d53c3637f8f1291b70f9c37f8f0c904b3c2c16147fd91b61ff23c9c3b5104a1e4c789c8eb0e213c464258f0f91e223ba1d2c37507493be61bb8ef89e1b0b0c3888f0b8ffa236c4794f0986ea0fac1d04f078e220e1c782cef311d93c0e2c181129e0312141104eff833e34c277ecdb50346377277dc791109d3be624084149def224445ec8db11791f2648087c89deb1f1c0a348dd8f26237435e4ef39202206a778c793104a0ed23fdc8f10ff522de48488b69ddf051c1da8e7f0f8d3a1e74380fc91b3236c46c4eed835e36ba775c5190a22024c04880250046006400885fd024a09041104ee98c7a0f4a773c6f707451f360d181951b891e3e3c787cc9dcb13b467a439f86ea0e7a1d1c37507453b8e0b080889dc313ec0434edf916e24243e34edd916e24243fb4edb9212222a19cc4ed195d0cde19b83c706713b660ae81d3049d3b5e26a8ed59da203aa769c25b055d3b4642c87c391a21f0a54dc5bf03112a5e1028201031a0ddc20b86c907a50e761ba839c9483290454b842715353b3e1bb872908353b361bb84149d971bc43a74ec981a20622763c04d1cd53b160e78ec3811e012c0514ec1898a12cc1e94ebf918a215e4748856901f148c02581dd01450c8e19183b5101e3af647888289d770fc41fa824c9d730bdc0524125824e04942fe851900593ade04880bc9d6b1e8c47d88129d670fd47304e6b811e39aa758c8f910053abe04c87858f4a1e1442b84d69d5b1e9c755c8d111413aa631484d69d4f18a402184d68f171e2c4054ea582b2042a751c04309ae09b4750c85b1d3f229c3f9480591f6201274ec31301613a6e0588e6f9cde201274cc5c50a3939a601d8e6901313a5e29b86a50aa53a5639e866c9d27010c15b8e9189de015c03a4e8f861e0bb2746c01d002a3a2e17180869d13163c743c6bd111a3a1648088de90bf23e442f4e838d3619a2740c3b5103239fe48488249cfb0b540434e7b900623e43d04e7980ba02c273bc2dd010d39d63d08e7391f21eb20a9c15307a539c647c87d09cdf23ec3d74e6d9192229c3d44e6b8a420292734c26b0f4a1fc647487f08ab314e405e450f8a0e143c2a845578aae14042ac43b187560ec42524e678bb21b9439f4e65909a22be45888ae81fb156c2c740f581ea03f40164e638a761a4a730c70905460f4a72fc53f01813976238822d0951396e383868b1cb30aac31f4e5785c20b3c1e94e5587ae1084251427b8c2618e2138c27104f600b2386c6ff0e19) (q (ReplayFast.packedGroup 6 0x24647148ff30a4e13f42f285e30ada18042e285c32046183445688a911e2242447789070eb22a043a78a7f0db21c3a811c5291bda126424e85270a62362c7da8ceb00ae308c61384fd03ce012c1ff8439023e06041be82b50186000c81181109fe7246429885291fe6346c7bc8da89fe714a448c90a7215a128427e90a903de08640f490ab0e7a19ac46088c3118e232447c88fb11a2229c3e887e7107e22843d48ff3212142ae6b08f8d1c1542a648c90a88fc322c43f050a9867e14a429790a72152149c8288301066242b425090ab03d242be2e28f80a15b06b40d88d60a157292c51b8a4f099608ac1f98a26a153394c7bc8d62a14f38a47bc8d44a14b0ffc6bf50a39c1a3ee46f1509b8b72023c1fc83ff1bda086484d50a1832e34e284ec1ef20a1426e0e5818aa0b310dc0bf8e711071415e27784d49f5f14bc2948e0d201a378a7c6c19709fa3e347d749198a5e14c42948527123219ac46088c711f223443e8883f20b2023c291909b174e2e8c6d58d8b0b723f0425081ef1fc235c40d4900d086e35fc1fc81cb031a17c401480d90e8e415a84dc66b118e234441f88c311f6204c3f388c111f21f4429785290a4e426484d8fc103de08647f0909f0942149c1a6830720be427284fc197035236da84ec437046a0ffc6db813d19bd426e250852709fa0d341a7830720be342c15b8e3d009a426c0f782191c1a065c832817d087608d46f180c306fa04d40ee810aa137023c05f50998a5e14a42938e2b1f8207bc10c8ded1fc2370c0ce900ca0b3246433588c9114e1ea4298852920b2346c7d78d8aa0b3246433588c9114e1ea47ea88c111f21f44294852709fa3f040f7821920b23ebc69c81971f11424627e8faf1a72065c806817d087608d469580c306fa04d408750599a8a37b40d08f3a9fab14bc2948e2b1f5e358a48cc52f0a6214a429387331232148c7ea8dab0b7241627eac9190e663f52845c6210cd13f56291852f0a520cfc29385b9211617c42f58e2b032207740e584a11bc63834063856d0a5e14a47ea8ed71a153f562938fb520be07bc183900d069a3f543e84ed7808204f42778ed692331ccc29785310a5224648318daa92334244399852f0a520cfc29385b90be217ac84589191ac5422e84582191f8124662938e2b09423ebc3d488a7102a0d34183891920a14246399852f0a6214a429385072132346c6d58d8b0ec206b4848809aa1331ccc29785292132418c6b150998a5e14a4831852709fa38ac25081ad1f5e1ea43d088a711f220543e8834d060e41440f782191f12383284bc7610d5214142838f8120661a3410582ab1ee5419e28f85b920ce17aa50bc4d50bb2285a84ac2191f59424e46188fb10ed42463d488a7102a423e351900b8ef2402c348508d860e0d32845c0911f82087c82a50898e66418a843c093040e3eb23dfc79700f723ec3df407980f6000403c508589ea16a2841c21903d1420627a8556a0ff0f24265507d8a3e1e62427c03d0be217ac0c8856d109d3fd628f8ff4a0f71aa43b0854f0b2e17ea83cc8e90f8141de0638180a0eb3c3c45650738fa241c647c8852a0df3afc26a506d915a223e478888ea0d70a7c19a50698b2e17f2833c5b9041e17f42cb903a882f0ddc20b50018a46023c0eb9000a0cb04f480682350fa223e43f250638ec241863518772a0bf018475b5001a0023eaa82ec5b90be1416e0308045010d1fae42287eaa0b33f043b085f10bf6072c0988221090a1dda82bd0530a3941562dc87610bd617ec38585670b021ddc26583b720a6147426786d71d9a1cc2829c6610cbe1b5a828c091017d3f0e7e183ff10121f5c0bf504f9ee61df2826c42505dd412e007801d20930c04144491984322462823c6a31399411618089c2910b229c4058fc48f931f2444250438a4e3f02820c30f069940fe2938f44a07b031c074503b8a3e154281cc135021940de3b48600a06b1b0c366874ea0671aa4818c7610d2140be354902d8602294a815c6a920531d843bd50278e52105a812c4cf0dad408e09a8070a0430d3440988fb1f4d407e186834ca01f06f480780a2a03b3f0c808866a907723ec41d501b953e108454c501987e6132a80bc3ff1f8610dc40188f910713cee27e8f3aa02b0e4408850139ee60932808ceb11181403e2828188a01b13f479f500b860e125c1a650098122083c05d801b017e141428f8601092205740f5818f06ee401e3958416a00b1484801c0a32003029c02682fc9fff0c1c1764ffd8d523ca628f8f289ff702ec00780a29ff30fe41774ff78a423fd629387989fe715b42f24ff191f620ec7f34fef8a421e627f6c2191f713fae468883e9fd319ac46388d1107e3f9e1ff84369fcb21143d54fe38342026a7f0c5b90a463f7e0ee8f329fbb1a8c3ae86909fb723443f44f8b9f1619aa7ecc81306993f5e4018fd591f220427c5cf8b1181227647d889c9f63003c00e8fb09fa71a8c3bd4fd1917623c44864fcf87fe27f27e6c70b049a05a43bb83d30d8e1d3a7e5c0911f56003c05d4fc9869a0c1c7e3c6a30d213f161838fc387fe0bba7e0c5b91f013efe2dc86009f6b023c7da4fbd8362178a7ddc0931f73034454d4fb781223ed603080ba9f6700c47be4fb188760df418082849f5f06b404d4fad81a217140c44fab8a4602447d4c1d701453e9e461866a9f4b) (ReplayFast.packedGroup 6 0x149c387c5b90c02147c2aa855120d21dac2f5411f8a5e14c4294833f0a4e1c3c08f8c771b46393c3e08f8b032214a429385311b46083c7db8d03012200c47d980990e661eac422885d200239340d181b51c0a3eb46ed50018a52149c2988da3041e3edc68185b90bde3ec62b690568f8314a408f85270e1e14c46d1852f1c9e31dc19f87c11f17356c8008f33841e40723e0c5290a4e14c46d1820f1f6e340c2978e4f1f66026c39987a9114e20543b08f830a2e423a08fc70f0a6214a408f8fb1040e35fc3e08191034206740d28d1b1ae236a429185b91e651f062948531040e35fc0f784fd0f823e2c6d447c18a5214c43e082071afe07bc29181d720ba1ccc33588c111f21f448068fe11ae11f061038d7f03de1f0468d4fb18a6214a408f852f1b56149c7e08da90e7a19ac46088f9100642bc7d84fed82b2091a7e3c16704993f160e7815d048d3ec629485310a5e36ac29387611f02145c7e38fc51afd047e387820f023d3e2e39e8f8a823f14a4387811f0a5e3ec424e8feca03b024405d806700d21d847e685ff0e163dca807d01717f93fb62948091023e1c3c29380bf060e3f2c1a6881311f6230c3358fd3812202ec03380690e7a323c6458f731f9b024405f83310176019c03487611f0617fc2e18fcc9f9305a412648bb91e222ea7d8c0910a4e02ec007801b201e02fc1838fcb1ca638347c7c73d2039047e387820f023d1f0627e8f8e823f1c3c08f80910a521f048218919832224646b081a5036e34e47d68d2a923306440d081b30372408a40bc845102d1f06293870f1f6e14a408f87c1195e410c7bc8d088f831c3c3e08fc90a52047c048833f0a4e3ec4294852709fa1cf46b0809b1f061ea43d085c5114e23e47058f89101624627e4d043023d3ec67d9866b1186231c47d88d1102620fc1a6834f060e0ac415b80c11f6235323e0c70f023e127624b84998ec23f4a08fc0910a5e14a46b1820f1ef2394c08f8191034206cc851411f8a5214bc6b18527041e3edc685803101321ea445388c90cd218843d288e90f821e8c47d87970f4223e43e888151f663de47298091067e047c1a6834f060e0ac415b80c1209638f208fc52f0a52015c6488c95044614c427e8497093a109424c842f1f92047c0c082b5018e01c46f1813503a609227e4ce0d03822a6c12490a3018626be09a80e88e1f3fb429485310e1e368c711852f0a4e26bc0c88a031c9a16e429190ad043238140c98f331bb5280e0c88091033206ac70290951bb526be7f685290e1e14bc72785311b46149c27e89af03de087c10c8e051f92393485a90b30cd6230446188c711f223ec46887d110061e5c40988a102fa40342f280c30016000c0038ddb0ada42e4025833f216e0d3c09a82b7022238d435183910996280a858d0b105ca0fcc04150b58a5239347028e230a62368c29384fd216a19ac46088c3118e23e447d88d10fa2200c3cb88a102fa178c0058003000e08cc85b90b99a063ffc82f50b789de01ca85ac7330a5e14a47b58e4ea1631a8c3ba4f6b8ec23daa7e4c70f0a5214c46d189af043238140f78fed1f921ccc33588c111f21f4480690559fc2376a7e4cfed0a4614a438785311b4626bc10c821f012214bc727833f0a4e41524d7c5290e1e42c472685291c46149c2978e4f09fa42cc33588c3118e23ec46888131142178c3b086010a2e26bc1168fc8935f14a429789af1c9d42ce294852f2112393a4d7c6a3135d42c629485270a5e42b67e08e4e9fdb14a4298870f1b4602447118d5b215a06440ca81a7035e38146ed8fed1c9942b6294870f1ab614bc727809b0f52429645388c920b3422433548df91be1af27f9c3ff1fd313f482c49198fa2206e0c0800b05e11c3e7f989190a6214a427e870f09423fa40f7881b1b521cf40d8866b1186231c47d88d10fce20fc450843b086e17941be856d214a429c6b890ab81ce08d2853c04b0386034408950a58a6214a4852481b9fd214a410c881b032e06c4705481b9fd208640f784a10a5213f485390890cd6230c46388fb11a21f9c409883f114210dc7c4881b0bc942a61ff8cde9037128421d86ed086e14a4293834d069e08d418380e720be206c7f38cde90370f6423a829306da04ec15b838b1036240441383b507fe2ffa853c4a10a5e14a427e8e531c1a1cf433588c11186231c47c88fb11a21f443f3883f11423ebc0be843b0bca012c061837d0ada0444846c13504693fa6250808f0a5e14c42948527211a3fa46d48dab0e7a19ac46388d1107e10dc3b086010b8a4292846c191032e06a40d890239c163eb46f04fe98942023c29785291fd2171481190a70cd6230c46388fb11a2204c41f843707f2063c00d908d1cbd429e294852f011e3fa42e290892045424631086330ca9408e25085271ca61cf433588c3118e23ec4688813107e0d3421b830707f2030400d818e9fd3149c29785291fd2408c294852f21123fa62508e531c1a1cf47f450238cd6230c47d881309421d8430085171f913e261ff8e0a9503007414448ef803a0a12387c9190a6214a427e8e291b161cf433588c11186231c47c88fb11a21f443cb883f11421c3c0f782191bda06947c4470f8a5214bc71589191c523fcc047852711de1c3c21b83ff215e37b2477c191034a06dc6f68fad1b851c3e294852f1c561d8424c849d184e))) (q (ReplayFast.packedGroup 6 0x2ec0349008a0d314bc19f84fd1ca6358c685873d013600c43d487ab0f46229c42288fb1192202c42088a50f2e19b42f286210ada41a41588343068e0adc21d8e3d06fa0c041768251050d41a602b807500e213ac817c1350b5140ae7f98dec8fa723ec3e94a5994b206940d88dec94b338a40cb8e0a92330fc4265475b812241443008919066217142e183011d9a07a43a78a4914b228dc36c870108fe1c7c3ad8a55121a408e787870ca01713f42c58ec9108a165c3ed8111018605f22fbc5c51c1a17dc2cf85a309d604d401b80731fe21e5a759c5a90cba3acc3294fef8cba196c30d863e9d93232c4338ec89daf1a7c3014ec98cda188432e865509d64252427c1ef04323fcc70648158a5e14a429185b90bd617c42b681dd0396378c70680c71dad1c3e3858507032217b42b3858320a6427c61246a989423fca301c70f0a62180c2978da7023e149c84785310e1e180c08f8d190d52064440a8da5035e068c0da8d891afa421c6b748158a3e16e42f88733007a3df2354c5310e1e180c68c809b0f52229c464866b0e6620542978da7023e149c3b086a92016141c7a24603909e0644387811f0a5e0cfc29386031d9206447fb8fef1ffa3fd27fbc0910b8a08648384fef8322357c7138fef032a147c2dc85ed1c12154410c90689feb3fd46a18d37033235727facff5032a06bc7034ff59c4a068c6f54fef9abe39440d78e269f731e5c535c8fb0f45285e63f8c8307a5213e08f8ff70e1e047c293884f14d6083c7db8f830a5e357c7288d0701363ecc3d5884510ba285a535c84f0e1e047c19f852714d640bc84190229f0b15b42d44a6b8a5e357c728809b0f521eac4538845119221743358a17807a1abc50b84eb0aad213e08f870f0b72149c7fe851f0a5e149c6af809b0f52229c464866b0e661544275884e8e1f047c19f8a6b03223b2453581911fde1c3c08f852f0a62149c7dc8ffd1f0a06e40d281b71a22421c6874f85832234740d081b31f0a36046b98fad81263eb27dcc1911a3e06840d981b91b0635d46d68093040e3ee27bbc04109fa15d42f284d511432284468885894d7047c298852f0e1e3fbc7bb8a6b0a4e423a79dc5b90bd929ae298852f023e1c3c7f78f770a4e1d843548f450aae141428f8f9f1f0217ec81581ef040e165c11f909714d629cc5d58b8b1682176479d4f778a4e3ddc68f85211d8a15446ba84eb1fea36b42dc81d720ba17b402087330ada40127fac4fd0e7a19ac46388d1114215d42f24f779eee3fd46d64f778e7a3dda83dc03d01393fbe387811f0a4e3fbc0c88602a0e3062400d80ba8c07083c123824b20e215542a8876f0c0541c628286010bfa1dbc2cd8556a0df1aa4840506789f2155a81fc73d0cd54016837866a9d6b3ad41a74803a0e2200a7f7c11f0a4e3fbc80246038b36180a804c60109220cd2802c527023e1c3c8028f839f0614147a25005823e1abc80250078c420a2a802c527023e1c3c8028091041e02ec0338069001e006c7db852f0aaa155c2828f9f0bfa41a4803873d0cd6231c468883f201210dc21d83f906fa063c2cd8247022207aa804c20f0aaa125c12590090499401e64d8d651a1a3ecc399904ea00b083c28f85b920ce15543b58600a00701840238082a0031d8c19886908f83409c2f8441986ee122c20c470f823e14bc29885270e1e1f02764c521011e400a387c33f0e1e3b24800908f200a06b40d88d1ca00b36340dc8d12a00306440489001200a3fee7fd81ad032e06c469d50018b8a086404881890316180481b837b200d3fee7fd81b9034a34c27fdcd47034237ba764c1911d9240047fd8d8f036236b27fdc08f0a4208647fd5001a002065c0d88e0ea00338b40d28df09d933b2471681b91a913b260d681b11ac91c3e0c8851f0b7217c42f6907b0b72064480081ad032e06a43878bb31a3e360c6ba808f01a22a6c0c6821b204d1c3e2dc80911d921c3c40782191b753b260488d3d1d9234ba800c5b91b1e02448008d490e1e203c10c8dc7033a37c2800c091032206840d98df11b8e3b2610c8ec88f83047c8008521207e1f0284ac63309cd423e2908f44a11b02fc3428600a0670ddc20c5001823e1f0429386a90aaa1f0408f86a90ec2400425085270a0e40cc18387730e664082825c5830bd540b636b9053099e1472800c7c1023e14c419f9001209640b410c81e9205d412e6898f791b1940b619f852720471d8435486010b8a07a481650018f82047c28f903e918713dc2a747c1823e1f0481185310a5e3fdc4614f8d86fa0442461c1ef2096230c10c90009187128427e81e91f1a1cf433588c11186231c46488f911f6234445387d10fce20fc45087a90876179404d837d0ada34f4806817d1a5e030c846810e9f1b35947c68e0ea09707bc6c78d491c5a086439e8df11e773cec3354fa791f61ccc7d350439fb608d2811cff5023d40763e880eb11f21ef23e0c11f0a4e3fbc3e04f8b89420d323e0c7c10a5e14c47c590019a3e3de46d64f8b8f82047c2978f8b0a4e3edc048866b1eee230c4638d49170232cc47d88d10942204c41f834d069e10ec18382b1056e0df40608d51001e007403486af09ea0a2c32d862d0c7d3e2e2938fb7012214bc19f873d1c5a359468684a101361ea445388c9102a19a41a6834f0c420c1c15882b70182412c71f47c1823e) (q (ReplayFast.packedGroup 6 0x4e40a082931e3502f67208fcd1ab63f546d1808d1f9a356c63d8c770f5606447ae8ddb01223b640ae85830986091c7aa8069064a02f4804c5010a1a17b27aec19118f631dc0cd8f5d1c091eae68180571f9a356c01884ef0f55400639985ee9ebb02441018a9b0496006c06a84b1098602e4469c32507a521ce45388d28f573f346ad809d0f562114439886709c6162c27f85ab0a7a3d727f9c53d0b723d72130c26101d13f3676e87e91f993f56720808d18ea31e4681803109de3e4c7d487a391f61e8a7e9c0e500e53f36017804d1312340a7e1c4c31e65023627d808c9f5f013c1444fa980ba1e5c3d7886100e601d405780b109c6047423d82931dad3e4e01e86291d5d1e8e3d180989f131e5c3d78073015e04d40f782469e67018c7994f7586560d9a7afc2b10c66195a799c06507a53b7604785231f513b5e7cc80731cff0f9473f4ec98e6618843374e918e663a162d585ea94073b7415e498989de38d4484c6291017135c75f86688fd3023c29181d7008a028a301c4ed007a180c2a447d180e61e7e422879e8eb7162c09a85a08c0721dc53580968bef13c42a4408d82ce0b8c045c08b001e02321fec4fd0e7a178a172c0571f3102fe29383fd1dae31dc2978e4f017e083c7e08f32817f0ff476b86030a5e388c05f85f70432381474883fd1dae180c63b85270a5e393c4428c7b0bee087c10e83d3043238140f780bf1c461a5c3b0875b05ca1f4468142e580c20b940228e4d2162020c043873302be13ac7bb8dda8fa3393471185270d2e14bc727876100ae24243998e8520ca376c02581630fd21dea3adc52f1c9e1d844c4877b1a060fcc1f88061008a020a2fbc52f017e149c7278697067e3f043ad40bf9c46149c72786970ec231dc19f8d5b060202fc10c85f71c0a06544c781e90fa23d7a05fcd5b1c46024429380bf01763f04183801b1c9a280c04d898f0f5207a445385c5031e202c7fc4ebb8b263dca748c199032641547264e858a5e393c3b08697092e1dea4c4c52f1c9e1d847f0877b1bb6125c83249098a5e3d7c72749078e663d7a468c3b50d7a3a1441348c989fa3f0a147c2db07a50a1e1478015050d22160488069065e02f2427c4cb07d60fcc085483f87da042a387c21307a516ee2dd86d68bef3b3420d866120010ff6293809107fa083c05d806700d202fc18386031dae17dc3878f811f9a3ccc7e985c5092e2ff464581a5201d1c3e30186970a5e324c64b8f730ef61d943af83d3209e3aec3a786c30dde396432a45f78a4e024410780bb00ce01a40288fb70d2e16e47e08fcb1f7e17f47d187650b1614bc6858c931ac600c41e980991d761eac82788450e663b221fec52707fa3b5c2fb81911fee2962354c4fb010917de76b85f7109e07bc10c85270c061a5c7af8733110a128410e821f0e1e20fc3548061008a417c183832f201e0ffc60083d305ca05ac04146a98c063b5c2fb85270d2e1d8442781ef043e086419f8f5f0e6620fc1fe88850942232438790a90d521dec26583f307d60fc446884eb1eee36dc02587e718022ff402b87330a4e162c2c885971d92044442280270f3e3a4c6fb828b0dde1904829868c8d53213c10c86030d2e17dc76b81ef1ebe1ccc35488848fd30fac1f887e911a313f42d4865d0ada18842f28f750cd920fe44284a11d9a0cfc4f7843709960fc441f89b911a20d0c40482ee9193382c7c48fe8910b13f48158ded068a3f0a427c70f0a4e180c34b85f707fa0cfc3adc0910176003c00d80bf06621d847af86010a0a17142e180a30ef63b2c0f384cb07e60fac088470f87fa0cfc180870f043207a44c7470f8a4e180c34b85f71dae0ff419f87610ce21d6c7af45f79dae0ff4301852f1ca638ac0d884a10e7a1c3c42785f6901f0b941e947e9a0161f9e2fd85a30b863b2a2fbce530e7a38ac25081b11926325c048833f0a4e02ec00d806900ce1fa42e2818f0c0212342fb87e707a51fa67298e2b0e7a06c42938091017e0c1c80b8e0c8bef149c7da8d0b012202ec0348051017e394c39e875f1d9617dc80447e79436281c4d983f304562622387c52f1ca61cf471581b11926024434b852709fa3f543d487ab114e211446488a50cda1794310856d20d2018427d80bb0b521974329821f043a05ac73043fd8122180c34b85270b723b5c1fe87611f823d7c2fd82190e8e1f9c0c8870f0fd2148c05180170a391fa63f481ad21411fa66a281a11bd91f9e76b83fd0a4e3f040f7833f0c061a5c7af873304321d84297821f0fce22148158091101e16e42fd870b1d9a08743e882fd009a1fa4030905f060e0cbc80783d305b2020c1f9877a8fd31aa466f8db700ae04f401982350fd223443cd90b6910b0d14250909b2132205617787f38f161f623f3cecd067e0c043e8c98f13a627042f4870108f21d644e38907139e242436f88eb0e190ff62978ed70c06149c71583fd0322065c7fb8e0c87fb14bc71584a120e207bc10c8e0d1fe614bc83882191c1a07bc71580910a4e1ccc33283fd101e20547d78d0b0fb2221482f43fd8a5e38ac25084fd1ac63f547c987a90f421e8c6f188a711f223ec3f987d10f2e1f9c0bf817d046a08e421483fd0016000c064813504da38f47488d0b05ba400a748cc91192a172c0a18e910c120ad4459882f876a214441750718b72024419f8527017e) (ReplayFast.packedGroup 6 0xd9a238c4712131438e0da8039013943860dd9096a1bf171447050dd8aea136a238d0d308e1436e77d86bca1b31d843bc50d78c66194a86ac63309d1434e7f28947218316ac4704471817a39348608470a1a33cac41685d78bae19aa860d0c10346433a7e6c04f1f994306860907aa19f081c70250c18f422a2e10390cd1c0911c672780bd1c9a31d463c8a8b1c8211c404d8191218111c618987a90f423d3c7b088731ce619ac1a5834d1fa61a0405880b30e6a0a5423883df0eae01643dd890ca19b16c441450cb8b6241da864c68110e62192862c04921892a2e5458e4ea18f0564862c2d50105430e1fc82f0951702f47268a8b213d43060d181b51c0a3eb46ed50bf81a20622545cc7718f6064454590bd013a00bc01c803b1bb638d40ac82d5049a020c7e1c4b11f8542f66818ae78062025a545c19100ba0cfc1118c7518f21ea43d08f4f10e6217c41485b10b5e16b470281bb1bb642d431a8f510cd61b8c2e786bd1df613243588ae7151611c425350b58cfa13a43a8858b0bfd02f685a80bc92031d8473140bd920202f485ad0b5146d42ee1968eb6817b02f485a90b99b46149c08f8e40a16b14c405e508f9cae0d9a05ed099017a1e847398a3703de42d4046908f1c8142d668190b380a602ba858c32d20a141c60a6815b07a502f605e890192021a6c83850ad8c5a18ec30f50a3865a14fc828490192024286720909f8992092a7f6cd0300a60c7405848d580a602c205ec0bd11aa28de1078da2817b240405e8fa50132340c01c8fed1bb502f646a8da3017a24043d487a11fca1e2c84f8e4f0a7e3edc6818a37153616fc0c5801b07f23e5c72f4a3790be0cfc70290a1060e0cc47668a3705de05cc4a350a18a7e397c0288ed78b723b5a84fc7a91e9e172c111866b0cd21b8c187909b90e63d841a6834b0d0611cc1ef8717094a006600c873e91ab235484cc03d0131235646a81ef017a1e84739908ea12f034408648d5920202f446a907190a2393a46ac5b9062641c430087511fa6233c46a8a6b0f6e026400080b0a0e31404838905d1f4f3e9c3d7508f861a02ca846c30d05dd421e30090838e56123420b50718a76393c834c3131cf140ae00380ae946f02541808a49146e05dc4144fd386261a0a54bc301131d24060e08e05152e40ac27e89010d363f4c7fb8e4e92033904480820f0a4d40ae54b81d31bb600e40c8809d0f4240ac34d8e4f20ca3d4c6d15065841e2142815ce41011a40aa82ac2ed001202d2827c2cd05be0f4a815ce410322074c6ed8039013a3f948158da3041e31dc63d89470b5614f430080bb20a21244033806907a6130c7e4502b9a0606440e98ddb007202743d08e7300a602c48159037863a393a815c19103a6376c01c809d0f4239cc6818053015e3fde0f788509d73014c3d08e7301612a5e54b8e41023e3ae47fb8da3204f083c80bc53d1f6d3fde54b8e410322074c6ed8039013a1e8473987a90f163f761868fc181623e0e00482ec9ea739cc7a2c30d1cf13ae654b8eb91c813cde44b873e9d7306440e98ddb007202743d08eb91b46340c0e98ddb0072015c0c8809d0f42217c7f289470b56083c29e8ed78bfa162c27784e29d73340c757ce7300a6395618680b0952f06440e98ddb007202743d08e710382381419f80bd201a07bc29389018a62368a293c52720a20cb42978e4e91ff00c476b47c186ee1f0247dc093152d23e629f908c91e300f475748e980723cda2fbc5290bed239e29d8f8291cb14ec7a248e38cc23f72470c53b1f01237e29d9036919b1c0c7a947cd83361f3245ac08f1d7109ee381827a8c731c0c31c458f8e0a163a07ec70501f91c4637f87108eaf1c043ab47598e021d623aac7010ea90e1e1b6838687170db41c548b188da3952453c377204d21be29e8ff690a314ec7e040cd90a2033241bc851106d200642888008fc721443f147cf90a21f3a422c8f110dd1eee47887ba8f1b21143c64843908a210a406c84510191fd642287f48fb721143ed47c5908a1f123dbc8450f6d20b647d882c8f0323ec3c047ef91f61fba435c8b110d5224e4588892911322c444448999202237a3c3c9010f0d225e48088fe906724044194841914e21023c1c8e90f05218e47488628acb23e42b2482991f220a23bfc8f90efd220647c88cc8d7b239c35e487191ca1af2437c8e10d7921b647186bc8c3322d430c45b7913216da435c8970b6d1596440856489ff21bc27f486990da13fa416c86b09fd20ae43884fe905321a427f43b5905a0ed2413c82b07691eee41483b48f73209c1da40cd8f7603323c3c7b9019900363c3800c8f031e04006478d8f1a00323c4c78900191e0e3c1800c8eff1dfc006500f837a028c28281889cf314c473c4a9b81262a6a0c5c0930315061e0498186831b024c0c6418f8126063a05cc0910171397e0488e5e81830244060441d86ee107220dc3770835062604981888ad713342b540a7811e029a054c08f0151028604780a081b70dec06d43a186ea0e8272cc7091cb118fe384863e8c3f133c30f40bb812202ea2acc0910ab1029604780a48147023c05148858a7e2212805c5391f6d3f562b685ec9e6f066c79b4fd38322074c6ed80391e6f031c79b809c9f9b0f4c0ad839102153d7642a87969db31ac43bd45bd9fa613522ddc5bd0b751e8e3d187ae8f57)))) (q (q (ReplayFast.packedGroup 6 0x7bc88890cf128e1f6c88b886910ae20343fa882d0f5e446468180450142446c71a82f71c820c3482a511b808618a412990dd09b609b46ed856d06fa056408a511988e207bc88890cf105a1ebc8595117832206f40e78e051e7e376a88ac05321ed433e2d890cea2271f5c27f5111817a356c72687e91a0600dc02981d70a4611c40f780af0f5e20b442a85ab1f6217b2887c7af015d4436399866ca2171fbc42a878104da038426d51099cde0bb2883c6f50b11441683990dca1db006c0424471a1da14144708470a207094c17650f98dea16243688630a1db43e423880bd1ab643b468180372206368c29f80bb1d8a006c0078ddb09de403c2ba84d51c0a433442950eda1f202f46ad80451d8a028c6ed8191037a01042ba8e050b62031c4a388290f8a214c07590dd09aa04d431490eca20743e405e8d5b006e440c8828013009601346ed8e350c52437442988290b5616c40c48e04a20b02f46ad90f90146440e01b8053032206f40e78e051bb616c4063882d128e1ebc3ed878d21960ba40585101910a02ec828806706623f261e98f731f913a6629d8e98a1ff14ec28e50fd8d5643ee2649028a1f311c44288e4ca1ef0c3441690c78f5e02c2856c2530f1a251a545cf5d09ad175e1868e9b211911c672785d70d36390426490c71c9e175c34d8e410992092c72785d70d36390426480bd1ab611c472681bd039e38146ed85b1018e251c3e280410aea2086126813501d5175e05e8d5b1516368c410819108e239344c48e4f1052175c46088530cd619a485685df0c52390471a804d014614047478fb5000a415c68150f582ce022a410c4711c9a2a2c6d180bd1ab620844c48c7718f620a446086690c5238d402680a30a0202ec03380691ee6092a80bc829118126262d8886f1c09208605e8d5b08e2393411181bd039e38146ed85b1018e251c41487c50fb62304429817d0cd619a439c80410aea18a407580f109aa046c1ed838709de20843c7814888e302f46ad8a8b1b46393c3f484711f56340c34d802f009a2622545ce4f202e1a6c72084c91516431e0c8824a95171a6c72084c904962a2c05e8d5b037a073c7028ddb0b6201042ba882910a6226c86e86650bc9405e7278a8b017a356c80b8e41218e064486887af0196340c02280a30a0a43d4702818b07f242342ebceb10f1623042eb882aa1eb064463b8c7b0b62067c4148ddb1182056433482450c5238d416e84c7096a43c67998082a18f431c727901721e23902879c6691d7e4372878c313015643be19b8990a18f393c54590171c8202f46ad81bd1c0a073c6ed90c71a06031c2d880410aea251c41487c5101a214c0758e8f09aa04d412990ed89d6022c16e8e34a18f16c4065909b905a1eba80bca8b017a356c84d90ed202d426e54580bd1ab6426c6818045218e0284876c2f71c6a0c74869c2530c520bb48088668a18f02f46ad81bd1c0a16c441488c12159430618e825321730bb44068946a1372a2c05e8d5b213600dc85688c1118a20a442b85ab0b6238140c490bf0026376c05090dd05ee42d63148e34a15b02f46ad86690c5238d4850c4c90d620bdc16b8368a1372a2c05e8d5b037a073c7028ddb0b6200cc0638575128e1f14075813509920932838c783100d405e0c880a701421414009804b0312376c0cf8e04951702f46ad82231c9a1fa468184710626032c3d787b51e561a6c33586690dc6426a238c0bd1ab6075c85040cb80a63a7205ec0bd019614c451b40cb819602f42388e4f0a62368c85185c7817e39022c6c5170d1911c634d85331c82149c6d140bda1322a2c23880bd1c9a31dc63d858d1f4a438c6818ddb008e056404d81910346381485f80d10a2e171c2e4810d02161be436b8099007638d47f6c25d21593ede27d85a8951b226445c458da1a611c22b2c1bb217d11c605e8e4d019631dc63d8e4f0d36390426484710aca438c6ed90c7013a06440d182451c0a42fc28680bb20a201a419490708acb1ea43d0878b0a7a43ac05d830700360bbc1fc88290b5616c40c78e0488e3032c727869b1c82132405e8e4d08e23e948718d031bb60564122819120f511c606587a11ce6368c727869b1c8211c418388d5011a340a238c7a11ce6368c2648e4f0d2e3fb4171836683fb0c7417640cb88e2368c10780cb08e242e2065c4711b4602f472680cb040638140d181fd0f42026a0fec0bd219a3932065c4711b46032c7d290171a05032e05e8e4d08e21e8406581fd1c9d0c462c584e883fb430441440cb8f523d3c3d08da321da39041118c7518f219ac33487350e7214f47db8d0301960c1c06090cd03f9032e3d488731ec21e84341868106960d3430982bb056a11cc252884b108a1eec2b785ad019616342b241fd9c0a368c3d0853d10be1ea4439822318ee31d463c8c7b003601440338069105216ac2d685cf031e42d430086130ea2123435e88990d060f4c3f188ed06220f540fe8711151943b68518e4f21da438c6ed90c7013a06440d18e0501a242fc0c3850d0e5e41441948416a18f00bc018803b1a0638d403090c6a1db31d463c87a91fca3d3c439878b0cd619a439a873921d60c1c34186810c260bbc23c89470b5a1af42d888371e9543ae29e905088e314c42388a8b213143a612d802c951702f454587a0a1cf16c40bf4a8b95163932872c4c90d56) (q (ReplayFast.packedGroup 6 0x340c6d18053017a388c6ed8041091a13bc8bd91651c0a1e5c42a91311c9a148c8f35131808244c28f3c48d23cb072c05151e38a7a08647da51e181d61f144a3510984a6442473c51df80f620148eec0eb23b7002c17651d9863a07f48ebce6f1cf1475634088730f6945ee019805322ca1e5c3ca87d31ce645ea8e9c53122ef07cc859510f81860fe40c64d5b80ba07cc3c0910e80e301c41be82b10509149e3148e82891b356c24680bd1c46149c0c88195035e069c70291771c9939ee03088d3209e39ea8dec331043e41428a3c1ef217d39ee0af90028a4f451c8de82531ab646f401d85271b4612340308eb7013a39ec7ff51d1826a02228e7c25305e20bb441484750b5e3d2a407c2d1101d47360b5815707a5472e5358f5691a702ec4698eb6a3930fbc1d051c78f8a22928e1c02701860a2c1be80e8a37b38d48de91c2a38b08ac07551c38a4e368c24691c18092018473b51bf865e0cc41e951bd89f612328ddc0c1237308748dbc21f07a5234e24788d29cfb01240308e7ca36b071c8d9c0d10319085e10b91b18a3a06343968416a35f16e42f545958b2a15aa8d6c0c30016044c1be826ca3331a5c32d448d9a0613bc246919884ef09dc01651999a0613bc8cc51ab8cda46a639985ea84c309843bf51999ab63e4c72685271b4602446ad80bd1c4631dc63d8e35233238142df91a90322069c6ed8583009e034485f810d031a044c10b821302c60e6c1e9806904b600b426684cf0a061b5c39485f2a353015c01880bd1c463d6404b856d0f4a14448b280731bb604d40279096a333356c02b8031017a388c2938da3032a3d6404b87a10f4a217c288885705ca459403984d707ca04ec8cc5141834e45048b2501582c640528d2c33120a1465e31f8654a28f149c29e8da2891b340c6ad8031017a388c0d780970f4a144402b8073026a0b941f28f590ada44f46ed885709ae1e8442f85271b4631dc63d8f931c6a465c027858b228e034408883910a7a08642e28605031e469424691a780ce01a41e951a58a4e368c29e80baa34700b428580c0a28f356c05e8e23227a376c7c98e35009e00c40d780970f4a144402b8073026a3d642b687a11ce2172c2938da31c0a07a42d8810d0036030c8a3817d1c9e07bc8d0c53f01751c3e10b870ea33f16cc2da919d8af2466e4448870a3331ba48c7919789c6139c29780bf232b0a548c9ca031199463e2ad858f0af23c644465189a10618127d0c5b103e641540be47a382be3cca293cd5b007a149c02e85311ab602f471187a31c9a06bc8b880971c0a1e843d28e7310ae39e405781ef0b8a3e848c48ddb217e011c0b08525231e15b408484db0c4218a471a917d05ba464600e828aa31f058402380d10b8a356c3d18e4d017a388c0d780970f523a7c81b811106fa463c71a862904a609b28c7cc7718f645f41cd801f063a393c8c6d0531d3146267d080bd1c46356c3d18e4d22e2381402e81af012e1e8473985c50a6202bc0f787a510ae41e429380dd03da062400d80c30aea43740758629026a45f471a4fa1817a388c6ad87a31c9a01740d780970f4239cc29880af03f207dc73c87a50a22217c2938c7518f2340c2778fa12311462e0b1815107a5462627184e500e6462450545279ab602f471187a31c9a06bc275805d0a6202f47118c7518f200f47ac80970f421e9427d8e7310be14446818527015e138c272807303ee07e48c4c0fd0536461e0a19185905e22528c1ce6f016546060f780ae9dc7011c771517f827e08d41eb80e8a12f071c84b517d809202128bdc1f3201a02ba8bcc0c701d545de6ed917581a2011c8b9c58302c204327eacfd509a940de2c8856a8f47356c01e87a300ba14c481b517180ba14c40f98195224f449c05750379cf202bc0f79036a2df19d4334516d8c66196281bc851206d3a660498e98a2d7122c453497b827a25ea8b4c05300e5459e3c28096a2cb04f403951638c4244328b0c30d2205457e02280a28813101420488d0824b049486e513b807a44ea8aec58b0ada16928adc7a31cf1446e024911aa2b3042c37c810ca17714fc85d51578216043437c839ea2ab081c0c4515389ca0c1c319868ea27744ec04c41fd84a607f28a8c62109ad453e0138288a29b0b5c32e4faf9f5e0e8208ac4e5004a39e2087c1150026043a8a5c169049d159610385648413428c1968885041a08247aa8e5709860d9a8a4c2d706c5451e89e8ddb0a5e0344702894b834616c44a58096a28b18cc27251438912229a3e8c7d110cd45067dc8096a27f3a4c7dc8fa4a27b06d42ba8f58a2773d4c3d051398a7e3ed289bc5c30dad44d62ba80ea9ceb39d473c5133a09e020a7e0c7a90f421e2c7398fc0a26315d426a512f8f420272896c63309ce44ae2c585a2a253083c85151279cea0272892c0bb00ce0f4a065c5330195448e02b84ef0f1a217426a51219eba13520b2c1670105054e0b28152a23f21747f28096a17b135475cc85f10a5149e6818eb9217902f605e8da3041e149a882d10508e102f629880bca23b013417b80a0a2370b7404151198c52094c336901105d9445e28288e08a4f149c05e50f3808243ca293c5270b8d444635188e10ec2163251bc7610bf511c6063819f02f902f623880bd146d04be1e9812b025e00b2867ce73015d41563eb87b3015d02f605e8d5b08e2) (ReplayFast.packedGroup 6 0x16c405f882d10521e5c430885300e6138c90ac4d5240f04d44e2c58b0ada168a477cd0309de00dc4778e350c52094c4e584d71016271442d86970c9e1e2c7ff836291df12348748d0309de015c01b826503ba393429e81c31c0a16c4025921510a62174414879f0a5e01cc03a8e4f026a0ac419692071d6e04244775215891a43a401b853d04ca012c63b8c7b09ae188416b828705120e4400e921391a6482610e80baa40f12348748d0309de015c01b826503ba393429e81c31c0a16c40258c7718f6214c42e88290f3e14bc03a8e4f056242c4442832d06be087c10e83d31d6e0fac00d8110a4073a4c3148a8aa403476c0be51aba0a242c47ff8e4f0f1614bc41550e9a40e48043d78855240646ac282850304ca482470280d1217e0634245821502c21234025808f18ee31ec086810b0ada484471a83911e6643a41e95211808618a426d520f891a0bc484682531c82447471a5209a4124802903d2010f5e09946d1848d2356148c72681c3240e3812906c05d2419482e4318868a403482c1328da32402483629880aea41701746d15203891a368c132804b1a06014c90187af0f622154288920b1c0a070c06884ef207300dc26a903900e547ee2d785ad006e13bc2718073023a47ea905d20324131ebc6d1848d2356148c72692078b6214c441652039a06368c13292010a6242ca900c0bd1c4607cc9008e04a35746ac6d150398ada40e28d5c2652356480c7025205900a4232901c48d23a3012c8e85201891a070c0f78faca3ff16fc3e0ca9b031a122c3e051ab8a6201748d58e4d0b6202f471181f3213602ba8fec1610b5147ee26a84d709c613942b986131d1147ce27d808aa3a3070c0515137a26e14728d5c48d0b8e09927efc5b11059171e2dc8fde87030a041cf426584ca12342e38c7b18ee0184022838109d6021c0428157101e430e29e90b5843e3ed2132d0c31c0a368c8d58e41091a0994282838109d6171c022805d0a6242d404f82fd0bae0b741fc80870036063285ac381235639046ed848d04ca148c72685751b4613ac2e3804500823d143d7807b10aa437431090b4a187368c24682650a4639342d88531218546ae24682650a46368c1c085c72356123428284eb008a31dc63d82e3010e022c00d816b1e66086c0c4818f013e1224240835ea35739346ed8041091a02f47118e0503ce07cc8f950c39bb602f471180c703e605f43eb87b308d7017405742659b4611ac8d582651c990bae18682eaa16b42d416e828705120df400e91d101e509966ed85c7070213ac8618e410aea01747a287af100a099400591e5861a0bb2861c5c5091a01140208c7718f622d41718e35010e022c314801b02d64374799825310b6086c3c590c3031d46ae23585c7091a45fe02291e49ea706348b5818884cb12342e380451bb6010403d88550f0203c426d825104c911ae6d1853100ba376c05e8e231c0a031c2358fa11c9911ae6ed8e05018e368c298805d091a171c0228041017a388c2dc846b1c823d4c6ad87bd10a609448bf80f109b609961be82650c4238d416e828aa2ff368c7028ddb018e01741c085b908d639047a988c10ada13448d5446b870213ac24685c7008a376c02088b505c638d40458629026a094c3bf88c10f7a19b4075873308d53a762998e9c870312342e3917f0702478c6d151f98a4647921c0c53100ba376c24683810a0214142918e4d2262214c739885f09c6162c8fc8e4f23021d8430251f9891a0e042918e4d1bb647d68988853239f39cc3fd4ed787ba1c423fdc31d1cf10e06298805d22fe05bc24685c7008a376c05181cb1c9a44c44298e7307023d147204381a262216c3c58e9f10a61234022806d00820cfc76b88b5001638d431491cf05da3a8c1358835062a0e043fd82c2a2ff45fc6d1853d23e947de1e68334a3eb171c8bf8da3091a3ed4030804523ea049c35451f5891a3ed482f848f00c2011463b8c7b09f6203c043517f9bb6381405e8e2318ea31e48bf51f38b62441488e90b49daf123402288b51dae38d28bfc1f30a62017406380411ab602bc3d787b10f6601ec3e9885510c63f6c8bf817d09ca138c2d985b50c2e13542bb88990d7a22343c8858f026e03a41298386a3e30bc440184d6842f085c54d45c78b8e376c05e8e2323ce340a8f5c85910ba1f0c3cf900da01a03aa8f3c04100ae13bc8f5500d800e01ca76bc2530c521e3442e84d68b8f1234726852323ce023c29e85b91dae171c0e5821903162a6c00d8029018214741988661082d171e2dc91e70a7a02f47118d0309de376c02b804122ca1e6c7ed879510be1e5c3e9807b027a3814063878101d603a42bb857123e240340f790b10b8d47c66ed8e05018e14f402080bd1c4631d463c84e509c6185c2c585fd03de05f48bf85b50d7a094c3c883869daf340c02b84ef017a388c6ed804122ca1e5442f8e4f0a5e138c2c584e50c6a1e6c7ed87970fa601ec72691e70a7a47c470282191dad47c672685b923ce14f405e8e231bb6340c09e804118ea31e406380eb0aee15c42fe81ef046e05f42da860923df22bc43851e7817a388c6ed8d031b46479c00991ef1c9a13bc8f651ef9b46014c05e8e231bb60104246853109de45ec8b28e050f2a072c7398a9b03de42ca8f6c053008247ae8b28f5d226147a6245818c9d370c7474d81fca3cf))) (q (q (ReplayFast.packedGroup 6 0x464e02b8e4f006e1e5c430887700e6138c2a3813b045e025c7ac87a5231e215c37484d68b7b13ac29485bd1b46354a2dec5290b793cee42a882d0b9a13523e5c20f049916f627585bd0f95082635382088f97015c01b8f3b01ba368c5b38b6b1a8635743e5885509ae1354374856f232621d443c885f0a221394271807300ea184c08e83e5028e1f1c45b88dd119a16bc90b51938a8e17dc2e68697242e49623e5c057006e1e5c430807300ea1394271811d07ca051c14a87c70f963b6c3fe80fd0b1e0af42b1825322453cee02b80371b46350c6948d5d2262214c42e885710be1e7c43c84e300e617dc2c581350d2e13243be85a30ef61c8c76545bd89d616f42c18da31a86074c79d4fa9828e3b7c4664da380ae00dc04c87a10f4a29ac42f851110ee139403980750bee0f9434c919297a716e471a45bd89d616f46948dc1179a2f4401b8f930132368c53586970d323ea45e9525b8c4218cc1588654a30316fc2f645bd80ae00dc8c0887710ea21e42de8855105a217c2888b6716d6350c75484d709aa16ac272807300ea188c313856d0ae2050414a85ed057a07043fb8d370b6a23728c0c0370bee1a5c34c918114d602646a19259a1f6357a8c0c057006e1e5c3d7886100e601d427284e3026a05042c5919316da2da46a18d5f099208247bd85a31a3217a48c08248a3270a547c9919311e1495e28b85ec8b7b00dc43b887914d6215428885bd012d49560338ec0a4a7012c0ee80a8a4a300cc8b2524f8b8a49360e190bea497138c924c58b146d491e0189245835e025a921d0e90a8d1f862df818c876b0ed43f090cd03f505a60b4815507a5490639985f0a16306f410382468d27307c61086970d32389c29f8885065a42c475b80671d820d9c72b864909261a4a5e9cbcf17a635bc1048dde946f14ec51b50cfa19e1e5291fc80514d620b404d809902e60014178523d84a21e0291dc25305e145562e29154a4731e0c3d252378a7a083c05d5235915e182a78dc3e51e3548ce2648207049503be7cd80eea4631324127522f89920da2916c60703e614b49118546a4571edc43f52298b62489e4148874a44721d473990b2a443031c2d890ac9ab7031c6ad520f83e602ba8f8c6070a8d450672687f58fea232a874c79f10fd400e3b0853b0b7217ea7eac7870f713e5e02b8e4f80624502726c25304d5390643188789c6b14f42fe4e2390fa1522702ce6d0131376e48880989b47152443b8a6b1f4a333c681c039013126268c2858e900739cc40845c7861a39cc7588f831d39123602188031d5102f600d8088810726246d18f971bb638d4275853100ba12342e38d03008a020c0c880bd1c463f540b08e410a4639340cc8e0501a2042c8ab83ed011539062e38d03091a01140418191014531ee2e2818c98ef18847cd4989891a171c68180450106064404780bd1c4631dc63d80610146028428085030a463ed482f90b51c9a0c1c0d581991312376c7028e4f01a2390401680bf04a242e271acda30a6201747cb8ddb1faa38d42468083032202f47118ec31fc214147268043033218a470284d701a2216c0c6878b07f2483a7eac083032212347ea8e0501a2447472085d721ee0fe42d5818c9fab020c24680bd1c4606647f08e4c9f2f020c0c8848d0b8e340c02280bd1c4606ac72685230145171e27785c6815b4234186878b0f6a02b22e3c0bd1c46020c24685c70a4639340cc8e050a0a06440d58ddb01a206341fc80371faa39047cb8e3504a618a48f84fd5891a171c02b80bd1c46020c2918e4d0332381428281910356376c068818d07f23eb41c08da29f5b14c42eb4f97891a020c0c8911c9e73215426a45c7891a020c0c88ec31bb602f4711805709de00dc8b2879710aa020c0c98e05035639342df85c691df00dc29884ef21663ce426b45c783223f521c0c2191f59099637b8380810712340478c7718f6099402590e911de171c68180611d86028428085031f6a417c85a8e4f2006020c7cb82fca007171c681816104c93e5e16c82c904e239ee06783d29c9f39ec1a88127200531e626b885b10ba3a7c3cf826b001201d263acf970181171e8748e4f1c8202fc2e39221017a388c7278e4109de015c01b88ef091a09940258c7518f2488a910c48d0a46393428288ef21d2488413245c79c9e390487480bf0b8d48962779203806e480a2e3c0bd1c46393c72084ef00ae00dc477848d04ca012c63a8c790b8e488e43489470a22215c43187db00ea01cc26b903909aa138c15d82b50276188c31380c301a2156c70284090301171e2d588ef21d2099424685c71c9a48862d88e05043242fa727c4ef006e23bc874848d04ca44747618fe11c6a14042838e4d0c52262426b825310b6214c414880b0f1614bc34b8fff2062393a90fc4170e5a1472354c1610d51430e394903291df31ec63b90e911de099424690c30a7a3ed410e880f243b0584801521ba02e149a900c9470fb620349004ea19d4209aa07dc02d01f60a3290cc4750645485e297882ca3573ae426b48ef9a0613bc02b8037091a09940ee8e4d21d214f40e18e050b6202ac63a8c79242e390447782f71c6a18a412984d72356216c429885d03de3a7c3c58e7110521dfc3cf817f04d60bb429780c900e610141f282b30645485e8748d0309de015c01b848d04ca077472681c31c0a) (ReplayFast.packedGroup 6 0x13c0889315804e0a2a989c3ff02f54c462c5930f8a624a92986c52d0a8d4bae29c80ba957b148c0eb80a69563077c0874a4b8dbe1c42082c52303c202a207cc10501f200b2213cabd084e291c2108a4a884f2af4211842715613c0e1ba837b1e052afe063803925d6060255cc375157e4c3455c842b148d2af65248aaf085a2af2986cabf0852109c52b530b978e0e0c61b4abf86ee0dd455f8aaf08662922979c37706ea4bca984c7470ef92b069848ac11572108455f5309a6122af42148ab0a61310942178aaea60f2a2c0395305806e2a2c97f53038982092a980ccd111d2337a97fc4f3006e01ca97ec52d01614bee5c9805316394be6351865ca5ef076497ac74b0bdd4bce0ec84c10e961192978c8770a914bbe20c90330499459e01e9166a5db012414552eb8fae1e9c04e52e980ba14c405a52e792861522972c04109a94b8e2a480412525294e5298a510cca295a76bc6e11dad4b8641888fca5bf13ec2d352dd807a3cf426a52db8a52152296cc5170a1a4b5e38487070d194b560298074a5a7013c08552d1819e042a967c5130a320f14711c06b1edd047e1a6811f1ec2388a966c34d100639e273dc04f021e04341ba8e7aa5973ccc04452c98026003c09952c78a5620a2962c69f0a954b0e3b08ebca5831a6c33552bf83de17f295ec04501094aee0da90e31d5b3ab42f052b9864e3b0295bd29d09da4ad643b8855226117d602e84e48bdf17bc28285f4a567123c19a517b832645ea958c1950135154e2908552a48b00f492252af810a021c14f91cca55b14e42a852ab83c20be405352a98026028a7b6cf6d01394a9e0e08a9aa54b017427152a38b8a081c2fe44718b6211c2950c8a10bc94a7e260824e914b178c3ed88a482b7056c261824ea53b13b48f8529b82be4a661c7810aa52f00040575001807a02643d288570a0a13542b690011ef94a5602b84e2a527250c26a52918a7e3ada947c53f20bd4a3614a82c091b71b74386406f80de236a0a4c1490c1a4a2e3e788b28e4f17140c542a5805a3dbc15283d28e4b1c94393851c8eab11f43aa420d866208348285289861e0bba943c4ed0a8d4a1629181d70bd94a0e3708710a5031c7c7a55033890240ca93fc7170ea949f623984a488bb11747a444198306106293cc3e30e223c44252526f8d3e17da933c52d0a9248ac0584b678f4a29ac42b8ea916ce135a87fc5b921fd16f601d809888d739042fb43b589d6020c1da8cfb08d616f402188b519e5241e17b80a88b7b33ec2de885710f2216c7a78529116a152467986970c521a6433689071a0d16f645a8ea919e511ae2758cad007a020c2948b25164e16f46748f93013223c467987a114d6188416b8e7310ee47c42a48d050d32341c4288da303de11ac65f45bd807a020c04c8a6b10ee152434b869921f6341a1dac5bd0a520ed2920c4c506cd42c62d59240a0db15142e78666983b04ec5e6c8cd0d6f22fc44980fc8d2704740a392670f8d0ed65e684eb076a1adc3498c5918ba390c93791f110ea21e442f851123f51a4e01b8ea9116a38dc8f3926f1b9616c476181c31be90ed65e6805709d60ed470d8e43006e3b146e9913110a62174414879f0b6201cc6fe813521610ed65e68057006e13ac45a927910a6217442b8e7310be1e7c43c84e509c601cc03a85470bee1c0c09a811d05620f9414a869720da49f460e86931cf202bc18c83b4a4fb13ac42f84e30b16139431988b51d8a168c87c8654a4f713241b352799d5238dc70991311d8a372a93bc1cb014d49d60268faaa4e717b42fa85ab0e66499641488c10cd522d602688b48d271a4c6c44bcd89d649945e686b780ae00dc429885d10ae217c3cf887909ca138c928807300ea17dc09d81430d6d49c645d888f0d7718e435d858e8d6f0a5434c88690ac2163c448888d117a1ff477988cd0c720af435b825507123a8a936c07324d704ec8c74bcd806e135c26a80571d52188c937926b0b5615b437485cb00ae17dc34c85ed16ce06440ee81cb00f620145e6813d22ca1e5442f84e509c62f4413d88b9117e3bcc44980fd075604841c380e897a3095c14d82ec979b2f445e6919f1b6949962e58057006e13ac9328e1b03ae49b401b84d50ada17b42d5926f806e135c754882d16ce21dc34c85f6a4cb00dc275926f24ca012c76281dd01520bdc7548e12a4df172c02b84eb24db214c42e885710be1e7c43c84e300e6151c08e906d90521584305906d0b1d499602b803724ca49ae43a887910be144427284e300e601d414a83e5023a13547549269857a1fdc933cedb01f949962fb803709aa15b426b862100ae3aa434c8b67105a16ac2f681d7039637047098deb009a0bdc16b80c724b348f41444b6780ae1e5c430807300ea13941f291948b7b16f42948b669b471a9c3b088510caa1dec10e863d1d812d9e2758da316cd2dae288903896cf2d9c5b592591aba47c4931c87710ea21e4930c85510be144492fd1fb1059497654688cca3f7015c8fd525980ae00dc2e5925924a201cc03a8d29026a04ec158858324ba215426b84d50c421ba492f887510be463c271525f96d22db42fb86970b7217ac32a85a30e8e1d042c886d70d3218ec6af525d90c244ac271525980ae1e54288885f10f2138c2fb858b0b7228dc34c8d5e903f1ff440f51e9a3d242fa6d1c4eb1b45)) (q (ReplayFast.packedGroup 6 0x14b41b9836f1f12064402e94331932072c0eb8c07185e07cc82a817aa86701747c4819106e60dc4a19943f8f8600327c4c2eb1f12014c59c943d808a02827c4c7d51f123242735c57524211f561758521014e0bac9bd8b390066014c3ea48a585d62294648937b0a422ce473580a700a600bc02587d517c1229617588a5000200bc0208be1014214b4a1e48a585d63e2402880531672011405280a10a46064464c88a517c250cc3e18859226213ac74548a583220dbc0e781db038630bc6428c070c0e1cf42d888a526f93e2629682eb06e60dc47c48b39008a02940508523032232643bf87bd286650f45f0543386e60db48b2c57501e13e26a1f8be11f121f561b983710efe1e0c3de87d528653e26a1f8be10a5a0dcc1b884f30efe1e043ca91651f1230baa1fc52d05d6012c050943d86e606440e781dd038630bc64c8fa1180d50ce1b78191287a30bc0eb81bd286550f61b9836d287704f40745435a0e20bc27ddc1c71f750bae1758c7106de0dc4a1a8b7b28730bc43c587a9213150de1b7837105e150d61b7837106da0bdc62882f10c52201c3f8804304d94da67f588c70cd9475e02e837306e24da2175c30d23ae0baaa19cc0721963262175c36f06e20baaa18c05725fd50be95a91f0a85b14a4278933ea857147c95654298b7e07342f9542792861512959c2070b8a06fc0c4500ba0164acc2ac43118c660c442fe5425a39a02228b9c16122e53c9e0308f26a84713b47534fdd90ea39cc43b88051fb950867c18e54a83f062428680baa83b1fc4403541b80a63e22a0cc0f70059505e46e88fd0e7d40962669024842f004c00b8216a01b034481c4f5b8c0e13cc01b8575027a06ac7ad879f0f8a4032a0ac1c30701504e09e9179832645e2a08c05724a1424e84985f6a81f14ac34c85488acb17142b2540d8c664cfa911c52d244647c2a05c85310ba215c739879f10f202c403a83430a91460629191809d433a8426b540990ee002440282eca80f44c40a352a589de4a92a02c18b031e03440f654038a5a47c2a00c5350aa94ffe3598556a7fb018485d52af80c2402c9578558a28711248a1418781a2061a9fdc5930bf93fee38d873e9feb3fec7fa53f98df2041c8e453f7853619d413d53f587ce1c429f9c3e914954f5623c93d4a047408c48153f19e821d5a9eed3dd11d54fbe08e8146a7db122419953eb8db61c429f4c6e707114f9e1f593e58de60e7a9f1c0ff03c54f860ec93d6a7bf1c6c7a547578e2e1d5a899c20b042244ca910c03f24414f767a08756a7b73ac417751838a66460c0fe539f8a664e7a93cc6db24f14da691c80989e6b16c49b48f3501354f662b684daa7af1d2c2f853d58e3e1d5a02dd3d502f9016602c805b0f75454e2989152a7ab13f405753d3860e0d9a9e8c6f902123c229e7c31d22314f367a087f6a797215c4344939927624e4016500f840606f480780a30036140405d52af891e4aba9e4c58b0bf54f1e3b282110c0145ce02380bd22e54f162c185a887bf0d2c1ef834ca78707849d453c1839602a29dfc2531d1d4ef63a393a6a7771d3436b40c98192046c0be53b181960c4c9d853b98a424ede29a8798a76b0c349d9ce552763200c1a553a9809a4ea29d7c6d720a6133c87f53ad8a423b122a5c6070a954eae02682fb01494ea617d80a89d23031c03d87d3107603ac0c084370ada3a429d3c7410dad4dfe02b84f126fd4e96290931ca6ff4dfc2fb4fcb8a7a3f2a9d1c771049d3f2e1078fcaa7430fbc1ce539fa71202c28e7d1cf10e94e76063807b0fa620ec074939b82f608a421a5399802602a29cbc51500594e569138544a72701640fb80aea723058404550cfa19e01ca9c7c1ef026a09229c6c86727171edc3fd4a81801e2a029c4c7b5270f21cc34153858a5e4cfa864c52f21924cfa9c1c0770f7e03a29c0c52d00a615249bfd0e900e94df62d881f302fd15660308558a6f7011473553798fb24dde3c582f0a6eb075417c80a0a6e70ffc0d28180a2ff148c8bf420181aa08040c4537183aa02829b7c39505094db60e28380a6d70b2412d8284a6d3068c0be53678c420a1a8c9c52923254d961ee838aa6c71cf47b6536184b63f329afc1f921654d7629586990a954d6e29893468eb71e9428887a110be015c29780730eb6138a9acc52b0a914d5e4868756a2a70174739885f22a602c29aac3ff09fe20ac3eb878b10353aa60218ea910b61e2c7a7862904a63a8c178866d06fa0fe43998466a6a712841a753518a4222d29a7c5b1033205f29a6c1ad0139424e8498668a69700dc27984d4a16b417c85a92aea69300f426a534790be39cc02e92a5015e4d162c592bea6872f4413d53418a3e153a99fc05709c94cf605d824d00ce01a47b9533b8a52378c99cc4f5266f1abc2ab5219896e0b4c1b44ead9d5a026a1d5d21905e1052e09180fc828b052c1d58144a303072c8c053358b1604d42d1533389e6014c29687a10f4a39cc28880b1015e01d497f811b08f60a4c1f28eeea663014c2969243a48601ca85bc057216d4cbe29784e2a65b0b5c143532b804e00540885329857a3c2c38853278d66153a941c38b1de64a0a992c55b0af14a0e476928294530e0c5144793856a1e4a991cf61203d4c862798546a627031c989531f801e464298ec5350aa14c6e295869d0a914c660f9817aa62f) (ReplayFast.packedGroup 6 0x1e244b6c4ef16551e2636986c706ea13ac0488061008a416c0428f6f1ee2457c0b082dd17ae310c31892110c5225b42ba83832966322a006c4ed21565304277800c89bb0c3c341400da9aa13ac675800d1dca010c908856d148e337c8178d090b62535c684857519a2012c5238cdf0b6215b477281db0c52010ca4f82531a16422433688c1118a3d3c41487f109ba46b43c4502f8a463f842dc94c90bda17ac668808303221ccc06384a1070610ec41e9079205e03a2523c56d043217149268cd10aea4604684400da9ba337c77c8d090b620034a6b489f8d364992006d4dd19be066412f841f05f600345238cd0801b0134020857521ba188406381990b6200342f285e10e66418c685852f061e20a490087bd2389003644d889f1d5620a483c84dd01e200341be825105193be666f8b2d1652172c2918fe10b724f0c66880830082064c25094d707fe16d42d98ae909b615b42f5873326d210da574c6270c46211444c88ad11da182446d8ae91df22b82a6ec53d043217149268cd1294a342486e862129b6020c250873d29b9537e21d866b1086232aa6ecf811a161a6c810c30f2041536e2e281c905f61c9c0c4840d01aa0a3c8a754a58b8a4f0c84394a4a9b30bec1ca81db08cd535e04180bf295953562778cfca94352843a087471e464602a69c12701aa2a6a9e0c523278153062778caea15713aca6690aaa967078404150ab89d613b40308d55296634e4a5e8d4d242215b485586970d36358ca6885a9239a0cc410f8e5ea15735546a2862900860184a4f825321a6526c6b18307118a231c72f87f11fb607bc10f821d1c9a09b440783411dc642ac69554bd80c213ac73bc0491ced52ee198832f239952ce29e84ed1aaa08642e294b31a9a527c7c08d62a96714f410c9051060e01842e284eb09da35546a2809100920b74a598ee30112358c695816b02ae14bc02094bd09b653043108301297552f634d84d129795306020869b060e171426d86212976534c6b081ab2982233c8b68680a9a7073454d8727004e111414554d185a2533e31e865aa96714fca5954cd8a7a42d2a65c5b10a964b1c43a54c98a4616e40f085eca98f0bec3ea4f6b9e9e3d84335834d0e663daaa62c2fb148f0e540ed8a471e0e2952147c2cb051d530e06a818ea98301ec40282ed001609447cd80f0a157064c85554bf8ea21802a5ece831182220430087510d0552ee8a78289031e00ac24482a4a9670b74a5954b9839652de2df85f28feb010c31485270fea09aaa59c0610092022416e806129660cbca5ac63d1da552ce0b591cd0e1e4692a58c3910509527e187949ea95f3cac40954ad832e4d52a55c4a107fe0d349ed8810a95303440e1810ca94f03440e292d2a94b072ca51c5bf0315528629181cb291d527e88190110a4d515e2e29456a93b18bc36b549b8c5219a2a4cc30f0d01525e1288288a92b121426550b580c2011485a54938386061a3a6d48f0bda1d342dd5491a91e1d1c2dd548f8be217bc2c085baa36b16fc8da4eed835a06cc6e147cd86524144242836485071f3414181a7036a37ba141c7cd1dda36e213bc28304ed453e009914ea91b0dd41bc828ca9170b4c1c88286a91330945eb8b2b027a01e2a43c1ad037238a2a42c1ed28ae07a2904c0672411520e1e99453024e168aa40d1031c7551fe10c8e5f0036063a469c06911a5389619490509b8b37140dc81b51b81371671281b31b8951f671381b91c5941ce898907308e151ee261947985c20da2a3bc03d0267376c2a440cf80ce08742c980cf02a204caa3ac52f252951ce09a82b100f151c609e925128df001c074545985a65162a36c16b0a7a0184909546b86f60ddc0c654698a564ceaa33c12b024e4b4aa32c4ed0a91518e453818ca8c313b496d545f9d9a2992a2ec01b0175451e0e29146928703440e2804f072a044a2a6c4d512861532a1cc36f06e250e2a2dc53d041e4142a2cc38d050d515e068818ea8ab1bdc1cf51259eaa4492a29c70b02620f4aa28c7090ca9513e7608360a89b066c0bd544b900e1fc41365449807a13b491c92daa88f0e541434ea180863a826adc5311ab5448e01b91229f4306647d051058082441247cc09111f1460e18e91829e6b068c79a529d8a524a72982c4f326092afe0cd8abe9f5b01747d651118a7644427e9c69b1fa53a2e27c8e8aa54b14c495254458a4215529b9c5b126e54df60cc937ca8871b74388534d80624d3294dc04725354b3e1e192ce819b0dcc066478786e61e1a86ec04121b94dae024936aa88311cc3ab45f58a6217d29b2c6e126c94aae29192aaa8671484053528188f24a02106c53f041940de2e09036a7cf081c86f50cb833e432a929c52324a54f0e29193c2a7a3113c9e8536f88a24f9a22ec6f308b93fb632f8fec97630bac5d85299a47215227d7cfaf050d48e64a184d6a3af13ec32e5175838e45d27c4c69b0d013c7e16e808a8d53011c3544c8582c64a62638c1bb040a061c2408248980f0dcc1b8803d247241ea452cf1f0d190db610284b104950bae175836d16f51f56027936e824b00f409290e286db00f48eb42eb85d61f545f0804b06da02823c6c52d06e60dc402984f3006e15243c6887e86db1f545f088a518e20dbc1b68191039e076c0e181dd185e32146038c9909424df43ec884108691f5602087d51922))))) (q (q (q (ReplayFast.packedGroup 6 0x3cac42a882d10be19ac9a5855d0e32497499f4889806e2d4c5a786710dbb1a7c937852926fe21dc43a8f2b10aa217c9a584d7267e4a543748623119a156c45c88990cd61c64416464592e6003432283070dba49bc01b853f0ce21a7c43b887d10f23cac40288551ec214449a584d71f161ba431182ed05de19ac00492511112003c02780bb1a5253ec4edc5291059222601b887710aa135c311862126961ba443c851110ea217c43e8f61100a3cac34f82ed0cd60d2c004825106e20ac49289509168e14a4a78882c8dbb19c434f94f30a525024a32464592e614fc0068eb720a201440f786710d3e53cc44489d713be1914325865113ba27844ed89b7119a1b7415d88b71e19222633880370d3e49bc294937f111221dc43f83410c0e43443f58238a9e71a7c5808afd0a52519443b887510523cac402885f0cd219ac27184e50c4e188c38c94f2aa433b6c2c74889806e17dc9bf887710ea21e415a885510be144426a84d7267e4a5492886e904f64c9444488beaa0b15b4a71c855269525ce00689732a0a2dd4633952d29c6311aa82c973001a5484a82953f008a4a3c89c830703de5514aa1848d1871551662f91390a7e14a410c8c1b0e0e1c2c5fa94ad0b5617eaaa1d3c305f631bc05081db03922f2c8398bf4aa0b5414a9fc3cf07960cd4a9f5505a51e0c1c338806d0a521a7c2a4887710fa21d4795880510aa3d8442f8ea72a09541e12f9506aa730bec144552192e600345b285290d3e519443b88551d4e2d7479587090cd2188416e8ac389f619624b9c00d158625cc6aa952d1c5e4806753885b0f1614f4a8c905e92e72b0c00689732a713ed6715953d1c2925ce4b9952d2a4254fc18395410d36539c70a95410d3614f48f18fb503de4802aa0d4e31c794806aa094e71c7637dc2979200aa83434c71e553f8a7a417aa9ec69b29cd1aa603086a8aa771e2442d448d891a440a85ad4dd10b525ce29f952d09f601140308091216a1b1c3698f6f12e6310aa7ec15f29f946fe8df8e5f296a46daa9ccac32a22353400694e39d4e538c42d553788b20a2aa9ac5b1258d47de1e491f6aa6719a440588c1000a3ac41765531a26236f2a97c6291d4154b627d82dd20b554ae28180f4a40316c40cc9200aa5310bc7834815902a05eaa93c25105d954961ba8379051525ce318862912e5547617d951e95870034a8e8ac2aa4713ec82d551d8a7a13eca8e5521808a148c8af80a503c20bf2a8fc1db014154760228061012242d44988f6e8b4b164c2d2551b8d2e475a16cc2d905920f4aa8bc6212a112b0e0068ac31a8214a4a888d4b1d4e215c43c95171ab21a64a3255179d4e215c43c885b0f16545ca8cc3072205545e29f852916c2018472f9465253a1a5c6ab821d043e16e44078a3720c61d8427d865d0b221bbca8ad0530d213b8e27d8ee2aa272d848dc551185ba01240308ee0a0930c1ca834ac3801a4124561550f8b0e1b5a561c2ff158554360e2818c958714a434f946510ee2154753806d10fa21d442f9507061e354427d86a31585542e3348e8f0c420944a84c28905160e54180550389ca138433e805f258e1c747435049801a540c82455079ec220147958f712a0b19a4176834b07be002412b82c109ca1fdc45b9342aa070c1c294869f28ca21d442f8877100a3cac16e84fb0cd20bb43108009228a1962824d04905ba0124030800d09f63b8c04490eb02ae05ac34f852928ca21dc79586690c4221f4024825f00da540c14583752a0a3dc469755058a521a7ca3288771e5619ac33486230c4e20b443a885f10fa21cc42a880500c24b948db8ed30c6652645bf8b7b29e1540e1bc825b2a03087c8e654ff824e0f4aa7ec39125a5412603090491cbd53ee1b7841f0e322d1c10c8d210b6616c446e88fd1ff5412634f852928ca21dc79586690c420b7402494fb20920b7402485290d3e519443b8f2b0cd61ccc334862129f60a2c144844d1ef553ee16e804900c213ec04485290d3e519443b8f2b0cd61ccc1bc825b239a12147bd542589f65092a7cd31b10fa53de2958f70a9eb1d2c7c854f38ac22a349a154f18e321574a77c899117222349a184e509c2017c2c754ed90e65262387c70f1f7553ae34f8d3f29cf010c48454b18b624da60d29354a4cb16c4a5644d38ada134a2fcc5f90eed471602482d929612ac61ca8ab0801b00348e284ed09de2cba8e2c00d0e1613ac03084ed16ea319c022905b010a058416e8bdb188e0104a6e885b242215b42cf51418c524504334400da4ca4714276800d10b23aac429885b29aa4da4a7354e989de4a32a73c4ef29cb33d4a71c04329bb18a43c4cf4f0f1219a29b4cf4f26d25372a70c199006e04f40639134a9bb13bca5ec25f296740bc685545d8a7a0864a2e818ea6d339c42778ceb215e337c9b48d091fc24f0c668808303264f3606383ff1fee05ea9b4c5b12112066433684d10bc94c4e7f093c317a6334404181ef03264c4a857c53f043242ba946ccf50a4e342a932d1c509da53028e2c4eb238a416c27682dd0562003442d8e9f24ca310c02186291c99499627594cd238b13b4006885b1e9e3554a5e8d4d0c52149c6b190aba11219b279fc1931e7d40be2978f718d3621cc7b08f4f061e3b9633586830d020d2c1a683df28824f3494647898f163a7c72683432205003600684ed16e2) (q (ReplayFast.packedGroup 6 0x1c149d7d4371e194d4e01b887710aa135c3118627269621d442f8f2b0d3e30cc6178e2726fe4a5499f866b0ab6233439b8a8c93bb037c02b803710ee215426b88790f060dc44ee458d8b1a17ea868c0d3206d3076184926f183a0c227b3c6a30ca9307601b887710aa135c311934b0dd221e4288887d10e63d84868869f006e21dc42a84d7269621e4288887510be14a49bf9431252a307499f45f39ece17ca929c2fd24a546ce2b694c8a3531a7c9a9519b838603448cac0572071434629590d09d0b4f0c74250a5a52a4cd4a184e858d3e21dc795866b0e6621549a5856d0a4602fc742882ca0b300dc8f5934a99a716e459acf670bd52cc609e947100f20df4392c2b10515198e015825d0a3a1c943314b118ada4c5a579cfed1597418c3a18ab58b8220062c88a368dfb1d1c2f546958f2e0ffc7484309956a2c6c34f85291112152458f887710fa21d4795885f06122cdca17903f16222c9c0ed93a90a02141c66987070e121a541839506861314a434f854910ea217c43e8f6110ee20147958889163e2bcc37e93c3166a2c9c33888011f16001400083090cd20bc427184e5105209ec3138623080215862b08a8c956b2cc455a888919c92ad682c8ced156a33bc56590a52635436e026951ca14b44c46648875212354d4a0a8cd69597215c43c931a956b33b434f909119922ad47a7887d25b52ad612f866b0e7a33a435182fb072a2ad47838acaa12333b434f9131214a216a82cd3c320b21a7c05f8548a0b3148c34f88771e562154335873320b233240ee905ca0b3148c972856d16bd2cc6598869f11124b6c43b90911e561a7c82c5091a9f233e2830c5230b7228dc2c890418e821d1c9d74f71a3364c92598c69f16624b6c2948b3510fa21dc12f8cd3905a334ca1785b11ee2338ca0a8cd499a753dc6864b358a524f0c59a4b5f8b7246a259ac87710aa201459a856d25ca13540028e8f05e2341c66a83f907fe46d46714b3590ee20b42d5869f10ee3cac335873320c12cc634f92db0a522004002804110ee2014795869f05da0bc4335882d060e0fe439985ab16622cd4a6c8b5f07fe1cf436e8ce096bf16ac68285b128fe337259ac5ab19a616c4a3f8cc696631a7c43b8f2b0cd61ccc1fc853f16620ffc8308b35198e2c4c2c3857f11c63fb436b4b358a46072c2f84b31a786333c59285f31fda161c2bf90530dae1d9c3984b0b96160a2a400c87710aa135c31184d50dd215b4795869f105a19ac2d5855d0e661c642e9880101ba17cc59a8b31233917ce29181dd0be52c3e02682fb16bd2c2e0138112900321dc416885509aa1a7c795866b0ba61c642ae84d70c461ba44008b0b161e4672400c877105a215426a869f1e5619ac2e987190e6615742d584d70c461ba42b6887510be21f47b0807b0ce2097c82090911f164d4c0d4830920c22cd459886bd1132200445c82c10c7204fc1ec946f09c9424668290618a4617aa820c877105a215426a869f1e5619ac2e987190aba135c31186e9083e4f0c59a8b31282d2d8e250904096bf076c1ca8b578226009c1464b4981be1dfa57ac219249928262dc87539fda418236ec1c3236519164b9800d0c8a0efc1e586fd0e0e2c0c5aa8b6515ea00dc34f926f0a52015c912937f10ee21f443a887916ba0ac415d88551ec2217c288934b09ae4a54a1892510ada1ba4310811d026a2d2498b839516da132c2508f8b1412281423e87928c8b25cc00686451956350436e8d4b1d4e215c43c8753281e35623a9cea710ae21e4429885f0a524a5494e858b2006355a36ec53d04be25cc3228cab006e35045b18b5f001a1b746ac86990a56152443b887d10ea21e442a887310be14449a584d70ada18843118b5700a201a497f807524a204d41588d27267e1d4c98b868307220c1ca89905096af14ac2a4887d10e62d8c5af8eb7060e1a043418753806e14ac2a4887710aa135c9a586e910f2144443a885f26fe4a54a1886370ab604740a182bd0fee3bc43a988dc8dbb25cc4428645195635045b0800d16ae003c00e805100ce1b748288331051e424494e88511aad424601b887710f2215428884d724a21884a848d2696af221405d86dd8ce2097c5b085291fda1b7434b8b57253a355c2dc90618ec228dc8308b5b8b224ef25abc03710ee21d442a885f2a26135c99f82db21211b76294803726fe17dc43b887510aa217ca8984d7267e0f548ca4645801a1914a75864512e600344448ca9006e1b74a4c8d508dbb19c44b9800d111232a401b8b5716b61b72444c69f29cd191632288891a9200344b98ca70d3e2d3c5a9852b263621d443b8f2b100a21f47b0887310aa4d2c01b84d70dd2188c786c30f251220a4335834d07be1a0c38d84250aba436c93e48898c8a00344449409006e3c34a4cc52b263621dc43e887910aa3d8443985112696135c374862321a13c36183869f16fe2dec7865409801a2224322926f006e21dc43e887910aa3d8443985112696135c37486210c465024007801d00a2494403a8529056254248688d2ea81314f475b50d190aa4d2c4028f2b0d3e0c3ca1b82ed05de5264416866b07be0d345e880090e3611b4381855d25fe226409d87b89113191412f8973001a53e4659464592e600343228889194d3c364ee9532968f013ca8449dd8c46189c01b869f24de14a49bf887710ea) (ReplayFast.packedGroup 6 0xac4a8544dd861200346aa83b31ac61a6ca738d4d12e632bc6a2803709ae135431086270c4615b402b84dd1a5617cc6b0864515621e5c7958b31207e020a598c9431fbe34e2558c07300ea04d415893168c8b0df41ca808309421cf40d894de8be72dbc5b985cb0be61e5c3ca885f28ea162c2ad932517a6220c10c88dd1a7216d441645f38b9634ac0278d550d363514039807502760ac48c7947510c23cac402950a89bb44c46b092510f2a217c3ce88730b7214f4a3a858b0bf61d4426e43b3861235544b98caf1a8a00dc5ba8b71001a0ecc2f9885b10ba1e2c3cf864524a201d469582b71a9a3fb405f90630e8627762be90d091f3160c55845f3861225cc65783b3001a3a9c6a6803709aa15b42f987970fa63fb426b862109fa2dd45b88d55017e23e469590d10e86418a47cc53f24123fb45ba8b711a8a44c46b085b913ba414447c860111be396c147865493bb07bc10c8f3f1a7117ce006830912e632bc01b84d50ada135c3108ea71a9a14fc6a28b7516e24824a088d2b00ae17ca1d9c53f061235544b98caf1a8a00dc5ba8b71001a02441d985251662216c429885d0f16217c3cf864500e601d49288135056e34ac6a68fed252a4cfc2c58633138a27743178bcb0afa1b5c2e187670bf52f2e86889351793414c89b49dd93ba01d25e2c6211ecd2cc618483b31ac214fc4b992090ce232bc01b8b7516e22dbc5b9800d1d4e135c26a91311a9a188431386230ada15bc69580570be61e5c3ca885f267e2a36402882d268616bc54643b38a7e25cc90483091aaa32bc6a2803716ea2dc400685b90766216c429885d0f16217c3cf864524a201d469582b70b0643446a685f31fda18bc36b92950ece4f22322c53f0b1b00240288fff1d6d0ece2e5853f12e648241848caf1a8a00dc0068ea709ae13546a686270b1a34ac2b686210ce22dd45b880570be61e5442f9295267e4c948c78883076622dc13d45f3809e01d403982b1026a4c5c1c891bf0b830074a84458d8b723a14a08430992e600343228529061216342e085f294131a6448445f38be63884708869910d74b9c75345f3a0c217cc504887710aa3a9c9a58e331c6215d434c94cb1b9250546f945f3a0c217cc2a486991c663a9c7f0885d1bb21e7c78645f38b72418443b88791e5621542888ea7269638cc2b686990be63c346e445c1861216342e0886b1c42387c34c8b310a912cd62c59294966321dc43a88552a6a44c45e5486ba0c221ac504d1f10a921a64725486b806e097c43b887910aa144426b86270c462824786886b282a21dc42a934b10ea20b4598953517de2fcc9314b3198d231b48cf8e0090d7375c5e28bc924c5170683085c11c421a6497885b90a463cac42a934b0ada2cd2331c86b10e1170683093c30a4600dc7f086630a924c8434c8e451bb204f40d490590ada46047019431018e1e5c1ff85c08cc73f8483085b90a46172c29e804d006e024443b887900f62154288934b09ae15b431086270c4617b48c085eb0322198c5988dd9178a2f246d9919f242d41866738d010a561a649a98cff25e21a6483053538a561a64303854510ee21d442a95352262336ca0a8ccca0c3215479585231fc23334669d2e50ada334a504c03710ee215426b88790a2221d442f8057267e50c403a8a03919a0a540a18a028b831f4c748822d02f5163650483090b8216323a9c3071cc5163629f87531c2214a4753885310ae217c43c9295267e162c319858d0bed1d4e3a993530b1614a483091f11c623a9c75c9294a6a714a429f906123e2152471886971d4e1d8451b88530a2e217ca06868ca0c319c483047538122148c428821f0d4616e451b85910e161d843b9874b20820edc26590288b832824184853f0b8214a43a98e1f26a6218494a933f0b1618cc9e6458d8d2e1d842c653cd8ec228dc28b86a30d194d4e42a882d226216c45e5cdbf282a37a257ac85f15ea20a23a9c5b9182e306c3a945c1979614a433885c12642418601b8ff190ee215426b934b10f2144443a885f100a4a5499f9431023a03f477b93429e1b04f4a1845c18c0e31bc63587611fda418c351877b092e3c34a18822f1fe216ac2e285c11c021d0ca568e429fe31ccc3b08c6b18de14fc51b86010b16164410c92950e8638044308ff11c853c363cb8795105a217c57ac5ab15e92f2e2948fe10b723c345e58bc70ea53c362dc813d28623a163ca885f15eb492494a4a098612339c5908b230a7e02445048cf11d4e215c43c929d19fe148c2dc9063146e1d043a38591205928265908b2315ea4a745048cfe95eb14a457a441b8e5a106a57ac877105a16ac7428cff285e16c46668af519b53a1642a87d327863f8467d8ccd03524b942b69181279a336a60ec76120c21dca4eec2b11ecd0c264ee8309183a3a14444869f1822303401b8e19263621dc42a84d70c464d2c43e887310ea3cac4028f610a56189c7864e858d3e00dc937852926fe21dc43a82b110aa217c26b933f0c4218cc7b349dd86123074937887710fa21d4795880510aa3d844398e8513ba14a49a9803709ae188c313934b10be50229a9c529006e21dc42a84d70c424d2c2b68e2d26a644c45878dc693bb19c401b887710aa135c9a588790a2221d442f869f0a524dfc94a933f28620aec382811d119a22fc3c789dd028d502634f93bda52a))) (q (ReplayFast.packedGroup 6 0x1f4c3c0939d1d22100c0bd818104b2095c1bf8385093615c40f885b511a11f8e39985ee8c1f10ec421885c87fb1cf40d8926507fe10dc1fe8fe88b33002c0744397872e1374307839709ba16646e18fe11c5250546f685b100ae1f8c04180bf14b24d523f1c037161e3d7403a8073056204d479f4599984e308c29e80370156166471491310aea216c42c8f4f0f163aac0648ded043217143f180830e7a06dc2f285e70b5e16b4336860d0c4e188c8f747e38392062c0c483f9003631d2064d13110b23aac3e188531ce215d40cf80c70b6241cc86580eb0bc2032423b81ff0c1a198e3f188b28b33183c34a85991bd9183e01b8e15216a3a9a2ccc16f0b72148c6138c23006e4f0c04183ff033a02fc9aa85b30b6a166442d88530f162bd49448e2a8b33172c26a84d70ada15dc31185eb10e2237476788af11d6183c3868ae0880706a407543fd908208ac45183fc872f1374901853d072e100c6fb82190b8a50546e6813d1df238ec0e591810bfa165c2cc8a2f146a089c5154403872e1374201866313ba50547058bfb17fe00dc02b88c710b6214c42e8f4f0f16210442f879f00e601d409a814302760ac415a8f3f010602fc250873d0362139421b866b07f619b434d8827117a4d0a463c05717f62ffc01b84d5161e135c2b9856f010602fc31086230e7a231c3cb879510be1394795866b0d362a32463c1b10e7a12842b6805717f62ffc5fe8c01006e2ac4644837d1fda10ec7068feb0d36231c335466389ba0e5c2018e8110ba1e7c81b8ef91b6e1714429885f10b61e2c7a7803700ae01d459880bf0cc52cc610c8b3103921884393866907f20d0c1775037a8223782740c403006e135c3108b310106128405f90371df21cf40d88db70b8a3a043cb883b086e0fe4a2e4e819df2015c5ec8bd503621cf4250803709ae189c901807300ea050c09d82b520b220e421d843707160fec740505990be47ec41450378a7a378470582190b8a015c928879510be138c2c585fc9663013417d948d206e3be45ed8b311b6d40de02682fb291a323c7058b318432536a201cfe1080621743cf8695282236da34ac53d1661198e29e805709c649442c58db7043217f2201d3c3010612847f085b90a46172c01b84d509ae15b431386230bda46042f581911b6e2ffc5fd87330ae202fc02b92510f2e20ec41684370e42198a1cbc4dd2406100c1cb8e3b0d2a214c9018ef91b9a27742d88c47188614f4a6b879d206d1a5690180571df237344ee804b0b62311c621853d29ae076c34a8797242e40deaa090630ec21a8c3a4874314f7414c31d868c8d2b480c01b84d70c4613542b785731df237342d88199188a310403a807320720aec15a813b018610240c087d90f160bbc944830b06865504351879314f50e5e26e8403072e1a5481b885310b22174755879f033239c42d8853d29ae10762d8816f05f6076c1ca8e85275215b428285e50e66536423483f9090205fc20e81ef0e56180281bc037161e16c4a6b4c8980ae15b401b8ab100e60df41cd813b08761b5c41c871510be3a24271469589ba100c1cb80370d2a214c42e879f10be3224646805700ea01cc15882bb056a04d409d8f3f017e138c04194d707fe16cc9ed858f0616461279fc1db072a531c3cdc02725a51a566448c8d0d2a00dc26a8b0f09ae189c311919f29ad0e5e34a80371bc20e5c42d885310ba3d3c3cf85b100ae01d415894d705f61e6a3cec52f10511e6e414852f1bc61d8483186a30ef61ccc78a93670cd90e5e2d883970f2e535c5eb8bdb242e2bcc6f1439780ae00dc26b86230c4213542b785730ada16c45eb8bd917aa2f6c026807500e60ac415d82b502761024a6b82fb050e453c1448397206e094412e86d705e21c54403886d1d12218c45e9475119a139a34acf3f018e064c09e804d006e135c310805724a21e5c3ce807b10761e047b080e904a20df4146828b05f60ac404184a107fe0d3c33284368807480c2e58fe10d2a373479f8193027a148c01b8ea709aa135c6208c450ada15dc2b88623299202fc0418057094249443cb87950f363a4442f8fdb0806138c11a887115d3224c0a5469582de00dc9e1808309421a545ea8bd907fe02fca6b85b30b6a2ba426b880b10a61a6c57a8de29e7f21743cf94108d2b00dc09e93c30106065c250852300ae1a549284e898ae615bc7444ef9806e04f48988575035647aa742c39503b601340878113026a009c03c82b1298d2c3e26b84d50c4215b45874bcba2623b44a704b3184325292523d41519bd137667e8ceb09ba010c0208e85148d137626e885b19fa3be45988ceb29ca097c5e58cd1215e02fc66f93c3032634248448f769df3137442d8cfd1df23c367a794bd25193be626e885b0f16214c67e8ceb1df2537467a4ef990be39c441490af19be16c468493c32626020c2c583ff09c617ce00482f089bb33f46758ea70be613740208e8599a22f2e67a8fe1282a342466f8199017e107ca624b318a5e342a2f9cceb0be63a9c523c04119a23f84a0a8d0919be06640208cd119ea4994a6280828c8b1cf444f45f399d613767538cf509ae13542b68621148e337c77c8d09226216c46688b0f29ad0ece18483b31ac614bc184800d1aaa0ecc6b1869b29ce35344b98caf1a8a00dc26e885b10ba3d3c3c5879f282234ac027805700ea) (q (ReplayFast.packedGroup 6 0x40fa3b3cf1504910e4e062800d1aaa1eec65792031a9a0e4c7f687bb195e14fc01b8b7516e2088c0558091041e1a1472f801b003e3e1c2928d61179234ac0648d390b8a4acc300908328fd1a165ba8b71065e0cc43428d610ece4f9c69c476796ea2dc40b48223015616c40648d2b019e0f4c147839107ee12e404180bf26d11a16198820f0a7e3fcc2dc85930c020a3c342868b0cb50e4e062800d1aaa1eec65792031a9a3fb429f80c516ea2dc4006820f216a34e42e285fd0c02237c9fd85910ece0a3c36b862f145e397c00e806905160e4c1e950b5801a083c7f6853f018a1eec657803716ea2dc411180ab0122412472f801b003e3e1c2928d61019234ac5e4c15d13ba2f24832c58507360442830c1d101053e1e0348067003a083c7f6853f1fe616e42c8860111be1d9c1e9828f0dae18bc7c35049801a083c82486412221412600680c516ea0cbc5b8833102d2088c0558f271ac2032469580cf07a60a3c1c883f7050e12e41804f278662083c29f8ff30b72164c300828f145f1a143458654818b13b40624909808a3c9a062c00d018a28bc4844a0b8aea282a517cedf145d40f62b6934aa06f214c7535007839e0282517d00f200e28bc81b903d0d3214ac01b853d041e48dca2d805100d20c1c19a8491090617fc300824d0b5604d42cd880b0c4220b43cb88cf00ee1a04158916ca07b380c2d8820f246e516c0348529066a20b42488861166a17fa81bcfab201e392c700853d041e48dca2d852b00d20cd424884830c02092c2d5819103aa4d547214e91801e004c10181bd283d28be76f9007145d31be0e78e90945f083c7f8820d110a403c7d5923700ce31bc7e48bf10a5216c44168861145e50b2637cc6f18d63f22803c69f041e48dca2d8051060e401c2a480bf03aa4c0a803c69f006e21e42888073026a091c12681d5092e047a748c0bb0036042c1f58244957b0e440874909801a03147488abd200e340434c9037005e01344848cf0a06f403c7d58cdb19fe54d44299131199a05740e7820f048d401e0068b0f01892af629f820d110a2c3c5918b2102d2449455e8cff200e003c02580bb199a07bc101907319b5401e1068885161e403c66d85b116422c8c0b4820f048e06440ea852926aa33ea74ac2fb26e13a4674885290a7a083c91b945b00a201a419a84910bfe18042c585ab2416138a748ce91161e14a474a8edf801e48da74ac69f1d2a2214106853f041e4824a2d83070d3e434c58e8b1f1f913a56442820d0a7e3a54107945b060e54cc3108edf1fe31c2c38385fe9dbf403c442820d1dbe05740b48b13291a2c342d882fb033e4d545924edfa46e007429f9209041e0834126824703aa3b7c145828f0d8e1b3c3a790629dbf2214106853f06ea0fac8924e9596662cdc8928169041e48dca2d82db049a007418383eb200e54ca748cb0f11123eac0268885041a14fc58e8b1f224a05a455e4e81871e0fda55ecfab157a075c026824f09720bf2644c1cf049d31d69e5913097f714fc8804bcd82d248248094b0f808a1eee27d8f26818b003406284f30f752a36407815301151eee8138338818b03140068a8d0f76355c2948b6116ca2c3c34b86991ab22cc61078761222217fc3bd863d1d752c3e5878d590a9221dc43a88552a6a44c469a85651a4d2c3e338803715eb3fc42a447bb8a521eec34c90651ab12a36062800d204e32aa44ac8950f9e501a52cc1d30219031629480c49493130424c40c594920312466c8cd1dbe501a524c69f146b28ac2a448c780ae231a517c6332221231e01b88c700e928ae43a887710aa4d2c2b6887912e7144442f90a4919344ac94a47bb8a9221d442f87ba918f4a542729431023a2f323ddcb351fe519e642a885f2696271494a440387fe2922062c0c5080622246544403818a1a7c0068403196219e4651869f0aca329429486958b62489c2a44679a262215c43c92da8807100c006459984064a9a26ec38d0601100e12f853d041e3fcc2c585290d3e519443b887d10ea217c2718051209203021fed42722610ece9fc83a10de617ba1cbc74b0ef90c262d8935484c3514c2d340c5a04e003202ac06102ce446a006c00d12e60c241d984dd072e38741fe8e2f1d4e18a442d8f4f0806391c74a8ea710b21f0c42d878b1d3e214c3148c6118ca00dc2cc82531c9a440c45182f11d460acc15c84750e6a1ce47a58835103a1eec1c480c5027601540d582608b3316c4753885b0f16214c31480372206202c45188290e6619e48318e48893700dc09e83830352166475144039c5e3a9c42d878b0a7a100c6ff821903962a6c00d95190181100e7178ea710b21f0c01b8403083e10749298dd4883b065c09e83832079100e75388590f86020c2018fe11ba9100e01b813d0326031c8d980ea87fb0e5c70e84dd0806391c29e8ef91baa50546ff8199083a020c39e85b107fa1e5c41d92171c921d84351877b07fe125c21b43fd8a7a3be46ea94151bfe066420e80830332318463280370156499402b852f00e601d40a1813b07fa126c11488c905260c8a20ec037161e214c42c885d1ce23aac3cf841c893f226424f87b888074f0c041839709ba1a542018dfe9147135c438cebf0cd9210e1288f9a904f13f42da925d09c9100e1ff8fe11baa031c70e81a9027a148c6308c65006e015c928879700f6) (ReplayFast.packedGroup 6 0x3e64a448b2f236e469414744dd80ce014400e800f0c4202643d285110f42217c04a88850a7e2a04145837509ba49440398c2901ca468c82883312365468e02880990f4a14447cc82b524a2308c04a830108b211148e1899489bb0074007828b06ea2a040338051012a221429f91a320a213748dbcb2f236d47ae96e8571227a15b447886230c4e188401e80990f4a14443d0885f0f521e2c442853f01763adc183848f28720bb4177800904ae470c5978b2b23460b6ca4151c3a4a23e640398c27057604e420491bf843237b28d1cd090d463d9c51786330ee613943a580be893b409c24e8909001a00f404c87a909f64704a6e8e14a2db069c8e1502f81223b9431f8e5904b6468a772c4cf04ba00b23c4c4fb1f911b461ba8110893b003401e80990f5201b4484849d205e1b4429e9051060e537477246d1801a242424e8789205e00f404c87a91e9e0b740b084fb012a14f482886d10c4218b47418e591bc6069c32d86971ea11b4616e804902ae058427d80610122196438482ab1cb21b4436984cf04ba473401682890516122406d830108b21c9a817c06123411e2627d803d01321e9442b806100da446c3c4853d20a20c1c8f58ee59dca38f23c4c0611cbe0cc4183911b007a02643d4878b22da40bc91f8ee3019e1e248df523fa20637328b6c4fb0c523f248df90d18b264b7a817c03d01321ea4092878910a238ea24ec00d007a02643d38fdb121207bc91f813502c2494c11a849d092e1284484808302c2003401e80990f523d3c3d080610122086410f902f17aa2f646f18db70a5e3a0c3ce92c1219a189c31190d0a05f13ec01e80990f4a41e4036916d12ba18a4817495d8c42012416e952512b945b601e80990f4a215c3d48f4f09b63a0c092856d22da394a4aec2dd009204d427d86210cb2470c38491cd04b60a2c144802d06fa11644ae84d101e5494e0d38195043236da24ec13503de127411a502f807a02643d4902f1c7948fe006890900c2446c27d803d01321e9442b821d043e47cc8df91eb9f0a48428dfcc43188e203a772c03d01321ea44398f611e9e1a6c29785271dc946ce180838d07a5466672c9198a2db1d2c2fc859ea26f16fc0c7512b88b20c12888c593259124262768908a20b18a43364fab9f560262868c5b50b66505a807c16127893f2631092f89f5753b43d44c398b5251cc32e4b5b8d2e2cc24b9c52b28ed24ae01e809925ba1e843d2856d12e524264848c39001a24ac5ad86991a021a6401e8f958a522d9c04c4b5b98de0032495cf930ce200f404c892b19e214a45b3492b807a02643d092dd0ce214a44958b6710522c8c59085ab0b9a3fb48318a3716b633fa7c7c42506993a560ec85ee9d230fac1e94c39a04e00344848c3909f63e4c01e809911e229ac310887725b61a5c34c8e331bb70b7432e4c398a5230e47c9803d013223c496e892b1fca18844a385cd113e38c46f9821910a131be01e80c498733e4c27d8c6f1872384416e92f90c4223c261cc69709f63e4c01e8195012e3d648b38a6b0ada188443b929d113e30e461b8e3110a25344a8085a898df14a496d923f10ed2426006803d0d3e031244fc4fb05ba4be2342d2d91f450836310865c8193162c731863309c103166ed92da801b003444f80c909d6031448494d5001a0324275889f121220ac062820d0d09233e2d89104841b083400680c909d6227c48480c51f9613bc4674bfb809a3a52467cd0b1a121a6ca4f830f19ea013474a8f8f01051a162778cde841b003444f80c5019213ac4848885041a14fc34280bb00ce13bc5978b2b1f91227e06480c5001a409ca60482b9d22403a1c9c5b911bd0326062800d07261a14064882b001e013474880bb1bee37fc29f8ea70c52383442d8f4f1d0520ae0648685001a0e4c062900f1f5637fc705882b1c1a1a6ca738df71d2a020c85a8fc51b6d20ae064800d0726403c062868517fa30045fd40c9801a3b7c0068393018a3eac064882b18de16c444f8e2f1c923a9c3ce8852913f550434d830f0a5e485c44f88cf0e661cf434180830ea23e52637ce3b1ca654f4723482b819200341c98685018a3a54041882b0b6206940418c6f1c92432e297935498df020c05f935490573a540418fab1ca6391c29783ff25122c3c403878b1a12218c41594750b56162c71a40c9801a0e4c7d58685018a088c055853f227202ec00d8c6f21960324868815d039e0284122810b089a0bf2064c0410191432e6848e3b2406391a637c00d07261a1429f80bb00ce22141068fab018a3a54041912b0b62069439e9355222202fc8658c671baa05a463783d2a257323c6458fc8a22344c40db8f77279543466688dd524063732865c37b06ea2f5c830c15d2093073c0854c758b6231d2342c20f00190e4e00680c51aaa0e4c1079061060e00bc0098223015614f48138caf240635340278d2b0d0a358c34d90d11ac2432c0648d388d0b031400683931aaa409c65792031a9a14f41079061005e004c34290491a7217149599087031d418600787bb8a7a083c0604393818a355400687bb195e0e4c6b1869b006e088c055853d041e48dca2d801b060e14bc8688d61219634e406485b11a5620a40ae88c1048e40fc83051018562545a868c52f1fe616e42c5860128ea1d449c38864a19715949598d2b010642d634d91311d7e)))) (q (q (ReplayFast.packedGroup 6 0x1a4ea6a941119f9166648480b9056a387416d90ea893b19648b6902e85b7242405c800d223604d40d3803d01321e9c7ed87a520f239243d0879d1ce21ea47a781ef046a0b6c10c8dfe88b744343be42db83de446c09a825f001a069c484803d012211c406385b502f603a4075821f0dda0f5c2108083070e25743c8866d120a1cfa15ac909017238746338c63001a00f404c87a90f4a1e2c28882b525220c1c88182ed1c5e002412882db29aa33f4727833192fe375216dd4bb22350ad6006803d01321e9428889090172387404a801d00a20184a6a8cfd11e23e4c7cc8e4f0c4238bc1588b471ba908a60e094a2817f110c45340b9866202e4111800d007a02643d285110f42242411484ef244a015c3b392dd00e60aec09a82b501ba0b6c29780bf1c790b6e42f869325290ad6006833109de23c43118627007a02643d285110ece0ad415d92dd244a02e411187a1121208a422d82db1c79116e04c87a110be1ea43c588731ec23d3c34d852f27790b6e00684ef25ba15b401e805700e61d9c42f8e71121202546f1913d0b8215c406f813901ca394c1288c91192a188415882db002616647068409104e0602198c22912121274006803d01323c343d440b9801a00f404c87a510ae14443d0885f0f523d3c114849d121202e494694e91f6a23c496e8f930c4e188c6208c451c7a015ca3a852f0f3a4b04727855b20b21c648ce40b9801a242424e82290662025401e80990f4a14443d4878b09de015c3b388f125ba0ac4310856d08b6013ca848ab104a2007413a839507223ffc05c89bd068252544e1445b89de23c43118627007a02643d2851100ae01cc96e88570f42217c3d4878b10e63d847a79439134e4cfc94a88290e0604748fd845b1c9e463a4d3c52f267604f4715445b9c561a6c9d7433184be00f404c94b30f5108a61988229121240549128c43188e116a345c15d03a617bc124936f021d0cc63458229066205741118671017d25fe027809511e244047cc40bf801a00f404c87a50a221e8442f804f01ba025427780570ece23c496e807305620aec310856d262e54241ca8251017e1dfc27281191f511a2e34582288f2705742c18a588d171274484868a866308a4006849d121200f404c87a10f4a217c288833100a21a2c27782e511e24b7403982b10c4215b48d1468b96562cbc22dc6a316610cc6006803d01321e9428887a90f163d847a78229093a242419882b108b61eec18383490696125c34b82ed00123dec3bd8f990e661a2c275866d0c42194a3b3c4ef05c9116e158803d01321ea47b08b2f16561eec1838b5b06950cc622d84ef001a00f404c845b0f42217c114890911e24b74310856d0f260cc4197876717b62f5c0b4912c8ecf1e4c00692dd11e2188c3138621007a116c1148909227a15c4183856d01321e9428887a110be1ea43c5809500ae0b9403985c105760ad409a813906e2083c3b38c8d134e0bbc1fc8727037e020c20088c987f623423b3c97f050e1d9c05f88c88ecf07643b38e94936b3fc4793497f92fe0c024d3ce0b191a10249ed497f83b23a5422a82488f271eec11445c1969201ca22dc00d007a02643d28857045212744848b2f1656334422d84eb0f760cc419781690b823f2426d45c189d63e1222dc00d007a02643d4878b093a242404a88f125ba44f4310856d1a121eec18382ef05da094416d80130b32337c1ff92f701050b6e144828b0602116c74a4229801a1274484888505b6170406e822905ce0f541f6803d01321ea404a94e505fe273c4df86e10e2223b4779913f26c908a62e0800d12120b6c3c9901509de3e4c70a806700a2003c00d800d007a02643d288570a22221404a92dd1f263e6403990390ada310c6238135022244ac4bf80b70662269c1e9822907d6270a4bfc9bd0686411a3c9c00d1212127416d803d01321e9428887a90f16025429f8eb729ca0bfc18389b5056e0aec70a8c41188a13bc02b82ef11e201cc31086270276273c517879308f2274a2e0c2db001a00f4484849d01321e9442b87a90f160254442853f234a3adc2e094e505fe0c1c173923f07ea0fb44bf89bf027a039c9088e14a34b0b6c006803d121202643d2851100a2405427790ab807a3e4c0398e15027a373280ac00d007a242424e809929ca1ea22e0c00d007a02643d285110f521e2c04a853f1d6e539417f8307136a48fc15b8e15027a42da2c6c04f2029137631090aa85b71374484849d0b1a13bc16d88850a7e2cbc59585c120a202ec1988067051d1706595821d236d163626e8909093a003427784eb007a02643d288570f523d3c4428b2f1656163403385c109b615b48d98331234a0f4a8d9c56d1656221429f9051236e469633687330b520fcc7bd45c189d63f222c6c03d01321ea47a7853f1d6e1a8c97c865b0c421a2c33687330ee51376484849d001a00f404c87a50a221ea43c580950a7e23c431084dd0b820ac48d2858d1f31469616d853f165e2cac8d28067237a0a3a8d2cb2b165e221429f80bb1d6e123c06783d28b83013c2e0804f0a7e3adca8483072a4d13760068909093a4b742b688f10c4200f404c87a50a221e8442f84dd19a2015c17280730562468e09a912d80ae44b47b344dd801a242424e88f10c46189c96e803d227a15c48f580990f4a1444442853f00a2019c26e82b105b6) (q (ReplayFast.packedGroup 6 0x45a208bc03d060e31bc08b915b1981045e18381171cea3e9208bc30708b60cfc01e8d8b174e1e447c982d700ae393c6b888f125ba0264310856d0f521e843d28ff30f16217c2888ab107221ac432a863305560fec195811698df0c1c01e87851f523e4c183803d19760b5c2948c6f0d32331447880990c421ea43d0878b10be3e0c8a28f668f0b0cfc01e87bb1f291c4e093816c88b7116c38984eb27fe13b48db4713811a116c3c286a7217601441968885214600f426490e505620b5c1708f550e26425458e4f5598c23d523c2c45b0f0a116c8f584c31f26314a946c6b106cd47ae22d91eb28b548fe3188652a46f06e40d08e0aa3d747ac22d878589920b5c01e9237041e003c12584c303221e14a9251eb968e0c1c246845b12e6310c26149738d3225ca8e4c2d70d620da27e6c1bb1f99470e3998462a37b0bd4a2c51b7811a25b4261d45b0652083c7f8923700d214f4261512587ce4ca2261c169224a130c3e551b38c52228a605cc0918160f4a8d2c62921e52d263c58e9f0c522d228d1c2f506c1467e42c87c301e546767a78fb4a33318c432c516d803a005404251638dee4722897c621229d44b609a80f2a19f014c867512b8e0e398a886cd7f033635c23cdc3950f35440601380150225183e1c1860e9f9b03447e6479b8f361f52875ccd1227a34225b3c03d16cd42760099462a12b18a4753885b1d3e1e2c5a4d10316923932823c593041617fa817c1b301392d9e2988b66a02b3e947dc916897932f247d24ff385ea511a786c8771e563ed2630c7070ef530e62968132979314cc02987a10f4a39cc28880af016230e403947919f26365222dc08d18c22f2478686b10f2213ac2ab8cf50c52132401e80990f523d3c22d47918d623fcc2ab87909fff080472b4ff39f2613d467a4f0d89da3c327dac6990cd53e1634c86689e1b31845e4803d1f2643f43dd8cf898c302347868bc918c21ac427585571f0a13b45978b2b1f6a00f46858fc18a660c747c34fb58d6213ac264930905ae3fb47bd877b0cb61d043b1863d0dae05a42bd85a898c302347868bc918c23f047da4fc98e661df27e0c4eb05ae1ac4264836906ce0bd41838fc10aae00f4684808316b61cf40dc8cdf013a1ea43d28f4f0f1641e433682ed0aca081c268800b104233427e0c4c905ae1ac41b38307007a3ea27dacf0d09d60b5c5e486b1007a330c66284c906d20bd465f8ed30d32155c6604c619e1a0b5c264803d01321ea47a784eb18c13ea62968f879f8202627c2c4ed19813c9e94985489e1b3c3435882d7007a02643d0885f11e21884791c6550c6617d23bcc8a721061de2786c6b121022f24786808d19813c365e4803d21fa02343dd8cc49da706e49b14bc989de2f2274ac61b0dde1972648c5d31051319631786f3050d31867bd916325f1186e32e865b0c3618c25e4c03d013223c496e862117921e94288803d00a601cc03a856d0d620ac409a80530f42217c2d186550b16425261cc11b08f60c7c47f4bc9a1fa3e4c01e809914d621dc5a38bc905ae23c4310803d01321e8442f8b470d621954319942d07f74e146d5411781062e845d18ba507a60bb417781170012095c1fd88fe97933654a078d9896b70ffc0d093db225d2d2615893d2968f1ac484045558a16140c2aa4b318b0a16a2588c5811e45296638087030cf928be357865c936b0e54a5349a7895e25fe3b2877a92bb1abc61c46fb8736161437d4909838e52da443c6991015209e01e84d72692188458847bb8d3214ac0994785813a18843c247919f2633d2349c6291c2903be005825101dd16662e2947e893b077c2f74331838e0e0215ac1df25e902e62d8919e801b0ad448480b9001a0cc47178f93204e5352198c00d007a02643d288570a22242405c87a1056a319c631809501220154a6a8cfd093a3924198853f1fda006c007801f1f0e14947238bc9227a375224ec85f18c23194297947520b2162c7f98e468663003448480b9056a0154a6a88f10c4233f402b803d01321e9428887a90f16318c724820f0f760c1c4da8e4705da44f4128833085b713ec73b42b5921202e415a8e490a5e3874006803d01321e843d2879d10ae209c16d8dd512fe375401e80990f4a215c28887a10f3a217c2978c6118ca097c3c894d519fa23c49c2947525ba0b9402b91fb0c4e18dc9928073110e050c3fe82bc85b7003448480b91c3a0ad4724852f007a02643d0879d104e166418387a90f160b6c8818e2e85b7242405c800d1c3a00f404c87a50a221a4c27d82b51c9214bc3d0879d104e166483c87a91e9e012488d82dd05b604d424e86210c5a46643344827807a02643d288570a221e8442f8c6718c63184632801b00d20184a6a8cfd0d2623c47c992dd23f6375431386231c5e15b4723919f0b1a209a2ccc00d007a02643d28857121202e415a8e490b3237544ae897f9c5e3e4c90884eb29aa15b48fe495d9baa00f404c87a510ae14443d0879d10be14bc6338c6318c231943c894d519fa23c49c292dd05ca015c8fd86210c4e188c319856d05622ac4723919f1da60e44413c70f1bfd1e460b0911a8b33242405c800d056a392401e80990f421e742d587a71fb61e9442b85110f523d3c70e81a70d2613ec2cc8e2f0c524844092866d0cd215b472387330d2e1df42d485eb092e04d4280909d0469) (ReplayFast.packedGroup 6 0x127e5b383ff0b6a07c424f8434a37f0f4c4ae8367236f121c348516b89f64e428a2ce6f05dd43ae18183629ddb3bb4041495d864e2572368c37b0da1439627d91fc91e3017c47890958c424252855c2f518dd425617186b123ad41660e290be9f8312b47994fb3807a3f027cac4bf09313d5673c830707353ca61ba837905093a4629e8219017531be25f91c897b33eec5eac1ef241928be384865a92e713dc98e4397897e0e5a4aec32b07a52426488924491ff019c242813e880f135c26a86210ada101a413c6b30a723ca22fece790cea17d2203c04f05ea0e540ef8b56852307cc5b3421d89ea28ba02fd33900bd05fe72b8362827f514409f417d9f7646d48b58908827f045c145413780be00f404c87a50a2213d496e856d11e218844ae411786ea3a42067c09914d621dc3d08e730a5a4054859822b2619032625f846880bf045c29e80cf20a2032402f811708b633ac7c98cf505ae2ca45968b2b165e00f40f7821d043e086466f8195013a1ea43d087a50f1639c483c885709ae135431086270c462d9c04182f5237a3fcc14383d319a24c041be8291018e15c42da817b01d222642028137027e1ee2067c11700be032422d8ceb1f2633d4067832d1a160c1c16b853d007a23c404c86210f521e843c5885f05da0bbc00483f902fa43ac2dc85fd0b164cba0becff328ae020c5ad8cde819f0c941838b2b165e00f410c91b919be06545ad809d01061e948de885722a1032608b805f0192033c0be853d20a200f408b80c90132033c02f817d0f521e2c183832d080e020c0bf8b5b05da0bbc706800907f2515c7278de282ff0324183803d01321e9442b85110f521e2c3d088f10c4e4b74a1b82ed0012393c0bf8072880f0cb418382d7007a02643d2885720f214443d4878b0f4223c4313862125ba0bd47f9828705da0df4004837118de01cc6f1817f827605fa0bec1ef05ae00f404c87a510ae41e428887a11ce21ea43c588f10c420864203832d0d4e3e0ca28817d010606b402b8e4f16ce36dc5fe88272371101e01e88f10c424b7404c87a11ce21e942889079043207bc42b87a90f16188c3138407010606b402b8e4f00e6301c09d817f1eaa3832203c21905ae0bd47f9828724a60df4a388bd517b236dc4b98de282ff217c9c2870302fd05f617a8ff3237a0a1c929837506fa46e4a388bda819f00f404c87a50a22033c15882e4819f045c02f80c9080e3e4c6238c451882310c01e80990f4a215c28887a125ba15b4478862708b602540be80571c9e42ac0398135027605fc29e80cf1c7a0304353801b001e01a4088838f0606513a1c7c399071e3e520bfc85f0a5e51d482c918e82fb032402f8117067e07bc7c98c45188200f404c87a50a221e8473887a90f1623c4311862725ba08646fb819500ae1d9c7278073017204ec0bf817d080a002c7d988fe92e7015c3ce8e4f0171101e7c98c45188200f404c87a50a221ea43c588f10c46189c96e845b067e0c1c17782ed07f2002412b90ab1f3201cc0a1813b057a23fc3fb8405080e23746fb856f236a38ea3c2c85f0f410e6e35887908193017c22d839b05ae03221cdc45b00be045c3c28973065a14fc3538f8311e2188484a8e5f001e0074033828b0736370c89e88511c510e6e6128c2907220e6a7cacf9507a5425622d9095065a3e0c6128c29237a46e284ac08303de116c01e80990f521e843c58e711eaa46fa4b9c05f08b625cc7154fa985ea1f526d1c6b10ca92c7e027853d1d6e0074034828b072246e24b9c057007a4b7404c856d0f421e9442f851128ea4cd4039478580be116c064cf931c29017e08b803d0f0a03247c9809914d621dc02f853f12e60b5c16782e1163e2c7494e876123723efc67b4973822e1e14064805f0a7e0cb4828805f1f2623c4310803d013229ac43b89731b46549400790ba9b470cb47c186a728a21a9c59ec21d16731d847d449738d4e514458e929d1b4633da02fc03d013229ac43b87a110be23c431186270c424b743dd8f930a5233e459e8b3923e20b5c358853d1a1a20a42dc86550aba18cc27084e50b16017c2fe80fd0432223467185b51131032608b89730d4e0cb4294803d01321e8442f88290b561d840648a3692e71e1422d897319dd3ece14982ec904f0e440b188269f533b043bd439b87a60e6c7cac76913ba54527c1c06929693d560d08b669e471ac432e4c6f834e51c25b3c3ff15cf0bc4005817a8f2312fc1b04117807a2b9c08b8cc1165a2ca447892dd0132189c31187a90f423d3c739885f0a6239e490685f5261e20a42ad814b1122223445e889927ee1c64335411795ce045c19f803d0f22014c80a8fa511e24b743138c6f1c9e04ec5b387a110be39cc299933f252a20a446a8675231e174c7d94c6f9f4a3e4c22d833f007a308c6138bc997922d9a584cff310aa45423c8c45b007a362c3c882d711e24b7404c86210c4e15b43d487a10f4a210442f851100ae393c0398d7102763fcc558808306fa06b435883670caa125c319843b09ce1cf48c74ae7807a1e147c98ae70a5a1eec4788099187218843d08fe50d2e217c4a385ab16120b5c7914b0999f214ec9ad4ae78f0a3e4c08b803d19762c2458282d70f76331435383670a761d8434883fb9cc6145c31e8ec10b2628da112c52d10ee21d443c8a6b1ce6144457390b3044a))) (q (q (ReplayFast.packedGroup 6 0x19f634c852f0d621954319942d10c2219479588730cd619f439987510ee53236276940f10ee21d443c885510be14449a59475240e50c2622c5c5043238d2620c4eb1e452d2673e8b491882373470a8cf514d23532620ce7d09da017c6548d251a7e2b8602b8ae0969339f45788217165e30a45ed8a6916e92cb635883969653015c276887710ea21e442a885f0a22135ca16925b00e92bc62768a0880bf39f4276805e8f7700c43dd4aef8d621df2570c69924a243a49ac4a6989de3e5a03bc043027a031c129877f0f2a1ef4429807701d2099c26b48c9818e0ffc91d8807101241e43eb8feb27364e1a446c5630f0f1e1c446858e8f73020c6b08d4501ba14bc534879510a61ee42d883ff128e203491d47b996e62dbc277804309aa15bc26b86250c56094c02b852f00e601d40a1813b05661ee44038869247616bc46447b989de13542b780570a5e218c3c191fb0f0e42e418d87b894d335842978eb11052433491d85ab1a720fe410c948507011c86646805709de010c297825325ba02643d487a10f4a1e2c42f88290efe144442b948124764cfca3a855d024201cc26b831b062e1c8431a81430c562342523c85f0a2249b4a3a4619a87e4e1a2bcc21928ad085e10b8579267214bc73e8e1519ea13bc4788d4d00963f841948e3b010650549328df68af314bc2bc94090a724ffc4138e7d279a23c430c8cb091070344a8646938cda09b4214923a8c333a9c42d8629008639f440588a30d2e1cf465684bf169115e63148043042e14bc73e82f30af2012c7f08329010618642778ea71146216c429873d1e9e1e2c42f8aef290118662978d090e7a19b446090cd148d15e62978e7d281218a402180dd165a32bc59480990f521e843d28f4f0f3a215c33685ab24221ccc2e98d090af23e4404145798c52010c0d6809d0f521e843d28fe51e9e1e7442b866d24221cdc39d855d0af2220c46e863504aa186210bc21726720bce73e8ceb09de1a4a10bd3391cfa3d7467a8dcd09de04f401b82171c7614f40d58575179644c46fb885b10b21714a2e82190f161f0c1fc905101d60c1c00582f2842f39f467a84ef11e2353401b8dcd1882311429785cb2556020c29e8a69042e37dc1ff94ad0b6a16cc57084d710b6214c7a7885f27b62bbe8b7933e95c3189c3118665113222ac476860911b62bc47678ae0842f148c04891f90b7e072c10b4a69806e13bc4788d4d027a14bc40586270c4606a42e58c41188a1ac45348df7295a16d42d98899115623b430488db15dd29a60e5918114d216745164f5d9cfa3d749048cd109de4eea904c52f241250262778ea710a6217c99f8ea710b63d3c314916f0919482631480431cfa2caca048d0921ba43cc42d86970a7a48245a484c511a63b02a04c2530c52010c9558083070609b43f68e9f1d62216c178921107fe15b48c08cde9ebb39f4a08940909de015c7538f5d24a150466958cd1281b13bc02f54098c5232bc0d3805f1eae3d4427587a90f4a1a5c7a788570cda4844399856d0efa167c2d484c5025205b29ffc521264d4ff617c81c928654c9e27a9326a7a7444c23853cd89d64cda9e4c4f528554f160e4886e841b1ac410653bd87ce0af28e1c73d0bcd1a4e73e8ceb1c2a1a4c8e1449b9d4e21643e1862909354eee73e8dcd19a218a48e1cea710b6214c2468f4f10be45bc9c24667850a0a1c128862105e6199c1fc91c295ab0e0c1ff8ad4a70f00fc0d4838301d148061c1826c86530be4a8f42a581220ca41524e7da70e39f23f9c7510bf505ee3f9817a9cfb39f4030905f85c63b8273ed05f1cfa01245ae8b5924014ebe17c8362a72314f4904505fa0be4e1e1719522a4030b8c27d946d0115417e98182e304be39f490084eb011614f482f84ed064a0ca48cc93869413010c5044b4d969a2d2c1e9538f80923ca29c3cb7123994dce27d865aa6e3215c26d536985c647ca9b2c19b1c0d3bf638585a29b733bf40d081b91b712426484929ca1d7031ca264e7d9cfa23c23a2c745277539f627582e3011639f49fe90eb064a0ca48cc91cd0d8e1b4c72c86310d62195a8ccc7090d7e1b2c8cc50eba1d612fc171928ca1d713ac73e93650d620b8c04a90eaa6cb13ac17193fd064a4d8e3589353945e3fba5abc395009e2d5a9a4c05324a14cd60b7937303d2030c00390389d7b420c453832b1d794cce3e1912d85aa2a0414390c506fa44b28b1d163050941ce29990ce85a70b4c16383d2840b08142068228a05707cc815934e96af135c26a86210ada2d5a410d13110b21f0c2ba9073018e07bc410532990c6201a98bc529250d4c4e15282a907a54bd61dd92f4a61b47f426b53098c42546a981c6b320cd4b9e1ff92e6a60315b484252f587720cf2777c3e500a6235405782931ddd4bc6264877c91f723ec0c452e789fa206a96dc03d01321e9442b84d70f42217c73992dd045e30e27eace7310be08ba067cfa5007a033c9994eef823611ec77747c98f92051a08cc1191fa94b2696b91bea56706ec08552a783e64d3a949c161136945ce27d9172845f17f45744227872a1f54013816102150896296803d044a4c84113822f219d4a469c780ae97b339cc5ec47a3808e021c3d1808aa4a73ca47608368a3fb18848eb47538c661d4a574c5f5261e483473c829b04f62ba445f4e8b9d1647ae51780651fdd) (ReplayFast.packedGroup 6 0x21dc43a8f2b0fa6201441d93db1f0a0bc418b831b0c42189c31182511f36127a27fc699035a026c4889358880f01dc02f8e7d195e472401e88f109d6160c203808303be04da203c58305ae39f45978671012206b404e87a90f423d3c3ce85ab0d623c8c7f785a90c4201a412d866d0e6617aca9585ee87fb1a648494137809e0bd416b8395026d0d5686a865a854b077c1ca82f5009e160c16b81378226009c3ea407780be01dc09b821780960ca209bc07700be085c15284ef1cfa0d5409b84ef0a5e1f745048d4e86ab14bc1aa8853105216aca7a4355a69615b415a42a5806e13bca0782d7161221da10bc05f00ee085c2778e7d026e0ff210bce7d042e0bd401b84ef00ae037429782a505ae1f547f982510c42135c429885f10521dfca3a85ad0b6204843c342a5826e358210bc03709de101c42e879f006e13bc02b8073026a23e203bc03709de015c02f80dd0a5e01dc10b84ff054a0d548f8887710ea21e442a882d10be1444a16947528621c0c09d91fb111a30ea27fcfe109de0374297911d03860a9427f91f110ee21f443a88790d32532c42a882d10e6217c2888a5917ee47ea27fc037190231f4703940f10ee02e642a80b910590a96277852f177e1c6210bc07700be020c152805f1fc213fc04187210a5e085c9328c008e43505402f44ff991e085a152c03709de14bc88e88b505ee070c28184ff0e7a49944518bfd18024e4431082d7054913fe17b8fe1191e322c71a407780be01dc27f888709de015c29780830f72521c9a68c070f421e9442f88290a22215c99f870323f61c8471d47b98f72353227fc05f09fe221e06e88869157498ca07488789de14bc1aa87dda3e221dc7958855105a4d2c2e98fb489ff13bc73e81370106017c027807709de14bc6b087dd1a7216c486684ff0f2a214c3eb93348fbb14f410c855d8b8a421ca2b407780be157403b471981ba0d52387c2d71e51157606e85cb06a90a9629e804f29160a24540914f04b60a948dd40b9a69602e426b40778b9600dc277805700be0374041807707fa06b47ac907b22ce1e843d286e9148d0ff65ba82168173189c31180b886ab00dc277852f0d32221ca0786270c4621dc43e88751e56201442a921710e6217c7da943726962964a3a87190aba3dc203bc4ef11e200dc02f8b7516e2020c16b80771a7214f49c88355060e3adc8288069163e087c1e9862110161a5c920435587fe13bc01b852f05de4f6c403885310c6135c99f817d8c423d7203bcb7116ea013c0688fbb038e084c2c1817d022614041c888d30e1d017e1fe8b4900ee39f402f8af119c9017e03b83fd1692017c2788a091b7a13c405583550fba385c898885310be4b1ca9a94750b56379c2c5853d22de21ba3eec5232556029c3ee8e1286ab13c417c8e1306aa385c898873d233a216a1aac2f91c26304c60786990156148c3ee80a30026003c8ff8de7033a0ffc29e88651d6e0ee41aa945e8fbb172c01984f1110e189c3118c0d18221a6429781910396379c9aa85b30b6a22643ee88ab15c221d4305854495c30ffc7388eb110be4f6c5b394750636048c0ff488d84a6485c3c085b111190ff65708b4900ee39f41fe4bbf8d32181c39e8f0d0a890ff627683fd24b613b434c852f0bee282443b887510f2373c5df8bc324c10ff627686990a5e2d7c1fe8a0919ed2d7e02b85f721d24942570c07709da2d2403b8e7d15c22d7c92dca09199548ee4ca85ab1d9e17c2904c4c50ef942c6a0788771e56485c8588fb496bf017c03b8523281e21dc795885525ca15b45af8fb495c3017c03b8b4915c2148c34c940f10ee21d4795885f285a18cc90480a3005e3e149bf92138c420ac46d15209a81e21d442f942d0c6a14bc34c887d10e6296443b81cb10aa00dc753934b09ae36c45df86271dcb02e44164ae195c201da637c73d1f692d2603b84ed00be0bdc45a8523223a14bc5a48c6f03cd0ff630383fc969322d42828501223a3a4410c945d22de014482883f90b160c1c177932909c51f4616b87d080ef01dc5a482f280ef2d2403b8bdb042d01de5a4807709de472203bcb4900be4724772821700ee020c62382f91d5101de0c891c900ae3b9410b8083188e072403b8c00a39339f459782169dcb085c24d8c46969347245a4862f0c42017c17b804d1cfa334427780371dc9472602f91c905ee013416b8f291cfa13bc5978e34a3932d24317862100be0bdc02680411dc938d69c882d71c693b9626b885b0f163b928b7c1c904324624a2e4ee585ae1ac463791c906c63c24183952705092d2602f82f7009a0b5c45a85010ce21f460488a81229e3b9475b8e591b45017e02f8e7d22de32bc695803300ae351409e84ef0fa2188498347d1969245bc02f8e7d195e13bc3e88d4487670fbc1d947d185ae39f46578d2b027a00cc02b8da30c661f449c25207843218028b7c05f169219c473e82d722de2cbc6758cd1191a188447884eb007a1ac47f783cd077605b42d48f570ada4dc43d24c8d991a23c28b7ce7d28193fae2c585a69f2f16442c44c8d89d60b5c7914571806201cc7dc8d0280bf017c5a48e7d191a15c46514e358d6247241b18325864a3b022b8c0411cfa2c0457e82d709da503c43b887d10ea215443984d509ae15dc2b886210c4638d47aec6331b4538d642f86990a5e540a432c53d2425)) (q (ReplayFast.packedGroup 6 0x219c42a879f09ae3a9c3108ab116b115e602b85290b72492a238ce7d08e22ccc38c8b7688e3181c1e183c1076e0f141bb857912122d342d88529244e4a1a070c0111cfa0ddc23890bb001e038442486d30d8e0ddc4bd8bb713c62f749558523179e22d41ff863105d22f024bdc6cf0d8e3f84194874f12f626045fc8c7f13c714a4914929c93030dac4c083ff15ee300c2948993a4c64a724c0c6d30d8e0ddc4e089fd05ee1cf431882e9189525ee5898b25166614a493240e1802239f41e283b701ba05b423890bb00a20cb436986c706ee21240708b130a5213b4a178b332556148c59288b507fe18c458e82e98c5227da070c13d13020ddc09e898506ea260c01984f325fe1e5c42a92e501c20ba43c0447186ee21244bd81ef0a8201dc2a0899307860f041db83c5181614a427884710096278a238c99300ae39f41db83c506ee05b45f1813d24a226143cb83ff0fa6321c23892ab13c925ee73e854107860f041db83c506ee264c4f48c0b0a5213c402b853d0176003c4f1816d12f62f8c09e9251130a1e5c0bb882c93c70f041db83c3078a302c7f08329193616c44f149e98a8201da4f2c077193525ee4c98e7d076e0f140b6897d027a25ea4f1c3c307820edc1e28077190e52b460549939cfa01dc59d497b80ee2f8a488ce7d09e22bfa446c1cb0fa1212e2c1801890931714a2e438983de03ae2e2818e81d307343e84019808e05843684011982e15041e083b7078a0dd40088b610032132c075860718d61d2c2dc8f91178e069c7ab80390f4a41e41c48993039a2fc406380e9045626a400682208713305c0088b6107820edc00c84cb01d6181c635874b0b723e445e38f570f4239c40d3841f15f61b4c1e1836b06ee0e244ca89fd039a1b9c5f890eb20ee07bc2d985b510a2505c639863f0c6a27e21c4cc1700220064075860718d60f041db84cb0e96107c1c488eb11fa3b5c3dc8a208713305c0088b6107820edc00c84cb01d6181c635874b0b723e445e3841f1e824f541c489030f7228943b78761143e1a6463947b98dce3fea1c4c1a71e1e3b5c4e78453133d03ae1e083b709962d8460b80eb08a62722075c99b035e065463587d117e1006660b801116c21ee462d888d003231ac30381af133603ac50d845f139103ae1ba89e907ae0ddc4fa846d16c2305c63581af133622c4373871b1096211c40e883107123d2c06e816f03c9006660b801116c21ee44468c5b06ee0dd42e580eb13ea27a4424871b0dce006445848498e96286a075cc5b15f60dac1bb8375045a08cc118874b0b7211947c881cd178e2fc404d803911d2031c3d487a10f4a16cc2da8f4f1ce241e487580eb01d222c4376884b1092211444b86231cce19b2446cc5b06ee0dd44f789e51402181c635874b140e1c6c373873f12063c3c76b8a048f73004420f90450022107c1bb87b9060227023dcc011083e0dd42108301137d004660b86cf0d8e0f041db888d0996316c0088fe118d6181c3a787b88023223462d83c1076e132c60b837706ea0044635860713ea27a42108a0080230f041db888d0996316c60b8bc7035224440088379078a0ddc1ba837b039625ec4f189f513de24a4985822d046601344d58985005a0884030816c92f70f041db888d0996316c60b8bc7035224440e583ff17e124461bb8375132a264c2108996911b305c1db83c5111a07847f085230fa22f1c8af8bf1164205b40c9897a911b305c36986c718d6181c44690db186e18c43148a14911b305c63586070d8e1b545e385890aea2842443c0c71f411f762e281c928d51f462df946a8f77078429193d68f730ddc1ba87b90f762b8c2108ad88f770ddc1ba8425085e2b4a3dcc37706ea2b5c56e842915d51e1e2de87219cda3e1238cc4f311e119f673892e72199199e06884112a19127e0d891c286131ccc7be42f3a03a11c202fce7d00be01dc24f8fe100960ca41798ceb19da33a439e8fb521222302179c2f309e2127c02f804b06523f8403b83090cce19f46378a091c2519f67f08667118254d4a0a8a091bcd199e5048e168613017c24f804b05e613c434c82f7116a140433887d10c4200dc40542f3893e017c02583291fc201dc29782f31c52020c88e819103860c246f6449f9cfa01dc24f8ca7063633aa2dbcfb51e9e21f42fb44ffaa421f1a24fc077093e13c43dd8a091a7e0b5c34c84f1006e202c310867c893f01dc27788f11a890bce03b82f2854b54d443a4077854a017c03b849f0a5e13b434c804b065239f427f86070a8a21d4a9a8bbf282a337227fcfe11cfa2cdc5998a0919ee0bdc71a449f854a017c02583291fc201dc2978e7d23923424041911d24ca070c66f44079fca026a1c0c6211f090c5e41785b6854b0c5c2768e7d00ee0c5c19c82a5007a017c73e80771a1206bc04e8fe51a1214bc29e89470b5616c466f8381043207148439484862f23c403b82a5080e39f402f849f062d033609080cc893f14bc4788e7d093e32c2269c62109a5127e30382d7009e1a645df8545195a21dc17a8395073612fc7958805060e199a203ce7d11e232ba152c40700ee017c15284ed1cfa23c418bca0919510a961528e7d062e32b418dc4ed11e10c5e16b8e7d062e13ac19c81ad01361ea47a7820d1f090c5e73e84ff16022bf416b804f0d3214bc1988ca5032e0ffca5694650b66) (ReplayFast.packedGroup 6 0x279c5c789eb10ee29ac04d92b1032226045c549eb802227a634f946093cf004418689e180220cfc07083c307820ccc1ba89d5137a0c0420f82ff04be3c1c4f0498b861e262a040c08100fa00b24d9ce5b0cb5200e01b8b288693200c1a4498b861a2eca067c4f3019d0386008833f0a82003407089ab171d1c9629492b681c31504008833f01c2262c0068045136626a41bc83750a5226ac5cf869f28ca21dc43e8f2b1ec219a48d486210e49279673988750d3e51924d9cb93135713b44c1c05d130526a6022837906ea0bec7a6498b80221fb6276888881c3004419f85410fda038458e800d0d3e2c144c2c30d21a5038600887ed067e150407084f3001a2612070c03701c200424c2cb9325f6260e34f830d24cd24462168a9491370cfc00647ed87860f14047804d0fda3dbc008833f0a82003403547ed80220cfc1e083b71136132c1e187ed06660ddc1ba8929124a24b4491842106820d14592803726fd226e026837506f20bec142828d0022193420f825f06ea1a7c50e8f0713d51fb600885e3867e0e262a0800c857339bc88140e1856e038211cc4f116bd05ce15b803501c31a7c9bf401996760adc62940118022038400c817304720c6c5a0812117261b4c36384fb0c6213b43148a0e847305cc11c8b410e1e2e4c15c869917660e2458280350c524224451438982e613c458242b982e608e45a0870f17262c142788b050bee21dc42a8ea684731c645824023832a07cc0114173863605ca11ac4bf0e9d05ce0b9823504721fb415c805d0a5a39cc05781ef0242279c2f1887710aa508c5f6412185ee048215cc7ed1ce608e40b9852d07122ccc15c90b287131fb4296889b00ba39cc1bb837b0711226e0b9823516263d6c27989108fdb08e411a81730f2a21d444d87ed130626046018b1309e2500a4c1c98318062ccc0e1805312fa2f724c1d403130613c4589498383860724303852d13064c8458649838c0e3d6c2ba849f16491fb643a8853047208d40b980450bc626040e1929d06f20dd45ee804109da135c753862105c60a2c62547e584a600fc90045e3a53a300a11cc23502e60f041e2888d0a4625ec1108bb704721fb495588b517f22fb4194c253007e0e0c314826c847339cc44687fb10a2302211ac1730a5a0ddc5a589e51302064411c91b5039a2da44d48b450fca214c43a823500825194276869709ae0b8c8fe4235968a0edc1e2837706ea2bfc0b6813d130a08d42108982847326040c88b770c0e48343d98e731fb621d411c935d092e12645be41738a5a05cc1948b77033216c44f4860710ea226c9ae85e321122df2194c3c1078a05bc11081f30a5a0ca4063898b0b62444c9a7498b83e6262c4d4ce732419262e0c980dd03e605bc3ca885313522ccc4c581e705f20484a118c4a9353014c4be4329811e07cc29686cf0d8e0de41bb837506f627bc022891b135626a40168051015e1ebc4fb8bdd06521d3c4d98c7e93ef14b47ef49ef93ee2f744f78b0c93ef07cc296804b13ee2ccc30381990b6227a43f2889b046e178409a856d0da127de02581f30a5a42cc739887513de13cca078c9b0a764b3c7c049ef8a5a07cc8598fdf0f5d26ce21489b282e70f041e2816f044227bc0b9497b809625ea387c2f7009a1c3a4f7d2ab0a4607cc1bb8fe1135622d41ff8c3d13de2f3a4bec13d25fd05ce1e083c502de08840f9837702e62da41ff89aa82e70f041e2816f044207cc296837712fa27dc57f89ab216605cc84d49f78326212c5a2497d92fa0f041e2816f044207cc4c5497d87820f140b7822103e60edc0ef8b4513ee2bfc0b6813d12f927de0ef8b4503e627dc0908b59230621445be49f785ea2d644f7c253007e356a4f4ce731ce240aa4f3c37706f603aa4f2c1ef06ee0dec0758b4a93031714a3542b983de0ae2488c607006e2e2c5db94032662012c43b813510aa40f43684389871202ba15cc37706f603ac601401981c2004400c82b885d314ec8184019971e14b400c8b1700a613cc4888bbd13020ba4615913110a6215c43c940f186214ec96793469303006458b803709e61b4c363804d181e18c43148ea710b6214c74f885f1c9a13941588f5c85d326040e581e117ce307c17489e50e1e303a4f2c6d30d8e0dd412f83830c5218c455942e98da61b1c1bb82f7181e18c41ff82e89303148c36986c706ea02a43e882f905ee2f9c60f8c0f0c6206741c1862914c525ee0ee8f029223012c00c808f0d9e1b1c1e183c51fc20ca46158c1f0e9e1cf44a48e2280331b3c1bb837506f60114488816110960064194810b18563b2c60f81c30e7a3f3c5f3491189da1b1c36a8375177a13ec4f389111856162450549118a464aac45a8c1f0706303a15cc2b9002115e63c581fc857313b415c412185aa4e3a070c01101c204842a090bb00be30c2090c0111cfa038458b84f302420ae64788b5082430384008854100be30c4196852900a239f458b84f315f202ac3538121181e0bdc8a44121806e1b4c363836b06ee097c75382530c521234750863110a627dc23a82b30572217c3bf832302424a52238c529245247c2070c0e1002239f423884ed0af223c457f45799cfa0f141db816d0a52015c4788b4524a21e5c3ca885510be4d2c4e284e288e3038400884711cfa150418d8aff122201dc5be858300ae00dc1ba857910c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc05751bb901e4b2a67dcd9b1c3633ec291808f18be316c2768fe11ba601048dd94650d2e2c7c88f51bb90ee21d442a8e7309aa2bf42b691811bf93ca628291ba99f7150429691c098bb4b6c6cd4c59a04e366a4c9ce73105202bc2d592be925714c498790410b16242628b8a36912b14d483e4721812e33ec39091c9010614a4277892a8e43020c29480371c86088c2778057044a3cec3cb886100e64a5409a858b0b4615b4006872085bf173441642258a5200dc2778057262e3ca443b887510f2215442f851109aa4a5403a856f023a0f9444a858e812f020c2948cfb18ba316470d80971326390a04bccfb1c36020c01b84ef05be354c4848a6b012e08948e051c99aa60b7e04184ef1fc2374c16f92e50ada41248c08e1b1bfa45ec8e0c00d1b350b7e2dc852909de00dc02b885310ba215c3cf887924a2386c7e58d9b25aa4d6c29d82de822b01742988114a1eb14b47ee92c493ef14b40f980af13ee1eba4a5c52912953aee35184990b4e534475d429d853a00b233bc67708fa1c447898758a09f0b748b54fc38c52301a682c57525752c9e14f833a918f1be41464545a672413c42b887910b61e2c5938b25010614a42768fc30a8a33cc12980430c5254bc8818a0910160ac41838d070d2e3d6c1b345458a52447445a82f70a02148c4638d050a8a16c43038cdd037a33a2827d1c1010614a427694231f8633cc88e88b50a46341489885b1199e070c66e4fc39052214c59280831f8633cc45a82f70a02148c4638d0509da4e5430384c319d13f0ea118082918f2c9c592869902fe341a410c19f10411c8627980372696214c42e88570f3e21e403a854905be19c49f3869f1b3637f42d888c685bf152442f8e7305be02c41a185fd1c890b7e6cd931b1b4d0b36390809a84c3059c87a82df059a3f0c10882609f8743d40b38ff1049a3f0c25880852222413a8e1c765091e1802137c50724ad09a6137800504d12d9e3e9880516cd470629c93fea023094c336901105e146ce02191b28d9b1b043668630a3773b3420b80d10b92426a1dcc3c707720b9a8d8c80d119525ce2908972a35b171492686dd04362c0490f4b5f8a5a2d7ca0146958a5a1a52463c52d105200dc296879510a64d2c26b920b118d4676906922b262d2dae42a8b6aa327015c79451918a2e454a2a7c5350a9d1e1e31487869fab14b402080971eb2459c7ea8602a2df13dc8754fd59faa1e828abc05d2441452e045808700ca47328a4d2e11e9544861f693e4894f12ac1d384a69e0b1b847828ed6a23f1a7c34c8e449d8f3b1c0064ddd835e069c6ee48c38a42230a3dcc4290f710db6955836c80ef088c03b4f8385963e0a37dc62f0df5419602790648d17160c3455113859652d2876c2f524313f4e2998fd293cf07544f346ed81a247a21c5c6ed07151b4602386d0a1d7147c98e439384220e4a342c53b0d0943a627c91c0a1ab003c8fc509d87ce4faa612c0111849047e2a0811ea137024c8d8440986de1022848c1a9273942260199382921324248c940fb809e03ea83bc0032359418699c8082991313240ae8c88a09316e494250439ce6217c574504180ba1d8429d81158d221a341838633022940f60458c3b22ae09e40855031898e452a80ec53b25853fbe6fe8e7d1af93f5e27692da9f9f00f427680c49f6f059c7cdc4fb1e3d2d7e43b8b5f10e93dd67608f748f5711ec3d54f9189e63e1e18e92669f031524874916895df1ccc2648aee9ee3073c88e417fa176019c19686a70f9a05fa7aec71900193d6e85d888524a93d362798a089e5314a427892429e1b3a0c752cf3120d13a8627c8e969ceb1abc4ef4e6d862639d271ac4ef22a5388e2c592de9a6f15b493947b3a0861eca643c4ef027a3206890916898ff15b463ec15d210931be27c9336904301044104c3b802643b2618c9cd13a219944e5424582b207441224c2b804a4c3a60fc5050a024ba49a2930e982f54dc1444c0f8026006c0434015803a00540434c0b95e20cd2604c483091e0932603c03d223e136a1a4c30d069239525fbc0751dde45a25e1d1cb0f5d2efe2df81c70bd9199e2e48666977b06f48af45c1806617025cfc3f925112e3e1868f8696bf1f4c739902a929700f44a54b5183b63b0a5a4c69b207d2ca69ea8f131dad2c7e2dc8a370ec216448208772962f1a7c589c54b161321dc795903e8eb715b43ad4b0183924ea257ec1f32419207e1c3881f05810e2e1ed80e707152bee381861324b92be6027839505192bde6ae8d29033e34da578ceb7091e02ea575c04923220222571c1cf22bd241e0d180968ad31484a00412d8ad204b406d481b809a241a1b6c1cb0b7e148c76e85f106da4272406c7db101a206a235c46b28592b8628b8add83de2382558c1d302ba2ac256cc04706ea0dec0ac92b295af0dd41bd8f2095a700147474ab3808e3a92558c583021d298e00889e18b8a0ddc1bd89e0948f0dd41bd804b209128960088a1f86ea0dec0259060943b0de41ba804f051528561e183c10665283e43c851110ea217c4634a0b83821f42368c1590da1281e2b68a0582ce3eda500c16709f616824fcce7d001927be1bb8375097a0bd423049e786ee0dd417c89e693d70e0c1ff8bb693cf12f423049e1840e063a070cfd706950046008833f0a820034070801113c2279c1868b4093cf) (q (ReplayFast.packedGroup 6 0x2dc9d081031c860a746d1413fa396166c36081e30b92036c09f8277121904fe13980f70a023adc13985030a120fbc2e480db01ee1c841ac83572056195207bd1cb0b3609cc282850101ee01a481985fa81ef09cc283850101ee120c1ac82a904fe4b5c19e40f783c60a8412f80f7027e0cfc9fc898c854303dc1f7837528aa0e7c35f8ec1055a368a13fc4830552045a07bd1cb04e6078c9fc835b15ee0b5c9b785ef09ea149206dc3ef01ee036a13bc241207909ce05b91cb0b360fbc1cf86bf06ea3b0425994551b72078c900813f1cae368c7758e430606255205bc25f03c604fc19f93f904fe02dc16b871e816f09dc6dc815d0d8203dc0f1903d012202dc1f7837505421c84139825b1d821ac4a284277816e36e48e5859b04fe097c07b81e3027e0cfc9fc82d70e3e09dc4a882a104b6243213bc3592056195448a8276816f0b5c12f81e3027e0cfc9fc80b716da2a0205bcdb902ba03dc08181e30d820fbc132889306b20aa49298ff1016e40f2449d3f9027e078c12f8892921b40cc2ff4893867e263238fc95312c21c7c36f902b224a0a544b2471f92b2254c641896084ff36e40f1813f27f20fbc536827f0dd229dc1328a5484ff078c09f91cb0b3629c44ab903314fe1b0453393f914da09fc2428a3b0296224c48793d484ff04fc36081e32396299c4ab903314fe1c7c53a859b14e20dbc9fc8a6d0ab61c144b4896702ba03dc06e83ef022e1c249ea8a791216243478c8899111e4c94309814b0bb229dc51d8a7d04ca1c8413f903d016e1dc41b14957827e1b040f191cb14ce25a44b393f914da166c5388a7502ba03dc06e825b054201a481e8a3b0246052c449890f27aa29fc3b68a7d0dca17648c7495192be259c4a88c8312ad078e2e4824301fe079c0f193a11e17148c45a4c2187de3c2a2e4c0930d820fbc1ba8db901ee03fc0c391b5031a0904242903d0a2617246108ec11cae01a472187211b45308635886bf0e0e30826dcd1cb07de132489b4b6d86a6263209fc6b1027d2bde88e80a102064e8228cc25b051104fe09f8af70dee2db436487070a3230863a787728a330fbc09f8af728aa1bdc1d08b6d079e03dc28c8191239613ac9fc8fe1201209bc96b84c91b7209dc03f84f500d623c46104db98a06144c2f64b6d86ea0fbc09f8af728aa18b437b8b6d0b760e8407b91cb03224fe42cd85ef0ad64e9a5b6c3ef027e2bdc37b83a128aa03dc0c886c102ba42fa09fc13f03221b049fc83ef06ea0b5c89093a1073e040c35f85ef01423ca472b4af78caa04fc8e4461d8c3a18fa09fc4c9027d1b160ae82818d8a0a046dc81b526c90a063628af6827f06448e586c127f20fbc5b68505027e063407b93a11e2a05b488e84f70bde149209fcb6d0a0e140c280835d06b614640c883ef06ea04fc7fa911d274251541cf94510d86195472191bf0c7d04fe5b685030a020d741a9835b0a3206448e593f907de17bc1d993e502060a0413a82a100fe1954721813f00d612148284b6d832247cc5b6920123fe3fd2900d11d1d864e828ffd1f303224fe42f74b6d83224fe4a5b91cb07de2db489bc4fb02d92db60c886c107de0dd407b8ec31e522db489b8116a3e7064436086f31e2a03dc8f991b5031a17243a751f383220fbc9f2911d04ea0a0478a86f306ba0d6c28c93f906ea3fd4a2885ed04de144c2dd861f1c863b0228cc5190a12024c047819127f217b42648ff4a3d30a4c892498d931a26644c8899f19070a4c64146598c7e19628e5c6b1239544de0c3818d048244dc81e51cba3961bdc35f83750cba12cc72b51cb87de0e7c16b865d0cb60a048e4d02b06c54706383877294730ffc0f98a38a17f447485f51378a1a234a85fcc7b1fe940f62428fd4a0671c1c2438116a057120c38482ab022d3f5663d82209e53121425881871fe93c2e12180ff02d9391635f815d074107b607f81ec904707b489b81e28d8b1b144118d21034a34b2411c19d10451b160d98db881b70e8436280da9c870a9c15682a09c371cf48d94c2d8bbe177450848a7a77a1b6c61646c187de120436084cb2106229c358877299071b7c8924c2d9e161c32610c05f17012db66108b5516f206c45b64c219842320c0d68c2c984306bc0dc8c208d83090412186c10902386c85f8ecc9c3714342898f289ba7120420b4d9b80d24baa6a9c72920651b061f7848107421b0420b4cfb98be266c2ec899898bf268450985db143529be39e81b70aea29ba62eca4f14ae1764526472184ee5152150c10328310a76150829c812f4ce404b87208be74d6c3ca4097812e31bc04140978be6354c04b8e1b204e13b462e4c5982ce47ca2f9c0971c3631644b985f2907f022c61d883f207917ce04184ed0106025c70d87e91c8614b404b8e1b0be6374c76285650a0e37f42d8882d10ee519488f852d0d2e41022f9c52d2262214c42b8e7310be21e49068e79261e17d4a3281ef0b1619d42ff87611c89025e11180971c8617cc0418fd51aa633ec2f987211faa354c6cd8c5f18b653327eac5f3238200f42f9808309da1c8404b8e4322e237f48ba8dd3034e3f526cdc5f309f61c822f9c097112a390a04bd0610a82088c04b85f31b361aa4294902a8be714b42f9902ba56e374a2f9c52d253a21dc43a8a6b0fa6201473992452056354c6fe91d10a0a493436e81ef07f2) (ReplayFast.packedGroup 6 0x443f48b210066148c3e88bf1033a031c06e87330bde17c42b685ab258e23043de866901e218843f1930a91fb1f445f8819d083e2d8401c8f6d0e660c0455c45d181ba1a5c3518c63087a107c63980110d8e0edc1bc837706ea06442e88c6b03ae240c5b08f51007218847b68faf0e661cec9858ac1155e1dbc55d82a9156d17460c880110e7a3ed446088cb1d623f948718b61037a19f45f8443d98e6318c008809725e6130463588fd18e6318c008852b06ee0dd421e442b81364d742e892c688471a8c34b837706ea10ac6398c630a560044211809725e613046358911087b1194399843c9223025c00888fd83aa06fc0e88b6117e22f1c87195350f41108e21586cf0d8e107c2118911120631ac3a7873d11f9240e631801103ae0c02215c6a3085523f647e8903154124461bb837515222a3c210842912062a4a215c42b001a262a215c3c30782003419d89b688470ddc1ba84231482240c4888429085628f2488c37706ea2a542198a3e88470ddc1ba8951084624424a8c37706ea28f42108a3e922b173c3ce87a0921f2e8c486c05d120b14c418993b28e7f177439f490386ee0dd43b78771154a2a7c54c8b29154523f61bb837520360ddc1ba8425085e2a52469c621112719a47988e54910739bc97e48258a62455a3f1c04d2a491a565cc8b210a5a00444f08bf109e61a542a48c6b10ee5414824466f8a5a2e3a2f5cb612892318a21ec66b118220a42d889e117e10ae618682b91e89102e3d487311e9e15b43f1866e87df318c621800d21a609de1868ba2830f11ec08d8ef082f32014129882d0f02041e0bc82f0816f014c982407f80fe1134227818707de102c0b68107087a114405b89c7131e27444e089cf0dbe408c2f5418784ee0b6c0c3427787de01fc257844f087a0dd400d80611e6609dc7f847579da2136a398c03d0e433cf426d4187830e0fbc0b08ee68e3f1cc481246c18b8a220a1a1d09d07ce209214ec04121ba15d48cf428385061b0469d8d2d0326351a0c3c343020e01fc1f7829d00fe11341a186f90b3a061a13ac04904e91b9602680a08d8714b427990ce8d831b0477f8d228d8306ac0cc8d208cb3067c69a45df89de23c21d1c2d502e1061e1f78161030e0e8a1a1c07f08a2113c05b844d087a107c4e589d1139e0d0c37190228bb71484054440b898201fa1e7c52d1f010e9e62e83cf074e2b221e7c5df0bba2b121d3c5db158d0d0e4e889c1139e1b6c7fd42cb8a364e5a164caab09a22aa214ec4c102d909d61648518830f0b740b8ca811ced040e1e788d2816f0a7467d406980d202ea03fc0b707de01fc1e384cb0206057416593a082070fbc05b807f078e132c081815d1e29045e4a0892306862472081c6c1030e05c44fe86c113f6045c36089b90d8227d405b83ef00fe0f1c26582230bbe0ecc0814171830e0fbc05b807f078e132c08b824104ea177c372842b0e3617ac48188fd1e1e20c41d38171016e0fbc03f83c7099609044d843a788ee102a0b8c10314960e9c7a58171134909d650d8117030e02dc1f7807f078e132c0ae80b707de01fc1e384cb04460e8436c85db0b9228820c3d3f914260fbc05b807f078e132c12193f90bde284408b83ef016e01fc1e384cb0486090436093f90bba09d45448adf08ee05c4215871b1e96381c41b8187120a0e8436c85ea84eb045c2ee83ef016e01fc1e384cb04821b049fc86db0cb209d223fc47f0ead19662ee86db27ea23b444b89f30bd710ac7fd427595062a7423b817108561c6c8a48ffa822f0fbc05b807f078e132c12193f913320fbc05b807f078e132c121811713361ccc13a82230bb2267c2e4c70d076741d43054117816e01fc3608116827f1b7c154411787de0f1c265824327f226843b685c90bd5027e83a860c80ff027c03f8117027e4fe41d985c993321b7c4cf43b3813e01fc08b813f20661b042e483b31329172609f809f00fe045c81986c10b92299a2f5c9950b93267c1d9c2a913450d669f888ea84eb1b7c3728a7c83db3d049ea411784864f8a03fd3f900fe148c08b845d235d045e03f8fe10765040e1f38a4a80ff0dd408b83cb1ee601fc081809f090a40cc07581e30145036e15088da80ff0fbc04f8375022e0f2c7b980eb01b64e840b681ed0a060d64026808f00fe00b413a80a086b34e841f783a10dee1b0c02680a104f24be432c41eda742079e02680a281d703fc0f3409f822e121405b86c101d614140c5818f1e9203fc61086f72742027c18081ec813f027c0f6c2dd229d03ae08b84850d824fe41ac824308ba03fc61093a1009217240f685eb09f603aa2f5c279014903ae60780ea8b9316fc2f543598d82045c242872685531c34150cf1327a904fe0c88117090a04fc81980b70d824fe415082a9030e0d647fa85ef04de40243b886910602172438f87210a1234d40d68de88e4334f40d68df08e3f065c0d08d410a1235222e4c0970a12382471381951abd142634d830f15590d6608b8485055240cc0f181911d850aa61508117090a40cc36082a8855b142c289860085534e841f7816d009206441d9872703c6028c14042a1896a045a14ec191185a317a139c083036e06946db41e38a021414300411787de02dc08b413f816e0fbc24181178996391408b40f78666468419a40b784e6172406d85030a120fbc07b8721027e))) (q (ReplayFast.packedGroup 6 0xddc1ba8bfd044207cc93283ff19162a1c4bd838317ad05e6063817784a642b40bc87830f5e201c057817705e10b2e00c83c307820edc1e2837706ea312c50b8bdd15aa300a0ddc465037600345cc41bb88ca318c2118b2107de30dc0dd804d0d2a2d820ddc3c3078a108c055806b08ca318c59084f103760fbc61b801906f20dec16580370d2a2d842e8869918e638d43ca885325aa135c158866512051a5627892da8bd729ac7d245d188ca318c34a842387de30dc2328c6300220b74211862109da17ac5e3804109ae21747f285d10fd22fec6358c5b0e7a228a2f5c3ef186e0b74211862108ca318c00886d1122215b40c881cf180e2d820ddc5eb1642015c2328c6309e21194631853d0a762e6463986990376499a2f5c46518c600441f78c3700320ddc4fc875b13c214ec0dd8bf118e61a6456683ff012e0b742118621135217aa3adc46513f22852329c4ef2279119600c9080887b148447243ef87de31cc23287af07861b4c31f843d04be1b1c318875b003227e427c86528eb71fec5cc44658eb62e6442a942318c614e453585bd08ca2d823adc80507de07f46394465887a006446143ef88ca3dfc1f74465887a00642328c630a6e230a232c04307de097c00884ed0c520bf445181d50e66119221ec3ef04be2c8401a843d18c60044006862909e63a9c5cc88570a5a21e499088a310d2173c17e92f318d5174604c8b60887b097c1f7843d11ca13d412f83c3076e0b9c00c86d30d8e18fc3188656887b148417f43ef84be1b4c363863107dd10ae2768f9287df18a44e5421d856208721b5c57515d90cee57f8b4100a63e4200cc6b100310cd619a945a859b00c4277875b25b90206018808101310b2617f89bc8377262c639831d17310066357801880b314849d54019801a016463186a3192600641588697121d02067dc876680b3006415886a30d2e19343288059001a020459d8b21121a2c12040c03700ae13cc03a93810a222ecc43c935880b306ec15882dd07de0044040902700b230dc3c38b6080b30dac020805906d6340c47e8f7c81030b7400887e905922c3c04042c9986e469463540818d8e037436a80110fd2162416e808103aa0f0c1e0833b13160bf41648aa681031b1c06e86d500221fa42c48045011e0de41bd80a30a0602042d441bb85620b741f7852b0022003416687e9143e2f1c0dd85d0859b0dac1668b6100b32d045ac80590a4d0b361b582cd21321ea43d08f4f1ec221cc7da87e308790b360088c37178e2444314819105990fbe6298043228100661f7842b0031016629588c11102296446588171ce60c4c7e98e9d069a0f7c23992c700b21c749ab48fd8f521e847b088730f161f8c9df8b928fc714ac52c8e7306263f4c74e834d07be1c5c239805926ad10f62938b928857316400844238092549200cc6a307de006421e84230d2e00342158b3b160a171c46087a10fc6340c57f47e39f0a188429387e31639212e2958fdd281d10ae01982b7109617dc84984f1018a21d43108e73019610aa425cbb300a613cc4c5926688572d043f18b9287df10f421186a30d2e324c1f78b2b056e310c0068b2b1746032c3d78a6b1e563e945b8908b0fc50fbe1f789f917450fbe351843d19261a5c1bc837507de310c024894b05150fbe12f83ee803310f421186a30032324c5eb842b1656212c645921d11fa2e8a4a5c6211e1923f65eb894b143a310c3148bd70d4623f4649494b8d46324c31088fd8a660ddc74188c1119620a47f285ab0b622ff456c86dd184a49145b8442b856e310c50e8621001a3a0c5d188c11ce6032a00cc43d08461a8c34b837906ea004400c92f3141623f40c881d303ae2f8c5e78bb7168a10ac7f182cd14d6188443b935909e62c34a4d92ed178123f600886a30d2e108c21e801925e60dd4558801117c62f3c215866b0cd21ccc3108ab906021fa43f18b0d056e2f02215c01114162edc46088cb1ce63f947f18b450fd22c3406582b7170a49d45e04019802200645f1946917ba06ec2e88b451ef22f3c23287331f6a23044658f4f1fca21f421545d180220ddc1ba85d1179e130423284610e660bec7da8bc10f7b230475893be8ba32f7481f88c12a6a4b1c5db85ab28d506ee5ee801103762d140de81d5176e2f3c2d88644837706440088f7901362f3c3d081bf219a2eda00cc01107860f041db83c50ba2289400c81d10376285c5b4894b17f100662e880110f7a244447e801892230dd41bd8ab291fb004447e84650e663ed47a7887d09da4d6247ecc3d056e2c92232c37706ea130423245d18022174447e81cf148e1ef40ac801891fb326c7bc8b7c8ba3107c00883750ba223f45bb891103220b343108a1d18960c1413389be92231b3c363841f0e9e1ef41828ab891fb073c52387bd02b2312c15b8b328ba31b3c363841f0e9e004481f88c11ef223f400881cf037654d45a5443d8d461a5c6398c63002210f42e88bc712a2230448881d3037631aca9a8bf092a319a43108a1d0c5230da488cc6300220dd4558841f00221b3c363874f11fb2ae43de8a1f06091ef60278ad68ba31a5c3518c63087a107c63986cf0d8e1b5406e85d10f7a31ac3a787d18b1229ba3dec0dd002214ac3e88bf1018e067447e85230fd22c8401987bd1f6a231483c8903261634dc07849038fc6188427988a28f7b) (q (ReplayFast.packedGroup 6 0xb9a089c4ed26b6214a069c0d3009e077c1ca857f0225046601b8a8b25a9037e08c8d3101be37a42a98cd7006e0264535887724de37b427787a510ae135c310821d010104662a98cd709de04646f380df1bd214ac6bb8ec7001a0bec29c8deb087a37c4297869b061e1a04460885f11021e7494a86830b56162c3f9468181be37a434d903f20fa37ba295c7870f5e1ec473988550a22218c43a855319ae14c4277933f0c66037c6f4803700ae01d4158926f1bda135c31084f50a56195c3528df08aa704646f3868101be37a43de90e926f635dc2a982fb0f0e37c46f587af0f6a1a6c1878fad1e563d847c7866a8f7b037c6f48ded13f214a46bb89e50f0f037c7a28de88d0334c406f8de9007a02643d08e730d0237b43adc69f1f9d1a0608c8de701be37a48748f451aed14ae06f8de90d36032c295853306261ebc3da82b11e5621cc74186810c4218cc357865681c303849df455f80a64b543d68e9c8a571a6c9d841198232335c277852a823304646f684ed0a550a1e3de8e828233046469880450a5613ac06f8de917d62f9c95782868a57046469880df1bd218a4753885b1e9e3a0c6f8852b19ae22246f6855389f2148474b452b81be480c6f4411981be37a408c913f19ad0d863d4878b277d04667c984eb023237c431484ed1bda14dc35293411bde04946d7816126021cc2143c2b91aed046601d80df1bd2381429340df81be34c42a9831b1bd9037e06f8cd705c6154c6f684ed0232379c5048df10d4e123419d8307275e37aa08cc5531bda04643ad40eb95020a1c07590c48233037c66b88b50a4637bc88e819105ee0b5402484fb22d60e8c00a808b1b5e1884142813506fa0a7206fc7d11a62154c6f68beb17ce13cc06f8d770232379c19d8f4d1bd637c417c817f8a7e05fa08cc7d11a62037c6bb85531bda13cc01b8beb17ce0bdc45a85010a4637bc08c84d710b6214c42b8f4f10f20d846f8832d0d561b421b0c52b0d3241b4963411981be35dc2a986210da61e1a06fc5531bda13cc01b87d11a62014c06f92fd0f5e1ec440288550a223a9c26b92d51bce1884158804d05ee549c14440df8aa637b402984f30fa234c45f28be9060e1f8c31086291bce013417b82d7265a0a248a7825106320c7418a8df10d4e0d8406f881b0a02141c2918def22a61e544299039226236ba06fc49706fa2f9401b852d17d2014c2798191089e37ac461934b107214443c192d522d2157c06f83e5023120e641e88389187216c42b8841107321e421d86650a911f8e296805309e600dc26b930510a62174739879f015e4b5423d811b05263c6a3e8c5530e3237b23c3c05f1be1154e27a85532606335a2a9c6b309de23c469885350aa51d6e27688f11a611c3e7d28a6b10ee49ba36acad301311b4e1968f830a7e1a9c16b90bb20a20d9c007801d11fd1b4675b806706c61f3416946cf872a013c585412f891e04ba34ac48f29fd0e1e373842f070d17462e185fa882b060c20a44638896430a21cc6212259108e002809c82a7054c03280631519054e042808705a2054a1bdc4ef267d0de6080816c837f11940df42cb8a66251a0dfc1bf059606ec5b888f1024225b2165c1bf0596020c1bc86d30d8e0dec3188c430c521f745fe81bb05f23094090842312f6076c645819914a1108e6128b2b076e0f145eb816d027a28c21bcc1bb13ce108a1b5c4ef06750b2e16581bf03760dac1bc437b8e1e06ea1bcc70f0676310a1b5c121037e25b2165c121037e2cac0dd85df16e106fe0dd80190022116c165836b16fa06fc39984c921b106fe0dd801108b6048457f84f306f22d640df8b69076e0f041e283c306f6282c5a683ff006e0b5c45186212a4a28740078b45217606745a0852d26aa16ac29d935b0f2a20e442991690872039c9a5437b8376004422d837916b2048457f803709e606fc16b8b6916ee1cf44518621143a2d141f78a63169506fe1e183c1076e0f141bb837505ea27bc25e819103b207440df846316ee2d145a6873306f50de60dd801108b6048457f84f3006e0064314833b11462da439984bd21b10dae0dd8011143e279c387812106ee0dac58e8c3d178213cc1bc8bed07fe06741f78c4b03ae26521f7c19d0e7a0dee7bb8c7486f32f0461e86cf0d8e1b5444681bd0e9e1f44625436b837600444f381210032094c1b58b2509e61234a978307056249ea1b5c4ed0677094c3148ea723663a8c42d842926ed0b2e00881210376006436986c706ee0dd4295869906760dac387882b13ce287c31882cb1e9a18a45928adb13d62b92165c01100320ddc58e8bed187a2f042798c7507fe067416581d714c90dae0dd801108b6048457f836b1e9a2d621b5c1bb0022116c19d812115fe13cc01b869910160b5c3108edf2a490cee33881bb0022116c09083c307820cf419d870f06d62c147a68b9286d71a6400c83ee86771a6419d41218032419c0dd8e7d0da61b1c1e083c50ba200446128ba30d2a2dc409085310c62310c314836b04422ff41bc81f301060be4542436b80221b3c36386d506ee0dec44687dd18f6322c3a7808303861cf45eb858906d51a560dd85d1002239f45d1837706f600f404c87a11ce61a542e28bd5031d1a5661281bb1cfa00445d1803d22e22ff22e8c08d0375108e0dd845b16e10fbe18e89de86f32e8c61283c1078a) (ReplayFast.packedGroup 6 0x2494490878708a6038c48b49e5927a24c4268893493c3082c9fd471f8a2a144c1e584810e3d277e223908292b30f944ac49998056005c3778998937f145428589b9890646da1d4c0a306010b163788588857f0b141d482be936f3b6c0a549b18e0e1c8c812438787ae0e1a4d6c03109e22f247d249a985c63b8a4d2c58b2311268e57e81f3133f2d9c3d7499b8dea24d22fece7310be17f2151c2a30c7d19ce49f867312992666379828a931b1ebc5b587b0931713dc04340ff81fe24924c3c503002e029422980a292f724b44a4842f124925b601b82e709aa135c2968a0f24dd259e34e946492cb1a647c3495fa41a256614983f7830e1fdc15e416982d20fda4abc16709f64af24aac57525c5016e00580091ce239cc02d4953808e070c0504951a3b235924a5cd391a56067c6b04145a516051248cc2070e4d016e0f9805a8917246424581ad036206a469648bba542437232cc32b20390ad61fa82b4875b184c45d8845075a09ea140c2810cb2355a39fc6db0e2e1cfa4a3c485047e132a48ccdc50916348c0db8d46921f1ca43a7457fa38a009ca7e448b891637742bf8d5c891737146a144638b8a14f4903444f889e3c2210ec3570439060e0c1848b08c510562238414907f011c41f490d84864062481c3f106b6132a47fc46f0945207e1f5844d099512a61f184a91e22510a35cc3e9023a4fbc3e387cf1db623dc2c786b90e2103068d380c08f0f0f6c9f446eb8dd6099c40f474d8e060a6c0c34695829a01fa155c70905560f4a337cf472929187e34682ab0d2115fe0d581b11a510fee353876109320fec80e45718afe161c816455981960c4c29991d48aaf0c345c7800500020bb47378e548aa3010c726450f83da22a2279c559053e402a21ec70b0b4d0d8628685050aa10ad614f86948337160c15a40e589821df2062c1a7033600e406f80c501ca0d8466f845b19b619bc0068cb686c30a0407281a70336037c0d9819106c210f4041436186c2069c0cd808d01bd0d863ad8360887b1d2c260816709f6169c2fc8f2486c3066c0d380df050206cc04b83610d32380c3a5890286c3066c01c80e513f235ec296809914d621dca3242cd86c216f2140c0e5033606d4705843d1c021a7c0da819b01ca3f3c70540e5818a069c0cd80df036a037404a819101ca0a046708c051806059c27b808b048e093c2ab82b1092e12f425c84850d2e38047998085009237e475a85bc81cb03140cd803901ca45bc28f84f5255a40ec65b8537013239b467140e58a3e069c0cd80df018a06cc0c881bf01ca116c04b8bf502ce13dc2b8808b22da143c2ab86470c9a187a072c45b19b503160cd803909e6039406293c90132147c27a8e97059a360a062c0e5018a069c0cd80df01ba443422d800c8ae3523c3a6857b0e890396277805325ba03942b844f3836a066c0628e0b0072026427a90810d4a0b34707443d834e066c22d80de818b13c40cd843d036a00e404a80dd180a300c14081a701be064406286990d3e383c70084bf041223fc6c040c58072031221ec19b007206cc3c3890d09e610f461c8d7c921b1c6434f8dfc8f0f13c43c3490389823dea3c3c719033600e40d380df03220e2404c8a6b10ee1e1c5c58d7b171a4c6c96e869f02e6360c2b690011af23fb43a648ff81321e84739852d00a64a4480a48fd83b64ea2440c5030a162202463c3dd1e091c8601e86210e41230e2c4862f118d220627687991b1520f62798839806e31e21dcc3b912311fce37983a08fc70adc01a855e8fa314a427891f08f830a6c33d827a81ff03fc9d047bd8a5a02bc91594028f0f14b4a0d46c385c645aa097d339010604bc71b86c30a0a1e1c6798e7d1b261ef470984ed0a5a0114a17940316be372c43b88751bea058442a8e73295249342b681ef252e13523dec787011a33ca3c3d33901061b0c2798505025e38dc3c38e131df2372c3de8d93244648b40f7924d1be91ef699c8083025e38dc29491f110ee20b42d894151be91e1e36180372672020c27985050a0204bc71b8c3d0f0e44c49a58dcb0ada012c0e7815d21c237d42d887bd0986364a3dec52d105a506a3c3cc3d0986044c6c946c38f0e33cc99c8083025e38dc3618d930f7a384c02f929d1c721a9c40147bd987a130a361d339010613c4294812f1c6e1b0c739885f0f7a384c7628dcb2262215c43c94650d2e17f42958e388f7b45dc77c8df523a2372a3c3c12f1c6e4ce40418e7d22be364c29684ed0d8620a42d88df5177a070c709942f1b951b0e99c8083025e38dc42988752262500c6e58ec51c2504be0979060876b072c2df852323f2004c3e0412f876a364c3de8e131fc2372c0978df522fe072c8fc8cf3002600bc09e86c2825f3f846e583b51b261ef47098c3f187a023c0f9878719e6011427d82e31d1a022c043914b09da05ac00f8065135a04bc242928c8f0f0ed43c38d928f7b0ed46c9852d1dba075c3f4802f19e613cca0d885509aa15b482443b5876a3f2c70943b5904e020c73e85451fc2372c9c88541027a088c0368523067e13cc1da805f130e38e40b683f309311b0e54d81ef0d851e1e8bd84eb09e643ac04146818b8a06220bcc03f02f1154e29d8f9c87470b541d1801501160a1437b8f488a5714ec4299191022510f62a08f5c85cf014c296803709e6502a10ec3f1053e)))) (q (q (ReplayFast.packedGroup 6 0x36e24281271fa902161e084ca80df02145078085123a25240158017003e00a44a283e70db61c4447a88af030e24b40378917127208c42ee860a80df24ec042891d01c6036c4a4822d1246061c4968921128a1b6c1f3871111da225c0378f630eee08cc4ef892d128a24a438d846d1cce49e410e91f7126a088c07f83bb06f108ce20f8425210624a20c3c94512921b6c042891d07ce1c444758f4101b601bc3b7894d08fe246c9ea89291242140c00b8186845b0d04496876f129a251423e83e70db60d643884187887e10541d440f789de0ad2071c949010a247406d802b002e007c014894507ce3cbc47588ed11ee3d0444b8efb030e229c49c80e30ede253423f891b01ee4f5449440f79292036c3b7894d00de03dc04b873f046503de12f808500de107c07b822d04ce1b3420c40f7890a005c01483eb073e0e7426589470df21a5408640e3805600a400b801f1272097c042891d128a0f9c4a4806f125a1ddc72e891b094624a407b897b01c6248207bc25f012e111c49040e38a06005c39584450832028c18240db8efa038c06d844d1241036e06d80e307d60dd4042806f099e132c1e3871f137e1bdc8cb40db9242021413280db00de03dc182891d1292248c12f8293114e251207bc0e304ca0fac06d85031d8a0e741d080f704be1b6449191e91289099607183eb01b6038c04284cf123a25243b989450f0e396c453865504be515207bc0851239036e4a480e3010a036c1f58921089a099432040e381c6252413c808501b6144c014891d128a24949fa88ed1242225c07b88c701ba0a044c384c108a610fc48b818d12520a0c2e587b88503038c07b811792821a7c2aa808281ef038c042892101b6045c2418925129201bc28a801f0a16107c13384291252420c20a80bb01ee187c19b40e380de10cc12f8949128a249407189130502107c133897b085224342408928850310cc12f8945129209e4042891d124a038c489909d11ee3bec4908a0f07ce01bc2678097118e0d0c32d82810eea24b472d88ff12450a0628985030052261c229843f122e06349eb82808687021448e8949128a42744768f1911d63b6c0158017003e00a43be89390976130438940e3810a24744a4909d11d63d040c3834311ee3bec4768ef312420f9c492806f08f2025c46380e3027a12ac496447980de107c17e446f801a3682219c085123a25244a289251dae23ac7a08187114d0d1e34c8d58856b13b467e427d8dc210ba133c949124a10cc48b422d923a2494133893c81b724744a083471259021606d8949010a248413e8640843b007c285822c810b252406d84cf010a1b1c3188640810b11bc23c821d00de120c06d8017003e176432782b5010917664a480db0c81111e2818017088e028c17f42b5853e145400f850b01ee41ac96b82b488f3036c3b980db08f2252226fc30f063a367223cc5550e0e007c01580170052248c4a08939128a1b6c23c82a3127e1d7c33a870d11d623d445b88af27ee24f426f85430c9e24c226fc4cf099a324c30486d70bb2266a23cc9410a2a142c34786430cc90a8e26782a288df036c3be4441895e0c02217c3dd250509e637386db12dd08ce220891681ff00ac00b801f005224b449c82331225036e07f80db0ede253206dc0ff12921a8c06d84810c9a191c037871704f22c9c49f893d12461f0433d8fd10ea909e6037827881b703fc326876f129a10bc4bc897701b625c2217c64d01fe1dbc4a68717128a24f4494847927ba236a13cc01f0a163adc57886a320d508b6605833681ff1a8c037801f0a1603fc75b8af120d503fe49682790d461934328864700de00ac00b801f00521bd44a4893f1262251449e897507c61c4447588b7066e248c14d846f04f60c4c26f8937127217e448d822d24f2220420f842f049603fc12646f58ca224c44968647127e09e426f8949128a24dc4ba83e30bf21c4448d88f71df6397449d43518eca1dda13cc92104f224b44a4892504be54a44a2406f80de0cfc26789490d620b5c4a286db0e1a23dc77d86410c62248437b835b06a22494496892307ae10bc47f46418cca25020c3c4cf075e0a4c14a8787124624fc4a68e590ce249fa037c9490d6225044a286db0ee62844489806f1262061c32086658cca24f20c3c9490d621df43b98945067e24743c38a131246142c00f8eb71422244c25984c51282427447583e70dfe06fc28a802b127e1a3c15786751762061c37a891a94270d4c4904787899e0a4c14a89231cb624fa037c945123a0cfc275806f0f0e0a4c4914a1192921ac43be84c9098a12fc0158029002e007c49c891d1282251484e88ed1e3223ac76d86db0a06142c9938a0f0e2624c42a1909d11ea22bc50847138b3a166c49a89370bb2052c992891b01ba1c4a508c0830e7a18224bac4cf0db21b8c36d863112e91bd63b98707099e1334a2985a320c61d7c31f86d70dea1952507c017003e3b82505c1272985128e2368425094527f66a3873d1a8519f60d2867c8e3f121c38f405b832a016a4fdc037216d13ce73e84f28a8b39f42a2461d807a135a153c2a70c3927d602594a8865f0cbc7c144fd89fa47ea1c7c375071d186601f861893e714c482049ef8d32532a4f5c505292119f6758867c8c0714a430149e7806650ea20ec035083926ce44694a08f0f133c4d940e3883e) (q (ReplayFast.packedGroup 6 0x361a03cc2e700f200d429484f10a82003450494230c52361c1bc82b480f30b9c03c8523011e306c0088541001a361c1bb86970d322c7c71042e78d3e0b9a185c011163d0b9e29484f11469033e02b852909e217dc9bf929910ee0ac4310925880f30b9c03c8d411c3e306460a84f10a82003489e80cf1b0d01e629484f10d3e49bc235887710fa21d443c870314d63cac4028f6110be14447d29295169e351c1cf80050066348c1d4835b0cd619a41768bd1105a0d3c03c87390e6a184c18585ad07c2047446843a99ce61a7c834903f2a6a344c6a1936d01bd0e7e937887714d63e946a38b4f0a5221d4402869f08d64dfc1ad8e7320d254d468980df25120fe4424439d84a60eac881435b905a16b4795882d0cd619a42d7835a85cf14a4278854105ce00d40b9800d1412508c3148d871c420de694c83438d2e14aa173c2e709e215041a18e11182a30640068d8706e238841bb86970a7627cc3b084990a56141c28b860122624eac0f3866f038636fa1bbc037183230541b9c4f1054617da1b8c52909e222aa1adc73915f50d664669298868700dc34f82e709e214a42fb887510be4a5402b88790a2201cc08e887710aa4dfc15d8f27280e15bc27f42e78a52150470f800d24de3f746c642b789ae17f442942b5806a13c47108d8f1d260adc17387950232410c26a42af865a0fea156c31d110607f2154c53b09321d8483183fb097e1314632895d0e9e164c2e842a380a614b443a88791ce6144405880af25aa45a418c8315023639fa150cb090a910a462a0805e850739f402f8cee81c30c3c15b80e08503420c3bd427986e20dcc3bf410784a63a9c42d88530f1620a4083877e81e7065c14840ed8d361562001c0f3000603b2133c05d0a623e84001917084cb005c2489312848701941574233a85a1e147d2422d8c0e43d210ec4f10671061ea5f939e8307435c27441298ebe1dca08bc529262e390427241098a52200c2a34101a106063207fc3bd20fd039e2d890f681c736cc04b81a51bad02fe0df8bd711122f0204fc3ff1f590216189803d22b501be1ec86ea80570eec1f693528053484475f949a803f1c6c2368f4a802f0214496801700de00ac2f48935099e13343a38741003e24941eb8029084224a41bb81830dae246c385893711162512014c06f002e1d043a3874b005100ae00b806f0a26140c48b85ed0de21d2c3a0801f124a10b4014c0bf0032045c0df401f80de005c3a087470e96133c26683750dae0efc3f9801f0b063bf200fc5130a06117478e401780de005c281809f0146144c285801f0ed603fc04f801f00de140c00b80a3014a1dac4a68085125a117c4a286f308ba038c3a78913126a1c5407393f2803f00ac0148017003e24e4042806f0aaa040449283750de626c43bd4101810a24b44a0810900de005c28180a50146117c08084210d3e020a04fc09f005600a400b801f1272021419f806f021224941ba86f313623b62084c085125a25141f1806f1dae23dc77d8e5d1162246c4948183122e08c421684a6820301bc494894122860d1449140ff84ca060c300409f924201bc04f845f0601038e08480e281cf11cc9ee409f810a01bc00b8029013e093c07f86d90de21d2437786f322b2122c4a7896112c625a44ad80e70c5210ba07fc085013e03fc127810100de144c28589171f3a133c2668743030e1b5a080c0190aaa309204fc09f010a144c0158017003e00a44968917127208c40808019037651ac4a08555184a2b5c34f894b018a2f5a080c06f0a26133c266850b1f3a1d0a04fc06f0a2600a47a9809e817f144c26784cd0a16087204fc09f0d8a245a04fcff5122d021605f806f0056005c00f8029126a0214111823302024fe478a891301ba25143b883e9128224e435c89370b2e24c42a1809f1e5d04060158029002e007c03780bf126a04043788085045a24e42e5892504460ecc094423380de1154490422d802e13340148f210b11021603780bf126a1bc408089170a06005c051822d010a1144492841f099a1d2c4a2858907ba03747824085899e13340c382330dae0edc0424233877e0f2c265422d8a06005c08080a3017e01bc28984cf099a142c19f84c9097e06fc49a89170de2061c10ecf9d0dad061e28980290e521d040c68ff48203248403780bf030e24d4080821c830f01bc3b88233017e061c1a98935122625044a2892327a20fa433b86e11249061e0378457030e08b41338233099e133422084cb103e0efc1db830513321b5c394824284cf115c1ad8441120508ce037876d129908b603784570a0608b48e8823327a21db46a98265929a090e4928929054204a2119c0bf126908b605f806f126a087637880e2830f08fc121822300de02fc49a891312364f4437880e30236249406e83db028e1f3c47b81299dae2512071c4cd0bd2162205fc0e300de1dc43b68941129a25141f386df0cee0aa44918929090602fa071c56d00de24741f880e30eda0a8c0c389410ce615544a286df0e1a23ac47988b71e82236410e893d0dde193c037802b0052005c00f89390eda19cc26784cd1262150c64b8c930d42167c2d487430dae0cfc1568129001a1ca42428241128e3f5210ec2a3127e01bc3b6894d04f60ebc3ac41878ee201ba071c06f0ee224742b685150a16038c34686430c922792071c76d00dd) (ReplayFast.packedGroup 6 0xbdc1b14419808a0de420c8e1687ef04041eb83f1008a0fdc21682f9042e50f405281c90a02141406f84ed054a371c0899130885b011427684511c4e0cec70c8419a23a0bdc27d83a2882b0c1c34b9266854b0a94a0743f788ae38b21ebc3f707ae0fc421683d708320fc2073c05d0a5a039a1fbc3d707e20404022801107ee306c70f809706f2384416e841501be171447084fb0436452a20ac52d29610fde4d583f087d31a5c4f943d787d20f5c20a43e982020fa420a43f18506363408084ed07e20fdc6c78f951b1a13b402283f71b1e14a45c880111b121cf414894b10542361406f869705aa22d417b836906c61404282850713a21314259895d1d7a282c87843f79412503c6c2887710ea0bdc42a95352262037c4a98d6887e30a0c2768d8d1b0e0fc4220869f21b6518495a8d6887e30a0c6c384ed1b1a14a41f88d8882030a0c03c8cb919da0404677852d09da26ac673845d042e33242ba804122623c9c34b83f682030ddc673845f02010dde296837688fb148c0478b1516362c64008847984f611ce34b8b1e88bf115c677837919ca13b435382d707ee44c466481db026f3fcc269813688bb32e4080cce90a5a2c5458c84ed08ae33bc1bc8ce5296209ec06f869707ee44c466481c301a2206c28085050a0e040408a445789da1142229d48f13d61d0458885ec84f713b4228805d0a525184933887710ea0c54795882d10be19a433585f5261e188c313827b0e6e1582228c7fb2456503a223c31324cd11063f68d84886713b434f888928c2361443b8f2b0d3e19a4310889e87bb26ac1ee442f8c662b0a1eec2830a520f746c784ed019910b670f84ed085a037c217869706f23844580850713e510be276946110ee21d442a8e730b8a44c490691471b7d10b62768e1f0a5216c41bc8e11105a31d43d78dbf241a23f40f7911686f313b429494230c52010c1bc44299e8a1ebc795869f21ea43dc2e7866a88331a7c1868f451ed61ed21ebc3d713561a7c29482831b1e1064276896703b6539c43b8d85100a215417d8ad316ad0f5e14183d6883314a46c78d690d3a13b44aa441589da0a0c6c3805d12ca38821fbc4ed0a550fc634f82a087d30a0c1eb828307e213b41f443f18d3e14a46c48d8f1612259a1f6c5750bc10fae8988dc087d33d143d787b11ce621544318875261e4c6c2c5913125be05846e343d78a520f5a1f3c6a313e50f8e83492170f5d0f766c483771c4d0f6e82a90e687af36347168377a0d248ac4b3428380f215041c48e7d050642ec007805106ee33b42918fe1255647e445a8cc919d2037c67283b787fe031c129803f28690dde03c83891cfa150414190a300220ddc67482f902fd0dde29494b10432037a0bdc17b05e108ce4009052823f52c406f40cd861e1a7498d811f10ee3cac402904d1f69030601b80570e7a228c31086270c462a041448eb704a20c1c17690b9100e16bc2d685b110ae218c3c186bd2262033494a40af8b62432a03cc0c100f202bc11983b686a70d4c24c423389e208cc1bb83bf8d4e0f5a119cf95065a1a9c1df82330c6624021dfc4f10676350a1dbc0af018201e42788a09076d009602b85b910a2009451b429186763622057c079052203041df83da804b07bc2c580af004a4a521edcf950d4e0f6c278833a87b713c46c483d78a56508a1dfc07905220efc06043cf8e1244aa0bfd0bb001e14fc353817f014a141c96b43bf8d4e0cb42788011284618a441c88530562217c1b3942d0c66398c3838f5a8523030403c84f1052228246c783bf05f213c4a1186290232214c1588e731ea90efe278833b1c4d0a46060803500f2015c29484f105220cec0838e2701be0be40e48ea8877b1d841a743b791e235221bbc8f11a250d5e24c89f307f60d5c3448f6686e74f0c713434f80ae39cc42f92fd0ea650b2153c46b053613c49bf83cf07ca0fda060c2a7006e01e419f84f10a82030402f88f11a262d4c5a7869906e50306153834f06ee01e418d8d490d4e03046898b5509e200444f981278a36141c58f40c186361a9c7f6832f065a14fc471902916aa004425984c51d820304a2981271622168a1d7c52909e22bd21d4d1b901810dde03c84f106ee23c46a38b53169e0dc21bbc079006e14a427880110636351c5aa8d490d4e200c9908f3b07f61ebc183832d1cf2344a112c52909e217dc43b8f3b04490d3e15380790e3234fa153c2a700f23c2c1a7435b8b72154c58f434f854e01e41a7830b8d32386434b8c130a46023c18542b5856a4dfa153c07906ee1a6403c835b05ae0ddc34b82f709e20a9c1d483ab075d0ece4ac920c875f0b5c0088b9105510eae16b9063093227cc63284bf0cc21d3a1d4c32d06c50a9e16b80370d2e013417b833f00ae13c40088c35185e30cc1928d8f054e188498284d702320f944298e7312be4bf2153c2d705120a9c32a432585ee14f49c886d1064a0da21cfc123073e07ea1bbc35b05ee0cfc16b8376873f1f7c447858e86ef13c429485f710ea217c94a88790a2211ac0268057006e4a6479389fb26fe18841f2811d052a0a2415e82510ffe1e3c2e0814686b713c40088c13069e1a5c34c8e1909320fec262832d12ba36142c9890913e50d3e294803709e211ac9bf9299056b18cc909407989e20b9c03c8d411f260b9c03c8d41183230542a0800d135a))) (q (q (ReplayFast.packedGroup 6 0x1e207cc0f9095611122acc1c301a23d4c4d044458a8227e43928d6b0d86364207cc0110fda181c29492c50e4a21dc4028529162e15042b0855901f214148f184451b2635ac6cc8b9f0d811116022808f23c62e546c98d6b03921b0482c80d10dda0fe410a929b05e2203c00b83d31e66094478040f9808a023c4fc8b951b2635ac0e486c101a202a41fc840d088a4a6c178810b214e3ccc12880f88ac321dc2948fde8ab327e46bc454b93f23662266c4cd0a95154e17c81c92879133602e860709da1334021929d233a045c43b887503ee2154739885f09aa39e498786b727ed152e294854b10ea39cc9c9885f00ba181c27684cd0086045c2a6930f0c4a09e43818e890b5e4e52296c35700f214b44d585530aaa1a5c34c83791c9613b4246833b05c60c1c9d78e508aab14a4276886a8aa738c427682e3008a114471f86a70a5627cc28380a522be0be40c88e37134637e48e88dcf00824c322a3c621085d150e259897e8a5b0d5c296854109da27e42678a091b5a0b8c35383ea8a5b15044fc8d968a3b09e41ce451b8f5e106228ac32d079d144e39e8fbc89c31c0c38284e08a072f841ce44d383860f7606886ed07b911f629d92d91f3910ce30094530bf50d5e294807909da0d5c3038725253a21dc43a88551ce6217c219805d16be1ef473c93930bea4c3c0f781f905361c0c27f94230a0510ce03c8357253a21dc42a843328464a7443c851110ea217c43b88550e4a181c19f847d0ce2132c6658cbb13c6505466c44cb89da015c01b9193285a01d450184d688fb4a7443c851110ea217c43b88550e4a181c294854108fa017c67c8c5118aa497a1abc079086613b400884d306ae132ca3093170d2e18a45049423016e14ac68640b791de08ac05b450b90c64a921abc4ed067e33dc6278c49189a00dc1538e3f0d4e14ac26b862106ad0a9e02e940f0d3221d49338e73054e4832269c4ed0a5201e400884d30a16144c66186292846015c9828853026a217c29d849909c61d8483184bf0b161f9a289c6a709da14a419690bb00a2019ca11885310be13943198e630e0e1d8c7ad908e8a17010c19f84ed0c522824a118c9d1932343442d885d00ae1e2c3cf930500ea050c09d82b30739134e0088541189e365c02f82af1c7d10ce27685290866181c392929d10ee21d442a8e7310be12ac269805d16be1ef473c93930bea4c3c0f781f905361c0c27f85039996493c66c44ff806e464c9a58279230e052a269c8550a8200342948cbb1ad600dc8c9934b026a15b44fa8fdf1af112ae265929c88fb13b46cc8cbb1ad60a9401b9193269635e4220c135095510ce219867108820de426744418a8200342768cf71c6225b46cb44338a82003425184ed099e017423e84cb28c24c5c220843309a61e5c3ca822b10aa39cc42f85fd260a2ba49a544cb90ee2154a11447d89da133c06e847d28c24c5c22084cb09a718a447744cb8456111c26589fa899f150400687ed1b3d02f600980bc899b13b494e80432471132e2fe8794897739443fd8da4895715b44fa44a795fa3802251ce3f1c620ddc6cb448b9b5a111c8ce447f8c66045a23ec4ed008614a443b887510aa39cc42f84d709aa4e4c987862b231d117e2d8921688bb13b40b086a91b5a111c90687b110c6388c987444783de07cc9278e0e8883343434e8cfe8867015c74992511bad10b60ce80de873f0cac1b18367095a0c0a190c69900ba14a4a0782a524ce21dc43a8321242e39cc42f85ad241a0e7c271441995ba483200bc01726250fde00b91ac81f3005c07c43f1802e3dba1f4c01721fd0f7600b909a81f7005c07d43bf802e46321cdc0171d310c2e00b851c81eb005c07a4271802e09c2016c017005904ce48a8f7c80f304cc03c42ad8d463a548314133863615040068fcf0d3e3f5c6c341018d3e04ca03cc10100f215046538f17055a0f741df830b05aa0bd42a089f91a2614a41cd83071cf21ebc3d8882d10c616ac924930e87bb04042a08f1700f2329c156830b077e1a9c16a89f91a2613ec9b991d70c6618842fa88611e56215433684d713fa01048078d22877f0c2c156854113f2344c1df8d3e86170c2c6a4434385aa012416d86c326d200748b18a80861715044fc84511a250ab62a089f91a26260c6a04291860e1e42113c047044d0a0e53588050da905e616e91d681d70b54075410182020d0c14180792556148c45a8fe10a520ab48bf80df05220174276817906763034608830b04f505e66e08179025d0a466c284ed05210ab665c8ce919ca017423e82ad19dd0f5e34e8446868704041a183d707ba005c291915f03c20fa48bf80df011e0ffc87f84ed083613ec4f843e99356025a1eec3d706860a0c2198d8687af0404291834322be078414183dd1b0e115c7104343850601e465c89ab19cd04061fb8101008a0f5c1f8834305f2085ca1e80a50392140428280df083216c4296882d0f5e39e41f4830705aa0e6a20cc3792156385a1f5d06309f63a521a1c10107e20f5c1fb834308590fa62768379022654c21a1c41909da14b41bc83eb05ee0d0c70991d10542141c1f443eb808a106405289530a02141428384ed0a5a044c1f583e905410d0e276852d1c2636f41508343226110b608083f107ae0fdc20c80df0b6214b4a58882d0f5e21dc1bc8e7928c2384c183869705aa) (ReplayFast.packedGroup 6 0x13b4392929d022e467443b88750e0607bc0fb81f910aa39cc42f8e79261e0a6c27f8ce3249e3352223c44108ae13b42238d0d05ba11746f280411306392c17b88b50a02141408984d70c42178a223c54b006e37942458447016e483431387af0f62215428885972695110629485630bba1a644f7844105ba184c31282f70e4a17446b3462585ee0cfc4a990db16263fba309c60726ba21dc392861309fa35b2309c52913de1a643048d7b044e2c4c04b422783860bec11346098c0e4d742fec87709fb13b44028f2b0d3214a4747882d0cd600142e98f2688831a64294860726ba21f44398a5910f2144443a885f10ee215444e89ef0bfa1a64294860726ba21f44398a5910fe1fac43c851110ea217c43b8855113a27bc3928237196a2e0c1b8423789da181c27e8cb70386206c282924d03de04dc65f81b1093e110411b413785ae04da27ec4ed0c0e015c9a592ff0ada04d474289f5171235f427e85128bfb181c29485e1162e144c65e8b9709f9178627687250bc2359c6b785f9839217a617d86e48bc3013486d8cbf233635f22eec6070a521c9494e8d7510ee227479585e1198a0b742f48da1223a436c2ee8da70b62144a2f4c69f162e369c17d839526ce19a22f0d29d10f2144443a885f10ee21543928d7509da181c12f85292696132c2b68b171d0a369a2b1cdad09da503c43b8f2b0bc20b742b18d9f05ee0e0416e85e395020b6a2b1c4ed281e21f47b08877100a3cac34c804d0ac63a3c3348da504a21884a9c45e189da503c43c851110ea217c43b88550a52330c02b803726964a544be92ff09ae0474313918e8ba3154c1a1427584ea0a2412e85d08bbb35d40e18d828ba318fc56145cf8d2e4dca2c8c5410b9e0032192c0790b2203e41928541099a181c12f8541253a0034a88887710ea21e419f8cb310aa217c28884ca8b2303e41928541099a3592077c00501dd158e34e8b62864b01e41928563071214a42a0805f1cfa1c9494e8cd510ee50547ef8ce28ac70c942a0838900be39f4686432580f20c9412f83890fa221e4288887510be21dc42a86070a820cfc02f84ca864b00442a0838900be0b5c64f8037075e1a5c19240f980f203e418a8563002216442e887ed0b7214ec1bc8f9d1a2e126480183fb0bb313142c9895c8ba31504006832d13f21704055942310ba1e7c429885f10b61e2c3f6804309da19c42948057286201d494a814302760acc382851c8b232d743b090630d46400c29d87470e82164453d86d68b9f0cfc265459789da152c8b4822b027648348c78c2a8ac70c5407c807909da158c22884ed1aa21fb42aa8d590d2e0cec1cb8d5e8ac713b42a08563099a282468a456389da14a42a08d511a3e18a4a1189f910a62174659885f0f3e015c982929512fa04d42c58f651a5d0dde69e8fbb1a5d0c5607c8377062915863e9880515cd077629d85b91f3a148c04783e90cc207742b8826e8a07065c4d1441ba1aa42ea1bbc3770022106c28185548837148c04780110a8216e41f4853b1f3a197c3308b112992460420d856106b71a9c1ad456185fa00346c98d7907fe27021bbc523011e00441bb45038d2e148c047835a86ef13b42dc853b26b621d4a30869706b50c5e3518b1e854f0ddc294869909da503c43e887314b2282401b878d054d0c5607c8079002213b4281845109da01742e5852905d6158402186292846216c42988571d3e1e2c739885f04a644247268afd272617d4987877f04da0bc48d9886906320c54381856307b21c6c18b456198ae3f846e880410a9633e402284fb0ac21a5c34f8e3305c6452c1e393528ac313b429494611e4e21d42b68e7323022bf46fd454b80ba13b4928813d0f2e1e54982885520864b92281c4ed0a4600442a085030d32503c50488771e5621547f084cd19a635aa281c5410a9618a43f6942310b63a7c2378fe10a06158473e8d7525561f946d345619fc218a466a85b90f761f946834503a84621743cf885310be216c3c587ed008613b402b942d24a250c403a8703028604ec15985028a9713b429485411b32315c2a5800d19f23f8402b8dd124a204f43ca930510be1884a1692950c66162c9c88bd31b46087c72b43d1a08621d215bc04309da0adc1e840fd853603f477b8638899b017c00643d18a5213b4021929887970f441e582211fe112ae2768529262e464c43b8875026a19e2222cf6920b503e603c8445099a03e42b084ab0b2d170658183fa8b2f01744fb8d330c0e43d46a586a70b8a181c02e85410a4a0e6c2768725233a045c3308d2503de18cca2b90592106105c1958e628ac301e426684ab0ac10d1e34f83468b1f47646594561888a01e4266860701f23544296d1cf26b9133607c8445099a0de46a744cd81f2353c4a88445888a03e403c852d0a8227e403c844501f21334296c4ab1a29133603c844501f213342f1852d095632a2296c6710c0e1f4443b887510f2215442f85110956132a266c5410712017c2558d50888b03e400885411a3a11144fc8cb0888b353c2788b791a3a133c50482af1ac90d5e7ed887b23e103e603c852d06ae03e422284cd0ac115662ac850523a1158602e89f70c0e01b42768725253a467443b887503de227442f930f0ac2163c1718553025e127c0a5889109f61ff415f89ba8b1f493c6e445619be61b0c6d84445845a)) (q (ReplayFast.packedGroup 6 0x3dc408c84ed075639f42a2833b19ed0eb608c83ad09da025408b8541082200341d7441184460c821d7c411075e28246c84411a81e21dc40282a50096025408b81cf15ae0ebc65e8b9d1af62b8c2828512875f17f4a0743ad812a045c27682b38a821144006940f10ea39cc6cf817317f6033425d4119812a045c29484f100ae046419f8f71042e0eb41d78411015620ac01b84710c52508c982883d10b6214c1f282b30f16217c94a8705023a1472238c12f296237ea208c1cf042e3dc42788529006e1044238942310aa506a238c2171ee204bca5885651bf510466d3833b1b310ebe71f833b1ca10eb604a81170d322bbc2db43ab88a205ce5048d9682331504006817300ae13c404a8117044603742948bb106a609fc6d083ab1c6618a4a1193050232214c1f28e7310be39e49069295285a048c3a68ef4875700dc2948da109e2073c1ab85651c0616c4a588829223e214c17d8b5686af00dc27883ae86a713c4725896d1b5905ce2a0800d09e2503c43c851110ee215402b8095022e073c111804b01ba0d4c152815d064205cc8068d7a82e713c4152940f10f2144443b88551e561a6402b804b02e640fc01b903926fe03441588d791e7e35f21a9c4f10a52503c43a885f252a21e4288887710aa1a641538d9f006e135426b943126fe1ba4992811d05761f22154c9831b5909fe154926e815f0694057413780ae00cc09e813712f908ee310837d265908de0668d74844f32fc11c8d6e83f31aac4804117800201e411384ed0c0e13ec506400181f2045c000823700f2089c02e86070a5215044fb81f906723294392929d233a328c43a81ef28ae217c29d85c509c641644d241f980ba181c29484f10fa2488c43b887503ee07e442a8e7310be39e494a942d05361c1427f423780f2089c94e8079044e03e408b800110f2144443a885f10ee2154303867104be14a411b8ca109e2015c4be84cb2862343c58b8471026a34644da8d10846f21e4288887510be21dc303825f0a5215041c486a7065a08dc19c872519463f7c65282190b324db472f908300a211fc731423790aa181c3388590844f03e408b800100f200441138d1d046e32c416e823b10ea09fc27686a716f227cc192d3730d120fea13fc9e91aad08ee68e853b1ce62bf469d85c509da4d6a11bc0f9022e00041138d1d16f2004427882370bee49bc34b8d5707560d4c1fd42379a3a13c403c805d0a7614a443a88791ce6217c2888afd241a4a544be8d3b03de162c69694570b8a181482c9082844f03e408b800100220e241968b7907f50006113807900024a74294887710ea20b473985ab083105fe393868108220364a4e914e8003089c2948079002200040bf88b50a0e140488e819105aa0bdc303804d0d4e0c941b492d7092e08dc8628e77026a13ac1ab823a846f0074031827f050905fe0bf929d04be19c419f86070a5221dc43a887910fe227442a8fdf10be14443f584cb160e1c9411b8cb4800313b400042a98d3e0aa2000c22700f219c400884a70a5247c443b882d0b563f7c402854113f21c940008d7b1ada2e7428940018a5247c443b882d0b5a16bc7ef887510be201479586070d3e2c5c334866b0c4e174c2a6800500020bc417684e508ea4f7c38183ad1069129e11380790a5247c4303867104be129c34f88790a2221d442f887710aa150400684cb1979129e11380790a5247c443b8b131fbe21e4288887710aa150400685e0855314a443b882d1e5619ac2e994e310ed089e03c822705510a8e9a58627208614b2113c4ed009a004415182dd044e1a9c19288b50656140428392d707ef13ec8a5422785ba19c411389831bae01041e886970a564c321e8c041075f14a42a48f2707a24a62113c08f130614ec113869713e6141c47e83f7012e140c7004227930631a463685290a9209ec43a80971ce6089c25342a385460bdc35383aa869f00dc1d742a38ce20a8c4c18cff0a96375a151c25f21b619c44c18c6d18d233fc04b803704f60a8c34b93170a561d8405b84d5069e189c296c7950b2d0aa6026801105520b7429682f71cfa1a9c1928baf06560c9c1a190ed1e665092296c2dd0a8227e46cf869f28c221dc79587890cd1144e026808f0386034436e849fa9fa1bb41fc8f3305e20944016448b8d3e518443a885f10ee20147958529105a19ac33485b30b6a1b8c31194ee8553117417b82d702fe2ebc154445d8ce2111e2a0800d1986367c01b869f075d11060068d808827171451b432585ba0bdc3538362845b170c330830a82ff0bdc0bf41378f7e45e208bc0f900f20044192822d026e110408b86070a59045e02e89f70c0e2dec5c08b7f1a7a13b4392929d233a045c697887710ea07bc0fb81f9009e034444e88551ce6217ca2b85c51cf24c3c82c829b0b1613fc6af8cb3093e144c16e856d0b5e15ac74484fb02c2163430890652596104c36b444188ae359209bc5291a3a347c303869913de4d7427687251a2221dc68788550c12345c5898d19038a04da116c0790882111c303852d0882111c5d8805d13ee117416e860709da1c9494e811710ea1c0c7398e79060e08b46dd8f451bb20bdc2a983631bbe1a5c13d422da53a21d47398e79060e181c8ce81ef00ba27dc22e82dd009a08b424582f7223a254c86d83630746192c075448ba49e380a22ec60700ba) (ReplayFast.packedGroup 6 0x299c4208319095210da083c0c1004a0072060c01d00f2075c3f480cd037e148c59184a719e211440608d0081c701e4071801d03ae1fa40668523023214a42a0817325563b7440d802f028e015c7e581071ad505ce0068d6c81c7007403c81d70fd2148c08c852901c64aac76e881b005e051c82495052835051e667833b1995038e00e807903ae0334291811901c642c46ec40e380f200743f480cd02323334012c5290049033e767905c819b14a434f854910ea39cc43e8f6110ee20ec4028f2b019a0074067814700da05cc34f80cd00f2051c11c833f01c505ce9e1804d0d3e01e419f811915fa082425091a9032e05ca0a3c147003a14a434f854910ee3cac42a869f0a46334a0a3c33f01c6007406685290d3e152443b8f2b100a20ec43e8f6110ea39cc0678147278601e408c854115fa07ec4fc8d6e83f7007406685290d3e152443b8f2b100a20ec43e8f6110ea39cc067814700f212840fd84fb088907ee34f85290a92033403c88751ce62bf400e80cf2786046411b81190a521a7c2a488751ce62bf45c18b870ce2122a0a3d3c30d3e01e419f81190a82051c0fd8cdd001a3e2c1868cb683f74f0c34f8079067e04640c98afd03f608262a0800d044d07ee026869f094246a40b9c2b10cd20ffc31082f1108610d20a3ccc715fa003465a4139962246ba067c47f019b14a400e81d70a461a7c2a488771e5619ac399905c81833fb422940bf82720e7200ec095022e02fc85080bf003a15040608e0113061102060c541001a013408c80c11ae6367c02080c70d3e3edc1d68447019e0bec0668da48183114406083571f6e0eb2060c25f0182260c725822302321a5c7db8cff0212182c29583bd0932418c456934b0f2a3c5440e85770b9250c41c589ec818304644c18dd6817f007405f8c031bf230143f68a091c02383c10483791b0102fe00e80bf067e06fc0a380c1098605ca060c119017e030419f81bf02ca05dc6cb8e3f189e08220bbc0570082031c111942310a6217442b885f0f3e21e498b942d00ea1dfc14a82550c7248d445f416582ca011473e93750541059659b8d0d0412330a0a3c01d017e05941538a09028d059608c801d017e030402080c702ca0d5c34b80e721f638fa0b2c119003a02fc0608041018e039c0a3c08d19ed039e02e852902ed030619f81bf1b9e2f7c5048de504120de46b940bf8a82003406080bf099e365a060c541001a19c450484a2817f260c71883791c95007629480bf003a010489885751e4e1a5c34c869f18ea4284265401d817e013408c8529003a2ed45dc80e305ee4dd445a8db50a02039c66382d7028e03046b34147854e36ec353922e81cf02fc0718119009a4dd46da82f70a8227e46b38bb9176a07ec13d40e3823215040068db31306359a00ec0bf04460464294801d01c60bdc16b814724525182071c529006e0a9415d8541001a37646b683570d2e14ac9a584d71fbe08ba00ec0bf009a0464294854101c60bdc9ba911d01ce00744fc94b11add007616a805d02ca007454082850dee113c1b4841506bd07ee16a81478d2e48ba073d4b1199d038e05f81190a8200340718fb71969038e2d880bf023214a40738bfb01c64d5404b40bf844614a414d8057006e02fc898857510a621747938e7310be1e7c34b86990d3e31d497f81350996048c26487cb03f502fe14d82230232150405f81471b622eec3f68a09284636cc6dd8853041239cc42f81231acd051e294803700ae088c2d882a513b61e5c43092ff00ea4a54a1683e5052a04740a387c708f722dc76d86ba85771a7c15d429b844614a427f8041226215d44298f271ce6217c34b86990d3e06fc63a84cb0246132463081fb1cfa082467141fb8932360a091d20d1cf217d4987847b0536048c0fd92710fbd132e2a0800d099635ea27fc11909fe14b40468cc68a5b16c408c85290a3a332c02294b126ea372a28ec5292796508a27fc1190a3a13fc6d887ed1b6514762a0800d1ada1fb46b544ff854a16c408c852900ba43dc6e483791bb108be3d7886110ee08bca3044cb8a56380a0a9c1530422404a25dc6991e4d129e50483791a0104667f0811888ff025407c4475837a45521d6c541001a33fc4c18cc287572af473d4119812a045c0e78119287a056494f815909f620fa08cc095022e322408c42df806e4d2c16f941a86b332ec19d8cbe8543365c19d8da4823313b41ac8119012a045c35182a086b30eac04a811702320d641d64471801a32f222ec53b0d461d8424c861f208e3dca1d6c5290a8200342b284991af61304a58809686b313b434f83ab012a045c08c85290a9221dc1ac83ac875f08047e643ad8a823f7c00693e7196d0d6613f83aa857714a42a4887510be4a5423588790a2221dc42a803728624dfc08e82bb06b10eae08c8095022e1174276898319fe19c41a78697054327cc2838ec4845b14ec116411989da0a8404a8117042e3dc41d58119011a0aa667c833b1a0d0a862a0800d09da025408b811907560aa429482a11306340457185010a0a044ca118e3315c614140ac81cf17f6446c04b801b00ca52c4a7e88fb1c050a862948da10fda1a7c6cc8bfb0542369a154c5411c96343427689f905510eae04a81170d320eb47b8821707560ebc7a7887d28c10ebe34c8f850cd61cf4314812e87570eb404a8117042e))))) (q (q (q (ReplayFast.packedGroup 6 0x2df4261425580f200042a08255067e06fc261827b09e2023419c427b8d32503c43c851110ea21dc42a833f011a09e442f8529252a11ac31b80e704be00dc9a5943126fe0f9408e926884f300042288ca084ab01e4000838904f20d1c12a827b08ae345a13dc4ed0a52152443a8e7310be41a407382dd00920004294816709f6446c05e80510f26138c687858b25c615b450042558002095410ec5410439095629485491456095213cc4ed00020e2413c8d570822345a13cd40f10ea39cc43b800120d213f468e4255800232844258caa846f004c98a422fa00634720bac5af105905966598e7d1a3d048e428900303de162c615920c81f335bc2b28d7c81cf08bc07c81650002039c09190fd1aa1048e000822f01ce059407c823702e60a9c68a40e782ca08bc07c823704463d34073833f037e0004091415582aa082c8884123898643f468f40e7806a13c475388531ce6217c90681230a3a05d40734237845e03e40b28001046e0234654423782ca08bc07c817302ca0cfc11780f9037e00040468ca10b1e442418385c0845f0c6c0b241fb8d4e07ea113d29b1e65089635381e684130c4434741fb865a079e23e83fa82ef0b8c32c914a82e70cfc0df84c282cb05940b980011a9613b40008541001a15547538d170d2e14ac1a34173885605942a0800d1fae36420b2c7ed0eb600042a0800d135634520a0c74b20c504de3a580e482331a8c00e411382ce3aea071c6a3060e0076470851705d10006000801d0226013417b93c101c5044e04a80f9003a00041b680e2803b13b400e4025a6461ed200ec0010a4600940e581e7003900be44681cb0b7e148c2f6857b0b020efa00ec001004a072c2df85230be21d2c17e93991ea50006276802f012a00740008117020f06f488e4001812a045c2a0800d000200bc08c8529020e367c6b9869f00821524793887510f215b442f85111f6e42941d64107805e3edc0008541001a00741d682a727ce0d4a000c0950002045a066c05d0a5210a2000c02f1f6e03340178095000244740de80e389da0092066c095000213b4111801d1056033407193e7020e2e5c5cd8da106e232f2083c529020d038e08c8cb51ada00dc34f8224819b05bc111852901c644c42ba804110a63c9c34c80cc81c704649f3898301c502fe02e8892805f13b40b98113005e009408c8095022e20ac6b98ba9175a2eac01f8137067e508c504885b10a621740b2878b10be1e7c02b942d286201d414a8141017d04de09b8173822600bc01280951b2e20ac08b411382e6044c0178095022e023401281bd1056508c504885d0f3e48c409a89fb27ce33120b9c02f004a046404a8529022e20ac6b580410aea3c9c34c93e71b31051e351899c8227044c09bc025012a045c01785410fda28249f3846e8227009404a8117105600bc08c85291ad63644083c57500821a7c793402f812a045c0178025018306f4919402f844600940b78119005e260c9f380c1054e392a060c0c1020e0c8489880cd10a503061908e32805f260c01780c10566392a083cdd90c520ada060c11901c6114401280c11a01038e2288dd8819b39cc42f812281832ef489885010a0a044a017d3e7004b0074291802f116a0334060802501c500be01280c1019a0074071810708fe4aac76e8137005e05cc0a38dfa82e705cc0a3c69907fa0ad42354137a5563b7400790bb1afa0cec6bc4107803a03340608025026e038e2a0800d1af50096012801d0a4622d406080cd003a00949e180970a46023c0718bf317ea2fbc0dd8478804b051c08380c1003a4aac01282a71bf60a9c0b9c33b1c11009600e8025028f041c060801d026f025418a87e92556336419d8cdc820f03040668df306f2038e2288e028183007406080e31e16051a071c0e30182033400e81472786025c2818107025f065c02b8529018e08e44be813700661a643cb879504f21e0403d885f13ce4a54a1683850e0a156c14c86170c7222e444c85b526a9038e00e852301c6030445a814681c70304111801d012a038c9e1831481c7033404b80c1025e038c294854102e652b42da85b3001a0ffc0c98b9b172e3684a07887710ea3cac4028b6727b63ed47c282f103ea07c414b873b0c2a001435e909106fe20ba0b9c0cd012e03040978193018e038c00e8523011e14a42a0847107fe05cc9479139060e07bc40a41738ce2088c0088b9b173a2e5c0b984730a9105ce1ff819310ee21d44028b6727b60bc40fa81f1052e0014191837f2121051e111847e825f038c0668107823215040b940e38182088c066801d0a46025407c88b50446025407c93c30a06025a060c01d0b9601e407180c1020e051c0bb80e30182007403c92ab0a46075c40d8529025e06741ff923b26a905de7a68176828f148c0eb881b25561fa47e58358820f01e400e81d71dba00bc0718529020e4124a0d856d10aa4b92083c01d00f21fa406092ab0a46075c76e802f103614a408390490ada12ec1544107803a030429180cd037e023c1ad40c18182038c00e80790fd20334294854108e200cc08390491f9615b425d8da0820f030400e8079019a06fc291808f20923f2c1f4822d173a197c58840c1820e038c06080330156031c00e807903ae033429182a701ce38cc1ab904920ba4f0c88f856d0e663b3c19b819d25ca0ffc42d88a314b6) (q (ReplayFast.packedGroup 6 0x91e6e9828080d70f141e1806b07e104ae0b39031048e093c25a8f3321e209c409582d886230c4406543398f5e02ca198c1611e7d0c96310817886471df4243877286431bb41d743198632358214dc46105350c6e0d48a288633155c6d4427f8d1e09fc774431581e2471c2f243118f6e0b2a185c4a1207e232c40b901e85cf056406642df861e0a0c7ec42bf8a6645da15ec33714b903162d48f9701890aee6b18255a27636aa117c22f1d9a024c185408983320222120c0e904a9036e12080da816f02dca3e42b782ae4342081c3c3020509de13b81be856b160c24e42b38a760e3a154c04907450a9e36f85c882070f3408142a59e6639da06bc0d70b290a8e25a84c702ce4b2a11bc23725a50a864dc82968537109c041427b84f6020a096c12d0059043e2c2810e8533009c9b042978c3e0ccc34841018202020a13fc493091e1a4213dc27b1ac206dc695427b837206cc6f04279847e0da2080d2370202358211cc7ad016108be3978416843b00ec603826d0ada3e32104d0dd11420fb2102c57511750536027839503a2053496841f9865612c41b2417782ce4a7a04bc3ef012d05a631084d882cb1bdc32e412f83de0c1c10440898a6201740444101834a34e2073c039205d02260f983da804b009472a40798d4e4532000c089000201e4387803100ae13c4073825f0a521e843d28a6b10be144443b9295267e3e64039940f07ca0a5408e82bd08f61fda044c0011f4a01e6044800109da01e429488f1007a15040808470822f13ec80741138e8a1b5c1e9840f08cd01e6000831b00f103361ca81d125a501e6073904f00f103160b385a680f301e4044cfd7000101e6044800101ce14a42a084ed007a003408081bb1ada2e740da80c50366069c6cf8079012d0226276800101ce0b740664079811201e2066c6032612459a05cc2f5022d02de0d781ad1ca10226102801185ba012427d816722364b2c03284b9071a05a2000c011017202ac0008089043a0a9c13c40898022039c04482d5016e1ebc79586b10702475a05bc0b90ff60042044c0e700da413c16e84fb09da02e4000805d00221a64073825f0a52503c1eb89bb10ea349c15f8e7310be4b8c3fb920d136e4c3a008c001002213b405c81130b9602240668cb3006e152c69785830956059405b88550545033606681130022000405c84ed01ce0b5427d812f0d2e3c8c9b9900f0c4218cc69785f5008246aa097c1130022000404480b909da518443a8e73241a2bf40f783d106ed033600880011ab226ac05cc0b90002004468f84ed281e21e4288887510be21dc42a86990226172c04480e70a520334687904f194200dc9a5929528624a64374926a819b022400080111a3e13b4a07887510be1a640738529008208e494c8ca10c420b7416d8051085e139205cc1130022022411180010a52150427684cd001a2dfc5bd80cd006e0d3c34b83971abe04bc6978583066234f405c816589da14a40b2412f80ae004404480010a52494409787951a7a217c59a8c4482cb1e5c43090a4802313b400841098d4e0c940bb40c987ee237c2428498802300440918112802313b408985cb0112088c00880e70002042413d816516863fb4353822f10a204c406481e706560c9c1108ec10ef246d2064c2f503be034c1ca874501910596044811301ce059411180110d2e0cbc23e8b3d10a105960898331065a39f407380890446004400085290a9221dc0b2827f08d618cc0fc427f995a32940cb8ff716cd09ee08481130b9602241118011000209ec5a186a7045e079c2ec849884f7042413d8697065a0224111801103cd09ee0848001011239f419686710446004413d82390b8109ee000834f19450596196853b0d4e0cbc16b91a3096e12b41e783a8821319c404480010a521504084869f0a9221dc43e887510f221547b0885f0a2213840b2827f07122cfc68c8f8b060e09ec0008b4301ce013c08985b90112088c0088fbb01a2071c3768215052e46546504297a9fa3ccc88983d284ff059429485410002042434f854910ea217c270867102260224111801101ce0e245a18b3f1fda095413dc48b1a21095606989430cce543a0b2c5410002042434f81130b720224111801101ce00041c48b431a2e343c11c8ca100920b741fb84fb1376237c247848513ae0d044ff41178faa077c1ca9100822702241118116819b017c0b240898112095487e807881130954066808909da048a044c0010a820224084c00d1a2d02261738088819b0954338800104f6044c27880cd12da355a066c00104f6044c27882550ce201e429480cd03762d941ab8697021214ec22e852b0ec2126428b82df047e1802066c0cd04f504563ae81148227095403c800104fe2de45bb8113196109fe12a827b00f2000406681bb16ca32ac089c4fb022509ee00080890712345c13f8d1c811301e407380010a520e2468b8ca100920b740b384fb0112014434f84ed28c221d442f8feb09c50956073829705ae0cfc000825516fe2dec03c825f011a0874659803704f6347c1ab869725e21ccc45186211b4618cc2fa88670f3e1edca1892d5076639e213dc00104f50a5e12a8079052e00041a38d590a521504276800d28c2347c43a805d10be138c2c58299140225b465942998ada160c9718d2e852f000412a8d651ab20e240668d1e84f7) (ReplayFast.packedGroup 6 0x10ae0008cae885300046a24427800234e220ac001192d10460008c28881f00045d3440b80021a82203c0010c190ff60008e4887f7000472343f18002319a1f6c0011ac10f960008de287c300046f043dd800233421edc0011a550f5e0008bda87a300046e143cd800237521e2c0011a150f0e0008e52877b000470e43b3800238a21d8c0011b6d0ebe0008d7e875b000470643a3800237da1cec0011c150e660008cde872f00046ff438f800234221c6c00119d50e2e0008cfc871300047174385800233d21c0c0011c290dfe0008e3a86f300046e64377800235321b8c0011c790d960008c4286b70004623435980022dd21abc0011ae10d4e0008daa869f00046c543478002365219ec0011b510cce0008ba2864b00045d0432380023302190c0011a350c660008d9c85fb14cc18e83ff228a02c2173c00100223872089c1db008a493c06885c50dda085494d91ba81a70e5406981df02250b460229374858f0c1c11242458a46091215ec29f06d105260e28148857715d409542a5a23a0bdc154423f8c5e056611f82a08233203c24284830231054e2ba815282430cfc090804702b1042627d8108848b072c82e42278b021bf20acc4bd048a07440ac82112266006c11342a383fa50743f2429f896e3f0214cc505116909c69bb885a82f716fc0e383dc80130ffc0f985610f5e0024907402b89d600aa016c21904e200b2004c009000e05ea14bc7090d7e1b2c318865484f70b5ca4b42338a46075c82e90490de216e4047853b07d23e7411942658e0e0992138d08308c509569fd895c845f0b1c28c422b98120cf2114c25303fa00fc8384209832e07cc4cf920e8403012c80341f9840e08a20f5c0c7033a0e0c84441e78912079a00bd2f5002d079e20b872d045d07660df822483730bd43cd419985621e6a0c1c5c50d4e238424c81e7042a4ae20bcc5c509a505de28286dc814f06f429d82070b8a3e8c3939087037a1a9c25e82f9014e0da40fc85051ffd059e3ea862104a219a417686970521054e06380410b62066410490dd119e08ac76a4149872a15fc82c86ed26d6519c1e941458d362d2418988cb102e3e2a095c73d010b18a4438921080ab12042429456805b1714a02401d8002355200cce6d1a0500468138145000200446aa80111b3a004400e86a3069d004604280550002052409587e9005a2dd4042801d00320d4c0b38010829304ac3f4802d1a360214298805d06020b7400e869709f6234c0b8402d805a018416d8084805b0004042812b0292054c00e803d066e36ac26f8697005a076416e852f007a0d1c2a38faa805b2e9c02487e9003a0064180808312d62d6c6bf85bf0382080452281b31ae20564638832105320344032802c82cf16e49e34153829204ac3f48fb3057502160068001010a04ac3f4801d0d2e346c4c28d4c810b0034000801d0d4628142b687310c520212095c0010256051600e801912ae018c62c82d109f6059c022843d02a504ae00e8149140a059c96f85670ada1a5c0bb81451ac2358c0148d4d07c604ac2d891070aca34e20bbc9f9003a0524502856d0d2e05dc390812b803a13ec0b392df0e16006402482dd0546446c0328a050ace2b0c98f863f0df216240958391206a0d441524177805202166ca80851c790526351801c828b003468d41378f5e4ba2095c1672236006c17341278c3e3dca00ec0010039031629894b0803b00740bb80c4822f010c13840c5803a049c0b387e9008a13ec50282b7087a031436386f1022d049e0b38045011e291c76281cf1f3e028409582fc822f13ec3be8323101e0a8a073c2dd15d50076073801d1aaa391c09b8083140a045c2b68dd50366301c7e1862102f238ba00ec0e7003a409c0a28127026e09ea0a2cd630d36059c27d8a050ada00a40a48d4c824f409c041812702ce088c34d8145140a15b427d80291b2a052688d82dd23d505160a281911cda026a0a2c3130d3605140d982bc828b1a6c036814520d20c4c34d87af0f6a3cac7b092c108620d32093d0990f4a215c502856d24221cc41928e3c81cf007481381eb01ce35546338127098213ec15b877d134e1d2440780110c35049e04181b90305039e813801d066e059c111806d01ce107c26081491a36358c34d8313024d052619b825509be1a6c093cad1159e28cc30683e11166052477d83b081cf007481383370602039c2848d6281cf020c81381b9052e039c09382548307409c6ce805d1c9214bc0b380830e7a0a7c6ea80e70f521e847a7885f09f64b7c336858b0c42060a14fd0271b3a15946ff85b1080e0b2a14bc2971bc61cf42b2809b1c1a1e9c2d88eab140e17920a2ca73028a28b214bc09b024f1ea47a78b48803b409c29d847d003a07ac3b0827b0726049c14b427b9c8e36a42988318803b292400e423f8a2e08ca0f5c121174644ec5b8401da7ce007406e85cb03d6007418080dd0b9609ec4c7401da04e00746958dd5227635c200ec5cb13ba11f429d8167204e1d8400e84c103a23c94488810f0422414c14b401d8aca011c0b3822300da0404180835708fa059c813801d18120ccc1e183bb053e43c200ec01d047e40a21abca4f144e05160a2860c821f0e64087417783aa05da1a9c5010a1a4f821a7cfb31c910d1e2059098868316fc3dd4281936613ec16e862d0cb909c6314953b2421))) (q (ReplayFast.packedGroup 6 0x532406941098b160d52071c53b0b724d6c27586a70211032607180c909ee42643d086a50a6e153c2828507025d038e06480e3027200f40b58098827344ec1e640e3819204e40ec817f1eae1e84739920d03de038c73c41d991e213ac22d81d9076606d42ba8fc30d4e0e0409286211bb507667ab816b8f4239cc73c8307067e076209cc0c9027205ac0bfd13b05cd05ae7ab87a11ce613ec0558e79241a0c1c13b81ef0a7616e47f893fb11be203c1fb808b002a003c78091cc8273032435388f109d60b8c517833f037e4da4746816b02ae25741b382431d810426739920d03de14ec2dc8601025e1a1c32d40c982120322097c05d0a6239cc42f920d025e39e2084c6a520cd032608480c9027200440bf83cd07c20f44276805d0a6210f41eb90f71e8a12c42d587b1076228dc47088630b16164c10d84e905b218cc351937282ff00440bf82db05ce0e042aa83b285b705fc16d808300ba14c424082bb0712128418583490d2e0ac41f544818a060fea1b2c62902a50b6e02e853105b6140c443850d0fba056629d80ab05720d6c3b086a320c612643a4815885b70174020838907f618a4412825321ba0e5c42d88530b8a07243c5877f221e0bc20bfc17f0a760044612841101560b743b086a323ae08fe11f8498858f031c0c9931882ff05fc163808309420b7402e853121ee00942d58697002213ec55a91d70932238488385a9090a4062163c17f008a0bec16e830d1e8a1ebc795880505da094426e828882ff14c41fd81bb072e17140bf808305ba146c39e8f2b207e4c2433641bb8b6207cc9e9417f85f60fc402e8531110e0e5c0e481bb05ba3fb40bf81ef241a1ebc42a878921b90af602e85311e8a4ed405f87af05621884402828904a2479209cc0c9057a04e405581e10a46023c29d85b907d253241168f9d20ba197c588873304ee44641b242bd81924f0c09cc011015614ec2dc8f9d005e0e7c24c40c980220d6422883db003a10a4298805d02720fb42ba8887084e171408b837700920b740644139803a04e40a0c2b906ed04e6024801108520074228835905ba0fdc0a08083094214ec3b48fbf090a1132084c13902120af4022833f037e1a9c17184fb20be0a5c8a5806500c63dd215ec3db0a9a3e540414109867e06fc08488b505ee140428382d50d4e0b6c1a192d7057904261ac82d500920cfc0df810882730cfc0df82c707b60f5c0478f0b0a4645fc95583790762020c31483ff20220fa411687330cbe04e2163c4810d4e0b8c14b82c6848718f412142c78d4e120419f81bf058e023c60e42c7867e06fc1bb82c72211158612986290082442a240cf0b011a10a427d86a706b20b54024833f037e0fdc16d8c0f06560af41b38083090a12040d48823153628e421345558aea045a216c1a9085915361bb82bb07d904b6022917f0259152e1db83ac8a930f9404182bb06e1151e316874287d3023c29183e889ff14ec351876111c213fc1744199839e00dc17d8b5710ba1e7c8b4819925a915162988828815b0ffc0564541a6b6145c71a452d8a0e09fa11bc03703a20e5436782370ada04d4640452b84a63934a0e91e482f745bc22040e981d205ea294d33b0aad147619f80ab061a0b2228cc04b01a201540e1884e8a2716fc0e380d10dda263c80c881f25a60c12226c33f20890e7e337885082f7147c29b817a81d314dc2df80e91f3a0e7a21fc8130695042e258842681b7070c068844d087e042c06d94928a1b0ae41d1450385720dfa27fc61f1e59063e2e2853b0ec21a8c174861f031d13f61ff808289db0ae41bc418f9e5a4fb40c7414f83920bec52640d38412020a05cc1df01720e5417a879b0b0e15fc9b5814f01a50af617a82bc873f147c29b809309d9057e0af839e822b198408a41798a7605e2278c2f9010513b611685bf012615c45df415f8d5a0b5429b84f91cee3c7c750806500c6057c28392c8873f1ab427c82e323320e7c3d144e18602273a00cc3d1085200641de44df88223094299869b130a0e0426f80df2962436c04144df89be4a4c04144df9692191446085ab1d62144a26cd2050f5d134e86d8384899f1ebc74e44cb9fc20e3a164c3370591131e02984928977124c718447188e2027225cc1c90105122e2459210896b0c7452f44b19fbe1ebc907448389f2120a255c1d505f250ca254c45b08550f3e189869b1fa619ac1ef834d24fa3d0ca204199826a066213fc3cf04fd0eee29990c082070eec08142b3879e0aca1d4c53d07510a6e1f185ab0535129ea588082894740fc0db88c1118a3ac483c91dc874b14cc1d2449d8f5e218460f44938a663a6a1d2d3cb24210c6e0e58083063608e629183a50de61be4a5c400980120e620cbc3990762014c11c93488013065c004448983de07cc244448b8af2216a244cfbb084d121e40281fc80531a6c01444838d6601141718e8a88ff0bf406f447b83fa0e2214dc69b06260174834939f0f621d4443193110bf50006000829a820300040804479800242a2239c00109bd09de000827684e70004139447180023bb2237c001290d11ae0008bfe88cf000464a446180022caa22ec001165d115e0008c0088a7000464740838002020a228c00116e1113e0008b6e888f00046b1444580022dca220c0011c5510f60008bd6886b00045d244318002308a217c001184d) (q (ReplayFast.packedGroup 6 0x6fc023816105c602f414b8063201e149404f816503d1027e8ac861a80c70b8c7718063052e058414f809f1d02257204fcee300c601940b080bd008e0acc08885850c3501e6010845b05ae008401788f109d628bc03c80830d8642643d487a10f1613bc73882d7067e06fc1c680f302d60e6203cc2d7067e06fc1ca82f51fe61f54310825b06c60cac8c581b9265606442b68c06804300840558b470485008603c80d300422924017856500223f8407180830ce2027c062873d006e014c29884ef1f5a3d14a5890f711460dbc20087af0f6211ac2d686270c4621b44028863117a4d0c1bd40c5818a0e5a04fc3fb013e0e72071c083071e03141cc402180f2034c008802f0aca00741ac8451084e10ac29884ef244a0ddc7f680210106048ca5883ec804327740ae81d1021e23e41ca86d70a4a008411640d3805e01e429d815d067e06fc06981cf04023b147e2815b049e141c7cf820b12ba0d7413f40d380f200bc2b2842701c60ddc31481130106034c0bc83ec81a70d6419f81bf03a6160c345826f0416034a089c0e306ee0d6403c833f037e00bc4ee853b02ba04840e8810f0952414c3538e3509de40da071c02f00f21594213835902ba038c1f68113018a020a089c33f037e074425e814d0372092410882d281c7013c0ae81d30726160c3c983ab00360c9c8894089871e04ac1c2407980f2038c08980ab011201b4017818f058a418c24c86a3077219bc74a88e109d6145c1f3418f815600bc06891d10a0e063a16dc1c30a32265a089c02f21b614ec05581130ec21264351826b8cde23840a0c5170541044e86d8140811341bc017811301120b6c1c684cb070a0e6457e853100ba18a402187af1f421fbc42a800b1d4e09ac83186a309d60ac474a42db89f605847f080ab058a2cc40ac42c5809602ac0ed90630932115425780a90a0a0452044c0ab01120b6c1c640899fc202ac162825f09960e64269808908f2020a16dcfe1058b058427d82dd017a3cfc8328159a0c612643a7866f0b862382089c02f058a171406881c3031a0fe416d81c31302058427d8141022605641f842c58b8a00bc06881c3031a0fe416282db9f5a0e2a162d2930283146424c40e3a0de038c01b8079005e03742148445089e14c42778141084e07cc8e988ef0f5e189c31188551dca13520a0c02f003a48941bb804f08a20d644ee80d10b8a050429283bf0b0a1bec4a1858d1ea612644a388e08283034424481c704ed045651b893311c1038e03c906f005e0074215904f028101e603c80e3058a045401742d9a5ce52c208ad3391fc20b6406f83b30b6213bc99c84110d4e0cfc0df89dd0a7604542a282db10a63a9c1c042d9806e14c427782d9241a433c3d787b1026a215443184d5138a4a9216cd3390a761a9c06e8fe102be0b6404184ef022a0cfc0df89dd03de07cc34282db1c360e8a16dc2f71fda0b5c36b8c650df50b662778531006e014c99c804b03b60be405485071c6a1e5442990391d4e2d5c0618fa10745057e2778531006e0e740f98afd11de433c09dc7af0f62189c09d885502bd0b16017924f03de03440e1804b04ef014c277898d2419060e40688cb0cd905e639e810b87fe4042074d4b10745038e03c802f26723f84361838f01c614c41cc8499097e129a071c33f037e00bc927821501a2070c353853b08fa038c0bc850701a5038e353804b05f23214054895d0a5901e6837807901d210a41f680530a62042c1ac833f037e060a03cc0e9005e01e406e84290912172c01b86a704ee13bc07188ef241a214c09d86270f62057e26a918f0a1503a619f81bf005e03a4214815f194d03a619f81bf005e03a4162906f07da14c402e810a858b160c03c90e5085503a601780e920de034435389dd08560d64292804702c213ec1718165877e16140b2811081d345d4074842a855714147a940ad8b7239cc5ea80ac84f317cc9a442778a7613bc2a0402f805e13bc35183e71256145c43387b70831032631386230191095629d88510ec21a8c093c4990416049a121c8e50a0a141c27f41399ce61e7c09c41f789de44c4429885f254a162c2988053132507668988eaf10a505fe1f78821097a020a0b5c5c50d4e104c4708499044a164c10d84c50556196a09cd20d1cf245a43d592d4825f1a9c29d82f705ae22d488e947b06c609e4282825481fb13bc2988037027a4d2486787970f2a07dc42a8e7310be135c26a8e79254a0dec31180fc81c714ec27789fb0a821e52064c5e70bca101c2d785ad23dd00be017913b20de0324017803d07ba0e2c298805d08b60e348b881a7224e0e640f790de815b14ec07188df27f6395a017d06f005d01e629b8ffc805f0324215846100f200bc1c68233071e0e2c02e853121ee3eb42d883f9073206f448c402f819201e41c5805d005e01741ee8531071e221c1cc85c508c23d143d787b110aa218c3518ab5146e2384495906321ba164c10d84eb058a1884759402f811e118422e852307d200bc116865f07322c440f980ad2992020a03cc0c90a620f742308079071a08cc1c7812f073252c4412808317f60e12097c461014d034e3b086ab0a76187c59c407987ba034c1c7853103760e642e2805d11c207bc90687af10aa158486e9131070a1884275807881a70174298808f08c2117429183e9005e08b432f83991622) (ReplayFast.packedGroup 6 0x1e2c23982ee8187043405b80630256008c29980c3079a03dc63a40c3816e018c0958023071605bc06180f70332031404140c3821a02dc031812b00460e2c02985330712030c1cb85b110d2215c07b8ea681870e242b28475079a030c114412b991213240318021018204ac05b81bf021a0ec42ba813f01060aec1d188b50a0214144f0911d009a0bdc139804108ae02ac18e81411f8e09341cc813523be13bc24e4141842208f4169835f06d208ac34b822f0c4243ca09fc0c117f6122c1d1412b821a018c2d8812b027e020c5fd821707760de209fc10d0a6652c2095c4c90aea01040cf80c70b620434299812b049a04d48f0412b8b62043429981ef27a504460cf80c703aa12f4125824f03de04d4179410d816e06fc031802107fa14c408683e5022203040bf83ac822313ac2778261078904362b28217094e0eb205ec2f7047502de19f802300c6008405b83c500ba133c1e2880508be0e640de891907f2423205bc0b709de02f429980cb0f5e201418987e3021a04440de8ff91231044606587af0222117c1d84111806e157c15880cb0f5e215426b86211e5608dc5a48082821b0de42b28fdf074502f61f285650a620eb42d89114816f14c427781d8816b1ebc42a84ef2261018e9dc85350032018c01b8b47016a14cc27a80b709de02f469a85652546349c2c591311d724a9205ec0190b623f7c63a886910c2349c42b930f02ba457426a40b781961ed44398f610f5e3cac1118b49079d02d6031853509ea008400c853103ee34bc2b28d3d016a3f7c43040b5803200840fb8d2f02ba3fac9524063968e00640108c6f19560064659805d07c60064659869b062614d42d585b1194a081c0c3405b8a664e2405a402f837a4aa423a40199f664ce402d8021078a119c17580190a6213bc2f5814c8033088c02d802100c60f0c00c83e50b060f140189171075a2efc280802e80c7008402d83c505d6119c0319245035e1e843d28e7310be144429884ef241a4a944fd876726be4e4c1bd8f590296050c14a918480c7008402d83c505d6119c00c83e50882159409f83ac80b7008405e8fb300320f940b0804700b600f4031837104a60234220917121320eb43d4917501a23a7c1e181af212a0872031c0bd00423ecc02d8063011a1102031c03d004202f47d9805d0a6200641f2816105d6119c02d833f044645c41d69175136a0f0c04180b7248a449c3d487a10f4e07bc7a7885f1d56515c84185ff0b16018c27140bda606016e7d9802100da016c63780f280b7008409585310042056c02d80bd021a155c719410da1321e84739920d03de00f48b8853102b600840a081610a6a26d42ae40bda09e0dc202dc62902b605840238021017a043484c87311cd21ea43d0856d00b63a7c134837d0222034484283ac821b02f4010803d0a56388205ec2b102b6058402390990e621ea43d2856d1d3e215c30e84eb017a04340c8816584a608720adc0210032056c7d98021003214a20adcfb31bb10536018805300321e5c3d78bf68283155c701413f8062241c3d285110f4239cc00c853113f6099c7778766800715d486e8c77000500e601c81b5226904ae89d8e2082471acca004019a67244ec0108fb307fa23c400c83c5024611047ab87a110be14c402e84fb05c6069c095820d180d04ae27d856d09a2167c2c584e90c66173c7a84019824601b402985df00320ef407b8e4e80330084091801914d2110200cc5df0246037404a80191786032a091cfb32672008422d913b07f904860108d0682270234008410f811a008a080c85727b103ce00883c481c739f403b83c481a7017c22340ad9cfa017c1e2409f80be110203cc69b069a5104341406b8d362d24a578b6280c71cf481f866d0816188c31384d111ae17942d685af108900863518020805f16e4017935b0f424262017c03d09de0e3404c91710f422f641cc402398de0042010d06f00420254017802300c611f403585250aca05741118a49020241ec3d4884100f20c1448f898f139208b4977840713821d8445481ed13a501e604180dd04be1d8424c9063092e1ccc21d843704fa2864511850f080d01ae0e98ab10b060dd4137825480c7008c0108095005e018c292806b00f20c1448f822d0ec2418c12389d3139e3b2c4e0813f138d01e629d80ab0ec2126483189a708861b040a0811480d7025406e825f00d6020c237907b0f52210424c9063092e1ccc21d827d09c101ae7f6904f009e277405587610932418c23e892f00d61d0a031c02300420254055802f0b96160c031819b01060c144e489c70932273c1cf8513035a0a9a031c53b0b723e742c189dd0156013c7f6806310a21264242839f2032425a031c1df056a3c0c3a240238042116c03c8021012a00bc47884eb00c6027c84c87a1015a14940118093073608b4181865f01a61d3c3188c3081a716144e384d113961bbc83140ad867e06fc23e80ac813f0084478802f012a01e42758063067e06fc06982e1059e027c29280230b8a071482c839b0dda085432f8e571cc21afc91f409f93ba14ec2dc858303be0ad47ce826f0e8a18ec34788a5013d034e01088f1005e025403c84eb00c60cfc0df829701a6149401185c5038a1bb407194cf2315008e277838d00460e62071c9dd038a043c1df40d39d2a0ad204fc95d23161692031c9dd067e)))) (q (q (ReplayFast.packedGroup 6 0x1cf479588050cda02a6176862104f5016e00483d1002e020c218842f0e7a15d40db8023000a016c2759130802f00240e480430aa60be42e280b10312062c009840d015214047d18023000a13ac06a833f037e005c1ee80c31d5200dc42a837909ae0b4c89740b1842a086c00480430aa60be419f81bf004602c42ba83d707ba00140298037018613ac249885506f2135c0268621237a08bc1e940b18012010c2a9801700460f740028037018613ac79c40178046001427591f4801300240418217008500260118533001206c400b83810e7a02142ea80b0802f00240c8911d0085002602180230a66002439e8017023d02c680b9104802f070c068841f0d860e34029849301660e02004c0b10086008c299800900a6005c249911d01d1005e058804b01a21cf400b40b385ee206c1558a56802f107c021833f037e023c011802101561a042e2821b042a3f547a984170d92005a004c73d083e15640044017802e12d2004c0230012010a058c023063a070c02185330e7a002402980b10f5e3cac402866d05da188412880230a661cf40e18043011e4f3c07482f705ae2a0407d40098a661b0c0044043804602d40218533016602dc02180c50106076c01180b50d3602ac01083370626039c2e38811069a264411889d881cf008c05a804309be037c1c685b10621031606280b5804602ac2398043016a03440e185c5031a030c1fc880505dd02d601180ab08e614cc1cb80b501cd001e2d8853309620b2c00387db254d010e05b80430106008c29980c5079a0ef408681bb072d04360648043010602dc0628023079a06dc1de80ab071600cc09e8473018615d48ef40d9890e1eba062c0231d4a2d22021c043018a008c29980292a7a486c2ba84eb0b6200141d840c5816e008c0218313004202ac06280d9021a06ac09583a305f60cdc4de412b839243ba086c3790bf20ec206cc02300861a6c1c0804d05f60af2062c0430b620f8c011404380460f3406280d9039207541cb80430779039e05b83bc81b317a41c440c9804613ec00240c5879a008c0fe880710ae39aa021c5b1018e4a9c3ed82ca80470084062837100860eb400c8447021a008c06c844107ca06ac06481c90aea045c52682f907f90316298802100860eb400c84470156043422080c507fa0cdc18680b307ca06ac7a287af105a039c1e281390b9a2762073c02100860eb406283fd0032111c08684411e8a1ebc05983e5061a13ec07340b3861a171492786dd03de0fe426c80b282030c3442d88530f1639cca1040c58042010c1d68019088e0bdc88e81c9018a0d0c1e240c58042010c1d68019088e043422080c523ce0f92062c0210032111c17b804d249e03440e1895303de09dc1e240438a620084021844100ba12c2021c021003202dc223402380420dc4021862900c6012c011844102560eb40f980c50106076c0a08807020204fa0a0c02106e2458410b83fc827f201c40487f10fae41dc9a7412b80420dc412980430c52018c2e280d90dba429c1fc837d28960bc206cc02106e2094c2e280630ada036436e83f904e2484206cc56d00420dc4011844100c6172c1f281ab0192072408b80850c5243cc1fe87330d2e0be487c8a52819300842a4406f8d62150a02dc85b10b23d3c75580c90cd90016061831d0a6605bc03180231e56201442a910300de0014218842f07020f4489890dd105a05d431386230b5a1af441b84ef071a04ac02e83bd0d3642345a492811e9611dc02d406f8b8a3fe436e400580c60c744029103000a0de402683d7087a3cac2e285cb05da0bbc12883f900de020c0e482fb031a062c06a80d904360a3c461914f0a8e0e9a037c73d028a40fc33683cd0d2e18848a6400580c63cac18e8805220601ec0d5806f01061cf40a2866d05da1884002800b04a204fc0a1837d028215d409c4143835645920a0c04d051a0a2c17b82dd071504fe0d58805063a11ec2ba8f2302720b8c1c24071806604f403889e680df018c3ee81c9083e06ac18e88052206215403d85c50b960bb417780050016094412b83f9031a062c00980d501b2086c03782fb118615d40a7406f86b644c42ba90dd09de03c403783851e0e203c5214139806604f48ef40e790aa201403d81ab0aea010486e91df0c4204d4073837d23b603c2095c5530549031612983ff26f24df2061c7af0ff502d60f98fdf067101ce02984ef24a1018e03187af00e5018e00c80b506ee018c0208575004610a40d5807b10aa135427584ef0856030c09a8f1e81870b740248575008213542758015000502d6031857500e61ebc42a921080e7006401087fb088d018e00c806307b501960108019088e41a400e40638032019421580370046018c2d785ad0042111c2278445085213bc039885509aa135c2b985cd0c46226447688db143101ce277803700a614cc3cb87af10c201cc9c98e7926be4a940a1831f1311019605a80211352019427d82e326c502d60108019003a413c28e406380320084223938b0595008e010801900c602dc22380c3084e15941ed805d018a008c00e842b016a3a72062c0b700c6006406184270aca0f6c020844f088a088c046842b09de44c4429813910b9030e03180b700ba008400c84470a660c747ef90c6816f02dc095802300c6043405580c3072e15940de8919079a03dc1fc913110b6) (q (ReplayFast.packedGroup 6 0x8409081e12786532482e808519f1007600d80070042489407e83731c31006e010889500360f1402e8531000e0cfc079817b003a072c10483ac803b008444a801b078a01742988fe107ca001c19f80f302f606a425084150b72148c82e85ed0e6615b400e8371041200941d6869705010076307921080373f8401083e50082001c29884ef01fa1104824856d02021352003c023003a148c9db800700360e24011801d008600ac1cb80b1230100ae003801b071200740118fe1079a01740388042803700740118fe1000e0f349e1808300560b9c0d4801b072e07cc02180ab08e62d9c09b401b803a008c7f08007079a00ac02093c301060b9c0d485b9008602ac0e59181048a15b42398f530ff6006c3d7911b026a477a015c01d00463f8400383cd00ba010c1c5803300560e5c8c0856d01ee3ce4061402b804600749e1808305fa010a00bc52303ae4124042905c800f008c00e85230156005c38380070796072c059881b06b5005e358801d0046148c2dc82270f7606fc02e8fe1008614cc010801700e6018c1c683dd008201d402682f705ae4f041cc8d5b241e09443d78285051221541d086210056135a03ac01d00463f841ee85b90f76020c0218385016601d2039c6b100de007401185230b72089c03940638086018c05484c7070102a601185b9003a1eec041805d0086013417b93c108fd018e00e80230b721eec041805d1fc2010c054804d05ee4f0403182fd0761018e00e8023009a4f040418fe1008614cc03184ef063a065a054c01d004616e43dd80831fc2010c05480b500c60e8c277849a816b131c1bc40a9803a008c7f080a901660de2054c023003a46042b68037190d01ce76e804d02aa02d472b861a80c70674063813d057e018c3d7807b0fa6279c21082c680c707cc3d982be80a714d42918798803b014c00c801d0a6a41f401140538086008c00c805300ba018c214807301ba1224054917505c645cc21381df018902a600c84290a660014215803709de23bc859813b20e501ce029801900c610a4021853307b6010405482d7017a1ac4064842b09de01cc3cb879510aa217c26b86210181032616b805d0a6613ec9c681090b3d02f6054805300320f6c02080430ada02f426d885310be0b5c029801900460d640df80430a661ac4060862d16221d0409440c18d6200646d191d70c660dec21540bd85ae00641ed80410c421ac46d18f2323ae18cc275842b217a4e12054c0530032010c1bb80a9016315b424540a980a600641bb801900a6010c1ed862901520a8c04140a980a600640318429004602a42f781cd084e07cc05840a98152010a031c0530032008c02e804300c6020c05e8697099201bc3bc81f905fa109a05ec01900a6010c046842b09de0c74246837705ae00dc864817d1015018e596802280a7014c01140438046008400c80431ab20064010844700a7147c09140438046008402183fd1fc216e429a897300b6376468080631c41010e011933900423f841f2805d1e164aac1b8808300860f148bf854a80874aac04180211e160dac1b840238042001401193390785008e00280190046355c00c8005063a014c65883ed0a6613d4359804311a9014e002801926060fb2011d3b900a6008c00281bf07f6001422980bd071e005e0228016817b001405e84c706fd02f604182f7017a13bc02e8005063a0bf43fd839d0f5e1ec42e288050a220bbc9a483f90dba0f8205ec00506860e3a029c023000a4ee41fd83b3018202f41c78053000a0e74062c2fd010502f600293b907f602341d94023a772008c00283fb07660be41688bfb018208041c7837f073a0f840298071818e08a2011c00500e225cc1fd8553042e0e7401181f300ba031c05e822906fd02f60028217004601042a9839d018e017417c943d0322011416a831d25d21ebc03d878104a20a141be89af1f3501c60028071017a33fc9fe838e817b01c40e48533000a014c05e83fb05f20c74061849311aa21541bf87b10a2213bc01b800516ae4d241f040bd8392001429093fd275212ea038c00500e24ce41ce4071800a02f4062807119fe4d441c7407185f601340028053057e1ebc3d88511019200dc0af807b018e064c03840c980f6014c17d804d000a14849a885db11fa375c0c880c7006601c691e8070818b001499c837e817b001426380b7a6720e3a05ac1d72462167494240b3a3020914042c56d0e660212058c0210032460c2234023800a0064696802307c102a639993ce81130f3445a837880eb0364299831d03fa2354404839908f21f5c16340438f62218c02e853109de139495286330b1600dc3d787b110aa14448b48075026a010a031c4ef04f1016e290931d0ad2075c824905d0b3a4e8a021c5a1056215b40b4865680470084241400985ba1abc9b94005a6720014031400789923b62002c0b70046001c004800501be031c0cf85b1008614cc0208575059620a41d287c510a60e0407880bd21b9001e0118007000a002402d91e70731016e002800900860cfc0df80230a6601140dd8457002f13ec171806f22950026002800900460f4400383b0800b032400b80830e7a008c004804300b60f7418e8005279e00dc06184eb06f22014451804d05ee02a202dc05b002e020c011800509d602c48f685cb0aea0222058c023063a010c02682f70186) (ReplayFast.packedGroup 6 0x6401485a9026a0aec1a3802b008e0d4a015c4fb25f21a8c3b0853b047d00a6002802500320d5c00d80830b96005427d802b026a011c1a98ab50051011e00283190d3611cc02084a280570014012801b00220d3c04185cb0632005427d92df0ace00a403583528053441c97c4025800a006c008834f010606c42e583190942000c19084fb02c22cc4035835305b6056200ac005002a0d4c2078333056e046424c4015800a006c18c82dd068e0ac43fa8251005215b40018321011e13ec2d4859f02c201f400c812d0679000e002801b063242643d4803d29ba0d1c002801b063200441a790990f4a215c83c809509f6103c199804905ba413c78f914b002a0d5c09a8157034e000c19e80250e9612bc1a8402581060c0425089c300fe0a1200dc005008e0d1c00d87a900ba00ac04d832080370014023834705aa00ac190801b0c423104478401b800a006c1ab802b0642011c1a3805d1ea23d3c3368025000a011c1a3804905aa00ac190840f066612cc2628f3300a6021a012c6971f91006e002878b1e9e011c1a382d50036020c17a81671fe5006e0028f4f00360cf439e903f0cda001434b8047068e0b548fe401b800a1e2c03083af008e0d1c02e82d500560c842078333004a0f241e385b900c63ea404183ff00360bbc573830703de3b043b2849503c63b3c8254025800a1e2c03083af008e0d1c031800500ca077c041878b00c20ebc7a78047068e017416a802b064200942078435064a0ccc76683ff00360bc4573800b04ae09640f881f5030216cc2da892700da3ccc1ea8391105e4c7c35e86210e7619b2036c005008e0d1c015832101ea014c8be4065800a1e2c03083af008e0d1c02e82d500c63ea40418ecd07fe2652031c00505aa103c199825104ba0bc405c84fc80c3001402383470092103c19980930b7e071c8da80d1093d0176002802b064200942078333034e06540d681af06ae0ebc041833d0b7e0bd40a4404780ba1e2c023405d800a00ac19087a90b79001e01d8006808f3a7c030800500560c84314812506ae00940d78161008e017461d816480c30014015832100763a7c7a7862900860014015832100760cfc03680079d3e3d3c31482530aa20bb4178866d04da0f64149871b0dce001c161405d800a00ac190805389d623c2021c2530d2500ae002802b068e010c041805306ae016e31480051fc20cf439e810b20220ebc1fc817723a1014e002802b068e010c0418025070606a415d833d22fe23241d74043800a00ac1a38045004a0be410b81050aa60d5c19e8365075d00ae002804505aa3c2c88e82f7067a064401584eb02e2005404582a90c420a1409a821706fa0a741ab402b800a44740c88f0b067a0bdc012802b042e07241ab8019075e44c4020815310b21884999402b800a44740c88f0b067a0bdc012822301061cf4015835703860ebc07585b107fe18840c1402b800a3c2c19e80830e7a44740c882f7226201042ba885b10b23d3c3e184390cd90096002808d069d008e02f83ac80430014191800d08ba11841c7802107ba008c01290dd10b6214c3c58e7100560abc056402b800a01042ba832310560e640cf82d90222020a012c0050646003423086210c520e1436984c3000a02b41914023800a15d4191800d085612a40da838d180e3f0c07186210da60e12010c00506460034230802109520e340fd80e280430014191800d08ba11841c780210c4218a41c282d705ee522c540886480430014191800d042e020c39e80210cda0e3446081b11ce23ac416c9415073100860028323001a12a40258f7126ea20ac1c2808302f20e6200ecf3503e2102200dc7d90fae1e2c3d3842305e10066002857506ad0026004801926720fea00cc005016e39f4981833c8013002400d89f900360064024867100c213cc4c5401b8d36001419e830f0ce20cfc19b8e748033001434d833f0ce2006419e8337061e39d200cc69b067e19c400c84f909e6416c17f86af1399006634d837f09f60c3c881878b1d621ea440885bd06960fb4158905a8013001400c8cc3071e006c658869b0011006e29c944480331abc1c7400980120b3467b4009a1321ea47a792c11d061b8c3c58f6104be0c3c16f8e8f25120d2c1ef82570e36109416080079e6e1fe2002c00527720022002c0070036008400283c300320e3c01b80cb0f62218c28887af10aa27ec95284ef2429006600d80070042001400c83c30a661a6c189805d20d24e7c3d787b50ea23cac4398f890c664b34482849705621ddc7648ac2803325cc004c0070042006c00280191aca0c4c299801d20d21ed44398f890c661ebc79583ed0a4e00246a7401d8036001400c83ed0a6a00846b28007196213bc14d401b912a007400d8007004200642238445089e0174215869b06264e7c74e8037062203b438e87af0f622154288886309de27ec952863509aa135c08e855b0c4e3a1a00ec01b000e0cfc01080190156225422380650a661a6c18987af1e5601ec402852709f60ddc82782dd00923e6c1ed8135066e02fc17689d70c421344077401b80a6006c00e8083000e0174189869b0a664b342e385d711821094335401d800e006c34d852303c241747d390688037001c010801b003a020c9e182b906e1007600380230042016c00d8fe1244a00746e893c31bbd008e29189730036))) (q (q (ReplayFast.packedGroup 6 0x1ae0218045000208cc03240698236026a028c283087d01363d288570f4200c42978c9120ad010e02681bf067e0f04021820f0a7a01a419a404d809a083c7f8853d28b64cf403591c3092201442ff406b841e3fc46cd853d179901462cd8360809b05cc006404391ce44a4006403f9492020a003d339000d00d6184877c8067087c7124029a6720e32013c5210a72086442493c503ce414200dc69b006204cc7d2401987fe02c200bc05f078602242204001a77200640008fe100a500069dc801700ba006c16b93b90032005c02e85cb00360004041873d1ee2018c0d88027038602bc03f402785ee206c2828a570106319448786dd080601fa000d3b9002e017400d82f700320114054839503b60b5c7f98f3f0faa18bc0b1815104b6097488083d30afa12b436b80010e5211a200dc6712772006400b805d004a006c0ae802905f6033479f802715f20cdc326850880534ee40418019003600945a488c10cfa159403f401ba772006400b805d00c6436c035808280334ee400b805d005200ac0388019004a006c01980830bf201fc01a81d5016a018a01ad3b900e2006c014801700ba00640128033010617e403f819f05f619c419b8473148900ce01584ef2169006e9dc8019004a1a6c014802b00e200cc00b805d0ce2014c29193c30026075c19b847300364604122856d0e6613bc802401b810601fc0ce83ff019e296a00cd3b9006a014c014802b00e2005c02e8019020e479c0314019a77200d4029801700ba0134014802b00324dd403180b500fd00669dc8071006a014c03f819f0b62031c00b805d05ee00a4015803301061cf400c801b04760c5201ad3b9002e017402685231dba004a00bc029277200ac01a803f004a010c028807f00b2014c291801700250166038862900320aec0a980830222018a028d3b9008601c4314803f004a00a4015803500a2014c15d8e6b0106216c17c8f4f1d3e1e2c3348e4d22061a5c158829080a3148c1b680138026018a021d3b9007e0094014802b0086020c17c81db0165010e9dc805a807f1a6c01493b901c200aa01dd3ad00b212ac047808d00fa031c2ba8253224500a64b9800280434ce4014401b833e0812003c01b00a200ac01d808300424aac071842b067e172c22e8461007e0f747ab87a90f16010c003838480871a9c196832f05ae468c25b84ad075100fe01d80830336008201dc01b005600ec1c2803f0716008478580e30a7e01dc21581ad20f61ea47a7845d08c20cbc7f680430c4218bc603866d0b7615b439988e31ef61b5c06b8ec08087006c01f838b00760e140108f0b191a10aa01fc01b113600aa01dc01b007e10ac0d6803b013a1ea43c58e9f1e9e18a4021403f816e3f8400d803f00a30034015403f816e00fc00d83dd0056088c028841b01590146015839900f642ec02883b680f7038c015403f80360f74215803f083e088c23887a91d3e0ca203bc00d065a038c0064013800601c401580b900ee014c03880130352064c041834100fd004e03b805300f6097c001802b00e204f405281cb0b7e004c041831b04720e0ca69816d07e60fd453084a1004a089c35891810b3a186a009c01300f502ce2778ea88027072c05991f92556004c01287e1022e11242b69428814b01dc029807f00e201ec05280830c520104001802b299215b43ab9412814b031c001802b027a010420e87c310b213bc02b84d70c32098c0f5407b80ba000c0158071027a010405e856d017e4f0c052808300fe10b406391af0e6613bc02b89fb0f2e01ec41d88550f02279c1288fe706fa013402084a1004a0bdc8a8828c817f00a40018a69005502f602e8003005602e402080030056029403f94130f86216482b40a5809a47e203bc077014902e65348028814b028c038406b80d60092051c5cb017901de04480770019022605280b900e20f944fc800d07ba02242ef83da811301c4006833f13f20f7485d800f011213bc051833b097102e62e580b9017b000c05f40b98b9602f2052c0b90182029400180c300e1029606283e513f200341ee833f09de23c41ed90bb0112003c19d84f10149031606089f90187172c01084ef179503062e5807f076202f64fc80be8173172c05c83b1017a02fe8f38020817b02e44fc807e8173172c05a80b78036008205ac4ef1796133403840b38a4649da058d03f0b6246c2002c00501f102ae0028cc481530014207409b800a07fa049c0051b3d023e0028cbc811b00146b6408b800a360a043c0051af502160028cb680ff00141d7407d800a364203ac005197d01ce0028d7480e300141ab406d800a36b2032c00506a5018e002834e80c3001465a405d800a0d1a029c005067901260028bae808f00145d54045800a0cca015c005064500a60028320804b001418c401b93f2000a00ac1c70a26265a008c39f0899000e002801b0632103c19980030642011400a8011004a0cf4014833105f60d5c57983530d3643cc31082748053001400a84fb068e00a4156835280530014314801b050e0c62012c0050022000c190808f00360c6420783330a464f0c18b8347293e0d4a008c00500360c64012833d081e0ccc0018321011e148c18b83530d36020c008834f08e600a4399824529560eba014c00500360c6434d8011069e12848104025800a006c041801509f6103c199802506ae) (ReplayFast.packedGroup 6 0x4e000800b00250026000800500120d64009c33f037e0aba004c0d30001000e00080090026000c10181c1213d004e95583b4800700040088003215e034a004c0010006001400490af01a600460008e7d005500263588008801f000445a82f70a021f3400d400b8002017c28a841480130cfc0df800900160044760877b0efa1c8c0074011800220ac00188850022040a005c0011056000c033800b2176004628091d1002d003e0008849278a091a001c001104e000a004c6bf0d92318411a91c08007002400080030d6a119429c800b000a08644248e9110de118c0169051030a112c007920904c9002e0008067042602ea004c0270001000e0488001a67200240058053000a018c00080710026148c53480208003005400880090006000401b801f0042006401280990f52002c02980a929ba01747f68240802b007400180010a76002c02985b90c0217ec098801103be007c010800500320094031807f0442065424784851322265c1a281468023007c010800300020064012800500c6002c0298083035a128400a8010803f000c000800b00a601140ee401d80061d84000400b8006002c004801f0042001403192470f5200a402e86a30f16440c183801d008a02a4174865f159500a6001801d001601140548af2803f001400e80030016007c03881db00962d4428280290dba028406d84491ef500a600e801f00e22d44282801d0006002c08a84af0931007e0518062803b00740028062803b020c00e80090006002c02284ef0032008429d876100de126411284c5064e0cec219829900b9007600480030016088c2e5804501520094351876120c6126455a80ff244a479c02e8071003e146402a801d0a4a0a3c63283be803f000c005853b04d5007628c83008033177c00440018032001c014800b2672000402980211f4a1ea47b08031000a018c00e8a6900e10076012869b00423df4399800500c60ad404184731f15002e00580192672009200cc02f00560082005c029005e00840038fa50f523d3c29380290d3600bc01080071f4a1ea47a786690f1621cc00c800b0c2a3a3a00cc7010e060c3c33f400b805200bc010869b05be00bc01080071f4a00a434d8f790f521e2c7a786690c4200c47be85cb0016088c0d7833f00420c3c9448e8f00320cdc16489bd13220944158830108b2305c4ea804f070e079440c816f1062007a005c00b00521a6c0178021000e3e943d4878b1ec200c47be8f79251211b400e88330b5a0c3c94483df003e12940d1856f109a3ab44578406803b00a434d802f0042001c7d287a910e63d840188f7d12160c3c00e400b805200bc01080070d363de47d287a90f1650dc7b080311efa1cd439c88dd108a211c41a800a803b14bc03c400b861e4a2474782df07be11b400f800b04ae0074252402f800200a2015c5df000d00a699c8064800f0014003802880370b4c1b44019861e0142004c00300550016002801b00860064637808f005e021c00484ef006a00849d6803b012e023201ac0050036010c00c8c6f011e13bc002801b0086002400c802f010e068c89e8f5918fe0232017c0090036010c00280190aca00bc04680210aea010487187a510ae31bc82b808e800b010c01c802f000a0082017c0190a4200ba002c039000a159400c800900864f9c63780730ca602aa002c03d00320024021869b1da631bc3578005227a06d47b6873301ca13bc03a400582de010c00284c1006900e600c8043007200fc6378084807f010c00c803f20de022a01fc0430012015c0108fa50f523d3c02692c0807300fc021801900724eb40108fa50f4a215c0188fb118f900fe02180090b6200e400c93ad0042068c01e809d0f42043c01f4039801216c40218223008e0124063805700423e9455f88e90f4a11dc83c8d05007201a4331840680af4ee400c40498086011c00c84f5274a00847d287a10032010c00485b120de1e7403940478032010c0238c6f00c1011e020801918de00240cf85b1008613d49d28021013a1e8401fd06f0f3a02aa00dcb470033010c1118009003200840238113005600c404c87a91ec21e2c00d807f03461e8473882d9009200fc0324049804a19c434d847325120cdc16f83df13b210142528e65080d006e02180190042011c0128113005600249f38065066e006c23989d8808f010c03b80198086011400080650032012402380a700fd01267b8821700ba016c04140478012044c021802b006e0004032804501520164097805c8033010c00080651492010c000806527ce01fc3b0853b0012020c0d294b10e7a0ffc00c86970ef6125c1508ae11fd100260218009008e0084024806a808f011c021804908b60092024c8950011011e00488950012010c089802b00623e943d288570092011c97b40498086025419f8009010601242b281d300fe068454b40498086044c0158fa50f4a215c28887a110be00c403881b3008e012409a80570b4616a42c584eb09ce0b949978633056201945e291668093044c02189fb0055011e2b681130086415c015400980fa010c0299401008601ec049800900da1d84029853500fa01240238507024e078a03dc04300f601de22d80208013010c03d8021001201f434d8fa50f521e847a7885f0cd2188403b84ef01023d7c9c2407d80861abc029407ba772014a03bc4f500a5)) (q (ReplayFast.packedGroup 2 0x4006801126721ac400480050002002c19f81bf0a7a4e44019810307a6000c04182f9096e51e2001c0010a7a040c005833f037e00cc9c883d30006131400740038002004c001805f06e1000e0008003013e39f4003825307fe0bc44038eb120f2230420e805f07ca3f841e1873d2209000e00080030045) (ReplayFast.packedGroup 0 0x2672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46094 : (runProg 6 (evenMask 217) (s46094,get4 s46094 0) p46094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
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
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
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
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h35 h38 h47 h52 h54 h72 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s46094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R (R (R Z4852 u8 8) u72 72) u112 112),Z751,Z751⟩,⟨(R u21 Z1456 21),Z6264,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u111 Z2432 111) u112 112),Z7337,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z181,Z3697,Z181,Z181⟩,⟨Z927,Z5192,Z927,Z927⟩,⟨(R u91 Z1580 91),Z6511,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2829 u53 53)⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨(R (R Z1145 u85 85) u118 118),Z5955,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1889 101),Z6827,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z643 u5 5),(R (R Z4737 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1321,Z6096,Z1321,Z1321⟩,⟨(R u108 Z2155 108),Z7062,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z771,(R (R (R Z4901 u8 8) u72 72) u124 124),Z771,Z771⟩,⟨Z1501,Z6308,Z1501,Z1501⟩,⟨Z2541,Z7432,Z2541,Z2541⟩⟩,⟨⟨(R Z294 u72 72),Z3746,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z970 91),Z5371,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z6713,Z1620,Z1620⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u27 Z528 27),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1168,Z5982,Z1168,Z1168⟩,⟨(R u101 Z1935 101),Z6901,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z679,(R (R Z4766 u8 8) u72 72),Z679,Z679⟩,⟨Z1356,Z6137,Z1356,Z1356⟩,⟨(R (R u108 Z2271 108) u112 112),Z7116,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3603,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z809,Z5077,Z809,Z809⟩,⟨Z1529,Z6369,Z1529,Z1529⟩,⟨(R u116 Z2676 116),Z7635,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z352,Z3810,Z352,Z352⟩,⟨(R Z1013 u52 52),(R Z5462 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1648 128),Z6740,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2931 121)⟩,⟨⟨Z579,(R (R Z4036 u8 8) u72 72),Z579,Z579⟩,⟨Z1206,Z6030,Z1206,Z1206⟩,⟨Z2011,Z6934,Z2011,Z2011⟩,(R u128 Z3187 128)⟩,⟨⟨Z701,(R (R (R Z4801 u8 8) u22 22) u72 72),Z701,Z701⟩,⟨(R u91 Z1383 91),Z6178,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7191,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z885,Z5116,Z885,Z885⟩,⟨Z1547,Z6461,Z1547,Z1547⟩,(R u101 Z2740 101)⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,⟨(R u116 Z1033 116),(R (R Z5690 u112 112) u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6773,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z606 108),Z4156,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1249,Z6054,Z1249,Z1249⟩,⟨(R u57 Z2076 57),Z7010,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z717,(R (R (R Z4823 u8 8) u72 72) u124 124),Z717,Z717⟩,⟨(R u27 Z1400 27),Z6225,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z7266,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3522,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z755,(R (R Z4858 u8 8) u72 72),Z755,Z755⟩,⟨(R u21 Z1467 21),Z6286,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7351,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z191,Z3713,Z191,Z191⟩,⟨Z932,(R Z5282 u124 124),Z932,Z932⟩,⟨(R u91 Z1590 91),Z6605,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2845⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨(R u21 Z1149 21),Z5960,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1893 101),Z6857,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z666,(R (R Z4749 u8 8) u72 72),Z666,Z666⟩,⟨Z1330,Z6105,Z1330,Z1330⟩,⟨(R Z2168 u98 98),Z7071,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,Z4908,Z783,Z783⟩,⟨Z1507,Z6320,Z1507,Z1507⟩,⟨(R u54 (R u34 Z2560 34) 54),Z7462,(R u54 (R u34 Z2560 34) 54),(R u54 (R u34 Z2560 34) 54)⟩⟩,⟨⟨Z298,Z3758,Z298,Z298⟩,⟨(R u91 Z979 91),(R Z5422 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1631 u64 64),Z6717,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u91 Z548 91),(R (R Z4004 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1182,Z5997,Z1182,Z1182⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6906,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z683,(R (R Z4771 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1364 27),Z6145,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7146,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z826 u112 112),(R Z5090 u22 22),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1535,Z6377,Z1535,Z1535⟩,⟨(R u116 Z2683 116),Z7665,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3816,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1018,(R (R Z5492 u22 22) u112 112),Z1018,Z1018⟩,⟨(R u128 Z1652 128),Z6749,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z590 u44 44),(R (R Z4044 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6036,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6944,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 Z3197 128)⟩,⟨⟨Z705,(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),Z705,Z705⟩,⟨(R u91 Z1388 91),Z6187,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z7203,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z905 u22 22),Z5153,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1552,Z6469,Z1552,Z1552⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨(R u21 Z1053 21),(R (R Z5735 u112 112) u124 124),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6782,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z610 108),(R Z4180 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1253 u72 72),Z6058,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),Z7038,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u111 Z3257 111)⟩,⟨⟨Z721,(R (R (R Z4831 u8 8) u72 72) u112 112),Z721,Z721⟩,⟨(R u27 Z1404 27),Z6235,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z7295,Z2374,Z2374⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u111 Z760 111),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1483,Z6295,Z1483,Z1483⟩,⟨Z2488,Z7399,Z2488,Z2488⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3721,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z936,(R Z5315 u22 22),Z936,Z936⟩,⟨(R u91 Z1597 91),Z6621,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2856⟩,⟨⟨Z509,(R (R Z3974 u8 8) u72 72),Z509,Z509⟩,⟨Z1157,Z5964,Z1157,Z1157⟩,⟨(R u101 Z1897 101),Z6885,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z671,(R (R Z4754 u8 8) u72 72),Z671,Z671⟩,⟨Z1347,Z6112,Z1347,Z1347⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7083,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z793,(R Z4960 u22 22),Z793,Z793⟩,⟨Z1516,Z6342,Z1516,Z1516⟩,⟨(R (R Z2592 u98 98) u118 118),Z7506,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3763,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z989,(R Z5432 u22 22),Z989,Z989⟩,⟨Z1640,Z6725,Z1640,Z1640⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u91 Z557 91),(R (R Z4012 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1194,Z6005,Z1194,Z1194⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6917,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,Z3155⟩,⟨⟨Z687,(R (R (R Z4781 u8 8) u72 72) u124 124),Z687,Z687⟩,⟨(R u27 Z1372 27),Z6161,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),Z7174,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z830,(R Z5096 u22 22),Z830,Z830⟩,⟨Z1539,Z6393,Z1539,Z1539⟩,⟨(R u116 Z2692 116),Z7721,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1025 116),(R Z5568 u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u34 Z1726 34),Z6756,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u108 Z595 108),Z4126,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1228,Z6042,Z1228,Z1228⟩,⟨(R (R Z2059 u72 72) u112 112),Z6957,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,Z3211⟩,⟨⟨Z709,(R (R (R Z4811 u8 8) u22 22) u72 72),Z709,Z709⟩,⟨(R u91 Z1392 91),Z6191,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2333,Z7213,Z2333,Z2333⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3668,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z910,(R Z5169 u124 124),Z910,Z910⟩,⟨(R u27 Z1559 27),Z6485,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2806⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R Z5850 u112 112) u124 124),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u35 Z1825 35),Z6794,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u121 Z2978 121)⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6070,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u34 Z2126 34),Z7045,(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u128 Z3305 128)⟩,⟨⟨Z725,(R (R Z4839 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1425 91),Z6246,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2379 u112 112),Z7305,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u111 Z765 111),(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1496,Z6303,Z1496,Z1496⟩,⟨(R (R Z2511 u33 33) u53 53),Z7409,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3741,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z951 27),Z5350,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1608,Z6665,Z1608,Z1608⟩,(R u54 Z2862 54)⟩,⟨⟨(R u27 Z515 27),(R (R Z3982 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1162 21),Z5971,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1902 101),Z6890,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z675,(R (R Z4759 u8 8) u72 72),Z675,Z675⟩,⟨Z1352,Z6122,Z1352,Z1352⟩,⟨(R u108 Z2253 108),Z7093,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z801 u8 8),Z5061,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1525 u22 22),Z6356,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2616 u52 52),Z7520,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3786,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1003,(R Z5441 u22 22),Z1003,Z1003⟩,⟨Z1644,Z6733,Z1644,Z1644⟩,(R u57 Z2917 57)⟩,⟨⟨Z567,(R (R (R Z4022 u8 8) u72 72) u112 112),Z567,Z567⟩,⟨(R Z1198 u85 85),Z6021,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1988 101),Z6924,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u54 Z3175 54)⟩,⟨⟨Z691,(R (R Z4787 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1379 91),Z6171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7182,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z5101 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1543,Z6449,Z1543,Z1543⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u65 Z450 65),Z3829,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1029,(R Z5636 u112 112),Z1029,Z1029⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6765,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,Z2946⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,⟨Z1236,Z6046,Z1236,Z1236⟩,⟨(R (R Z2063 u72 72) u112 112),Z6980,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z713,(R (R (R Z4819 u8 8) u72 72) u112 112),Z713,Z713⟩,⟨(R u27 Z1396 27),Z6203,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z7236,Z2341,Z2341⟩,Z3447⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3691,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z920,(R Z5184 u124 124),Z920,Z920⟩,⟨(R u27 Z1566 27),Z6503,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2816⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨Z1135,Z5895,Z1135,Z1135⟩,⟨(R u116 Z1863 116),Z6804,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z637,(R Z4724 u124 124),Z637,Z637⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6080,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2140 u44 44),Z7054,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z732,(R (R Z4844 u8 8) u72 72),Z732,Z732⟩,⟨Z1447,Z6250,Z1447,Z1447⟩,⟨(R u111 Z2427 111),Z7314,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,(R (R Z4855 u8 8) u72 72),Z752,Z752⟩,⟨Z1457,Z6270,Z1457,Z1457⟩,⟨(R (R u111 Z2433 111) u112 112),Z7341,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R Z188 u72 72),Z3707,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z929,Z5199,Z929,Z929⟩,⟨(R u91 Z1584 91),Z6512,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2830 u53 53)⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨(R (R Z1146 u85 85) u118 118),Z5956,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1890 101),Z6831,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z647,(R (R Z4738 u8 8) u72 72),Z647,Z647⟩,⟨Z1324,Z6101,Z1324,Z1324⟩,⟨(R u108 Z2156 108),Z7066,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z777,(R (R (R Z4902 u8 8) u72 72) u124 124),Z777,Z777⟩,⟨Z1503,Z6317,Z1503,Z1503⟩,⟨(R u54 (R u34 Z2547 34) 54),Z7436,(R u54 (R u34 Z2547 34) 54),(R u54 (R u34 Z2547 34) 54)⟩⟩,⟨⟨(R Z295 u72 72),Z3747,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z971 91),(R Z5415 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u64 64),Z6714,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u27 Z531 27),(R (R Z3996 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1173,Z5984,Z1173,Z1173⟩,⟨(R u101 Z1940 101),Z6902,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z680,(R (R Z4767 u8 8) u72 72),Z680,Z680⟩,⟨Z1357,Z6138,Z1357,Z1357⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7120,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3604,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z815,(R Z5085 u124 124),Z815,Z815⟩,⟨Z1530,Z6370,Z1530,Z1530⟩,⟨(R u116 Z2677 116),Z7637,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R Z1014 u52 52),(R Z5469 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1649,Z6742,Z1649,Z1649⟩,(R u121 Z2932 121)⟩,⟨⟨Z582,(R (R (R Z4038 u8 8) u72 72) u124 124),Z582,Z582⟩,⟨Z1208,Z6032,Z1208,Z1208⟩,⟨Z2028,Z6935,Z2028,Z2028⟩,(R u128 Z3188 128)⟩,⟨⟨Z702,(R (R (R Z4802 u8 8) u22 22) u72 72),Z702,Z702⟩,⟨(R u91 Z1384 91),Z6179,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7194,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z887,Z5121,Z887,Z887⟩,⟨Z1548,Z6462,Z1548,Z1548⟩,(R (R Z2748 u85 85) u118 118)⟩,⟨⟨Z471,Z3839,Z471,Z471⟩,⟨(R u116 Z1034 116),(R Z5691 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6777,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z607 108),Z4168,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1250 u72 72),Z6055,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2080 57),Z7014,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u128 Z3246 128)⟩,⟨⟨Z718,(R (R Z4826 u8 8) u72 72),Z718,Z718⟩,⟨(R u27 Z1401 27),Z6226,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z7270,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z757 111),(R (R Z4859 u8 8) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1470,Z6288,Z1470,Z1470⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7371,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z192 u72 72),Z3716,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z933,(R Z5294 u112 112),Z933,Z933⟩,⟨(R u91 Z1591 91),Z6606,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2850⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,⟨(R u21 Z1150 21),Z5961,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1894 101),Z6861,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z668,(R (R Z4751 u8 8) u72 72),Z668,Z668⟩,⟨Z1331,Z6106,Z1331,Z1331⟩,⟨Z2170,Z7074,Z2170,Z2170⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z784,Z4911,Z784,Z784⟩,⟨Z1510,Z6326,Z1510,Z1510⟩,⟨(R u34 Z2561 34),Z7466,(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u91 Z980 91),(R Z5425 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u64 64),Z6719,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z4006 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1183,Z5998,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z6909,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z684,(R (R Z4772 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1365 27),Z6146,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,Z7150,Z2276,Z2276⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z827 u72 72) u112 112),(R Z5091 u22 22),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1536,Z6378,Z1536,Z1536⟩,⟨(R u116 Z2685 116),Z7676,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u116 Z1019 116),(R (R Z5503 u22 22) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1653,Z6750,Z1653,Z1653⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z591 u44 44),(R (R Z4046 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6038,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6947,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3200 128)⟩,⟨⟨Z706,(R (R (R Z4807 u8 8) u22 22) u72 72),Z706,Z706⟩,⟨(R u91 Z1389 91),Z6188,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z7204,Z2329,Z2329⟩,Z3436⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3663,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z906 u22 22),Z5161,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1553,Z6470,Z1553,Z1553⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z481,Z3858,Z481,Z481⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5736 u112 112),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1818,Z6785,Z1818,Z1818⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z611 108),(R Z4314 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1254,Z6059,Z1254,Z1254⟩,⟨Z2112,Z7039,Z2112,Z2112⟩,(R u128 Z3292 128)⟩,⟨⟨Z722,(R (R Z4834 u8 8) u72 72),Z722,Z722⟩,⟨(R u91 Z1421 91),Z6236,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u112 112),Z7296,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,(R (R Z4874 u8 8) u72 72),Z761,Z761⟩,⟨Z1489,Z6296,Z1489,Z1489⟩,⟨(R u57 Z2490 57),Z7400,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3722,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z941 27),(R Z5316 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z6622,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2857⟩,⟨⟨Z510,(R (R Z3976 u8 8) u72 72),Z510,Z510⟩,⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R u101 Z1898 101),Z6886,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z672,(R (R Z4755 u8 8) u72 72),Z672,Z672⟩,⟨Z1348,Z6114,Z1348,Z1348⟩,⟨(R u111 (R u108 Z2203 108) 111),Z7084,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z4975,Z796,Z796⟩,⟨Z1519,Z6343,Z1519,Z1519⟩,⟨Z2594,Z7510,Z2594,Z2594⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3764,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z992,(R Z5437 u22 22),Z992,Z992⟩,⟨(R u128 Z1641 128),Z6729,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u116 Z2904 116)⟩,⟨⟨Z560,(R (R Z4014 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1195 u85 85),Z6006,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1974 37),Z6918,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3158⟩,⟨⟨Z688,(R (R Z4782 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1374 27),Z6162,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2294 37),Z7176,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z5098 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1540,Z6394,Z1540,Z1540⟩,⟨(R (R u116 Z2694 116) u124 124),Z7806,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1026,(R Z5591 u112 112),Z1026,Z1026⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6758,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,(R u121 Z2943 121)⟩,⟨⟨Z596,Z4128,Z596,Z596⟩,⟨Z1229,Z6043,Z1229,Z1229⟩,⟨(R Z2060 u72 72),Z6971,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3226⟩,⟨⟨Z710,(R (R (R Z4812 u8 8) u22 22) u72 72),Z710,Z710⟩,⟨(R u91 Z1393 91),Z6192,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z7227,Z2335,Z2335⟩,Z3443⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z911,(R Z5174 u112 112),Z911,Z911⟩,⟨(R u27 Z1560 27),Z6486,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2811⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5874,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u34 Z1831 34),Z6795,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u121 Z2979 121)⟩,⟨⟨Z628,Z4568,Z628,Z628⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6071,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2134 34),Z7047,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z726,(R (R Z4840 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1426 91),Z6247,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z7308,Z2380,Z2380⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u111 Z766 111),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1498 u85 85),Z6304,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z7423,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3742,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z954 27),Z5352,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1609,Z6666,Z1609,Z1609⟩,(R u54 Z2863 54)⟩,⟨⟨(R u27 Z518 27),(R (R Z3984 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1163 21),Z5972,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1903 101),Z6893,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z676,(R (R (R Z4761 u8 8) u72 72) u112 112),Z676,Z676⟩,⟨Z1353,Z6123,Z1353,Z1353⟩,⟨(R u108 Z2258 108),Z7107,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z803 u8 8),(R Z5070 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1526 u22 22),Z6357,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2621 116),Z7540,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3787,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1006,(R Z5442 u22 22),Z1006,Z1006⟩,⟨(R u128 Z1645 128),Z6734,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u57 Z2926 57)⟩,⟨⟨Z570,(R (R (R Z4024 u8 8) u72 72) u112 112),Z570,Z570⟩,⟨Z1199,Z6022,Z1199,Z1199⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6926,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u54 Z3176 54)⟩,⟨⟨Z698,(R (R Z4789 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1380 91),Z6172,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z7186,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u65 Z859 65),Z5103,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,Z6450,Z1544,Z1544⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨(R u116 Z1030 116),Z5639,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6767,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨Z603,Z4140,Z603,Z603⟩,⟨Z1238,Z6047,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z6984,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3237 u47 47)⟩,⟨⟨Z714,(R (R Z4820 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1397 27),Z6204,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z7240,Z2342,Z2342⟩,Z3449⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3692,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z921,(R Z5187 u124 124),Z921,Z921⟩,⟨(R u27 Z1570 27),Z6504,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2824⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1138,Z5907,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6818,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z639 u5 5),(R (R Z4733 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6093,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2144 108),Z7056,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R Z747 u47 47),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u21 Z1449 21),Z6261,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u111 Z2429 111) u112 112),Z7318,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z753,(R (R (R Z4856 u8 8) u72 72) u124 124),Z753,Z753⟩,⟨(R u21 Z1461 21),Z6272,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u111 Z2434 111),Z7345,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R Z189 u72 72),Z3708,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z930,(R Z5216 u22 22),Z930,Z930⟩,⟨(R u91 Z1585 91),Z6525,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2841⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,⟨(R Z1147 u118 118),Z5958,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1891 101),Z6833,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z650,(R (R Z4739 u8 8) u72 72),Z650,Z650⟩,⟨Z1326,Z6102,Z1326,Z1326⟩,⟨(R u108 Z2159 108),Z7068,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z778,(R (R Z4903 u8 8) u72 72),Z778,Z778⟩,⟨Z1504,Z6318,Z1504,Z1504⟩,⟨(R u34 Z2551 34),Z7438,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R Z296 u72 72),Z3749,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z973 91),Z5417,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1629 u64 64),Z6715,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u91 Z541 91),(R (R Z4000 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1180,Z5986,Z1180,Z1180⟩,⟨(R (R Z1957 u98 98) u118 118),Z6903,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,(R u121 Z3136 121)⟩,⟨⟨Z681,(R (R Z4768 u8 8) u72 72),Z681,Z681⟩,⟨Z1358,Z6139,Z1358,Z1358⟩,⟨(R (R u108 Z2273 108) u124 124),Z7122,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z824 u72 72),(R Z5088 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1531,Z6371,Z1531,Z1531⟩,⟨(R u116 Z2679 116),Z7641,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1015 u52 52),(R (R Z5474 u22 22) u112 112),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u128 Z1650 128),Z6746,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1210,Z6034,Z1210,Z1210⟩,⟨(R Z2032 u38 38),Z6938,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3194⟩,⟨⟨Z703,(R (R (R Z4803 u8 8) u22 22) u72 72),Z703,Z703⟩,⟨(R u91 Z1385 91),Z6185,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7196,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z892,Z5134,Z892,Z892⟩,⟨Z1549,Z6463,Z1549,Z1549⟩,(R u54 Z2764 54)⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,⟨(R u116 Z1035 116),Z5694,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6779,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u57 Z2952 57)⟩,⟨⟨Z608,Z4172,Z608,Z608⟩,⟨(R Z1251 u72 72),Z6056,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2086 u33 33),Z7025,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z719,(R (R Z4827 u8 8) u72 72),Z719,Z719⟩,⟨(R u27 Z1402 27),Z6233,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z7281,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3525,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z758,(R (R (R Z4861 u8 8) u72 72) u112 112),Z758,Z758⟩,⟨Z1476,Z6293,Z1476,Z1476⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7375,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z193 u72 72),Z3718,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z934,(R (R Z5295 u112 112) u124 124),Z934,Z934⟩,⟨(R u91 Z1592 91),Z6607,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2853⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,⟨(R u21 Z1151 21),Z5962,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1895 101),Z6872,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z669,(R (R Z4752 u8 8) u72 72),Z669,Z669⟩,⟨Z1344,Z6108,Z1344,Z1344⟩,⟨(R u35 Z2185 35),Z7076,(R u35 Z2185 35),(R u35 Z2185 35)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,Z4917,Z787,Z787⟩,⟨Z1512,Z6328,Z1512,Z1512⟩,⟨(R u116 Z2571 116),Z7477,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3760,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z982 91),(R Z5427 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z6720,Z1634,Z1634⟩,Z2895⟩,⟨⟨(R u91 Z554 91),(R (R Z4008 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1184,Z5999,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z6911,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z685,(R (R Z4774 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1368 27),Z6147,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),Z7161,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z828 u72 72) u112 112),(R Z5093 u22 22),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1537,Z6379,Z1537,Z1537⟩,⟨(R u116 Z2686 116),Z7706,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨Z1021,Z5528,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6752,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z592,(R (R Z4048 u8 8) u72 72),Z592,Z592⟩,⟨(R (R Z1225 u8 8) u22 22),Z6040,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6951,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3203⟩,⟨⟨Z707,(R (R (R Z4809 u8 8) u22 22) u72 72),Z707,Z707⟩,⟨(R u91 Z1390 91),Z6189,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z7207,Z2330,Z2330⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R Z908 u22 22),(R Z5162 u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u27 Z1554 27),Z6471,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z482,Z3859,Z482,Z482⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5805,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u35 (R u34 Z1819 34) 35),Z6787,(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,(R u57 Z2956 57)⟩,⟨⟨Z612,Z4448,Z612,Z612⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6060,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z7041,Z2117,Z2117⟩,(R u128 Z3294 128)⟩,⟨⟨Z723,(R (R (R Z4835 u8 8) u72 72) u124 124),Z723,Z723⟩,⟨(R u91 Z1422 91),Z6238,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u112 112),Z7299,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u111 Z763 111),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1494 u85 85),Z6301,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2497 57),Z7403,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u27 Z945 27),Z5340,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,Z6623,Z1603,Z1603⟩,Z2858⟩,⟨⟨Z511,(R (R Z3978 u8 8) u72 72),Z511,Z511⟩,⟨(R u21 Z1160 21),Z5969,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1899 101),Z6887,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3105⟩,⟨⟨Z673,(R (R Z4756 u8 8) u72 72),Z673,Z673⟩,⟨Z1350,Z6116,Z1350,Z1350⟩,⟨(R u111 Z2209 111),Z7087,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z798 u8 8),(R Z5014 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1521 u22 22),Z6344,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u35 Z2606 35),Z7514,(R u35 Z2606 35),(R u35 Z2606 35)⟩⟩,⟨⟨(R Z326 u5 5),Z3774,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z995,(R Z5439 u22 22),Z995,Z995⟩,⟨(R u128 Z1642 128),Z6731,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u128 Z2905 128)⟩,⟨⟨Z565,(R (R Z4016 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1196 u85 85),Z6007,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6920,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u54 Z3166 54)⟩,⟨⟨Z689,(R (R (R Z4784 u8 8) u22 22) u72 72),Z689,Z689⟩,⟨(R u27 Z1377 27),Z6169,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),Z7177,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u1 Z840 1),(R (R Z5099 u22 22) u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1541,Z6395,Z1541,Z1541⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R u65 Z443 65),Z3825,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1027,Z5594,Z1027,Z1027⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6762,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u108 Z598 108),(R Z4132 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1231,Z6044,Z1231,Z1231⟩,⟨(R (R Z2061 u72 72) u112 112),Z6974,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z711,(R (R Z4813 u8 8) u72 72),Z711,Z711⟩,⟨Z1394,Z6201,Z1394,Z1394⟩,⟨Z2336,Z7230,Z2336,Z2336⟩,Z3445⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3689,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z914,(R (R Z5175 u112 112) u124 124),Z914,Z914⟩,⟨(R u27 Z1564 27),Z6501,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2813⟩,⟨⟨Z486,Z3863,Z486,Z486⟩,⟨Z1132,Z5878,Z1132,Z1132⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6798,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2980 121)⟩,⟨⟨Z631,(R Z4684 u124 124),Z631,Z631⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u34 Z2135 34),Z7051,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z727,(R (R (R Z4842 u8 8) u72 72) u112 112),Z727,Z727⟩,⟨(R u91 Z1428 91),Z6248,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u112 112),Z7309,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u111 Z768 111),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R Z1499 u85 85),Z6305,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z7426,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3743,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z964 91),Z5354,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1617,Z6667,Z1617,Z1617⟩,Z2869⟩,⟨⟨(R u27 Z522 27),(R (R Z3988 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1164 21),Z5974,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1904 101),Z6895,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z677,(R (R Z4764 u8 8) u72 72),Z677,Z677⟩,⟨Z1354,Z6124,Z1354,Z1354⟩,⟨(R u108 Z2264 108),Z7110,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3601,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z804,Z5075,Z804,Z804⟩,⟨Z1527,Z6358,Z1527,Z1527⟩,⟨(R u116 Z2627 116),Z7544,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3789,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1011 u52 52),(R Z5443 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1646,Z6736,Z1646,Z1646⟩,(R u57 Z2929 57)⟩,⟨⟨Z576,(R (R Z4028 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1200 u85 85),Z6023,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6930,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u54 Z3178 54)⟩,⟨⟨Z699,(R (R (R Z4799 u8 8) u22 22) u72 72),Z699,Z699⟩,⟨(R u91 Z1381 91),Z6174,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z7188,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3412⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3641,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u65 Z866 65),Z5111,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,Z6451,Z1545,Z1545⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨(R u116 Z1031 116),(R Z5656 u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u35 Z1772 35),Z6768,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u108 Z604 108),Z4152,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1242,Z6048,Z1242,Z1242⟩,⟨(R u57 Z2070 57),Z6986,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3239 128)⟩,⟨⟨Z715,(R (R Z4821 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1398 27),Z6210,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z7242,Z2345,Z2345⟩,Z3462⟩⟩,⟨⟨⟨Z175,Z3694,Z175,Z175⟩,⟨Z922,(R Z5190 u124 124),Z922,Z922⟩,⟨(R u27 Z1571 27),Z6509,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2827 u53 53)⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,⟨(R (R Z1143 u85 85) u118 118),Z5953,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1879 37),Z6821,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2999⟩,⟨⟨(R Z640 u5 5),(R (R Z4734 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1307,Z6094,Z1307,Z1307⟩,⟨(R u108 Z2147 108),Z7057,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R Z748 u47 47),(R (R Z4847 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1450,Z6262,Z1450,Z1450⟩,⟨(R (R u111 Z2430 111) u112 112),Z7332,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z754 111),(R (R Z4857 u8 8) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u21 Z1462 21),Z6285,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2450,Z7347,Z2450,Z2450⟩⟩,⟨⟨(R Z190 u72 72),Z3712,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z931,Z5235,Z931,Z931⟩,⟨(R u91 Z1586 91),Z6526,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2843⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1148,Z5959,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z6837,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z665,(R (R Z4741 u8 8) u72 72),Z665,Z665⟩,⟨Z1329,Z6103,Z1329,Z1329⟩,⟨Z2162,Z7070,Z2162,Z2162⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z781,(R Z4906 u22 22),Z781,Z781⟩,⟨Z1506,Z6319,Z1506,Z1506⟩,⟨(R u54 (R u34 Z2558 34) 54),Z7442,(R u54 (R u34 Z2558 34) 54),(R u54 (R u34 Z2558 34) 54)⟩⟩,⟨⟨(R Z297 u72 72),Z3756,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z977 91),(R Z5421 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1630 u64 64),Z6716,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u116 Z2892 116)⟩,⟨⟨(R u91 Z544 91),(R (R Z4002 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1181,Z5988,Z1181,Z1181⟩,⟨Z1958,Z6905,Z1958,Z1958⟩,(R u121 Z3137 121)⟩,⟨⟨Z682,(R (R (R Z4769 u8 8) u22 22) u72 72),Z682,Z682⟩,⟨(R u27 Z1363 27),Z6140,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7126,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z825 u72 72) u112 112),(R Z5089 u22 22),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1534,Z6372,Z1534,Z1534⟩,⟨(R u116 Z2680 116),Z7661,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1016,(R Z5479 u22 22),Z1016,Z1016⟩,⟨(R u128 Z1651 128),Z6748,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z588 u44 44),(R (R Z4042 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1219,Z6035,Z1219,Z1219⟩,⟨(R (R Z2033 u8 8) u38 38),Z6940,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3196 128)⟩,⟨⟨Z704,(R (R (R Z4804 u8 8) u22 22) u72 72),Z704,Z704⟩,⟨(R u91 Z1387 91),Z6186,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z7200,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z898,(R Z5135 u124 124),Z898,Z898⟩,⟨Z1551,Z6464,Z1551,Z1551⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨Z475,Z3841,Z475,Z475⟩,⟨Z1036,(R Z5734 u112 112),Z1036,Z1036⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6781,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z609 108),(R Z4178 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1252 u72 72),Z6057,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2093 121),Z7037,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u111 Z3251 111)⟩,⟨⟨Z720,(R (R Z4828 u8 8) u72 72),Z720,Z720⟩,⟨(R u27 Z1403 27),Z6234,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),Z7293,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 Z759 111),(R (R Z4862 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1477,Z6294,Z1477,Z1477⟩,⟨(R (R Z2461 u44 44) u64 64),Z7386,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3719,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z935,(R Z5314 u22 22),Z935,Z935⟩,⟨(R u91 Z1596 91),Z6608,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2855⟩,⟨⟨Z508,Z3885,Z508,Z508⟩,⟨(R u21 Z1152 21),Z5963,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1896 101),Z6884,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z670,(R (R (R Z4753 u8 8) u22 22) u72 72),Z670,Z670⟩,⟨Z1345,Z6110,Z1345,Z1345⟩,⟨(R (R Z2193 u44 44) u47 47),Z7080,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z790,Z4927,Z790,Z790⟩,⟨Z1513,Z6341,Z1513,Z1513⟩,⟨(R u116 Z2582 116),Z7504,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3762,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z985,(R Z5431 u22 22),Z985,Z985⟩,⟨(R u128 Z1636 128),Z6723,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u91 Z555 91),(R (R Z4010 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1193,Z6000,Z1193,Z1193⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6915,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z686,(R (R Z4780 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1371 27),Z6148,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),Z7173,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z829 u72 72) u112 112),(R (R Z5095 u22 22) u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1538,Z6380,Z1538,Z1538⟩,⟨(R u116 Z2689 116),Z7710,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1022 116),Z5538,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6753,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z593,Z4052,Z593,Z593⟩,⟨(R (R Z1227 u8 8) u22 22),Z6041,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2058 u112 112),Z6953,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R Z3209 u118 118)⟩,⟨⟨Z708,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z708,Z708⟩,⟨(R u91 Z1391 91),Z6190,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,Z7209,Z2332,Z2332⟩,Z3439⟩⟩,⟨⟨⟨Z161,Z3666,Z161,Z161⟩,⟨(R Z909 u22 22),Z5163,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u27 Z1558 27),Z6472,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R Z5847 u112 112) u124 124),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u35 (R u34 Z1822 34) 35),Z6791,(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,(R u121 Z2977 121)⟩,⟨⟨Z618,(R Z4460 u124 124),Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6069,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2122 34),Z7042,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u128 Z3299 128)⟩,⟨⟨Z724,(R (R Z4838 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1423 91),Z6245,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u112 112),Z7301,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,(R (R (R Z4885 u8 8) u72 72) u112 112),Z764,Z764⟩,⟨(R Z1495 u85 85),Z6302,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2503 57),Z7405,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3739,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z947 27),Z5341,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1606,Z6624,Z1606,Z1606⟩,Z2859⟩,⟨⟨Z512,(R (R Z3980 u8 8) u72 72),Z512,Z512⟩,⟨(R u21 Z1161 21),Z5970,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1901 101),Z6889,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z674,(R (R Z4757 u8 8) u72 72),Z674,Z674⟩,⟨Z1351,Z6121,Z1351,Z1351⟩,⟨(R u108 Z2251 108),Z7089,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3596,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z799 u8 8),(R Z5058 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1524 u22 22),Z6354,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u35 Z2613 35),Z7516,(R u35 Z2613 35),(R u35 Z2613 35)⟩⟩,⟨⟨Z343,Z3784,Z343,Z343⟩,⟨Z1001,(R (R Z5440 u22 22) u124 124),Z1001,Z1001⟩,⟨Z1643,Z6732,Z1643,Z1643⟩,(R u57 Z2916 57)⟩,⟨⟨Z566,(R (R Z4020 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1197 u85 85),Z6008,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1987 101),Z6921,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u54 Z3167 54)⟩,⟨⟨Z690,(R (R Z4785 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1378 91),Z6170,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2299 u47 47),Z7180,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3635,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5100 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,Z6396,Z1542,Z1542⟩,(R u116 Z2696 116)⟩,⟨⟨(R u65 Z447 65),Z3828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u116 Z1028 116),(R Z5601 u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6764,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z600 108),Z4134,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1232,Z6045,Z1232,Z1232⟩,⟨(R (R Z2062 u72 72) u112 112),Z6976,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z712,(R (R Z4816 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1395 27),Z6202,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,Z7232,Z2339,Z2339⟩,Z3446⟩⟩,⟨⟨⟨Z165,Z3690,Z165,Z165⟩,⟨Z918,(R Z5180 u124 124),Z918,Z918⟩,⟨(R u27 Z1565 27),Z6502,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2815⟩,⟨⟨Z488,Z3864,Z488,Z488⟩,⟨Z1133,Z5891,Z1133,Z1133⟩,⟨(R u108 Z1862 108),Z6800,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z634,Z4688,Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6078,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u34 Z2137 34),Z7053,(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z729,(R (R Z4843 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1446 u124 124),Z6249,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 Z2420 111),Z7312,(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u111 Z770 111),(R (R Z4899 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1500,Z6306,Z1500,Z1500⟩,⟨Z2537,Z7428,Z2537,Z2537⟩⟩,⟨⟨Z293,Z3745,Z293,Z293⟩,⟨(R u91 Z967 91),Z5361,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z6668,Z1618,Z1618⟩,(R u54 Z2875 54)⟩,⟨⟨(R u27 Z524 27),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1167,Z5976,Z1167,Z1167⟩,⟨(R u101 Z1933 101),Z6899,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z678,(R (R (R Z4765 u8 8) u72 72) u124 124),Z678,Z678⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7112,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z806,Z5076,Z806,Z806⟩,⟨Z1528,Z6360,Z1528,Z1528⟩,⟨(R Z2646 u99 99),Z7555,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z350 u72 72),Z3791,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1012 u52 52),(R Z5452 u22 22),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1647 128),Z6737,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2930 121)⟩,⟨⟨Z577,(R (R Z4032 u8 8) u72 72),Z577,Z577⟩,⟨Z1201,Z6029,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6932,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3181 u64 64)⟩,⟨⟨Z700,(R (R (R Z4800 u8 8) u22 22) u72 72),Z700,Z700⟩,⟨(R u91 Z1382 91),Z6177,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z7190,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3413⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3642,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z883,Z5113,Z883,Z883⟩,⟨Z1546,Z6452,Z1546,Z1546⟩,(R u101 Z2738 101)⟩,⟨⟨Z463,Z3835,Z463,Z463⟩,⟨Z1032,(R Z5677 u124 124),Z1032,Z1032⟩,⟨(R u35 Z1773 35),Z6771,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u57 Z2949 57)⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,⟨(R Z1248 u72 72),Z6053,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2074 57),Z6990,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z716,(R (R Z4822 u8 8) u72 72),Z716,Z716⟩,⟨(R u27 Z1399 27),Z6212,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z7246,Z2348,Z2348⟩,Z3463⟩⟩,⟨⟨⟨Z176,Z3696,Z176,Z176⟩,⟨Z924,(R Z5191 u124 124),Z924,Z924⟩,⟨(R u27 Z1572 27),Z6510,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2828 u53 53)⟩,⟨⟨Z497,Z3874,Z497,Z497⟩,⟨(R (R Z1144 u85 85) u118 118),Z5954,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z6823,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1319,Z6095,Z1319,Z1319⟩,⟨Z2150,Z7060,Z2150,Z2150⟩,Z3317⟩,⟨⟨(R Z749 u47 47),(R (R Z4849 u8 8) u72 72),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u21 Z1455 21),Z6263,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u111 Z2431 111) u112 112),Z7335,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩,Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46094 ok46094)
