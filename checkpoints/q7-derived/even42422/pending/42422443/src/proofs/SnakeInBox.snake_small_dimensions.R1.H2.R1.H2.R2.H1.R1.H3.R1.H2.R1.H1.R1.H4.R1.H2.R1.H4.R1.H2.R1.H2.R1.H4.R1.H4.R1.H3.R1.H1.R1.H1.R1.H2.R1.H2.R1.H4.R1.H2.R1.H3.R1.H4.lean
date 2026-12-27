import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s35445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (node (lf 8117414157133615890572) (lf 810740299956912168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844221082) (lf 6493893499862860808200) (lf 855787295844221082) (lf 855787295844221082)) (lf 131956832239784)) (node (node (lf 756688309946753158) (lf 138548129915004) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 55528894308389) (lf 630578722608611336) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238511067168) (lf 8781343810401557757964) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16980549845)) (node (node (lf 14161240211) (lf 105562780729408) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 1112479277443743758) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 6051252713483388846100) (lf 1712209) (lf 1712209)) (lf 139654890127552)) (node (node (lf 6789122479188201341064) (lf 94568469561372) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 990879885126164512) (lf 1532083) (lf 1532083)) (node (lf 53332555817045) (lf 8781587017975575740452) (lf 53332555817045) (lf 53332555817045)) (lf 3375401))) (node (node (node (lf 729663413244969092) (lf 3424615) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 105014166282383) (lf 9372080988917983051816) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658630518499585720348) (lf 6936669400828223897608) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 69826572574767)) (node (node (lf 7527046286980775231620) (lf 756690508969213980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368103) (lf 936847137911209992) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 7674692288364302270476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523849851)) (node (node (lf 117108525703317) (lf 774704908015468568) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243471) (lf 693635714461679636) (lf 4228243471) (lf 4228243471)) (node (lf 14430150867) (lf 8781496937186935144468) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 9297969746852769595420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759956) (lf 1071946878650048548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9298154428528259072156) (lf 3326257))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 53330676293663) (lf 1080969475228827712) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 7674638242969750470664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 62129856716849)) (node (node (lf 97316511015053) (lf 94569275457576) (lf 97316511015053) (lf 97316511015053)) (node (lf 26940786647049) (lf 1112473779751305228) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 6493947546356924235790) (lf 745551) (lf 745551)) (lf 2072701)) (node (node (lf 14429659287) (lf 810742501127651352) (lf 14429659287) (lf 14429659287)) (node (lf 1071961176731410574) (lf 1071938083161489428) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416725) (lf 7674638252865355120666) (lf 16443416725) (lf 16443416725)) (lf 3178773)) (node (node (lf 51129505521677) (lf 810742501530304542) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 936852088599216188) (lf 1564823) (lf 1564823)) (lf 6778806307) (lf 3375425))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 864779649745649808) (lf 9298239976024551850036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575583) (lf 8117206980551277395980) (lf 12953575583) (lf 12953575583)) (lf 2023651)) (node (node (lf 114910844559497) (lf 810743600102408238) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524453) (lf 936825696293617676) (lf 12416524453) (lf 12416524453)) (node (lf 1810637) (lf 7674638246268285353998) (lf 1810637) (lf 1810637)) (lf 1720444884832141374)) (node (node (lf 10330428900450345582600) (lf 711654507863588892) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783057) (lf 1071955127940530202) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869907) (lf 8117360113933724549152) (lf 6241869907) (lf 6241869907)) (lf 3326235)) (node (node (lf 121508719730843) (lf 837764099965665320) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639513) (lf 1071977665580089436) (lf 8120639513) (lf 8120639513)) (lf 16443547813) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 18144022421519) (lf 837761896110571560) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004372998078618) (lf 8781289765007005958152) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16107995304)) (node (node (lf 1269899) (lf 131952939196528) (lf 1269899) (lf 1269899)) (node (lf 10773348921001831055364) (lf 806225706286743560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575601) (lf 7674566187574735667212) (lf 12953575601) (lf 12953575601)) (lf 16443416757)) (node (node (lf 46732801122323) (lf 9664462920) (lf 46732801122323) (lf 46732801122323)) (node (lf 103365905588364) (lf 1112492471583473678) (lf 103365905588364) (lf 103365905588364)) (node (lf 1513271053890756686) (lf 8781370836397368541204) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16913400000)) (node (node (lf 50031738740763) (lf 94568469954588) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 1071955128343183392) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605853) (lf 8781496952580097933360) (lf 68725718605853) (lf 68725718605853)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 10671579287) (lf 1080959579624177710) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 6051252706886319079432) (lf 103916399665325) (lf 103916399665325)) (lf 140203907735783)) (node (node (lf 1216014783430770703) (lf 837755302262030364) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 6912598055) (lf 1112510063367127048) (lf 6912598055) (lf 6912598055)) (node (lf 14228750468) (lf 8781587004781436207116) (lf 14228750468) (lf 14228750468)) (lf 8523833403)) (node (node (lf 7822122132367603810436) (lf 702645111196188696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61027123585039) (lf 806234503185203220) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 6051252716781923729434) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 33537319477275) (lf 864776896805077020) (lf 33537319477275) (lf 33537319477275)) (node (lf 466967) (lf 936847140595564592) (lf 466967) (lf 466967)) (lf 139652608213198) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 10625756950164884652056) (lf 139649520484472) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 8117414143935113560072) (lf 4362592315) (lf 4362592315)) (lf 16175194289)) (node (node (lf 114908697059465) (lf 95669055520814) (lf 114908697059465) (lf 114908697059465)) (node (lf 10920724715757726105608) (lf 1112477078286237708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925325) (lf 6051252710184853962766) (lf 1925325) (lf 1925325)) (lf 8389369917)) (node (node (lf 14429708439) (lf 94568201519128) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688745) (lf 1112479278249050138) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 8117414153830718210074) (lf 1761367) (lf 1761367)) (lf 3293461)) (node (node (lf 51131384569877) (lf 94568604172318) (lf 51131384569877) (lf 51131384569877)) (node (lf 2023575) (lf 990895280101228604) (lf 2023575) (lf 2023575)) (lf 15772459235) (lf 3522881))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2617548835) (lf 1080969471202164800) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 6051198665889813790732) (lf 17114325179) (lf 17114325179)) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 95667176276014) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879653513) (lf 990868891822161932) (lf 11879653513) (lf 11879653513)) (node (lf 663631) (lf 8117414147233648443406) (lf 663631) (lf 663631)) (lf 2089211)) (node (node (lf 10805780631) (lf 6641584557038233780252) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833297) (lf 1112479278651703328) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255135771) (lf 8781496943784004911136) (lf 8255135771) (lf 8255135771)) (lf 3490079)) (node (node (lf 103914654638221) (lf 94569275260968) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 5682227753418909384712) (lf 12953526441) (lf 12953526441)) (lf 7449927779) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 10551816850933027127318) (lf 864783493874843688) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723839311931) (lf 6493920521460625080328) (lf 68723839311931) (lf 68723839311931)) (lf 8389533797)) (node (node (lf 17985404941) (lf 711652313672171544) (lf 17985404941) (lf 17985404941)) (node (lf 125906229469349) (lf 806232303356608520) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 6936714439023520940044) (lf 12953559225) (lf 12953559225)) (lf 974935)) (node (node (lf 83418980732527781374738436) (lf 1080981567977685078) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 1112503466699915278) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 8117306064141126238228) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260675)) (node (node (lf 10404369013426501156891) (lf 783712101901647900) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93091568007182266614972436) (lf 806241101328810020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492372788973043740) (lf 8117504244514963456060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 10671546511) (lf 98967590010932) (lf 10671546511) (lf 10671546511)) (node (lf 106115557138605) (lf 8117288043145546956808) (lf 106115557138605) (lf 106115557138605)) (lf 9372026984762366017742)) (node (node (lf 96217938927759) (lf 1080949682140479516) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503515811) (lf 639588116323221516) (lf 15503515811) (lf 15503515811)) (node (lf 125358554316932) (lf 6051198666989325418510) (lf 125358554316932) (lf 125358554316932)) (lf 16980599003)) (node (node (lf 7822230220957885309060) (lf 7084261376612771282968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015240155279) (lf 1112485874916261908) (lf 105015240155279) (lf 105015240155279)) (node (lf 1745107) (lf 8117288053041151606810) (lf 1745107) (lf 1745107)) (lf 3293453)) (node (node (lf 51129237069845) (lf 1080949679992864796) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515699) (lf 990890336124108848) (lf 1515699) (lf 1515699)) (lf 139652339712158) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910169) (lf 95665565466670) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 8781641045777941495816) (lf 4228341807) (lf 4228341807)) (lf 1974449)) (node (node (lf 88520417976457) (lf 11543904328) (lf 88520417976457) (lf 88520417976457)) (node (lf 11342766245) (lf 1112479277309526028) (lf 11342766245) (lf 11342766245)) (node (lf 1695883) (lf 8117288046444081840142) (lf 1695883) (lf 1695883)) (lf 139105067049149)) (node (node (lf 13745439023113) (lf 9297969744653746339864) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333678120) (lf 1112492472388780058) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150809) (lf 8781641055673546145818) (lf 14430150809) (lf 14430150809)) (lf 3473689)) (node (node (lf 88521223397517) (lf 837756398552432670) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 990906279244038224) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 83572548526104) (lf 92918464454791) (lf 92918464454791)) (node (lf 811043) (lf 8053850184) (lf 811043) (lf 811043)) (node (lf 1581121) (lf 8117234002149041668108) (lf 1581121) (lf 1581121)) (lf 8121131109)) (node (node (lf 1204243) (lf 98965710962740) (lf 1204243) (lf 1204243)) (node (lf 163831125229602) (lf 1071933685114978316) (lf 163831125229602) (lf 163831125229602)) (node (lf 647183) (lf 8781641049076476379150) (lf 647183) (lf 647183)) (lf 17114816751)) (node (node (lf 10805780629) (lf 8855193845887406506012) (lf 10805780629) (lf 10805780629)) (node (lf 8855301943827497287824) (lf 1112485875721568288) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846135515) (lf 6936768495413189017636) (lf 16846135515) (lf 16846135515)) (lf 3277089)) (node (node (lf 121506572181645) (lf 6862972514117985091624) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 6936606350433440595976) (lf 1531963) (lf 1531963)) (lf 15504007335) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 92367030583336) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 8781316786604770230280) (lf 35738221977629) (lf 35738221977629)) (lf 24428642404)) (node (node (lf 6346382602072256233604) (lf 837753103238774808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412490009117514285188) (lf 806241099449761800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 6936768482219049484300) (lf 106115288670369) (lf 106115288670369)) (lf 206716307161204)) (node (node (lf 83418980840616371656237060) (lf 1080990364070707302) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060967) (lf 1071955127135223822) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107603027) (lf 8117360107336654782484) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 6862999529118679597084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 936847139790258212) (lf 103915996881045) (lf 103915996881045)) (lf 1135028616763703500) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 18144022470681) (lf 864793394579767354) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 7674584199774221926408) (lf 139101174472861) (lf 139101174472861)) (lf 9372022478413690945710)) (node (node (lf 7600842271574581174410) (lf 810734804009386014) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8486285992611741450374) (lf 806225706555179020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229558850879494) (lf 8117234003248553295886) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 17114816699)) (node (node (lf 5838725143) (lf 9297870665461944008728) (lf 5838725143) (lf 5838725143)) (node (lf 131404458745999) (lf 1112503467102568468) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482325) (lf 7674584209669826576410) (lf 16443482325) (lf 16443482325)) (lf 3244303)) (node (node (lf 18143888187405) (lf 6862945487022662680606) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 1071955129416925232) (lf 1564851) (lf 1564851)) (lf 193520556802080) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 106113677861009) (lf 864790090944610356) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 6051171644292049518604) (lf 8523341871) (lf 8523341871)) (lf 111830139851395718072385586)) (node (node (lf 114909770817677) (lf 131952939237488) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716705222821) (lf 1112485874379390988) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220938) (lf 7674584203072756809742) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 139104664395965)) (node (node (lf 31338296188937) (lf 774706007795548188) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318524526761) (lf 1112503467505221658) (lf 97318524526761) (lf 97318524526761)) (node (lf 14363033752) (lf 8117306070738196004896) (lf 14363033752) (lf 14363033752)) (lf 3195163)) (node (node (lf 103914386186389) (lf 1080950779504492574) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543129) (lf 1071971068510322768) (lf 4362543129) (lf 4362543129)) (lf 1876195) (lf 3162443))) (node (node (node (lf 6198790635083801870468) (lf 102264246198330) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351717) (lf 98418102820912) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 6493947545257412608012) (lf 35737953509409) (lf 35737953509409)) (lf 8389566517)) (node (node (lf 10134659219) (lf 102264245649466) (lf 10134659219) (lf 10134659219)) (node (lf 163831125229602) (lf 806232303759261710) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027448463) (lf 6936669407425293664276) (lf 14027448463) (lf 14027448463)) (lf 17114833089)) (node (node (lf 101715631349897) (lf 783720903631814684) (lf 101715631349897) (lf 101715631349897)) (node (lf 483379) (lf 936836688792412192) (lf 483379) (lf 483379)) (node (lf 1794203) (lf 7674692301558441803812) (lf 1794203) (lf 1794203)) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 9297942731852075089960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8254873627) (lf 5460875831733246869512) (lf 8254873627) (lf 8254873627)) (lf 15504023721) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 9297969753449839362088) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 6936615357632695353352) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131956832239784)) (node (node (lf 756688309946753156) (lf 139647641542782) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 55528088969221) (lf 1112466082901360648) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115691421857) (lf 6051252709085342334988) (lf 106115691421857) (lf 106115691421857)) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 1080969473349779520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580074636) (lf 806241099852414990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192777) (lf 6493974571253223391252) (lf 62128917192777) (lf 62128917192777)) (lf 17047716032)) (node (node (lf 1269787) (lf 94568469757980) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 990890335050367008) (lf 1466531) (lf 1466531)) (node (lf 68725987057755) (lf 8781641061171104284708) (lf 68725987057755) (lf 68725987057755)) (lf 3408169))) (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 10805829775) (lf 810743601981456430) (lf 10805829775) (lf 10805829775)) (node (lf 11658900736126696767516) (lf 7674539163777948139528) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 13503584177088541540430)) (node (node (lf 1171471) (lf 94568470151196) (lf 1171471) (lf 1171471)) (node (lf 3154452519) (lf 1112503466297262088) (lf 3154452519) (lf 3154452519)) (node (lf 15369674957) (lf 8117414146134136815628) (lf 15369674957) (lf 15369674957)) (lf 8389615707)) (node (node (lf 117108257235077) (lf 6641530511643681980440) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449600047) (lf 1112473780288176148) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8117504222524730900500) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 1286173) (lf 1286173)) (node (lf 9002857884217955877012) (lf 1071955128611618852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1135028616360984732) (lf 3375413))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 53330676293661) (lf 1135012670757371968) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 8117360100739585015816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7583965233)) (node (node (lf 114908697059469) (lf 810740301567524904) (lf 114908697059469) (lf 114908697059469)) (node (lf 31338833158153) (lf 720652909616037900) (lf 31338833158153) (lf 31338833158153)) (node (lf 22146662478) (lf 6936669404126758780942) (lf 22146662478) (lf 22146662478)) (lf 8389615709)) (node (node (lf 10671546515) (lf 837764098891923480) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 806232304564568090) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 8117360110635189665818) (lf 16443482325) (lf 16443482325)) (lf 3195157)) (node (node (lf 51131384602653) (lf 864785697058848798) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 936852084572684348) (lf 2023615) (lf 2023615)) (lf 6913024035) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 864779649745617040) (lf 864793389479493690) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114341567) (lf 8781289767206029213708) (lf 17114341567) (lf 17114341567)) (lf 2023635)) (node (node (lf 114910844690577) (lf 864786795630952494) (lf 114910844690577) (lf 114910844690577)) (node (lf 11342749833) (lf 1112503466565697548) (lf 11342749833) (lf 11342749833)) (node (lf 1679501) (lf 8117360104038119899150) (lf 1679501) (lf 1679501)) (lf 1720444884563640382)) (node (node (lf 88520954929301) (lf 711654509474201628) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 738678303241830432) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 8781442900588476366880) (lf 8255152219) (lf 8255152219)) (lf 3490077)) (node (node (lf 88521223348365) (lf 864785697729937448) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 1112519964609069148) (lf 12953526453) (lf 12953526453)) (lf 1876133) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 34636831121423) (lf 837761897721184296) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 5682263782215928414216) (lf 1548349) (lf 1548349)) (lf 16040943843)) (node (node (lf 1155085) (lf 1135012668542779456) (lf 1155085) (lf 1155085)) (node (lf 10773348927598900822020) (lf 806229004821676040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575585) (lf 8117288045344570212364) (lf 12953575585) (lf 12953575585)) (lf 991351)) (node (node (lf 29139004497941) (lf 131951059927112) (lf 29139004497941) (lf 29139004497941)) (node (lf 103365704188044) (lf 936826793187762190) (lf 103365704188044) (lf 103365704188044)) (node (lf 131955422773452) (lf 6493992585651732906004) (lf 131955422773452) (lf 131955422773452)) (lf 3162371)) (node (node (lf 50031738707987) (lf 1135001674567352348) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 1071944680231256096) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 8117504237917893689392) (lf 68725987057693) (lf 68725987057693)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3260781) (lf 1409392645) (lf 1409392645)) (node (lf 105014032031887) (lf 837768498280611892) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 6493974564656153624584) (lf 103916399599773) (lf 103916399599773)) (lf 140203773485287)) (node (node (lf 9961593105864873598982) (lf 864776900026302492) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11745435815) (lf 1071931485487259656) (lf 11745435815) (lf 11745435815)) (node (lf 15302492292) (lf 8781641047976964751372) (lf 15302492292) (lf 15302492292)) (lf 8255135803)) (node (node (lf 7822230220957885309074) (lf 8855139800492854706200) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 91277957943850287122137102) (lf 1112479277846396948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 6493974574551758274586) (lf 51132995624981) (lf 51132995624981)) (lf 3195149)) (node (node (lf 51129505521691) (lf 8855301932278463594524) (lf 51129505521691) (lf 51129505521691)) (node (lf 516135) (lf 936845487502917680) (lf 516135) (lf 516135)) (lf 119861130412190) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 10625756967207516225564) (lf 8855301942174068244526) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 8781496930589865377800) (lf 4362592303) (lf 4362592303)) (lf 16175194289)) (node (node (lf 97317584773263) (lf 98967590404148) (lf 97317584773263) (lf 97317584773263)) (node (lf 10920724719606218145800) (lf 738667308125552652) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679499) (lf 6493974567954688507918) (lf 1679499) (lf 1679499)) (lf 14020088513050675216444)) (node (node (lf 14429642887) (lf 8855220865286147522584) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446959) (lf 806241100657721370) (lf 62126769446959) (lf 62126769446959)) (node (lf 1540295949585891350) (lf 8781496940485470027802) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3326229)) (node (node (lf 51131384569869) (lf 6862999530218191224862) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 1112510066856788028) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789603) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 3408255) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 303139) (lf 105561170116672) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 6493920523659648335884) (lf 12819226783) (lf 12819226783)) (lf 9224480056518695862450)) (node (node (lf 7674638256168252850316) (lf 837768496401563700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524425) (lf 1112510063635562508) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 8781496933888400261134) (lf 7449747535) (lf 7449747535)) (lf 2089199)) (node (node (lf 10268893321) (lf 6862945485923151052828) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320616) (lf 792721498770374688) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12765696388745191374874) (lf 8117504229121800667168) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3522847)) (node (node (lf 121506840682637) (lf 1135001675372658728) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 5903588682303826657288) (lf 12953526425) (lf 12953526425)) (lf 7449927719) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 10551816850933027127310) (lf 864783495485456424) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33539064504349) (lf 6936642379230459625480) (lf 33539064504349) (lf 33539064504349)) (lf 200119438671972)) (node (node (lf 147336437276676) (lf 756688309945958424) (lf 147336437276676) (lf 147336437276676)) (node (lf 125906229502117) (lf 1112477078017802248) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 7674584201973245181964) (lf 106115557105825) (lf 106115557105825)) (lf 2089207)) (node (node (lf 83418980840616371656237074) (lf 126453501706336) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719375) (lf 990890333842407438) (lf 3288719375) (lf 3288719375)) (node (lf 131955422773392) (lf 8781388850795878055956) (lf 131955422773392) (lf 131955422773392)) (lf 3293443)) (node (node (lf 10404369013426366930962) (lf 7895990175650529263644) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916265447589) (lf 792723702357032996) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441811996) (lf 8781587031169715273788) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 12819095695) (lf 98967590207540) (lf 12819095695) (lf 12819095695)) (node (lf 139101174472885) (lf 8781370829800298774536) (lf 139101174472885) (lf 139101174472885)) (lf 8855513644349823500462)) (node (node (lf 6420178585566483398790) (lf 85771571626012) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11745419399) (lf 806222408020246540) (lf 11745419399) (lf 11745419399)) (node (lf 6912860233) (lf 6493920524759159963662) (lf 6912860233) (lf 6912860233)) (lf 16980598971)) (node (node (lf 2080579607) (lf 711652310450946072) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 846775146168942612) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916693) (lf 8781370839695903424538) (lf 14295916693) (lf 14295916693)) (lf 3326221)) (node (node (lf 33537051025421) (lf 1144000075715772444) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 990888683031461936) (lf 1564857) (lf 1564857)) (lf 1144034166482518174) (lf 3391803))) (node (node (node (lf 122887) (lf 3473785) (lf 122887) (lf 122887)) (node (lf 106113677910161) (lf 837768493180338228) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341791) (lf 5460875833932270125068) (lf 4228341791) (lf 4228341791)) (lf 16174948529)) (node (node (lf 97316510998665) (lf 116559776448596) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318121824393) (lf 792710503654096908) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 8781370833098833657870) (lf 1925339) (lf 1925339)) (lf 16980549853)) (node (node (lf 18143619768329) (lf 864774697781821464) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369155862660497448) (lf 936833390257528858) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1753300) (lf 6493992592248802672672) (lf 1753300) (lf 1753300)) (lf 3490073)) (node (node (lf 103914654638235) (lf 864777996316704798) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 1112510068198965328) (lf 3825639449) (lf 3825639449)) (lf 6778806309) (lf 3375433))) (node (node (node (lf 92919001325703) (lf 85771571781660) (lf 92919001325703) (lf 92919001325703)) (node (lf 11208532131) (lf 126451891093600) (lf 11208532131) (lf 11208532131)) (node (lf 35738356260913) (lf 8781316788803793485836) (lf 35738356260913) (lf 35738356260913)) (lf 8121131093)) (node (node (lf 1812111379) (lf 1080962876280012852) (lf 1812111379) (lf 1812111379)) (node (lf 19998818338) (lf 1112519959240359948) (lf 19998818338) (lf 19998818338)) (node (lf 7449731087) (lf 5903651739295679725588) (lf 7449731087) (lf 7449731087)) (lf 140204578824383)) (node (node (lf 101715094446217) (lf 756690507358601244) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 846764694902824992) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853147) (lf 7674638258362913259556) (lf 14832853147) (lf 14832853147)) (lf 3326241)) (node (node (lf 121508719730837) (lf 7084333443002902364200) (lf 121508719730837) (lf 121508719730837)) (node (lf 34638710399003) (lf 7674476113383164837896) (lf 34638710399003) (lf 34638710399003)) (lf 16040911015) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 1134999473396383784) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 5903651732698609958920) (lf 68723839311925) (lf 68723839311925)) (lf 200119438671972)) (node (node (lf 7526974222789667537028) (lf 83572548173848) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8412526037914533249156) (lf 1112485874110955528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953526449) (lf 7674638245168773726220) (lf 12953526449) (lf 12953526449)) (lf 1693419988264583224)) (node (node (lf 117108257235091) (lf 1135039057157390448) (lf 117108257235091) (lf 117108257235091)) (node (lf 61027123601455) (lf 1071934784626606094) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107619411) (lf 8781442893991406600212) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 7084360458003596869660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134702859460757) (lf 1112503468176310308) (lf 134702859460757) (lf 134702859460757)) (lf 995415378645057692) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 102266124894266) (lf 53328528793629) (lf 53328528793629)) (node (lf 103915996946589) (lf 8117306057544056471560) (lf 103915996946589) (lf 103915996946589)) (lf 1974385)) (node (node (lf 7600842271574514024582) (lf 837756401773658142) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1384489) (lf 693631311851765772) (lf 1384489) (lf 1384489)) (node (lf 1468229559387799558) (lf 8781316789903305113614) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 16846250171)) (node (node (lf 10268893331) (lf 774711505085333528) (lf 10268893331) (lf 10268893331)) (node (lf 855780697969049742) (lf 990890334245060628) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832803989) (lf 8117306067439661121562) (lf 14832803989) (lf 14832803989)) (lf 3260687)) (node (node (lf 33537319477269) (lf 756691605259616286) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466535) (lf 1071953476324278320) (lf 1466535) (lf 1466535)) (lf 193520556703776) (lf 3277117))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 7084274890716363292816) (lf 98964100350004) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341855) (lf 6493893502061884063756) (lf 8523341855) (lf 8523341855)) (lf 2056437)) (node (node (lf 114910844559501) (lf 11543904376) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318121808009) (lf 846775145632071692) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712333) (lf 8117306060842591354894) (lf 1712333) (lf 1712333)) (lf 1139548161054572732)) (node (node (lf 10330320810210796666888) (lf 6420178592157042720796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783085) (lf 990890334647713818) (lf 106114751783085) (lf 106114751783085)) (node (lf 1753240) (lf 8781388857392947822624) (lf 1753240) (lf 1753240)) (lf 3244315)) (node (node (lf 121506572230805) (lf 86869472444446) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120705081) (lf 1112519963803762768) (lf 8120705081) (lf 8120705081)) (lf 15369789605) (lf 3195211))) (node (node (node (lf 684626317392527492) (lf 105562781081664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29139809902627) (lf 135805658841139) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806208975238779568176) (lf 6936669403027247153164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564533)) (node (node (lf 10403094675) (lf 102264245846074) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511141) (lf 720654013691068430) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958095) (lf 7674539170375017906196) (lf 1958095) (lf 1958095)) (lf 17114734785)) (node (node (lf 10805780617) (lf 810742501396086812) (lf 10805780617) (lf 10805780617)) (node (lf 417827) (lf 936847139521822752) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 8117414159328276348964) (lf 14698569883) (lf 14698569883)) (lf 3260709)) (node (node (lf 8117414157133615939732) (lf 6862999535715749363752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94905178124558541550665754) (lf 5682236760618164142088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175128745) (lf 3539287))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (node (lf 18144022454295) (lf 9371756729744811786280) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 7674485120582419595272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15436906664)) (node (node (lf 1155211) (lf 1134990678310223896) (lf 1155211) (lf 1155211)) (node (lf 10773132748219717271556) (lf 806222407751811080) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575613) (lf 6493974566855176880140) (lf 12953575613) (lf 12953575613)) (lf 16443547861)) (node (node (lf 1220629) (lf 105562780926016) (lf 1220629) (lf 1220629)) (node (lf 103365905588388) (lf 1112485874513608718) (lf 103365905588388) (lf 103365905588388)) (node (lf 1513262256791076936) (lf 7674566191972782178324) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139654890127552)) (node (node (lf 50031738724379) (lf 1035922482765021212) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 1112510064977739808) (lf 1466515) (lf 1466515)) (node (lf 53332555816989) (lf 7674692308155511570480) (lf 53332555816989) (lf 53332555816989)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 12819112095) (lf 837765199745728558) (lf 12819112095) (lf 12819112095)) (node (lf 11658900734477227950108) (lf 8117261021547782684680) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 13503521126143398363182)) (node (node (lf 1216014782356905990) (lf 783712106733486108) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 6912548903) (lf 990890333439754248) (lf 6912548903) (lf 6912548903)) (node (lf 15369674885) (lf 8781496932788888633356) (lf 15369674885) (lf 15369674885)) (lf 8389615675)) (node (node (lf 117110136316053) (lf 6862891440528599253016) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468943) (lf 806232304161914900) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 8781587009179482718228) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 18143888236565) (lf 837755299040804892) (lf 18143888236565) (lf 18143888236565)) (node (lf 516153) (lf 846775148047990832) (lf 516153) (lf 516153)) (lf 17114554583) (lf 3391797))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 53330676293657) (lf 11543707720) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 8781442887394336833544) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1974511)) (node (node (lf 88520417992841) (lf 92368641196072) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339370061833) (lf 806232303625043980) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695949) (lf 7674539167076483022862) (lf 1695949) (lf 1695949)) (lf 8389566557)) (node (node (lf 14429642899) (lf 864785696656195608) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 1112477079225761818) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 8781442897289941483546) (lf 14832803989) (lf 14832803989)) (lf 3227925)) (node (node (lf 33537050976269) (lf 94568603975710) (lf 33537050976269) (lf 33537050976269)) (node (lf 1368215) (lf 1112503469786923068) (lf 1368215) (lf 1368215)) (lf 1594330349893869602) (lf 3440961))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 864779649611399312) (lf 102262635233338) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12819325103) (lf 5682263784414951669772) (lf 12819325103) (lf 12819325103)) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 95667176079406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101716705222793) (lf 990868890009886732) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 8781442890692871716878) (lf 14832738445) (lf 14832738445)) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 8855148809891132719132) (lf 10268893333) (lf 10268893333)) (node (lf 97318390276241) (lf 806234503990509600) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869851) (lf 7674692299359418548256) (lf 6241869851) (lf 6241869851)) (lf 3359007)) (node (node (lf 103914654638229) (lf 94569275064360) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416622761) (lf 5239505895649074839560) (lf 12416622761) (lf 12416622761)) (lf 16443547813) (lf 3178833)))) (node (node (node (node (lf 1161947396767268868) (lf 3375457) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 17044242358287) (lf 9297996775047603634216) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026805) (lf 5903624711100845686792) (lf 35738222026805) (lf 35738222026805)) (lf 16846282987)) (node (node (lf 147336437276676) (lf 138547794247776) (lf 147336437276676) (lf 147336437276676)) (node (lf 10773348927599102173188) (lf 1112473779482869768) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557171377) (lf 8781370831999322030092) (lf 106115557171377) (lf 106115557171377)) (lf 1040503)) (node (node (lf 46732801155093) (lf 138548129792072) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580074636) (lf 936847138313863182) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912791199888) (lf 6936714443421567451156) (lf 114912791199888) (lf 114912791199888)) (lf 3195139)) (node (node (lf 10404224882845128286226) (lf 1144008873822109724) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568025198314593337380) (lf 1112519960582537248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 8781587024572645507120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 10671579279) (lf 864790096044884020) (lf 10671579279) (lf 10671579279)) (node (lf 139100906021037) (lf 6936696422425988169736) (lf 139100906021037) (lf 139100906021037)) (lf 131407411994799)) (node (node (lf 87420906365063) (lf 85771571232796) (lf 87420906365063) (lf 87420906365063)) (node (lf 15503532199) (lf 1071955126732570632) (lf 15503532199) (lf 15503532199)) (node (lf 15302557828) (lf 5682263785514463297550) (lf 15302557828) (lf 15302557828)) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 6198817661073102192664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524477583) (lf 792714901700608020) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287651155091538) (lf 6936696432321592819738) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3244301)) (node (node (lf 15944730714125) (lf 9298023790048298139676) (lf 15944730714125) (lf 15944730714125)) (node (lf 516119) (lf 1112503468981616688) (lf 516119) (lf 516119)) (lf 139652608213150) (lf 3424567))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 10625756967207516209176) (lf 864786794020339758) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 8117504215927661133832) (lf 4362592287) (lf 4362592287)) (lf 132507191877809)) (node (node (lf 114909770817679) (lf 102266125287482) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318121824421) (lf 806234502648332300) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 6936696425724523053070) (lf 1794255) (lf 1794255)) (lf 16980599005)) (node (node (lf 7895918115861830975622) (lf 6862999526919656341528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 1112485875318915098) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761491) (lf 8117504225823265783834) (lf 1761491) (lf 1761491)) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 7084360459103108497438) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 1071960072789655603) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 3162439))) (node (node (node (lf 9740205152083657170948) (lf 3441023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6644080675) (lf 1135012667535917120) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 6936642381429482881036) (lf 17114325167) (lf 17114325167)) (lf 2007157)) (node (node (lf 7674638256168252850312) (lf 864790094165835828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6789194545579406164104) (lf 1071933684510515212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 8117504219226196017166) (lf 5436465167) (lf 5436465167)) (lf 17114718399)) (node (node (lf 88520954912905) (lf 7084306414808068325404) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 806241101060374560) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810651) (lf 8781587015776552484896) (lf 1810651) (lf 1810651)) (lf 3178785)) (node (node (lf 121508719763613) (lf 1144008874627416104) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416524441) (lf 6051162634893771505672) (lf 12416524441) (lf 12416524441)) (lf 13208400242012121219110) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 10551816850933027094542) (lf 9298023796645367906344) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570860085) (lf 7674512142180183867400) (lf 68723570860085) (lf 68723570860085)) (lf 24428544100)) (node (node (lf 86321394720901) (lf 94568201715736) (lf 86321394720901) (lf 86321394720901)) (node (lf 6641602578041397330052) (lf 806234502379896840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 8117306059743079727116) (lf 12953559217) (lf 12953559217)) (lf 2023655)) (node (node (lf 83418980840614172431630340) (lf 9664659552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449485359) (lf 1112510063769780238) (lf 7449485359) (lf 7449485359)) (node (lf 131955422757008) (lf 6936768486617095995412) (lf 131955422757008) (lf 131955422757008)) (lf 3318163)) (node (node (lf 87421711769747) (lf 8486285986010308657180) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 1112485875990003748) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733455517) (lf 8781641074365243818044) (lf 121510733455517) (lf 121510733455517)) (lf 3440943))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 7010483411371519295630) (lf 1135006073687605300) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 6493992579054663139336) (lf 106115557073053) (lf 106115557073053)) (lf 9372026984762365821102)) (node (node (lf 7600770206283894702214) (lf 1134992877669023772) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15503581351) (lf 639588120886624268) (lf 15503581351) (lf 15503581351)) (node (lf 6912925769) (lf 6936642382528994508814) (lf 6912925769) (lf 6912925769)) (lf 17114816747)) (node (node (lf 5838675991) (lf 8412426949922274918424) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 1112492471986126868) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 6493992588950267789338) (lf 14832804051) (lf 14832804051)) (lf 3162383)) (node (node (lf 51129237069837) (lf 9372080982320913285148) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 1112510066051481648) (lf 1515687) (lf 1515687)) (lf 53332555735073) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 88521223381137) (lf 8855274923874838855732) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523341883) (lf 5682236762817187397644) (lf 8523341883) (lf 8523341883)) (lf 16174948529)) (node (node (lf 114908697043081) (lf 11543904352) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653543) (lf 806241099718197260) (lf 11879653543) (lf 11879653543)) (node (lf 1794187) (lf 6493992582353198022670) (lf 1794187) (lf 1794187)) (lf 16980549821)) (node (node (lf 18143619751945) (lf 864774699392434200) (lf 18143619751945) (lf 18143619751945)) (node (lf 1369155863667154990) (lf 936847139119169562) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14363033752) (lf 6936714450018637217824) (lf 14363033752) (lf 14363033752)) (lf 3522841)) (node (node (lf 121506840682651) (lf 8855301933377975222302) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 1071971067906097203) (lf 8120639541) (lf 8120639541)) (lf 7852564517) (lf 3424585))) (node (node (node (lf 92919001325701) (lf 86871083409438) (lf 92919001325701) (lf 92919001325701)) (node (lf 15235063971) (lf 131949449314400) (lf 15235063971) (lf 15235063971)) (node (lf 35738222010417) (lf 5903651734897633214476) (lf 35738222010417) (lf 35738222010417)) (lf 8121131061)) (node (node (lf 5570207763) (lf 1135006071808557108) (lf 5570207763) (lf 5570207763)) (node (lf 19998916654) (lf 806225706689396750) (lf 19998916654) (lf 19998916654)) (node (lf 1712335) (lf 6051225691885624573972) (lf 1712335) (lf 1712335)) (lf 17114718399)) (node (node (lf 10268876937) (lf 9297915703657241051164) (lf 10268876937) (lf 10268876937)) (node (lf 1466419) (lf 846775146974248992) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 8117360116132747804708) (lf 1794259) (lf 1794259)) (lf 3178789)) (node (node (lf 121508719730829) (lf 783718700582027304) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124059) (lf 8117197971152999383048) (lf 4094124059) (lf 4094124059)) (lf 1108016365720846502) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 10805829787) (lf 1134999473396580392) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311901) (lf 6051225685288554807304) (lf 68723839311901) (lf 68723839311901)) (lf 1957999)) (node (node (lf 7527046280383705464964) (lf 1134990678645768216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412526040113556504708) (lf 846775145363636232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526433) (lf 8117360102938608271372) (lf 12953526433) (lf 12953526433)) (lf 1693419988264583224)) (node (node (lf 117108525670547) (lf 138548129792120) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026184060943) (lf 693635709898276884) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107586579) (lf 7674692292762348781588) (lf 6107586579) (lf 6107586579)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 810733699665920028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6936804533563976614036) (lf 990890335318802468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1135028616763703452) (lf 3244337))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 35736342749209) (lf 1135009372222488634) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 8781388844198808289288) (lf 139100905971885) (lf 139100905971885)) (lf 7584211025)) (node (node (lf 79724190736521) (lf 1080950781652107294) (lf 79724190736521) (lf 79724190736521)) (node (lf 22542605918217) (lf 806229005090111500) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 5903651735997144842254) (lf 5436416009) (lf 5436416009)) (lf 16846119099)) (node (node (lf 10671562903) (lf 756688306724732952) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410598) (lf 1071938082557026324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 2007253) (lf 8781388854094412939290) (lf 2007253) (lf 2007253)) (lf 3293455)) (node (node (lf 51129505521685) (lf 756691606870229022) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466519) (lf 1112519961656279088) (lf 1466519) (lf 1466519)) (lf 1585320401323032608) (lf 3309885))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 725166411895472272) (lf 1135006070466150452) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12953575611) (lf 6936615359831718608908) (lf 12953575611) (lf 12953575611)) (lf 2007267)) (node (node (lf 97317584773257) (lf 138550009004156) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879653541) (lf 936825693676134412) (lf 11879653541) (lf 11879653541)) (node (lf 14832771277) (lf 8781388847497343172622) (lf 14832771277) (lf 14832771277)) (lf 2089087)) (node (node (lf 10330428900450345598996) (lf 6862900449926877265948) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 1112510064575086618) (lf 106114751783081) (lf 106114751783081)) (node (lf 1736856) (lf 6936768493214165762080) (lf 1736856) (lf 1736856)) (lf 3277083)) (node (node (lf 103914386186381) (lf 783720904437121064) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825541145) (lf 1071977664975962163) (lf 3825541145) (lf 3825541145)) (lf 15369789605) (lf 3244363))) (node (node (node (lf 756683911430455428) (lf 9664815200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 55528088969251) (lf 630578718045208584) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806208975238779568160) (lf 7674539165976971395084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852433461)) (node (node (lf 14161191059) (lf 1035930178541109306) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 1112477078420455438) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695887) (lf 8117261028144852451348) (lf 1695887) (lf 1695887)) (lf 16980517057)) (node (node (lf 12416458905) (lf 837764099160358940) (lf 12416458905) (lf 12416458905)) (node (lf 417811) (lf 936836691409895456) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 8781496945983028166692) (lf 16846119067) (lf 16846119067)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 7084360464600666636328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559963) (lf 5903597689503081414664) (lf 105016045559963) (lf 105016045559963)) (lf 16175112361) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 18144022454287) (lf 7084387486198430908456) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 8117206978352254140424) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16108011688)) (node (node (lf 1171595) (lf 1134993976845107230) (lf 1171595) (lf 1171595)) (node (lf 10773348927599102173218) (lf 1112467182413004808) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115691323553) (lf 6936696424625011425292) (lf 106115691323553) (lf 106115691323553)) (lf 16443547829)) (node (node (lf 29138736029715) (lf 1135012668878323776) (lf 29138736029715) (lf 29138736029715)) (node (lf 96768634421388) (lf 846775145766289422) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513271052884099144) (lf 8117288049742616723476) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17047617728)) (node (node (lf 50029859659795) (lf 1080958479038808092) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482805) (lf 1071944679626792992) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 8117414165925346115632) (lf 68725718605909) (lf 68725718605909)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 87421577519247) (lf 864786797510000686) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126696718364) (lf 8781343808202534502408) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 13503584177088541343790)) (node (node (lf 1216014783430647814) (lf 810733704497758236) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3154436131) (lf 990866692798906376) (lf 3154436131) (lf 3154436131)) (node (lf 15302557900) (lf 8117504218126684389388) (lf 15302557900) (lf 15302557900)) (lf 8523833435)) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026049777679) (lf 1112477078823108628) (lf 61026049777679) (lf 61026049777679)) (node (lf 981902380739747986) (lf 8781641052375011262484) (lf 981902380739747986) (lf 981902380739747986)) (lf 3326217)) (node (node (lf 18143888236557) (lf 9297996768450533867548) (lf 18143888236557) (lf 18143888236557)) (node (lf 466983) (lf 1112492473865175088) (lf 466983) (lf 466983)) (lf 17114521759) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3539315) (lf 1006706695) (lf 1006706695)) (node (lf 10625612834976808796184) (lf 11543707744) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 7674692286165279014920) (lf 1564735) (lf 1564735)) (lf 16175194321)) (node (node (lf 97316511015049) (lf 92368641392680) (lf 97316511015049) (lf 97316511015049)) (node (lf 10920724719606218145828) (lf 720652914179440652) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794253) (lf 8117261024846317568014) (lf 1794253) (lf 1794253)) (lf 8389566525)) (node (node (lf 10671546503) (lf 94568201322520) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622121) (lf 806234503587856410) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416725) (lf 7674692296060883664922) (lf 16443416725) (lf 16443416725)) (lf 3277077)) (node (node (lf 51129237020685) (lf 1080958479173025822) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023591) (lf 990895284127760444) (lf 2023591) (lf 2023591)) (lf 15504023779) (lf 3506497))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1335331) (lf 1135009369001033786) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 5903624713299868942348) (lf 12819325087) (lf 12819325087)) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 1080959577745129518) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416589993) (lf 990890333708189708) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 7674692289463813898254) (lf 1695823) (lf 1695823)) (lf 17114816751)) (node (node (lf 88520954929289) (lf 774711505353768988) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766673) (lf 738678307805233184) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586587) (lf 8117414157129253093408) (lf 6107586587) (lf 6107586587)) (lf 3440927)) (node (node (lf 121506840682645) (lf 1080958479844114472) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622745) (lf 5460866824533992112136) (lf 12416622745) (lf 12416622745)) (lf 1892455) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 10551681742394114621454) (lf 9371783751342576058408) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 35738222026781) (lf 6051198663690790535176) (lf 35738222026781) (lf 35738222026781)) (lf 137454927306978)) (node (node (lf 17985282052) (lf 702645114417414168) (lf 17985282052) (lf 17985282052)) (node (lf 125905692598437) (lf 720650710592782344) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 6493992581253686394892) (lf 106115557171361) (lf 106115557171361)) (lf 974951)) (node (node (lf 83417800140907063963435012) (lf 117657408634966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 936826795805245454) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 7674584206371291693076) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227907)) (node (node (lf 10404368998033204142098) (lf 7084333436405832597532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337364) (lf 792723697793630244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861148) (lf 8781641067768174051376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 12819095707) (lf 98967589814324) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021021) (lf 7674566185375712411656) (lf 139100906021021) (lf 139100906021021)) (lf 140203773485231)) (node (node (lf 96216999387271) (lf 85771571429404) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745419427) (lf 1112519958971924488) (lf 11745419427) (lf 11745419427)) (node (lf 125358554316932) (lf 5903624714399380570126) (lf 125358554316932) (lf 125358554316932)) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 6641539518842936737816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131403519221927) (lf 806241100255068180) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804051) (lf 7674566195271317061658) (lf 14832804051) (lf 14832804051)) (lf 3260685)) (node (node (lf 33537051025429) (lf 85768350007324) (lf 33537051025429) (lf 33537051025429)) (node (lf 93696104730989123072213014) (lf 990888681219186736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139652608147614) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 106113677910173) (lf 1080959575597514798) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 8781587002582412951560) (lf 8523358271) (lf 8523358271)) (lf 1974481)) (node (node (lf 114910844559503) (lf 105564660170816) (lf 114910844559503) (lf 114910844559503)) (node (lf 92919941079177) (lf 738667312688955404) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 7674566188674247294990) (lf 1925327) (lf 1925327)) (lf 16980598973)) (node (node (lf 1253401) (lf 810731503863889944) (lf 1253401) (lf 1253401)) (node (lf 1369129474381430824) (lf 846775146571595802) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761431) (lf 8781587012478017601562) (lf 1761431) (lf 1761431)) (lf 3424537)) (node (node (lf 88521223397525) (lf 7084387480700872769566) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543157) (lf 1071960077420576828) (lf 4362543157) (lf 4362543157)) (lf 1053968771944571042) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (node (lf 319523) (lf 1144019866924875840) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 7674512144379207122956) (lf 17114325151) (lf 17114325151)) (lf 8389599349)) (node (node (lf 7674638256168252833928) (lf 98965710766132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959808035) (lf 1071955127001006092) (lf 3959808035) (lf 3959808035)) (node (lf 909391) (lf 8781587005880947834894) (lf 909391) (lf 909391)) (lf 2089151)) (node (node (lf 101715631349909) (lf 756690505747988508) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 792721503333777440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853203) (lf 8781641058972081029152) (lf 14832853203) (lf 14832853203)) (lf 3211553)) (node (node (lf 103914386137229) (lf 6641611585233067819048) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845361676440) (lf 6493884492663606050824) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040911075) (lf 3227987)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 9371810772940340330536) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860061) (lf 8117233999950018412552) (lf 68723570860061) (lf 68723570860061)) (lf 24428642416)) (node (node (lf 95118293082253) (lf 810731505474502680) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113757855906) (lf 1112479277041090568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559201) (lf 8781388846397831544844) (lf 12953559201) (lf 12953559201)) (lf 2023639)) (node (node (lf 83418980840616371454885892) (lf 138548129792096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189316623) (lf 1071934784022142990) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 7674638249566820237332) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 102814874558611) (lf 8855220867485170778140) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 846775147242684452) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 8781641085360360095824) (lf 139103053717661) (lf 139103053717661)) (lf 3457327))) (node (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (node (lf 1318945) (lf 1144013272942362676) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 6936714436824497684488) (lf 139101174472877) (lf 139101174472877)) (lf 9372026984762097385646)) (node (node (lf 7600842263877932630150) (lf 783713206245113886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15503515783) (lf 1112467182681440268) (lf 15503515783) (lf 15503515783)) (node (lf 1468220762757857286) (lf 7674512145478718750734) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 17114816731)) (node (node (lf 2080563219) (lf 711652312061558808) (lf 2080563219) (lf 2080563219)) (node (lf 131403384938639) (lf 936847138716516372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810645) (lf 6936714446720102334490) (lf 1810645) (lf 1810645)) (lf 3211535)) (node (node (lf 51131384569883) (lf 6641584558137745408030) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 1071953475719815216) (lf 1515671) (lf 1515671)) (lf 193520556802128) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 106113677893777) (lf 9297996781644673400884) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228243487) (lf 5903597691702104670220) (lf 4228243487) (lf 4228243487)) (lf 811091)) (node (node (lf 97317584773261) (lf 125355869470820) (lf 97317584773261) (lf 97317584773261)) (node (lf 11342766217) (lf 792710508217499660) (lf 11342766217) (lf 11342766217)) (node (lf 1925259) (lf 6936714440123032567822) (lf 1925259) (lf 1925259)) (lf 16980353213)) (node (node (lf 31338296188949) (lf 83570937561112) (lf 31338296188949) (lf 31338296188949)) (node (lf 1369155863667154984) (lf 936833392875012122) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14363033752) (lf 7674584212968361459744) (lf 14363033752) (lf 14363033752)) (lf 3162395)) (node (node (lf 86322065875085) (lf 86867861635102) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543145) (lf 1071971072536854608) (lf 4362543145) (lf 4362543145)) (lf 1603345245797105700) (lf 3457353))) (node (node (node (lf 92919001391241) (lf 11543904395) (lf 92919001391241) (lf 92919001391241)) (node (lf 1017911383462019235) (lf 98415821119502) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221944865) (lf 6051225687487578062860) (lf 35738221944865) (lf 35738221944865)) (lf 8389566565)) (node (node (lf 1812127763) (lf 864793392700719162) (lf 1812127763) (lf 1812127763)) (node (lf 19998916642) (lf 806229005224329230) (lf 19998916642) (lf 19998916642)) (node (lf 16040730831) (lf 6493947549655459119124) (lf 16040730831) (lf 16040730831)) (lf 17114833137)) (node (node (lf 12416393365) (lf 9371702679952213475356) (lf 12416393365) (lf 12416393365)) (node (lf 434227) (lf 1112492472791433248) (lf 434227) (lf 434227)) (node (lf 2056411) (lf 8781442902787499622436) (lf 2056411) (lf 2056411)) (lf 3195173)) (node (node (lf 6936696433977169445004) (lf 783718702192640040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341787) (lf 8781280757807751200776) (lf 4228341787) (lf 4228341787)) (lf 16175128805) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 88521357582479) (lf 1144006672785539112) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 6493947543058389352456) (lf 68723570810909) (lf 68723570810909)) (lf 62129856897071)) (node (node (lf 7527046286980976582794) (lf 711654512695427100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412526040113757855876) (lf 1112492471180820488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953460897) (lf 8781442889593360089100) (lf 12953460897) (lf 12953460897)) (lf 206716307161144)) (node (node (lf 99516339658901) (lf 1144052853481914492) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154436111) (lf 806229005626982420) (lf 3154436111) (lf 3154436111)) (node (lf 12470404365078758055954) (lf 8117414150532183326740) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 810733701276532764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9002857885867424759972) (lf 1112510065246175268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1135028616763637916) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793625) (lf 105564659777600) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905906333) (lf 6936768480020026228744) (lf 139100905906333) (lf 139100905906333)) (lf 7584210993)) (node (node (lf 88520417992845) (lf 1134993977180651550) (lf 88520417992845) (lf 88520417992845)) (node (lf 26940786663433) (lf 693631316415168524) (lf 26940786663433) (lf 26940786663433)) (node (lf 180325276262408) (lf 6051225688587089690638) (lf 180325276262408) (lf 180325276262408)) (lf 9372081034554964132026)) (node (node (lf 10268893319) (lf 783720903363379224) (lf 10268893319) (lf 10268893319)) (node (lf 1071953480082833550) (lf 1071955127537877012) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1745045) (lf 6936768489915630878746) (lf 1745045) (lf 1745045)) (lf 3326223)) (node (node (lf 33537319477261) (lf 783720903766032414) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 936852081955274803) (lf 1564839) (lf 1564839)) (lf 6913040483) (lf 3350935))) (node (node (node (lf 747680011046158471) (lf 3391869) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 864779649745649816) (lf 1035926878395613236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 7674485122781442850828) (lf 12953575599) (lf 12953575599)) (lf 2007219)) (node (node (lf 114909770817673) (lf 139649520631934) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716168319113) (lf 936847138179645452) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432077) (lf 6936768483318561112078) (lf 14027432077) (lf 14027432077)) (lf 14093884496544902529086)) (node (node (lf 10330428900450345598984) (lf 7084261378811794538524) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524493969) (lf 1071941381091909658) (lf 97318524493969) (lf 97318524493969)) (node (lf 1794139) (lf 7674638256163890004000) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 121506572230797) (lf 810742502201393192) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639529) (lf 1071977669606621276) (lf 8120639529) (lf 8120639529)) (lf 2007269) (lf 3260747))) (node (node (node (lf 756688309476966532) (lf 9664815224) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 55528894275619) (lf 806221308240166920) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806208975238779502624) (lf 8117261023746805940236) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16980549861)) (node (node (lf 10403111059) (lf 1135009370343440442) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511117) (lf 806234502782550030) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714383) (lf 8781343814799604269076) (lf 16040714383) (lf 16040714383)) (lf 17047716080)) (node (node (lf 12416393353) (lf 864785696924631068) (lf 12416393353) (lf 12416393353)) (node (lf 1482931) (lf 1112503467907874848) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 8117504231320823922724) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 810740298346299432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001394393243) (lf 6051171642093026263048) (lf 138001394393243) (lf 138001394393243)) (lf 16108011748) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p35445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e62743ce871049200642d88009d53003c00d8ea89d9319143834ec78d2e098c0be87030796197c36d4ec5810e02fc751800f01693b0e1aa830f1d83191431a4ebf861e3af61fa82f49d7702e405d8eb980aa03ba75bc56d1cfd3ad62b685ae9d67021402a80bd01693ac6271803d0bc612aa757c0fb1c213ab60438055018a02d2755c0251ced3aa6213838706120a52753c1bf01213a9607d857903353a8e2728087017e07ac04d4ea1804a023a74fc6970d2616ca74ec6970d2616a274dc6490c653a660d68e589d2f0e1c14d4e95804a01a2749c30f05e93a4612a855c9d1f069c44280f31ca11d7641a875c9d1b14ec0f9859c9d170244744c7291d0f21643ab8e8587ea0642741c64b0c6937ee0c88193026e37ec10a4e81844639fe37585ae9cfb00dc03f4e7b8d9e1b543354e7984f20c1a72bc825105a216440587570e62395a73bce67011d39d60b88e738a7e04a2738c5d10a5212b2737c6c90396185c736cdb30121201e43c88068917122c24e83ca9cd7132c734c38507060082733cdb30c2d399616082849cc711c43814e61829e091403f82bb06ad397e405879e9c771bac37f4e37844616aa715c2eb02e601fa6d7c04109c215142544885805606e40464883843e08841e54881806e12aa43fc2a51b3121f6015809310f736cc30a4879901620b243bc4e3014116c602184ac8b5b16c426685ac90eb00dc2564401870210023f1c26b1b5d1c8e39987bf0d3f1f8c26144d58a0a134639987bf0fd910062338400876f023c396806904a32124391401784a20edc4408017046e1be443a43b7810e021411b80eb002e21dc1db401790f621f400b8237110a022404384d509a216a40a4823508ce111c441887910fe1a3435483db0dc21a7c446ce3710cd21ee43d887d846e021c042887d01d5222e39b888790b6209a442c01709aa13442d74017802e22141db4017846e021404380eb002d221612882370112021c37b888b111a09044428e2b110d389e0a4823484a3094443ec64f076d005e00b887a90ef1bec43ac4d50112134404385af0b52153c71348718a7607da1dbc4cb09a2142a128c237010a021c075887d1cc2397c1288871047e21d41db8461094210d443b42519cc238ec26a84d104a2118c2d44e5f810e021411b80eb0d82135426588730b3e397a730c087010a08dc07586c110f6005c3814e5f8112021472f8c790382350a1fdc37907f50ede0448087076e0ecc11a4e5f834e06ac64e4e5d8f82396e434886690eb08dc042808701d621d272cc0f3031d395e0468003031d395629b84a89ca7191c2854e51831e36dc39448658fa2212439c47c989e2014c048813b9b72029200ec7c90f96219200bc23701120074008801709a2021c72885a708de08d409d887d048a21c2728c875048221f2727c17500f51e9e42887a68f6321a43d84885911a09144424e4d8d161a7a725c46b067539260da8c1a873f19fc1f4837f08660a441cf4e2d9c5a0e3a723c17b00f539161bb8e2f8cea38ba721c17b04bd14be297866a9c5f1a2c1ea8e2e9c8305c40934e3f88da18ca6e1c2c7075e370c3c04dfb875e37ec3b34e3d839231fa71dc4cb002238e62a884a8871f0ddc1c74e3790d2212a3c3c787059510261c086b9081138d63e28e3390a2213a1d1c37f07451e1e3c3883b10a538c61bf83e3074138be34e838d1c5b38844264e2b827a11bc11a4e298a7604ba713c461046938960d88c749c4733e40da8d1e8e371c6c3e4474f90a21d3a41ec74d02b91c7638e883d0cb1388643087a48f531c743d483ae9c3f1f143c2c8510f0938760ae83af1b861d3270dc1c119e51d461ee82cb02be1e1c41d87509c331ab4335425189aa13440448087003a005c00885ab0276094411a4753836a069c68347198e321d4a70bc37f073d1fd60ba807e868321a43fa433f867e0efc1a04e1582e2079c1324e1384e60ae23a3c8350e8d38462b9819a873b0dfc1ce4e0f92da27f42098a069c1b0e042004e0b8d021b6a704c3af1b861f02703c5450b3538160f5803d0135380e0f18e0082430484700c0850072026a6ffc49b09120f2a6fec4e5007207c404d4da1807a36823cac32b075e1e546fdc8510f5937e6042803d09c602726fbc3e907da098a6fac2fd01391e5e41d8796827704f409d85ab1be713540104df1810e02da6f7c02d011e37b61a98deb8e56216c3cd4da787da369a6d8c0851b6137a642c87889bcf1cbc6f2c83510091c5638a87909bc705b40934de190161df23c5c85b0f15377e18e80a69bbb1cd43ba4ddb814e36d66da878a9bb313e42874dd78af213626d7c02d1b5e023a6eac6c90c31374e02680689ba30c541794dcf85d201f26e6c5870c311fde2a586590fee372e430883e8f9b21643e64dc990b61c826e3c63f0c2937161d787a31b8721a43d44dc185b601f26dfc78910b21ca26dec053014d36ee171807c9b731ca439ac8590e69059e0b383ca9b6f21643ab4db590b61cda6d9c82d10161cc26d8c4df013936be1448dad8e5a1de642487788a2b13e405b45138a26131428a43ad87520eb423e4dab8f8e204640988108a2f145c2a54da989f618da6d3c695055a0f2a6d2c4690d7210126d1c4ff0175368627184aa9b3f0ad42fa4d9d85ce0b541e54d9b879e103423d4d998b7e17b234cc68b0d31253e1e783d9129d) (ReplayFast.packedGroup 6 0x3ec09747a589e213a478d4391936a13a411683910352070c6a64391936a08b4101847709d213045208f390c2e209c415885b106a1dbc3cd87bb100a108c4d983910b210f461fa8c22872311dc213867d084613a4273835506ae091c187810d1e460e4476d8c2287230f4422882a306ee054c16083910f4a21843d583af07ea2d5a520c47709de13a42608d971a9e1b2430b8825104e20ac42c885b106a1d5c3b787bb100a29040c784270b2200e407883870a5204b40a78246936b11dc04284ef09e213a42738edd136a33b467786c90c2e20ac41a87bb08461bac2d785791e353b760d181a90376070c742cd4d1d4a348a4dac477010a13bc27489b50af23a1476e8617104e20ac42d88350f361eec21183f1034200647a38da29dbb13a42778085136a15e479c8e8588ee139c6cb86c90c2e209c415885b106a1e6c3dd835508460c3c1f880bb003206824dac4e709de13a474289b509d213bc79c8e8588ee365c6a786c91db926d630b882710b61e6c23b86eb0b5e134c76149b387ea3532427c01b05311a6e43884f109d213046b58ccf0d92185c41288271056216442d88350eae1c843dd88050d36080c1168d2f036e3a1234dc4e909de35b44388d6b13aa0214273884f0d36108c1fa8f611a5d213e0d181b7039234bc7528d048d3713a42778d6d0dd611cc23a8b7d10e235ac4ea84e7098216442c785290b5e15e42bb8efd0b76203c406885110d2213c43386e3136a1b6c4d9866d0d353bf62748d2f08e611d427384f1199e3acc617804d16f22df426081fb00720fd42128dfb03260e1c15f80f100063bf409649d590e213c427489d518be39bc67649d589d221c47ab8f5f08ee13047ac8203045a07f44ea86c90c2e2094413882b105a216442d883510161d5c3b787bb100a1cc47718f5293ab329c4ea8d4c9eb321c47ac486f90de1da640987689eb30d1427484ef1eae3d642738ebb06120ce47af84771eba07f47b0c5791cfd3d7e0df81c3194d3d764bf89591306128411f83eb12413d666cb8e6f19513d5e6b58e6f19113c6e1fa8cc49d5f353c7578d249caf15b404283f107ea34bc1168e569d1306a463e4e5783be06723dcc423032236dc3dc4a4189de13a46a78e591a49240e4818f57148127560d484c11d123a9a438c4ef09e213a427388710c2e20944158859106a1d5c3dd8e57010a13944ea8b11161a33bc667856d1d6e11dc1018ed3196e06ec72c8423198a0fc40ef819f0b3e04043698f1a93ab185c41588350f76209c42d879b0ede209442c875709de13a42738f451eaa275475b8203045a3b4c7ad847709ce0d541878f231eb13d6e0d481bb19f53d66211824707ea33ec0aa8c2293ab11dc27384c106aa0d5c1878f23189e0b046c0803b13aa080c1168d4f03523ca40c78427048e34940788387029e07c409349d5810a3ad405c86f70df229a44ea8a4104763d5e04b89aa9eab13bc27484e71ada3adc101822d1a5e3b4c68281af1cb1395e4388617105a202c39884f109d2395c62f8ea7199d395e4388617105a202c3988f51104a21643ab84e909ce130475b8203045a395c7538c7d03523a127a9c4c11d4e31f40d48e59031e109c1238c6f01e20e1c0a7812a9caf322469781b31cad3d4627784e91ada3a9c654487190e21b047a24f4b8ba218527a2c4e51e7b15b479e48718d8213bc27884e910e23c9c67748719e961b0427784e9068a139c2b6859f0b323d14654834509ce35b423b8ea70e62202c3cf8355061e21c475d4f4b8d8213bc27884e909ce13247a88c5f19de333c37581bf1e9602427a8c6c109de13a47a88f2719513d4627784e91e4e0d1427384c11ada11dc0df8ea70e621ca440588590f3e1d5c1aa830f1d76080c1168e851a9d3d3e1168ea49e9b209c42d87e69e971cc4405879f1e9319143828eeb9dd618d27a3c30f06a93d160438eb704663c7279cc6c11e4d1d0e2708f3880db216c3a1406b80da00040354f438c9e136c2854f418782128279ccf390b313cfe2a185351e313cf629b85989e77193c2854f398a8614d478d47d590a21f5279bc8490e893cd607981929e671bec1314f319c66203a3fcc8510ff13cbe155833c9e5b0e042014f2b810e015406480b49dd3139404281eb1dd13ca60aa8e59048e1d5c42c876c9e4f1bac792c6450dfd3c8e02a80bd1be13ba675180bf1dd13c862b6859e9e3f015401880bd00f91dce3df87729e3b15b437585990b521a5c29085390e0612841d88f1b89b23c66306860b0cd53aee0438eba9e2f3af41fa878f0eba064278ac48b0e113c4e007801b06120a62438c22d10e13c4632288d89e1f0c244674f0d89ce3ada785c155004e3c26079810e9e0f13742864dc99b92209a782c6f50b5d199632e86650db53c0e37586349e031bac3834eff8d66100a77ec14f00c93bb60e88eed01353bee75e8eef0c2d3be6506840d14053bde1f584a09deb0fd475e84231de71e2442c87b89caf130472b4ef18916098a777cde910493bb6263819a9cb3130472c4eeb861e11c41aa4ee9813e00ec1824ee7861e0bca772c3f105e93b8e29485909dc308b47574edf906a1eea76ec617105620d43dd8edb87ea108a76cc7bf0e653b5e0d980909dab14dc2cd4ed38ada13940f88e069da31914767c6e70c691dc641a87709d0f3a1c30b4ecd8f360d52765c78910b2)) (q (ReplayFast.packedGroup 6 0x13bc6278ca9004a023c395885b0e4210141a484028a4318642e88608880713bc273856d1d0213a45eb82230b5e1ba437780870a420754201819c8a43139c2b68e8109d213bc0628c4f017e32a4012808f0e62202c3c88ebd1a9d10160268065029e14dc2ae40959e3a15b43a2863b09ce02543758eb71c763d042d48203045a02c436086d30d9a1a5c20284e91ea614847a38b550a9a3c62290c69709ca2dec5128f19012e14842cd40959e3a021c27484ef1ada02540d181a90376353c1168eae812b13a42778d6d08ee139c7a286c1012a1be6101822d0f72353a04acd6d09ca3ad437c8f5712fe02542cb84a89eaf15b42d584e5012e166c4d4895f047e15444934f538d2e13240d1859b0a4214ec78c8f5b16f53d3e30c8f498ba22202512cd2f07ea1e941a58a249e8f11dc3dc4f418dd63adc05886349e3b0d1478dc0ef1e1b138401b8e549d83021c2bc822d1d813bf677e8c8718f606ac6514efd9dfa069c0e08d489dfb359c0da8d2c9df71c84776c85b0e553ba65e38bcb07953b8632784db0a213b260a785290ab93b1e02184aa9d4b02247524ec38ada166a437c6e310de0852760c19b003202d275fc6c90c2d37ae6f583569d5716bc236833c9d53015401980789d171bb419c86349d0f0fac7a08180880b0e0423384049d0b3a140df81a9038631fa742ce85039606dc63a4e85991606cc6984e078f360d5a6fdc4db0951240e23b83548e8b043434dc4e71e85043627784f109d20d14273810d0d362f046738d930e8a240c0d184e909ce13c467382231d5a311c0438eab0d8237ec6c881b5038e351c7528d1c9bf713a427384f119ce021c2778d93178a2f042b687428e8b13a434d84e7021a13c467384ef1b262f041a287451207328405f8ee90f111e7e2f1829a8f13088c742474589d2139c2788ce704463ab462384ef1b263aac04886c10e62202c3cf86eb1d02134c7a4469b821a13c4274869b0f1208746628745034606cc0d781b718be32dc67684e5106b15b4703474589d213c410e8cc5040613043a2883519d91d1627484f10e8a0874662820309ca07ac79086c10c2e209442c87571cb23b4c65b4745843a3314101874518bd1e2627884e90d3613bc67784e71d6e33b43648617104a21643c48f6109d213c42778cef09ce1bac73f84d31d823afc662469b821a088c34d48358d923a1a34dc4e9021a1a6c2778835120637ea742c087016a016c02e86eb138e16b434b848a9cc73bd45aa4dfb89d2021c34d810d09ce02fc05c830f1d8a0d543cd885b104e185c4eac087016a016c02e86c917a62f4424589c7810e02e419c80b500b601743758e810b5a15dc76349b582fa098a410c851104120d604384e7017e02d400780191dda02e41878ec51b2e353c3648efa8d370434111869a8e8b1304745469b821a1d1404384e90d363c343ddc1a30f76329c0db81c918fa3a9463747bb834606cc0e281cb1d091e863df87a08d37139c0868ead09d21d1434d8bf31e1a39bc626469b821a26d441a84e90e8a021c1a284e70f7613a427384c10d92329c0488e810e621ca42bc880b10b235344d987910d3520d678687448f773aac30b88271056216c41a879b0f760d541ab830f05760b0405d8ea9192526d60868745120711c4402c6eb1d911d1604384ef09d232a41118e6f1b2e1d140d181b3038a3aba3a2c4e909de32a427382231d5a313c012808f0e62202c41686150ba21cb442487450e56216c390872910b21d5c3cf8eab1cde365c0438345100a0d541ab830f05760b0405d8f131b01201627784e9009a2f545ec823709e213042388475082211cc20d88051bf6064c15f80f300ca34940a781e704bd20166a781d51c22097c75780f1029e043a086c9b509d213c40868ce71aca13bc2738805034622f46c8856d09ca27541168d47034a381c68e48bd8346021c0d581bd1a8e3d3c68e4805936a13a408684ef1b2613c467384e7098222f41018233045a351c7618d911cc6271c30b8825104e20ac42c885b106a1d5c3c487210f3620140c78e590b2203c40058003000e34742948efd00720d147708357029e0b040968d790c8a0e5c25089029cc713a46c88d471aca13c467384e70982398c30b8825104e20ac42c885b106a1d5c3c48721100a063c72c85910b1e002c00180071a3a14a412280391dc23bf66238ee71e453b8603282c11af2178c27184ae9dbb00c42718df901360c140fd82df02e601e2731c6c109de13a46c986eb1cc53b0e08684e909e2339c45e822d1a8e080c4da8ec30d82185c41288590eae396476dced31a393b0e4da84e509d204342788ce7117a08cc04384ef1b260d142738f1c917b26d4274810d1db636442748d6509ce13bc6c984c1138e185c413882b10b620d43cd88050b1e1bac2d784d3117a090476148bd89d213bc45e8d92938f13a42778f391b2522f63228965138e025c45e4edb89d2139c27789d59d6e364a4dac4e909e2043467380871aca32844da81a3034e06e40e08d471a3a3b846c849b589d2043465084ef1b260244438c731101620b479c8616907f20fc32c47b987ea1e9626087b88d371d5c1c8c19300160bda086c9d510e213c427484c10d3611dc4da8203072233b436481c30c2e209c415885b106a1dbc3dd8805084e108c2c883870a521e945208cb7021a091a520c03903ae) (ReplayFast.packedGroup 6 0x1d123b7c4e1010a38123abc7e71dda02323a2c4bd0a0d19b60468731101620b430d408382f60ba4040c081001e020a31bc4e10a6e100e02184a887e7137428842ad809a3a5204ac4e7012a100c5e084ef1b2618dc15682231d6e1e22156c637012a100c3a284ef1aca0ab41f9822d1a8e219c04a84030e8a2f0427384ef1b2618dc05b8bc507e608cc11883cb045a351c10182ad1aca18ec1a2866d0ede1d5c623476f810e015476e47579b22359431d84ef1b261bac3be86c10f763ca468e81770eae1c1a336c4ef1b261bac3dc8707188e0fac1f48055006201e21f9c4ef055a139c6c9863b068a3adc33642ad9aca139c6c9863b0dd62f041a28ca106121dbc11682ad1a8e069c45181fd07e638ea3b7cca11aca021c27380b9016a3adc18780191b2222f404888a30e6207f4405857903421e447724637812a100c27387450c7613bc6c986eb178a2f0431b82231cfe16b426986350e0e0cdc371c54f091518de04a840309ce1d1431d84ef1b261bac5e28bc1068a35943718203046608b411880ad0162351c31a86370c1a17cc1e5876f017a311c41388678356069476d8d90904f025420187451782359431d877d0f72382c36d867f1b4d1eee2778d930dd618ec23887068f7313bc6c986eb1da61c1c68e84711e511df62778e3b1b251dbe6b284c1194203bc7478d1d0e6700cc71546e389ce18ec2778d930dd61b8c31a84d30b5d1b8e1a284e70c7613bc6c986eb1aca3adc6c888bd0dc60ce43b746e389de364c31d86c11c7519ce1d786591b961eaa14fc2e107950a5e14f8015052d02de043805d066e02da32ec227079516de2b7866a880b002403242ad9c1a101c3068e8a812b139c0438095055a088c05a805b00ba02e41878745080610142db8e7f138e1e244ea857908e22d545e881b71cc516de3a2863b09de2f5c5ed848b0e0e1bbc37483cb1e2a37dc36d865d0cfe367c300440589ce021c11180b500b60174756863b0ada3adc7628eb51d3e1bbc2778c4f17ae32a401283cb011e37dc3998f150f7e1b0475742ad812a139c1568403080a068c7608f1c880b1d1420184050c761bac2db8203046608b41a28e3b0d820ab433984770dc61dbe38384a107d61d5e1f484c10aba182429485d10b221be640386188dc735344d987a48ce713044c48d2f06963c5a2dbc5b709ce1d1431d8405055a02541a2866d810e02d4007801901720ce43758e3b0b5e131c2bc857701361c1c70581fb09420fac1f1812c8b6f0ab404a8345061216dc11681fd114516de27387450c76101420182ad068a1bac30e866d1c75101620182ad012a13bc6cb8d6d038611dc36486f90809169617583ca880b365c3648d6d08ee2f5c5ed8087068a139c05a801900ba016c2db8579034216bc23485a5080a0f2a2dbcd971ada1b240e184e7010e02e41878ef51a9d16962738087016a017405c86e91c1616947554405922e241c45f83eb047e2272156c0870e8a18ec273856d08060ab43758eb71c7616a411686d3080a3d4c25884e509b112c625881bf1d1112c664481b31a5d101620182ad09ce3adc10183450e8a18ec71d86c1045a1bac04a84ef046610142db898909ca021c6fe856d0b521a5c706823107e60c1401d809b0b2e12c402a8f23061e0cdc73183cb05be01e41f5870689633d1c6118cfb02aa091c3b7885b104e18642e884b08b6f0d2c23b8e571eaa0bd438a875e880b38341a2830907e7228c46f88cd0b2e1a3422a86e311a6219c46d88690ce6212c34c42ad89de100c04a874509ce35b415681a303523b046a742ad89de35b423b82ad040608b46a787b909de0ab41168d4f04061b043088f4509de35b423b84c119523d4474787310e521cac692880b10b2216c3be87570e421dbc0c8818f048e092c20a83f30016000c07b814f051636042028c4f05c63aa2202cbd517b215fc0ac84050b6e0afc40a87af875e1f2c3d742ad8ada021c1a284e7017202d402e8eaa812b0ab406280bf044608dc04a80a3010e1d1431d834509ce100c3dd84ef1e821bac73f84d30af20c247458e0d0e0e095c12c8959131a24844be813308a61a344374f4189de0d142608d971952313c3648091004a1cc4399872b10161efc42d882d0f221ef440487210c3216442e885291e820aec1a4834d0582109c6c0838706120bcc13382969e8301340328da5829e15724c4c7b91a5d1d6642d8758855b0ab437580950e8a18ec1a284e71c76369411980b10c6a18344c44f1d9e3a06dc0e18d2e9e3b35ac0d48d4c9b4b139c3a28095055a0d1431d8e3b0dd616bc26985771d162626705870709420fac2ae46e587d21282336c0871d7616bc3dd83390af215dc1848e0d03fa1b6c4be898d12b219b4346845b0d521b944c4886d1c661a62156c4ef09d202546cb8d6d038611dc36486f90559289629985410cd50ab627784e9012a365c364874517b618ec78e8577144a1b6c32e867f0c1217fc15685f48b4b16942a94a2589d213bc2bc8d4f1ada070c23b8bd70c760d1438486ff08c6369425083e914493c7627784e90e8a2f5c31d84e70b5e16ac37786e91e3a1b6c705867f0a9e369e2ae86091b4e17fa78ec4ef09d22f6c31d83450e1212841f483b51d7b182430385c70be93abe4178520944b0fd477a83491419100e3218744812b139c2b68095018a02fc3a28e8109d2))) (q (q (ReplayFast.packedGroup 6 0x151c33585dd09553da60e3802b01253d9e02084ae9d6f073c75b45e58bba17943354f658af221020b7cf5702dd3d762f385fe9eaf3b6434f8a698abe21020b7c66d1b22364c0b782031eba29a46c2831d012202a439b88870fb2162430b4a6994d206d47af4e2b807e38aa534cf5d14d20374049802b005a34746bc816d1ead3d8e41b86249ebf08746a34f5d8e523d4610e8f5b1a8d05be6c9866d1b222efc5e1816f1b0a3d7404881a31ea13d7618e87310e5221e472f88370e6a185c1a983551092189405380a90d860a9422683d70dc2013c1d7886c9eb715943d54f598aca3cd27abc2db01013d562f38f538dba188a0b7c16f1b253d160b682db00f111fe1f882f682df19b46c8847f1e8a05ba7a8c1b5038e351c7528d1c9e8f03ec0cd4f4588fe1cc439488790f56157c2b28d47033603ec68e81c70c2e160c32889b088ff2f045e281a308fe29a406e8093004600ac0168d1d1af205b416d826300f22276243889c94d3311c4ecc025011911fe0d18053068a08dc5df8bc30e621ca443c88370f9a1eac2b285630ac2351c0e78d1d1e8217a443e86170cee160c32c871b093e194453489d9089a11fa7a0c62309761b742a485ac9e571bac6d44f2989c201042a284ae9e2f339c273810d1b093c566ce83709e0b011c0524eff866a02e20b7c49f04c203747508c4682c7058c0b783ca8bb7176c77ac5ef0b9d3b96065833509fe02e276ecc471db7011c19280a69dab09fc3854ed1808e029a762c22319cd3b0e0ce8d468cdb19b445e4ec1906e397c1aa83530c4e113c1eb86a108fa007600e86ca9d6f03ec0944eaf811e00040534eab86260bd2754c2e300fd3a2e2d786b98d7211a47964e7f863a36f271dc0070149366e045830912fa25640c487aa90930c74313466d83aa351c3368e7f0982212431f8e3b1b36364a424cd851092088c2734e7f8cda079c68e802b0346024c3948e7f0c7e364c745885f19cd3a2e11187ca9cff36140418e7e9d130b4c17283ca9cff36140d181e71a3a00ac0498ed91cfe339c11180cb17822f1434f855f09fa16bc05a80b908da016c02e83cb093226d273fcc470346079c68e802b01261ca439a8047014e39fc740c3251b2539fe0d181e71a3a00ac04987290e6a311c02380a51b37080c3e54819808e1ca439a80a68cdb19b46c2810d1032366c6738e37844637d627e8eac9b3719b46c281a303ce347401580930e521cd439887151b330c4c43fc0a710d30024179486189c2220242fc73510b70c4c6de485990161b2a40ccc4703ce3474015804d0346024c39481d51a8e03cc385873110f23b645df8bc304d621f413886170d3e19dc35185670fba20642eb48518626029a336c3450cd921262788ce689cf139c06580b9066a13bc6c94847805638da3abc4e90ead1d162748744908b13fc74548438c1a3b42420c4fb1cfd20fe27f8e80907713ec78248318d1e21fa3a9c1ad0ea51a760428df48d231a3c6cc45ed8d1e17b22a5c6910a95145e34885168d171a2c34e46e18d1a1b8236fc68d0dbd0e361bb838c903b11246cd481b87023bfa409c4fd1d811f2e27d8eb68f6f1f2c3db476b8f961daa3aac7cb0ea91f7e42887de875f21441d747f190a2206a3dfc8510fe11c5e3df87168f271efc3c9477f8f7e1dfa3b0c7bf0ec11d2e3df874a8e7f1efc39f47d990b61f62386c85b0e191dde42d87768ad7204c2b547f390261fca3b1c8130ec5206641d881c8faf20ec3eb481790c220fa405c86110bd1ff643088188f6721843d9476590d21d922e2c80b0b891ef640587bc8a3f212428f470f90921c3a3e8c8490fa11eae42c87aa8e17216438547ef90b220c232cc8470cb11f8642286588fbf210432c47dd908619622e2c8170b8915ae3fe856a8a3f1fbc28f44c38fbe130a3edc7dd09851f663ed84c28f5b1f8426147ab8fb2130a1d7c7ad075d1c463d583ae801b1c44006470d8e1a003238bc71700191c4e389800c8e1f1c3c006470b8e160032731c1d10136131c0cd4dbd89e236f243bc08510ed38460448e10833b02240ce4199811206620cfc089033d068604481a08167021c0594da3810e368a05dc0870175253e1ed894e880f0e04203419b8112066a04fc085013d028604280a08133021404c4103870a040a1d0c37f074117d634a85f484ef0e0c13b40b9810e02e205ac087016914560438514813b021404e409b810a026a05bc4ff016d395e27c8f2a9bfb02146fe4e518a52166a71bc1ad1c6d38ee0d181e71a3a00ac71bc0f31ca2024a715c3cb02de0e5c0934e058ca21c1a6e5c5731b3d150e02184e10a86370e2f284ae8b6f15c42db4d9f89c23b525ecc767042119b66c287890cda32824eac32d079520de4058836938f13f471b49b38bb2177c335498d8a6e12ba4c4c4fd0ada38da46fc27b021d19b66c280830cda234e0d188bd89c214dc761466d988e00946c2849f09c214dc32884a70e121744360866c913b1264413408381ba020a437c03f05311eee02987210e6e1f3c0338069014a029c25b813508ae0a8c3dd48678e421cdc03380a5029e080c12e482780ae209a416c48706660dc23bec0d10ef9209e02c83ca8e57216c39580908f773a5403387b987ba370a3c8c6c10ba2186a3c4c4e1010a035c702477d810a13940f5803101351d5e01287568e4f1efc39347578eae) (ReplayFast.packedGroup 6 0x1ca27d9c4ff1d6536e66dc8dbc9c8f031402a8e4690ff1cc439487150e6a21fa395c85b0e561cda7d8c70b0e52024a7d7c2231dc93eb66dc80929f571bac2d64edb89e63b6a7d4c0b500b60f2a7d3c53f095d19b6279866c9f4b13f42d74fa38a6214f433541798aca064a0b3c17902cd3e8676c808c9f3f00dc7cec53f0951139e294811082df05bc673822309cd05be278816e9ea300e409744e789ce05ba291c5230205139e2738f509e8b191442086eb1e893e6e37585a89d8b21e438942c581e606c40c7416f858a05bc7624f998286051c0104f5f8e6a02924c6c75d0e7602920b7c2c5131a3d7c0b78ca11f32035c0688d85188e011c7c04f5f8aca3d7a7ccc16f1942138c4c682c50406380c7b98d1d034607446a3856501e6063c7cbc75d098526364c68d909f2b1cdc0524f8d8d821862055c0ab1f0f36d4179498d82de32840f584e50f1200f405083050bc600f4272898c9d83006403d49b584d60bca162c2c502de32845e08bc51d82339c27f80bf016e02d405c805b06720f2c24589b49d8305bc6508f871f1a3dcc06b80d11b0a311c0238ec09f2713ec6eb4f9189f61362761c15100c93b067c08ec10abe15941f88ec29f1b014c0b78ca11f0e07446a385650fb21f3c0b78ca11f0e351c2b2803d09c60b143d588250dd616b47c68f8f89a621027c6c54909f612ec2f384ab0c6217447c5c63b0c293e26325849f1e013e1e16287cb1b213e0618987d90e6e029a7b6c26b0e2e1a7a149c1290d0e0a4c1f38e169d830c4c6ed8eaa858b364c7c0863f1b0a127c1628ce702de328405f82611b263e0431f8d85058a339c0b78ca1017e3b046c881d103c6351c68e856501e63db27c2c17b01013e061628ce702de328405f8f811ee53e0e3d588249f0305bc6508ec11b2207446a385650f5620947bdc6151ef317446d04f6d807a138c34e8d79005e09ac34f87930e2e0bcc022830f01653b060b78ca1058a339c3b7c0bf0edd0b166c982c502de328431f8d8501ae127c130863f1b0a05bc65081d11a8e3b042b280d709c600f47bc43f98a5212a2162cd931d8205bc6508f6d1b0a0b147bd83f880f3209c03c42c5863a05bc650823701a2311c33687370e7a221c72f88370c2e18541aa83530c4a189c36282c487f30fe46c98f6d1b0a0c740518f7f867e22922e1c74b105d0fe60b78ca109c6364c7608f6d1b0a07446a381e31a3a3dfc623803107f1147e2f1888087f303cc2b2831d177e2f0c3ec869f0f561f6c41987610f26209431286271eb2374430b86150dba0fe422a85c30d8a17442d686e1095e152443585290a3e205a7bfc5650cda3df63ec87369ef7068c7b94f6d9d8205bc65080d71eda311c0188f7302de328406b81d11a8e15942718f798d3a35e41928f7784d63dd617987930d3d3db60b78ca101ae3db47b9c4e3007a026a7b6c04702de328406b81d103c6351c68e802701e6138c01e869d1af20c9413582f31dbb1c3c3c647df8fbe21b2760c16f194208dc6c8877d188e3b7418e866d0e6e1cf4443863f0c2e185433b8ec09dbb05bc65081eb1b0a035c24f82608cdb011c6ef416f8cda05bc2788ec482df05bc3368edd1b2613c46738ee51ea302546c24f4589a618c276ec63f09e636142738ce69c5706d4048466d8cda36447a28f691a3a3b745e08bc51d4238aa7a2cf511dbb3b743368d9117822f147a28ea11ed2311c68e803302da02440d181b51a8e3d1c07d84d30af615f409481270d1219ac047802d1af2176e13a85da9eaf205c40f4f459eae3b7278bc1cf1e8d3b763368d9102de2f045e28d930c7e361424f8edd01963c5c7b48d1d1e8a024c0d181b504b6351c7a384cd016a02e402e833102c53c5e39887290e2a13f47b680b5061e006417a83f10f56157c2b281a11a8d3b760b78d930c7e36143368d911dba3a847b48c471a3a0374174816d01013b760b787290e6a339c6c9863f1b0a3b741878ed10106311a76ec7290e6a339c24f8d930c763b74534c0dd05d20dc2109c32505e505be0b78ce70446084c0b78f16842705bc673866d1b22084c10c8d47036a29a46fac729012129a63368f5b1b21084e0b78ce704263a846fa8c46842719b46c8816f0e52084c5348d929edf18e42d68f418bce3ab62a484ba94d329a43d542138e6221e43948ce71ede361411b86170c2a1b0c36284fd1d5a311c7a0830f01763d6c1094f418e6220dc72f86270c4a0d4c1aa82c58b7e0b14160844f08fa1f143f885d68427351c673872909fa1f343988837046e2f045df8bc3178a0064022805b00ba1eac2af85610b0606847a085af0b7e1b742348659102e189c1e5876b109a0c6c1e682130d16276a7b7cee50196364c7b78f691a3a3d1404981a3036a351c07d8f470332133435e80b91ee30cc47964f458196008c012802d188e35e402a8f449edf2efc5e187311db221e441b87150c2e185436186c51eda0c3c31386250b7e0bd422a869f0ac219642b287b707f53db627e80b882df13c43368d9117822f140b78f511ed23a8468e8e2b988e00cc0478091005a068c0da8d791a8e022410d821701f638ac02c827300413d463368f510e513dae2b281909ea33d446c84547893e192c1b8416f8cda36445e08bc502de3a846238f691a3a00cc0b6808f012200b40d181b51af2351c07d8f47033204a426386bd0af6)) (q (ReplayFast.packedGroup 6 0x80c1358dd120353aee6e08ca1005a3b9c6c2808d0e621c546f0826b1ba2364c6e08ca1072e00cc016815719ce01540b78bc1178a05d480b807f0e6603e416b83cb067208cc75d50238abe1eaa80bc03302ea14ec03f812d05760e1c1424ee79b8209ac6508dc1005a055c673839700aa031c6f880931b7e3b9a6cdcca11b8200b40b78bc51782055c67383971b363f8c01b90172046361404687310e2a1ca41008d91030609e4030830d012a260425f87d30f624092813c157045a339a812c26b05ee0bcc3d584510ac60fea811c055018e02d403e822704563a222d2c2d70b4940860bf816b0795366e68e816f1a8e07dc80b8d9119423f8c6e0802d0126366c39449d5816a27546f843a187ce0e826e0cdc11af1407e00f80f105360e1c087501b81760ce46c95007866e0ce41e54fd1846208cc1e549d588d627526e0c397006a055c6738055010e32840b78d65202e36440e0901b1b82361404a8fd1012203ec394802104ce401c3d5855f203b08b40d04fd1872e00d46c88ca102de35940e0815719ce01541008d1d005622143968f37201a14a42f18881098e0b8c03f814f045a3f440884dc1806a01540638dc0a037405c6c88fe3194205bc6b281c11a8e07f404887291b36347429f839702ae339c02a81750b6239f4148812a9b3736dc2b28ca102de35940e0815719ce0e5c02a8f59058a0fc410180b5018e361404a8d9aa0330c3c6f850179e1a0e5a80ac1db201f03ec0cf50098d763cb27b8c56d0b312efe3908eed13b10e5e8078c47201232840b78d650382055c673804d177e3dc468e853f008203ec25484c7045a0e5c0d04f71994200940b78d65038202343968f3704a21ca42bf815719ce2f045e2810502aa080403282c111be3614078822d0336066426386bd202213340078f710175404625484ab201717647d14bbf809a3284012816f1aca0704046872d1e6e094439487311bc215fc6a381fd2016404468e8041095a17445df80f1001604bc809c38705154046026815501e6237c032500f9af240246508c4702de35940e0900f0afe010c650802502de3594046872d1e6e178c2d884ab0a5214fc26382011a3a055408880f10016401c0cf500fa01205bc6a38ca1188e00946b281c1011a1cb479b900b201b178c2d8500b82de3594294853f1a3a05547fc5009a012311a3dbc2bb0c1119661fd87b70cb140266c88ca1004a05bc6b28bc1178a36bc27085371a3a129c0dc85d10bbe176404685b720031cc443c86191ffb1b042cc48df91be1c2a7ddc1b91f763f6a7f5c4ef0d3d3f8e0ab84fd19cd3a0602d805d079538be27e80b48cbb08ac32e4bc381f62f0c7a347f38fe61f825e1c19f04563f8a5dfc26b0e1526363d787fb0a96145c2b0858c8bef1594103898d031d0e5e135900682af32840b78d651fd636440e080a317822f140ab800500460094015802d188e34746bc81751f3e14fc7fe84c7003204a409681fd072e209c80382a7845e06820abc05309e232840b78d651fd636440e08ff5011a351c39487350f9a36f40528209041617dc0ab8d1d01f60a9a31cc01b05350e26135828a85733c647c942a782ea00cc0308bbf178614fc256812d0d0e15642a484b709760aa425f85e30fa6385c1e687a882af05bc7f5810504020ae46b28ca11b22070404687290e6a36f40298ff51a8e15e427880a50406066c078870b054e004c2fb8061041608243968f37177e2f0c25f87d30f52055c0878111071214a46bc85e309590ae60b78d6519423fac6c88ff51a8e014c0e0808d0e521cd42bc84f1014a080c0cd80ff003e0064009819d0bee36f418787cd014612dc25c88ad0a92179c0758e8117822f1427d89810b660d9423482b9200117de0b78d6519423fac6c88ff51a8e014c0e0808d0e521cd42bc84f1014a080c7178d1d01f606841f880410a7e12b42f18d7904d640120bbc6350bee18e20b2c17702ca0f2a717c16f0146039c6238d6519423fac6c88ff51a8e014c0e0808d0e521cd42bc84f1014a080c3968f3704a22efc0828155040201940cd80f10e16043c13d8e2f1165401e1f8900585ee36fc04850039b6a02a2800ce89079605fc03f4fff84921dc439d47f580661fd27fec03500f601fc16d80ea9ff7081c72c80a49ff303cc0884ff79a3a3fce07d80330a7605d409445278a9a149a7f5cca11fd63fca7fac05309e2081c0d38fad9f5a02927f9c05309e205bc6b28daf09c2347444287290e6a029410182071a8e38440098e549fe3187c30a4fef8a9212ec7f6c5e70c093fae650816f1aca36bc68e81f7110a15cc7f4c73110f23f9e2708537094e3f667ec85989fcb03c40d04f9381123e4a7f1c81b0b413f86233881a9fbf05544474fdd808e019a7edc15500cd3f662e88f8c9faf0c4c4da4fd584d60a14083870e9fa71d1c3974ed59daa045a7e8c0f103353f3e09381291f9b1a2470b4fcb8d0e0e8a7e4c4b9061e179c3194fb59f6a023a109c26b042539ce0208e729f730b047dc82ac9f8f0b74304486f90de0e827e2c549096d04c625c88651b7904ae098801302553f0e7508efb1d293c5e10e8f16844315ec335421f81963b9419a80b70442087c4418d9d09320dc27e0c72301193efe10c8f169f7b119440d4fb79f6e02327ddcefb01193ee677d8ea09ceb010473a4fb78e5a09440334fb590be) (q (ReplayFast.packedGroup 6 0x43dc51a841712f543de87384150826262a87acb2f07162e42873c38106fe28f4515841f12f9290e1c0837f21cd28e63698708945b28b45218a35081a28f2516d0f51472105451650f58822106c51550f3892e0982878c1e70a8a010409750ef89da029a876c6450c113d461bf83851ea143ae0f690e98dae1672873c1ed092e1b5c22250e5828a0082871c75d0e5e024a358c44b068e0a8c35850e19cb6203286fc4ed0a0d437633a8ddaa1b713a428350d989a6133486bc6950d2618c286ac04700d1434e01f8126a1a3017c73450cf86aa35946de50cd904e01fa865c013001e0532864c729011d394e27b8e52a18f13ac3d550c58c86142209dc04702753a0e3758e82a18710a40cf50c18c7e185a85fc1e5092e097a85ec17b0062034403d50bb838e3da46f3cde70b19168e02984b88b3b167426385a2a17311ac19e50b7834e02426c2c4df0a1d051e0a38d84a16b01ec03e82ab204142ce27c850ca16307d417f809ea15f399c04950ad80a612da855c579043a16aa162c565058942a6268850882e705cc1ca8126a14f013425b4d9b82aa069407981110e821cd46db8d9a9037003c00c857303be067c70880a10b3e119c216881a8d630f5c35850a589fe37c2851c4ff1e45428615282c88ce319c434c509f82be16ec3aac755102942762bc819c8dbf008473482af07951ac61658e1f09011abe35786b109b1116622c86dea1370c5417a509989c2136284bc4e503d6166a84ac44f08f9424e226847ca123136c440508f87b61a2c71a847ca11b190c3a2508b89da141c82a80a69f2315b47c85089805a023a3e8c7d10e89421e17e80a0a10b00ec75150838b36168c2af86c121031eac41286168d3b00ec34e482190421fe42f686570a953d5e13782a905e520c67ab883097832f047a3507f8196088c131483583ce20d210fc649043d41f6269859aa0f7016c6ff50798d1638d423d4fdb804e3f6a83bc57920eb075c7a35073a0da13448235071896e41be2a48f9aa0db0094835c1c1011941a63938504a0cf05f40b483caa0cb153c0a64f9b89f63e6a7afcf5f0e3d11fe3c58eed0fb2023c2af800508fe067a831c1b50aca1632830c78b1dda1f64048808f030a001417b505f84d60bda7d8c26b1f614176387872ca0b713f411180b4a0b3178c2574e97893e087413041159d2e045282bc5b5040e13b48268504a0ab1cfc3f650538aca41463d587e4a09f035c701504d8fca1cd4782504b81e615947b64ca181e63282824c2070149411e2da85048eff1dfc41747278e4e1fb2822c6eb09f615b42d45043809a3eee0128fba851309ac14447d18fa21fa2820c4fd0b5540fe43c87eb0a0d3e966d9808e9d4b13440474dcb84463e926c8c02b011d359639a879890d30c4c39a8de910d2377a6a3c01900fd34762bc819e82df36842f1830481f303e4271816e8b9b08b47524293807a0a4a0b7c0f9007a05bc7ce8d1c82df17340d1816f1aca06940de8d471b9636427b1cf630f5940f629f812c9dcf1a7c3b087931dcd40ee2288794a0730aec1b65037867202e281ac4ef0fb140ce11880b4a0630b0449d4ee79dce063a817c03909c63e72816cf830c2940ae2bb84d8a053014c27880a48b9b03e427185cc9d571e2c755502782ea1572520c5650fb10a4e07d8a41052621da2e6c0f90b9a00e47ce4eb384663aca812c7ab0ffd406e18e80a885e30c4c1784ff786260bca7f0c19f1fc2066a6efc4f31bbd3e5627281df0135382639a8dc09bb70f543454dc1864a36f26c9c3c50679361609e807a99cf09ac3864bc58c7618225e0c467033d1c961928ddb0425173607c816f09c600f42e68725178202f404d8913978a07ea487c909121e12d44894bc589fa08b47594bc19a3a17346c8872501f2138c01e84a91b421a140b78d6519ce014c2788dc11a8e2f045e28531057203e4271803d19ce364c7048d85063a36f439b888701f236842e88dc69c1303e4069869d20353726704847a988f0c940554725988e03e401e84e31f2a3fdc6d084a90a5234742e68d9101f2138c5e08bc51b92364c3928d799f2618343058fa28e4b01340b78d651a3a055401385cd01f2351c0fd80f31ee6044406087471b0a1c9403282c10bc635e26e4c5d1009a05bc6b28155004e03e427785e31af240946a38dc9201236126e4c63f058201946e48614a013138c04280c120114096079856502221d2e3a5869ea01308b42bc80b50172136400c83312012068277fc0c11dfd3fde07c8ce71b423fdc6c985e320373aec6bc501784d63e1c6de4ff781f234742e68c4719ce138c0b78d651b2201342788dc11a8e3e4c07c84e3007a12a46d08bc1178a17243068fa29f2b13f46238d1d01f200f427184a90a5213ec7ca4fe3910e371a7e7c73f10113e560b78d6519ce05540138d93064a36f439b806d0f160444773c00b05e53aee19282131cab36d46de4dc181e617da6cdc0471ff5328602982070e1a3e522e6c0f9072f00f42718e5482af0ac42e6827681f332841cb816f1aca03e40d181a7038206e46a38ff71b2103e67f183971b3632846e0802d02ae339c02a808d0e621c5407c902701760c3c4da8dc081f33704650802d02de3b9c6c2808d0e5236dc3988715072e00cc13c815719ce01545e08bc51a8e3aec6c881fd0aca05d403f87331f9e03c407c818f0b4a) (ReplayFast.packedGroup 6 0x108204fc21706fa027c5ea84ed01b200040118027155621dc6fc81a301a22e1c7868bdd0bee2d7c0ee8bcd1b4217448ef40d980a6450c0d180d90eb62aaa06cc4e306fa0dec1bb80310e161d041fc811681431d1c006409f94f62edc10b837d06f6451426f8aab008e009c6d8809f0142036401d8b8717421c2c0aa82c10e3e01926d8c217228a2aac01380470eb529ee10b8a7b17aa451406d84df155636c404f8047004600e43ad8b3c94f7085c53d800123b22cf483c84ed1de54766013802f15562e848ebc0d320bb138c34e4a7b842e29ec023905c94f7085c53d905d9556034c6fc4a7ba0ba2cf48a1875b86fa0dec385870f0e821d6c53d5143842e41e601e8876a0bb13b410b803910ee3bce1be81a303c607c40eb8b8717ba17dc5af4a7b86f2068c53d8b8703d607448eb4a7b86fa0ddc178c155021d085e1be837906f60bc45db82171556011c53d8aed05fa2e840148edd9dba0bda53dc37906f6009404791430e61085e1788bb706f20dec82e8aed042e2f7417b87150e6236446d78b3c84b71c5483c421785e22edc82e8aed14f60dd47798ba123c6068c0e581c1038e06d45e68b87167a2d7c06e849302da00cc07d825b02e6475410b8e8900f13bce1bc837b05f62f3417b8ef323b1478e1788bb720ba2bb401680930e621c548f0c37906f60bda82ec37906f60ddc17f82fd01a62f345d082f723ba1e343c787791dbe0a2c0178b3d1bfa3dcc5ee81a320b9477e364837906ee109476f882b0c3147762e891db89c62202732c37b06ee39928ecc37906ee072c82ec6c908493956029837d06f64172178c3131caa0bc28ebcb5f1eb22f72178c37906f60bc288dc4e9097a446a859c4dd216547560e983fd043606628e9c21d0af2074c0cd50b983de440a7dec0c91f79395e0648e57217214528e8c5e71d5a16aa8e7c20111454736810807ea39745a48e4c4d12305373e01b8dcea38f0c146fc4d998fca1cd43f3878b1b3147160cd84cd0169219e0238866a3871c7442e86caa383030485251bf83ae17328dec5d1224146ee0aa8ff9834a3fe288fd11f0e8946e601491b7858245828dac4eb0c7a141a81cc30f207144be2f1912ea36709ac3874fa780823e9a78bc5791e2d46c62b981d51b3d4136276904d208d46be0ce81a101f608028d6c65301c946ae27690469faf1c843c58fd69f7b015472b90b50a2910b62168fbca35303ec0cc451181b2144277ec54f0b553a1635286ca8cf719ec1c743a19d0a3bf2092c689024a0e828d3c3df1c9946963e28e331c99014622a8050a347396c8c94e6d9cda186283cc731011d376e33a8dda87af0f5c33a90788597018c16551a188ca0cea345c66f0d15467e33c838ea33b0f8c3418e16a3371ec41fd4ec584d63b1430a519985b60a628cbc7a7071d465635283faa3271a843704e3588ca18d26edce351bb504ee09d89d8a09700bc82551918d96202c426500389e6400c109514d89e645326d6cdad0515423e337908ea0bb41740474bbf804a011c5df806880a31aa4370404f809e01441d7518f81e6045a8c6c4f11f91398e10c81d11cc6026c00c84c5016942d623590b4a31701f40a385a4a28b03548a24e4f8066393a8c4c5490b51461e37782250b5d46161f683caa3070704048518186a60f5c1aa517f83be02828bec38b11e145ee1358dd08db31b64335517985820d5a884c3fd067903de07b8133031d01260249108a2ef01240325175819a42ca8b9c1d71c013596336831d1ac945c6189916f90a235966b28352a2c700ec8b1516d9e323e428b5c6d703ea139479051698b6a14228b3c4710885459601d83010139458e18080a0a2c3013425e91490e89457e1f3839ca2bb0b04462514da29a029a8adc0dd1f09456670487e4a2af063411e84209c3b3b441518047014a0094033813308ae38728aac04f041202928a9c17501013d7e7af8066a2a3080c0a7825ea14b0cd4852514f840611c4125484f801e213a8a6c73d106e189a41cc6250f2620e26dfc2131b7e3da247ac38b11e9452e27680470a0e45263938068a28f12f43a28727055906462b282070321145602a8514a28b00c46d84ded863a37b404851438e2a0bda8a0c1e905fe026289fc4e503be440a89ec3e5073944ee0f48098a27307642e65137a1523da289ac6c9215d3a6e27f83351d3544ce1058f04a26313ac31e85088aab15242aa512f89b63b1a896c4eb0a0d44ae43686e09f93014c39a87cd1f92029a894c3f509861eb43ae87150721449e2b281ab031d44960189112a24706fc04951218c86142488fcf4d0c293c8e7918eb32169447629b90f88d233d5c348511b809a12e288cc6c10c25445e2db8598a22b137479d469b89d21a6c692503b816a098c02d805d09153e8632785129013163c7d088089bcf379c0494517a0760bda0b0c1390a2d056e0b083a902b5444e27184a8a22300ac04684d121b5443e03b83ed030138761ee8e1ca21b00f4257510b808e13b4834d06900cd442602587a8a20f13bc25b51058ca6142a26ac4d50119440e018809aa2030e2c45350ff801e18e287ec4f50a1943ee27586410a0d42b627890ac8a0b13b428250f989c2129a87bc4f90169048e27281f50141046e091811b0041439e46a850311a1438e2f28043095d38a61bf83851c51064e079802b21c6064a51ac37f21ce))))) (q (q (q (ReplayFast.packedGroup 6 0x201296ecdbd061e4aea14ac37f07060a5296dc4fd045a02d296cc20320514b5e34a8606a4bb125492e52d586660f2a969c1b9037e304a1f9c0cf0ca613e41f9461f9b7a187c2d152d1838206e460b52cf837e070462452cd819e3e821b6cd9d06d94b2e0e081b91a214b2602d8d9ca58f1b5c0fb52c5811e3bb43f387290e6a13b477d8f05047e1412913c39b072a489a961c7cd0e514aee32892baa44f489c1e546018ca2180295fc6eb257d4b061b38804a57f37fc38352278dea03f491351ff80ba47fa95ec6510c1106361fa82f70016063295dc49506d54ae66d484d30be637fc2a78f9aa56f165c36d4a69893e194453452b58c1e1362959c43f0e1141fe0e581b31a99220e2af81a089331b04221433181964024198822324d2416c02e84fd20ce220c24c907ea563080c84e52af898637942c852ad913a0dc2955c0f30e153d7e0238f5ea5531a4c6d452a7838a024a77dcea11df63f727f9c2fb1fe54a662499298a54b1a4c38352a389da4662950c63d0c2d4a7e31e8614a53b13cc192887ea53708840d0487f90fe023a94cc2fb06e544d60e59134a52f0aec14445e18bc21a0c14b52958ca24a4e07185128a5f14e4297468d89ba394a311c68d0d1e188a242c4850b8b1bbc383427184e217125e1c1db0ae62f0a948c63d09d6466208ac00b04ce0452947c2231e894a362bc91e6a1d307cc874528b82ea3aa27c6cf8d0e114a2624b81d304bd4a1e29d859ca3bf07542b991de9f4b3e946e3528584ea0082941c37f02594a062a7855aa1c30e4c1e550cb8a9e432a370c2bb21d916e637090e10b7149fe1c983ee8c4b13ac312456b81ea03cc2b5527d8ba243b293dc2e321d936ee01a8dbaa4f3436474f50db9d4a436a89dc03b2275471601a8e469cc7471473152778ada20ea93ac3f5213549ce0b8927183c6049a937c4fd044602ea403c8070c3547160078013017e08640e891c4a4db157c3ec526b8a9216ca89dc301227549a634b86930b593dde18a8f76a4cf16940b38080a4cb125c402526383ca0e6409552618bce3d12828d0510a0d497e1c98308a4bb1b5c384525b8aca44a292cc2d724af400c2ad5255a45202ea784c1a902aa0e2c784525387ea11c42114e07a06a381a90ac4ef0f551f8636490808a671b7490a40fd8a6603f22b5c56b0fc149461878da8a49f1534335524d8d76101a07ec0fd0a4d492e1608e44a49309d42e7524785760a6a922c5db24873c9c73d92418aea48ce2a68f9aa2db00ec9194e518ada3942369c6d322d93ff62b68ffca47f1bc435f500f83ae403a1a0c3410a9548f61718604a47710ec14d4ea9806a3aa26c9c565218d0f061e08d92a473118421a84a0a46f03fc010523586fe0e0c14d5233860248b2918c747022148be0fa8304a45b07bc04c4f2b8c763caa915c6a30ce50b7e16f82cf079548a618789b4a44f3c6431a522583b2067a911c13d079548862b281b7225147f62b291fca43f119419e521d88da117c381521990f2486430a511789fa08b488b81a09ec313fc1168f60a4373ce430c52198e2a378414483491369384e2b28e12a42f1dfc30c5215862a189a840c63f2101384e0d5858c9c23006427281df1c2202b404d465d8cba17cc709517f89ca45fa909c3390466368a908d0210ab9483e16b85f30c0d384e32e80b11c253c8e27e8f22a41b15948b490c70fc9482e272856d03ea166a904c2ef17a90a7e168829ea40f414c8b452058fd645a2901c8330b5e480636e86268b4313940ef85730b4147fe2f98e12a3fb06a489447b387f61ecc38851fb83be15cc0ce4e178af2385a8fcc315107237428fbc3150c493c8e02a80bd00623c8a8fad1f30da616da8f9c59f0b3a14e42db50158ae640528f8c1bf038a34128f7c08700aa00d47344e1b866202e4230836e8ea71d4c70d81b9038e34c270dc7531c3633f28f6c37f07060a728f5c1bf039635aa8f4c2011c2e07f2819c05b2065479e1168da323cb00640d049d580ba27528f1c3310171477e10c819ca3b306cc0e28c0aa33b0b9c1b951999d4a141a8a2c4ef214d450e1c28381033d4506275869aa247050c09e90d2a22f006405a51138d82445a110c57d0441443611680baa16301141878da2a15342a4046500989fa088c05c4fa989fa02ea70bc0fb03411a1e3438e169107220c7d450038d2e05241e54ffb835a06327f9c399052d3ec60168fb0994313c465045f7834a3fea1ebc1ab0bed0d361a683d69d5f13b47574f9d864a400a40dc4e51035064e0d6819285270a4c5d04f4589f63d127acc4fd2011212631f88489ccb00a4732451189be144277fc0252245366e0138d9a82e700cc0b94e63817e398a779c44f23253ade06b91408b4713c42d14e5589ca42c271fc0411f39149e2ba85269b6313fc77f4bdd843a3d925eac1b11eb12f3627e823308da02ea28ac0c90a2910ce219919c976f00f48894ba189c644322edc60b0bb52c5e04f8b1696bf1c2c38f806890df21bc14b40e181c2144a12dc25b04252aae0ed8ff294f718fc312487785c602023adc8250c31108638787388437073c10d91a908ba097a1fcc03302da3ada10bce3f0c61064601a9198813f027c5768e55005600b459e8ba101b314fc806409f842e41e404f8b3d14f62edc1bc83770346078c0f781d703e22e1c5e68b5f17ba11dc0c8875f0f7a) (ReplayFast.packedGroup 6 0x308c89c80f8a6873b6404852cf811e460c048802d259e3bfc61d5321a6124c84398475b8eb64c9e81782d48eb70b543ad8ff3263f174498ec63d223d3fce020853f09591d6e16a875b004a4c74047475b85aa1d6c77f8c931b5e329c29f804d00523fcc3e78721263d4a5e020853f095a181c2e892969fe709ac3c590350e1a417c2af856501e20fc49128c7c9dff0b742f18ff28eb70b5407c875b1dfe4c76012872d04a21ca43e684ef0a7e4c723adc2d50c02010407c8c931b5e329c29f86c9095a4c9c2e8875a852b0b7414a477f8efe0a2a9a0c63d267f3de488f533d85fe37e299dc04d0e8a1c9c7ed533789361c22749cde91d250b5616a80c1072e3dcc6fc82ff1eb33d640fd53338a522eda995c22d0b5d4c563e691450a92364c63a90418af208b482052c98202149a902c2dd25793af62da913685ab0b54300c2dd06cb1944196c5e30c110b5616a83651926343c6ab88850e521cb412880c71872343c0138d5702aa013403282bb0f9a13bc1968d7f0a6e4c72196c4ef0f561f340638c39009a2e6c30e85651a72194490284fd045a3af400c832d01750d96063836517da303c0158c290372023477687e70e6221e4277863d22d230ec290c4e10a6e44743c88f7086cb12f4026836518d24cac6414365897a009494842d586ca0d7c16a44698d5e19aa1afc029097a18f48da911f22c21f942e882bb0f9a446c2f3860085ab0b546448b7f16f634141af8d6b1ed21ca423492150abe159469784950ca213f41168efd0e0e1c2424285ab0d5a1b546ce854d0a4111a61af8c891a0a35ac7b487310f7a1ca40e392150aca34bc116933286bf14dc2708b7f16f6493a173c0f31f610b561b2846918de055499b931515be2b8c24a8651267a14c416a85d926750b563288adf15c6182416a82e709fa12147e892c906bd4cf6328849515be2b8c99f85d9267a1c242a985251cf54cfe56f8ae3094e12b430484c5001e0b541738fd106bf02ec1af80b4a62b31bc07c838b0402329c0de830b26294cde56f8ae325df138429b924e9fd3177c2ec80130b6e166436685270cd511a61b2802909de3fa49778b39166e348c83687310e521cb443c87cd04a211a490a855f0aca33ec24a865109fa08b43838709090a4c7477e86e90daa14c46ce85218cd6176430444699a462cdc59c80f904024854290855f0aca33ec27e822d213a3bf42d784691b39148669186c90ca21482977c3651fd205549778029009a13bc30e80930e521cb43e682511e6e019415d88df01e2481606380870ca24b5c30486071d7a179c1e283b500ba0ac425d818100421524252c4a50ab13fa627085371fd203e49028b39166e44742ec84a900261b62902c1b9005214dc049872d04a21ca43e6931e9fd314dc01484ef1dfe1ca439687cd04a24c727aac0130a4d1fce3f9852c86cb3fa4063933706ca2fac5fa933f0c7a13bc902863d10f220dc950929f0d82174424a86511eaa1c0299fc63d17ea2fac2778bf10d924a8499cc87924090d96063933906c94cf6293933b9cf61c2299cc02d0c7a4cec6068c31038e4ce299dc63d25a24ce685786c1092a4766328870886cb031c10091d9005a18f4049873110f24a7c2e8865111620d944c35337818e4cdc5f58be709c24cec99c8bf08db33dc429386d8a67714dc1c5802f21f2174494f88291e6e1de4145800b1b4a4c1299bc4e1018e4cdc99cc5370dae3dc299bd1d9266d493e88e8f710bbe17642a986cd249d4cde01680930e6221e494f85d122393fa60638c2f17e630544428729242a3fa42af80c7182a2fcc61788850e621c546268565184613f499ac22d23cb09ac4da82f7061e0fc48f280baa66703e410086c9071642741f884249fd3305461788850e5248542af8fe8a66318f4997c4bd21b54cb625e9042a65718f47ed872722593d567aa85fea65337a482f515781e60fd482f878d0f1e3cdc3ae8edf22ae4c12993cca709de37a43d58f5b20be157c63e83f1045a47a42e653258af208b40cd40a181424c12991c22d1c2d4c8613588791bc21c5430c828b082a417a98fc4ef263b013432885530aba15240a784bb00ca4c6e2f382bb0c0d4c66329850ea62f3e5c16253159242457c4bd531383ba204a988c6c90b251a0e34183a2818f031c02a8dcea61f209494f530d83ae3dca985c0371cd14c26016809294ab0e2c1fa8a54a60f00dc9834839907226d27dec0371f794c1e810807aa60b00bc0dd93038716043a980c38b051536b60e2838b1b5a024a7a6cf4d253d48b617f922ca06713f481952ff892a0c2a97ecac1157a0f2a97dc03505294be63308276a5ef04643bdc7470ef54bd60d68d489c4713bc7ad41b39c4606cc0e58cfc9ff703cc7fd52f380160a2a36cc6d10db14bc687388d8a5df06e4976c1c11a454b4e96b8ebca3b34b4c9768c0c9c9339240e081a71849463e8ec8c21035a304a16cc43b02590b3616c82cd079538ee1038e3b224d1b7e1c3918e85671b7c15983caa5db4b4c0e28c2ca5d7194c07044c187ea1302974c49f0e111306260839086cb0d9430452e7839e049a972c207224d4b8e0ba8126a073437c31d9038a2a345440525039a1aa40e47684e499c9230c2928c5e724a1118e2318634a3e347c407c4fc989e213ec7e452d5865e4b52941c38525054b8631d83709e8f07647a352df892a)) (q (ReplayFast.packedGroup 6 0x246e280875b15de13a438f82510f9a1fa4823891b15cd248e020837f070a009429f812d123f04bc48ec14f03463eda26ac4d50a021d6c026891d15722bbc7ed83350e3e09443e687e922361d142f38f2a923b13a4280875b0702410c8398b3f16760cd427085370ada3dc42cd91e7258d1356063850114fe2a2447e81b909d213542da8aa50f96138429b856d1b3e08b49638f7092370134274856d20e1245e364891692030e3c06088ff071e37e417f84e31c7e2402482c37f070a40f2480cf73072e07ea47fc381119923ae1c583f511d523f6063875b1559135601584d483bf077c4a1452d8a7614b2466c579222d22a6101889b8af20682431c9ad082a268a40ec1e1128519f69858bb700aa03aa296c03302ea4a0a1c7cb6d07720ec41bf892311362b541c784a10a5a16d45d886d70ada3a3459781b9110a00ac3968f370cfa229c0f08b4b01e60bc47868a988cfb2db444d8ad507720ec41c784a1124614b42da8bb10dae15b47468b2f110a1ca46db81b9081629e433483bb06ea0e0433e88a911fe078433c8b4b1ff63cd410185670ad21f2c8e18bb90bea17a447e467d96da248c44d838f0a5a16d45d883b90762128436b840b0cfa212c42e90dd0f7e247233ecb6d11362b541dc83b1071e1284491852d0b6a2ec436b856d1d1a2cbc2058e5b00a219f443187bf123e1bec375891b0c7a2ee23dfc6791d0919f60dc8e3321ba236c21a88b28a5b0ee41d884a115aa2db4296843511a914b645781c1034e2ec44a18b4a871f2db444d8ad5124623345d289010a5a2ec42da81c1115e0e3c48b843f11a90e3e1bf88f1079e0e0447d844915aa2db45d881c1115e207433c86a50f8a1f043d387b1071e0fec082818303f114b65b6892311362b544668901174a0e041bf857f0a5a23ec478867d0d4a19e400e881c8cfb1b5c48b452d8afe2e941c0837f0482091412186d70ada111474681e1165e2d2c048802b108e03cc394872d0ace36dc79b8ffb0222043c40e867d0f8a1efc2964901974a0e041bf88f711da24042da8bb10dae241c35286790d96218c71990dd1209233644d892308163c3c491889b08160e0449283091199249644d892308160dfc20683091195226e4918b6d0cce197c1dc83b1113612845d289251bfa2ec42da86db14b9249644d8ba507720ec4250892316da0e041bf8925176216d447d88f1081a2402492c92307720ec444d84a1174a2db459781bb124a005c1c183bd07020dfc1c281df125223ac47d88f721ea0904122803b11762264010823500aa0602494c92307720ec444d84a1174a2db459781bb124a077c1fa8b4a924b0e041bf88a9114e1034455489b92462db41d883bd113607d46fe84e512862cbc8818b4b153206040d28fde9137248c44d81ef1ee5226e5b68bb10b6a248c597889b16da005c1c183851ee600f401081dd008a2d2c0798055160613b41eb489b965e248c5b683b1077a2a640c081551135248e5b683b1077a248c4928bb10b6a267c5298a9914ce2cbc0c081bd02aa24a404b894694cf07bc52cc53f1ea1294e1bf83850062294c0f792e294a702f458184ed1762005c597930b008a26945a58a3b81e60f5a4d2c57903ba450a4cfcb6d002e140407580ef129b015498549438ae6450a492c9230a0245ac78d492396da14041dc83b1077a0dfc2508ba5133e16d45d889a5048609041228925081a10444a180ef1da6060449180971281250e2808a3b1e3524965d283b907621284280838106fe24944e5894d1332250c07580ef045a05d40fb494387720ec41de8ed303be060405e8234924b14041d883bd0702106c78d8ed3147606044a18097124928ee05e8b0320521cdc443880525422ee24d2cb6d133e16d45d8856d07720ec42508501077a3c340778a991da606045978d9f02aa025c4a2499f974a0ee41d884a10a020e041bf899f14b2298c20989a914ce28fa4cfc38106fe267c5298419134a299c51d499f86fe10342078a31133e299e04b830d01d647bc0774a5d87020dfc536931514ce103452e531587020dfc208841b14a529b61c0837f14b2298c20a8a6ca62313247d351eb9b664a7a7ecc56d1fb139c641287ff0c2a39c42c650c99b6e13047ad4bc381f60ffc912474d83864c42258c281253d0b5699380c70eb612c461782d50e9a36bc61880c71fe6174494f88251b2644e460d474d818e1d6c2588c2d018e1d6c2588beb185e0b5431e8ff30bc630a401691351b5e30c2258c75b05aa04143a683410eb61d3401282d5096236bc6b58bc3242a43225e1c565227234ba258c0f9004a12c46b591eb0d92024c3988879268e1862258c0f90a8a3ca42708bc30ba2178c25893211aad4a5e95088790fd61d123a6c75b19120b5427793151dfe36bc641874d00521f6486387cf0eea194488d85e7252d4c5664384bd0c7a4ca464586c925424c544125329990e151479484e1178617442f18c750c2a320c1fa932910491d366458565227231d21a0c025097a013427783b7011e1ca439687cd04a24514033813507ba1eac0ae851b06821d323adc2d5205e1d6a967cd930fc91d6e3ad82d5268a36bc2779339018e4b3c3988879253e4d1e2e88ff2a67336bc0638bf50c7a3fcc2e893390c294d160638bf3018e36bc62681c11fe617442f18c39005a024c398872910f2485430c85650d92) (q (ReplayFast.packedGroup 6 0xee41d884a1007a138c333865f08ee104c6fc8f7311da0c1436d859720b1104e33e81e1071e11dc1a283b90762128448a850101da02b447b8097082629640f0847707620ef40c088fc88270e041bf89cd12be104c4e748fd91fa08fc11c89a891fb254c11d892691ef199c32f83b1077a0e041bf8a2d13861b6c0f88a3f030208fc4a2467d83c20d14280816f0cf923b61c0837f11da23dc20a89068cfb0ee41d884a1010a199c32f838106fe37e483c8a2d256e19f23bfcaad05822e8a1c7c38f1d622d923b6c643267d0e3e7bc81e116ea190c1a283b9076212843b6861710521de4333865f07020dfc3bf8b830db628b447e8f73034640bc592838b071e002c017828a91fb0dfc04b88fd14b22c9247ec38b039226823bfc1df168607c459280f3035e0e3a3b6c4e307020dfc36086c9145a2e0c3b680971e411db60ef8b4303c2190c7b98dfd03462c940798f79071f0e2c017861510523cdc1a6d333022d0ab63bf861883c30e3c15688fd03c20d343b68ab301a6199c6fc91251e1a0bfc5898e0b160e16d448b476d83c20d342748037124a1f3c3f3876d0e621ca438a82e90f3e2bfc4b0863b0c7a2c644da87ab061e157c4b18af701124c2c02286eb09f636a42f391890975258e1dc83bd030608d42b287cb16252586274916912533c34589476d869a02440d3876c924b0d342748eed20c21db248ac085007a39a21a6c1e1069a0da4559434d89d22a140268025011e1cb412884bd004a41cc7dd80671626267c57a41e1869a07840d388bb840e1f22448c8bb0e510d360f08053069a224447dc025097a4b12448c89115150d360f0805311220d347768f0d0fce199c32f8b5b0b6a44c45b088051e4e125436d489189da0e041c28923034602443948735014a080c81181a08edb0d3449181a301210d368448b4709aa0bec7538b4e83c30784448834d0eda014c2768735014a080c44d889e91e30bf426a47758a5217445d0476d83c20da604283bb077a00f4868434d912207841b487410eda1f943ff834d0eea248c5ad8a8b097a46aa3bac1a30eea2d6c55281d703ba2cec5e38155004e2edc7588529173a0e2c08c4775a3561dd425e8a8a8eeb16d40d18381070a075c0ee8bb70a5216342c9855f0342080c124824b262a2a740aa8b32869b22440f0889f1246068c0eb81dd01a641743ba8da1176e174429482e90102053c1a68b3b178e2e74462c26b117f00bc980434d8ffe1f943b684ed07020dfc2da91690492164c462824d11e223ec48a820b08220d3244fc0d309c637e47b98f9f11330bfc0fd4891872e07861b48381157a249449181a3112240540f08adb117614043b68f0d15720ec41de838106fe039c53f818102aa2264123840d112d224649181a315ce16d4814873b0e6a1dc43f2824b226211c44028aee86d313b41b4889115ce06ac2b289290b6a1f943ff91310b1e3ce4577489187720ef40c18235040e13b444880f3113e15947cb912691771cd4814489f834a0414103818311722a94069889f267a07ea45cd3331b352246042820709da199c32f838307020dfc1c288bf01a600c445d88b900420114052873712ba2cec91686db11222f1a4aec4ed148122fe8178b3b151213b41038f0514821cda448c415117d0da61cb836883e300e40f8429585fa00ec14a452d85fe41e21b4c3b9077a060c11a82070a020e041b48adb12ba0fd407388ba86d30ee41de8183046a081c276850107020da429680e714fe22ec78281851ef914b60d2852d15710da644883b9077a060c11a8207113e25844ac836912ca140c4b1489187720ef40c18235040e14041d881f3157226b40738a7f0302055444849ad83e62ae410389ad09aa2b347ce87cb15dd26b617d8acd04d6268e0178ca092bb060c1c08adb07ea06a44ae852d03ed267e0a780410a8a4a0a494c7351b6e38ea44dc381070a226a492c20307020e1444d8abc924715e48a1491b8406385a47ec2ad071e246c47e491f89f63c0a0f8c1f11c51246e042803d1cd20eec1de805f09c6199c32f837f01a63c347cf905d1bf22e0c5928b6505fe2dd436d88f58d9223d247ec38f158a23f401b82e90f3e2d94844873110f224042e8929f24362e22480c2e925791e7e1c1837f0f3d23f654884bd071e0e0c1bf88fd16ca010c2f182dd053523f65628a91004a0ab457c850101ce0e3c27682791d421ca43968eed11fa1cd412887e71da2435486f830f057618ec97f837091fb009427687290e5a3bb439a82510fce40e226ac2db25f50ab61c784d5018e2a44333865f055a03046fc82ff16ea12f41cb8b830db61b2448642ad818e2a441bf8385158a0094156800f008a12f447e8b250a7e247c94148fd897a13a447e911113b212e631d84a58e521cb43e6825109724c6c74a42ad958a031c548808707620e0c1de8385004201040c08b2511fa2764394872d0f9a094427484bd0eae446c85382ad0c76179c2a482bb094a180a47ec1a3038e06b45c18943168513561c7890109aa12f4063850114fe23f419a84e912362a9449187232305248e1c0855f0aca479c545491b89c236bc88e85371ee22a242e886c1110a36cc30c44d5818e0e0426a891b26462a2c4918daf1549248e2749053208d246e26a8087008239a4022892307060dfc1c2853f025a053c48d806700d600a415d879f1599) (ReplayFast.packedGroup 6 0x14444690dc8da715b47cd86eb0a9a1b4c37f4b25810a2edc57ccf3f13992bde3218ac5a2d22a463f38a79910e3afa53bcdb3230529b632084eb0a1129a60ee916294cf01547d44a5d840e40a252cc1e3106303447b945238d1e16fc418429d807e0e6414e413f827a04fc05a4195994631b40d88c7a823b050c0ca811d0a4527362708f908fa337c423580b48c7300d431c807e8f2b06d40464525897a13a483941458a4a051408147938076421a1c8c7610f260e4223fc7d1223510862108795139e2bfa210c795139a108431e89cf17451086276838521be10843f3832508fe41845b049cf80860b743cf447f9dda13b404881a308fd1e564e1863b0c7a273c3ca4a5389a628fe1018840939f00b4047872f1bca01bc4e6849f139e290c5ef88e901062d8455687090aca06d477d86c11d9216424e7c02d011e1cb479b806f0cce197c1bf8385179e273c38486db09c243c40ea8b3f16c207141c580f31ca2045a4e7c70903462f3c03786670cbe0dfc1c286db0b2e43c40ea8b3f16c20e2c0798da5021d27367c4806e8f2b270c31d827900de022c24f826b0f2a2a1406e89bf05d229a457a8373061e0c2c1798a430e2a2c4c3988f688f2b270c31e826b14ee00b41a2837521121cc4394872d0e2a1f3412889b505ee1144274804d076e12dc03382c3057a04d43ca49c3805a436a4dfc06f120b0104482496383ce05c44b1418f8eb2063a4d4c033135126b62718e0293530dfc1c2816d25cd268e1bf83851c81267e0028dd092cb00cc6f149638a7604aa474c57907020e144744961892e110a4afc5e7251d00e61bf8385007249c24adc06f129b0dfc1c2803924e525161c1837f007e0a6a0eac1d5128524fe2b28f390b2124ee294892982f61572493c08300dd249602487c091db0e041bf82ff11d9245e27181d1220524160b68904920f13a425e808f0e521cb43e6825111fb12dc47bc0670a92053c2ad48ed89261102474c21d034123867658352916f0e041bf88ea83c30b0418a89dc833301bc00780cb20b501be0cc867d00de0dfc1c281e10fce3bb40488d911d42023c0d18a890046200e29f812e83c3200c0f0864309d242342848a95152216d431b8aa490070784321806f21121cc477688790fce200c274908d0a122a442da85211549200e33e819880df0664037867d810e2532037c06f0cfa2bbc0f08643158a29fc98e84bd0ba24cec7f98ab88cfb01bc0f08643068a14040cc8ac507760ee41d883bd07020e1427f867d0832200c6f8805509d229fc846911f097a1f9c2e8933b110e1f6455c855f1e522b9c75f920715b6489497e4803810e03bc056930a8cfb01bc0f08643068a2b141c0837f061e19f44018acd060e26d46f488250f32185c48183550d82459c56d480380de07840cc91ef211a29fa33ec38306fe1f9c3f588870f16397c30a89b506a6174456682bb00860a6a0ccc06f03c2066433e8313156519f633e8af910061f9c7768091216e068c4918af69007078433e864315f242344b08a848cfb078418981988bef1f9c3f28eed0e6a3aba210d08b00024a8a0ccc50103c20d1403780eb07760ee419d837f11c22324184840b060e09e472288e880eb0c540cc407380ea01cc010441989fe368c75c80b883330c4c58c410d80a6190c189908a820f10644fd40af8b6a4482037c38306fe00f4086806f0602178c14e406f83c20d14086803d09c624541dd83b9077a02bc08380550676269411a806f03322d945948aff168e0c4c0d2820712b6025c45b406f86fe0e140f790b900de049a0ccc10d122a041c02a89a503c201140cc8421000a00bc57a8b1f09d20c4c10380aa8b1b36d44da442183c2245402a804509c63d24274921922421cf42da88511251066648a810700aa07848ee8b2515f200bc42d92190e79041e48a81e1021a299c0cc8107008a10845528a8903be00bc3218a8b01e63de47624421882607820ccc1e116ca2ca454a8643024712f499d4107821a299c0f0810708262a42083c1e1068a140448a804507020e140838f7301da02b40cc812308270b04014864322c1048e5458a8909d2412a083c3b10b6a07841dd834505da04340578915008a068c0ee809722ba2a2c544826b0aca03cc01786430b6a00f43858e70815f14040f08345021a2454022803d07760ec46fc90790246104c0ee81ef020e0bb407680af08420ef41d8818103c209ac2c68a9116862c9401382c1097a03cc5af458d8b6a16342fb8a89058200a427484bd2292411a2fbc02f02aa2a2c2b280f309d23db22c6c3b107760d14176893b127e0b041a48a8b09d2414c2844421877a0ec40c08b8316762a940aa9030820f043483c81ef03ba068c6fc803d024607841a28915008a0eec1dc83bd00aa01bc11a833b176e14a41358421020e2d6c59d89a3162510861358af916862c9442d80f3005e1082083c5b5020e2c7c57a8207062626fa083c26b06fe00bc2c68af70626216c49f8a230e6e041c386458d8aca03cc2c6870b0ffd104e086907903de07740d1803d024624545b28b9d168e2ca42da856508264ccc2c64413808a1ffc40187351b6e09442fb8aff00aa2a541c7c4bd1fb5043648a81e10a020e3c20986430cfa01540868b071b3245a41cb8bc68cfb104c54e838f03c2190c271911f097a174499d8fa71665104e0f0838f068a)))) (q (q (ReplayFast.packedGroup 6 0x5d4484498989c64622484c4ed0b6a15fc00b823704362e9c5d28d15037a014c48484bd187e00dc4ae8d3f1c7605ac7468f8b13121cb43f48f6922d23cec64c4f8b9d6208044574e8d8b4a44124c4cd151ae200bc10d898901e246ca71dc053121212f461f895d1a7e00dc2bf823704362e9c5d2807b010239c402b85a505c626262bc822f0336471c10049098b6a086c48447599932142e0b78df887f31dcc124421b84360fe407c80d501be3efc6ae43f98436142c3f287350fce1d647468cdf1312361c5d38ba509da0fe464c80d109c644946ae85310a7a38ec69f82b91b8236221fcce8d19be13b44c48d870a02086c28587e71dda022c7b480eb1a2a14fc1fc90611a7d142e2858d5d043605ec7c58fa71a293e2e7c5821b0a16357406f80f91d1a337c02984c7098a05ec27680d1193226246c38ba7174a3da439487350f9a40a410185ab1dfa152425d85e70aba409e26384c5094618148c385a49f17086c2858d5d01a232644c48d871f3e34540e389891b0e086c2858d5d01a232647cf8d151ed21ca439a88810ba2037c07c8e8d19be00dc5d38ba51b7a404418784871b1213ec421450b9d1a08dc7c5850b19313efe64c8e8d046e142e075912f0a153e2e00b8e8d19be086c4c48d87174e2e9406a80f909da45a479dd163212d142e6b882371d1a086c4c48d87011600b4075906b2122136c39885d110f213d47c5850a9d1b086c01b89891b0e2e9c5d280c5019201546ae80f909d23a348b4863b212e3d44422920f239a0bac25088049d1b086c4c48d87017a326406291c91ab9086e76d8c991d1a03e461f821b0afb276439682510e521f3401288fc84373b6c74680e901de32644c48d87034606d40e38d3f1a2a08647df91a902e215f410d8f2c9d1b3b6c746823701ca13e47a14e8d987e35740668cdf09b626246c38edb1932380468a8f690e521cd47298e8c9db730fc63d80f91b42174476d931d1b113b6e0428ba7174a458a63dc4e31e7526264c4839719312626786808b131231ec0728237204d3a3676d8d8898f73a344c4c08b1b5e3c345d38ba501de03a44c48c7b028a11a263dc56d09fa088c63d4469810e14dc23490f8a19713d488a50278ada357483d8d9f0a6e3a42098c05309e204c2715c4ed1b3243124aec4ed040e02944ae87368fa313fc02a80b700f601f43e8813f230923f627484bd009a23f2391c4e90aca1c8c71546e38c8a20142ad920f0dc53a2629f9026913b4bcc08b46eda196030407c84e91d12157c271803d0dda2274187900905aa312c0438a9f153a13fc7a884d88ddb37a437650cb89f2030427193189d131eac376c82501f2030454f8a9d1b42174494f8615189618ec376489da0ba26d461b43498a0e1f3439a889d014e0d2430f8d88913b337c87d8cea890f47ac048426382f6456c17282d304c6089492b4263a2b605ec06e926904c62274243807b21963a228e1c6ef08d616ba83ec4c920f90a360148064850f0a340028286a3571d643c5818ca31304845db45cb8b9609da8b5c8870c313bbe13586191dde0bda1d9c3bf07660bb26eec0291bb9459e1c8882ea1fb137c06a90fc978f13b45e391aa88d314dc270856d09fa3dc4293867f08d1458e01e915d9ea2138c27d902a9e9b3d348985149809a3c3a4e6cf191399445e27a850a8fef04d43fb446989c242642cc85c908d14446029904aa20b020403e8059204140ae81590109ea313247a851038672368a2bdc57d0af626ca85cc37f07ca0f2a859c4cd099e1afa716c6751c5a43724f8c44b089227c284bc6430c7a36225afc04d097a2d7a843c4e3017a440a6e9c0290582374a41ac4e110691efe20a87be8eb708dc3ad42d185a247fa841c24f24710a4e0eb8292909313cc424491781a2245a476c1e911d92f0607d8bc08f3f010c3cf507b89ba43f2839c22524ed41c627d92789c23003c708468b87be1a2a5bdc06f16f51eee27887ba9dab00bc76a48df805e237a7b7c4fb1edd407e009901e9f0713d48824ddd90b637747c14f3b89ea3cea834c0db01f1416601b85e305c612b414b81251cf9414e06e8dcea087154402c85f5121d40f64d992bca073178c43a5031864a43ba811c56d212d406e02986eb09f604c631a8631061e179c09840db81b63e827fdc4c70b55189631e86249d0713ec7414fdf9a7e031c6614fb7800a3fda7d4c02b19453e9e29f855c9f3b053c7544f9781a205ec43b4bc78fce2f1c3f24f8385823de41444f7d8a0e1c9c7ee4f518c1a404279fc6c1093e47621b6d0a500b60cd43248e1b06d93ce63f3858322613cae01292c48ddb429419a8f1b00b60dbc1b882dd1b3a0c2c6d086ed0bf236a278dd0a5016e41ea787c4e9097a41a2768cf831b8d3b166e38ec1911639fa473c64f11cd36e618e8db89d7317747d14e0180823802757c4dd22e93a9e29490829d2b13cc80d4e8d89f24452745c03700f53a1606f8fa09ce3004c76048d791b2237430888d69ca3072c9844e41a4760a62714c013003201f270acdb92111380e22f846b04c5380629f8dfa9bc715cc0ed859a9b3703248594bc38afa2f0a219ce1503ce258c21992868a8f032c19a854699470c4c43f4ca181960b5263dce8b23bd0be66da82f8978f1d6439a8e3a9713015496d4b8383de38025bad2db045a233402e921f01712db631f8ebe96cb) (ReplayFast.packedGroup 6 0x1f043e187a71c661ec472d880b21ba061437b896c830b19141dd83b907620ef41c0837f088a2f3c27585bd1dd21efc4a18975169e061484045bd943a1a948cf844307f606c44b344438cf20e3413c8304881f11c4037823707760ee41d883bd07020dfc4f0896b081e283422285bd08863ba22dec471070201bc11b840f07020dfc2228a0b1c8a09e479084e50619110e1c0858b1411103e1e786f712ed07d631d838106fe16f4238844303ea08dc463810701f2111437b840f079e25bc4bbca0f1416376c84a496f879e112423e87c50f8238cc72d90dd12db014450f440f87020dfc4fd8a01140a0f6c84a8e5d00a1041e1c0837f12da103c083496d87020dfc4b4840d12d5231e333865f0346231c07c8ef90db6079c0f5896e918f068c0f481e512dd07d622185bd0c8a2f5c31d8b7b08ee11e407c88c7034625b45e881f503e625be56f8b37005642ba4b6c47701f2185c412882b105e1cd46f28ed912da286c21f89e492db068c23b80f904823a540488b0d15be46140ee9188918f03e4238838106fe111436b86f717a2231c121897312d225ac5b28976918f27fc50c896f037a38b2221c64508862f5c1dd83b9062a0cf44fa44438b7a11c41c0837f0d82479c07c84450c8a2f5c31d844303de07940ec81f315be2dec5aa8bd1216e224e2c192150e51110e238838106fe1b048f380f9088a068c59b8443046e290c0f481d30b762f4456f8b55101a20542c18ded0eca1c6c0c98847075a112410a444388e20e041bf86c123ce03e4222844307620ef45bd8245118e0604449809701dd231e33e88c3961a1b2e02986a989e20c748b745bd8b7a1aa407c864517ae18ec1c0837f0d9627f45038a1321ba213440587bf1422160c70346cb877a0e041bf8385092e1bec5bd88c713be27ec4ff8a01140a10d4352866f12d2162c11d86cb136e230c42e8ba7016211644f748c7877a0e041c2867912da27a45058a19143e10d435289730b1608ec36589bd118e21745d380b108b227da4b6c67907aa4374716884b109a396c405896d13c2283c50484350d4225ac2c586ca92db1efc0de89eb086a25b44f649eb92ee25b622a91928d5303e41c0837f12da125c37d86fd16f628845068a0313d628743548455086a0f5486e89751c5a212c0d2919a92db03e41c0837f13c627f45038a1514261b5c21f86f707aa43745e8896d142e38b442581b10d5211548cd45bd8b7a0e041bf89b913fa281c50a91ff94261bdc33a888d142d26e61c0837f0df61bf45108a0d14062d9450e45bd88160ee41d8838106fe1b2436391eb0df6128411b85bd082a107c5078a0912d6093c2dc89b88b7b27fc50085bd0d3147ae1c0837f13fa10545034ef987020dfc77c91e787020dfc208841b13f5222e30a888b10a1477e6da90ee9f6f1854412882f1bd23b647db808ea3bb1e6c3c589b4a22313c488851d983d23dca8d9c03b246946a605f8f731bf23ac487b518996aa40bc5db8b370a5206c42c8518587020e142af8565203a2d528adc4ed194543ee54c90f9897a009486d50f783d20c12855c617104a1eac2b288e91695409e56a8acd0cfa2acc2c6c3130b1a216a70acadf173238545864fd386262c327e2c45702661ea21a4c04709da023c79583491f85062e3c5826b0fb21c340c582f69f7f310c5f781c718211e1e0dc84868d171a2c1ef87869f171d4c7128c7f18e206946454f3189fa3572167c035059d026601d80989c4b3cc47128c669e6306f40d58c649a7f00ac69f40b388c2117c05945bd9e6216f27bec5d30e393b6e2768f7c9c7b135c0104e1d80aa02ea167c2cf036536264278dba93ab0f1c4ea4d87a5da34126aec05d016934fe0e38f691fa604622dcc6a108b616e2059c0550165347672d8050911b1a644468050945318fc18a8a289a2b01dc3024cdf81f207240db8cfa9317131426385ae836709cc14c4195931606540d981c725e906564c5819499330b546464c3f8d2a18125dfc5f50c092e9e2308d1d0469262e4c58ba718ca06dc6384ba7835e38f24c5c1c503652426364898a8eb31b24736446980ba43da22cc6a91cb60c5422c428f817e26b210dc28f0436380407c421b921235741478f171a7e20d46c3821b135a1c8c64c43498e5a094439487351c390a3e1478c3f1b1203e425e821b0eb232641a48d870c6e0c344684349851e30fc68a8d8901f212f44848d5d08d2337c2768047043615fc0e38f691f162efc3948eed09f61f9c1a44759851e3b6a234cd151b1203e410d89091aba13a482d8019008a0a3c27e8c3f174e2e942348d870eb23e2e25e808b038e2764456872903fe1f347e290aa851f0a3c4848d5d04363e1474280f91f160b8c18692f09f1724246ae821b02f63a2c02b8f85174e2e942fe85fb10ea409c4404f3b810a458a71dcd93261d0a3e10d89091aba05ec0408da11bf20a3c18249099212361c7868c3f04360e5c6d78c991a2a4cb483d80f89213242407c8d8984363e826b8c60d09b124264848cdf0b6a086c71d8c991e7630fc02a8d891b761f9c6b88eed21113cee71d85251931362610d8ba7174a00dc3e891311b1138ee4848cdf0b6a086c5d38ba509c600f476d88810fa217447a68d889213242471d8c3f008e086c2928c99261a257469f4e3b9212010410d8e3b010239c417582e30a7e3fcc343812c9c77)) (q (ReplayFast.packedGroup 6 0xe0c1bf8385006e19f48ed888110c20d0c2658e6b00e601c418390271192225446588db00ea0f4c7168e6f176103160378ba3018a00bc0168b3f14b22bba062cbb90cfa476c58c915b15dd00e6322863b020e07d401c818503ce031433e8b1909da11547d48aee818b01bc1ba80c51f090dd603783bb07720d0c1ba8825105e37a476c8442889f13ac41287ef0c4620bc3d08735063a21246ef83552302113c863804f0d4e44aa221c79f039e3644566821315650dd61ba929f2542174420f84550886364439887291cbe20dc38a845922f62bfa22cc4eb0c461cd418e88491bbe0d548c086a1089e013c8954455839e01ba221c37f15660c7456684b1060e288a20fc0352469079e3228185007207d4083863b03ce107c5568a8510d2209439484411b2229fa220cf79253d107e01382c1083e1d1488f84bd21b61f942e887350cda2acc8d98afe887f207c207c7fd0bad079e3228185007207d4083879f0efe079c207802705824cc4566440f8c8a2a5453f90890e6221e494f85d10cd20eec5df41e7a35201ba0c2c1f5020e079c0c28aa083cf079c33e8b0c83cf19145eb81f5063a028c3cf8e1503c739fc8ed87370ba23f8a0e7c0d11f0900e60fa81070c8a00e45eb8b37030a2a840e7879f161a0c7470a8da10ba23b120e7c0550fe90616160879f173100e60fa81070c8a18ec0378039030a068c0f381eb167e2ae424385d1039e218454441cf85821e7c594418580de191431d810703ea00e4521837f12c601bc59f8b33030a185c30a86c10ba228d4184877d23662a241608b28830b01bc0ea8b1f104a20bc39a8ed91dae2ae43be8a890cda0b0457a9085165100e60378039167e450459d81cf03c62ae47378b3302da1b049508825105e21e476c87eb0309078e037838106fe078c599849702da1104360830125422ca41eac8251bd245ea0f1cb3b1d7e20946c990c7163e157c8a141cf967601bc0e78ab903a207a458f8b330aca1f820e7c1a300de39bc0488b330e52074c7ad8b1e807301bc1dd83b907620ef401c895b03c607940e78ee915b61c8c5a7435186fe0e144b241e380de0e1473a416d87020dfc24b8444807301bc1a8840f03c600e41ea816d0efd103e5ef8e6f15dd0d46333865f08161b6c037838106fe0d442078ae7087e068c24385d1128a2e741868281145a095c465443f8cce197c20586db07aa0c3451a440f83c600e41ea816d173a0b0455243518cce197c20586db00de3afc4128e6f081e01bc0f181cf1b262af20fac6450c762ee45d4806f06a207d45978443104a10fc0f381cf1762364c5a544438c2e185436485d11e522ec221fcba900de0dfc4b1840b00de199c32f86db081f28d41ea894d06190f5601f89a283eb18ec3228ba906a2102c5dc86670cbe0dfc08281f507aa2ec436d86c9039226843cf90f487ab041403784eb12862d2c07981af07aa13943be8a99004e103c95088291e6e1e7c87a8ea7022d103e037877d1532009c2728943169606bc07981050d8216742cf85290abe431c41287410c2a045c2e891b321e90f564a18b4b035e102c56a802b215e1b041848a3483eb041431d864517520d442058bb900de197c1d8838307020dfc0d183d5176207ac0fa8ad510fa00ac2e890af10de1b0436390f5145a28ac37d8a37111a28ca1eac1a300de1b249508825105e37a476c8f6915aa07448648b4a86a32ee45d4806f0436290c24b8bb106a22ee45d4806f09d60e041bf840e830b02448988585218d041e322863b07020dfc0c28bb9175213ac03781070436290c24b8bb107aa103e22286c121550f5610d806f06a307a40e981e515aa2d2c5978f691b261ca2083c1850cce197c2058107081e07d45d886db0d9210fa0facba900de07ac18441858c8a18ec333865f06fe07d40378237030a0f54205835104f2103c18681eb03c61b6c77c843f23d61b2437d824f16760e2c50289ff0b7226da21fcef913722852207c38106fe27844ef840d082a26e44f14351883e068c037840f062a0d443cf8acc86a3102c333865f03d61b6c77c83510f36221c75f8615173a17448d9440f81221cc443c8e5f0c2e479c1ab43d587aa103c18a841f8f3e2e8a207c06f07aa103c24b81e503d20e041bf8279062a2bbc59f83070056126473b440f862a2f3a1eac3d5081e1e7c5cb440f87aa01bc11b83bb0772125c19e838106fe27cc4ee89f113de0f3c21f847d13f21f1433c87a707190f5603783bb077209e41ea81e9067a0c1c4ee43d59bde01bc5e78adb09d6078c599802f122a01148b78b070cfa458454e4185830a041e1c0837f020e383c4dc83d5082a105c4b443d587020dfc4fd841f12d506161c0837f030a0f5450389fb12d61bec37e8a0f1416283450486a10cea43742c5919087ab061403786450c76103c22183d508a211541a8879b0f16116450986fb143d11664da8e4488871bf48ff43d5830a1914037840f07020dfc2de83d521ba3914425884d1c4211644f18a15088a110a22cc6450c76125c37d8bcf08b2288422189ec88b311648bd8ecb06a116f650985bd143a1bec42e91a3143d16f650986fd12e628743df858b1431103e1bf89fd092e16f20c2c06f046e0e041bf8185081e27ea2decbcf07760ee41bf8315067a27ba207c44914020f6c8d2847c830b11c40378237079e103c224847d0f8a) (q (ReplayFast.packedGroup 6 0x3a0a106c9cf17320664550802506fe0e141068bd121e22cdc45b8a4301f1083647f8b55036a024c0efc7310e2a0a2c4da412f80e2077c474807103be06641bf8385025e1084106828721e212f411a428783460dfc1c28295036a06b41438b3a852b068c1bf838516b6071c58f82878082200a11aca8b035a2a22106c0710332108411a820d097a2a92106c0710332273c21081cf011a1ca414a872d1e6e1cd43988de1046e0dfc1c290f1097a2a145458a95153a2a24029902901e60e2c385820d021e09a488e87510ba20a1a156c53721d50a5614a86c1092600e43844295892606644e78421097a073c046873110f24a844028aac846b066411a8723151508d60cc84bd084104be0ef8aa1161a2d5411a8199004a2f443ca87310f7a06d44e786670cbe04bc07c86db0d92494c07c808b07020dfc1858a2c825f066401287950e5e37940da856507020dfc1c28493052a2cdc02081e5088a04bc3608ee2852b273c8888b98851b237c1464235939e2e645508199004a0dfc1c290f1166e06b4079856d011a1cb479b823503da367a11ac37f070a43c459b80f90716045c764810e83bf06640378aa1161a273c5cc81df16f601bc5aa81f1804a3fd20efc06f161a2a845bd808b01ce226c10181df17a2224483641df80de2a845bd83b1077a0e041bf9015103a060459b80f902aa0e2c44b41cf804a00b454a41998332073c0fa8ade839f036c271803d0cce197c1c0837f039e035c4768789052a413c04d80f917a21b6c5cc8b3703a21b241c58b5507ea295a0e7c4e3007a2dec0e780c70182061416a8aa1052a026c17f8bd71732068c07c8db104d600a410181df16aa0fd417b878d0f1e3cdc3ae8f091ed62cdc0f88bd083bf03e45508b7b0cce197c1d883bd06fe077c9868bd10db62cdc0c086c902aa0e2c4a841cf922a0eec1de805f161a23c406984f1173237e413582ff01f2073c0ef930d17a22cdc8ed86c9005e0e2c2e882ac839f2c345bd83b9077a0e041bf8b55046a081c8fe83f517a2272c0f8838b166d066603781cf007a06644748abc8333073c01e8199156600dc53f804d00822ae40218acd004613a41a1c0f303ab09ac7b6818b0e1e1cdc3c680a503120bda0ccc199039f01bc1c089cf039e032c1a18acd03aa2b9c1ac88cd15790d6603780cb09d215941358f7505170c3c80441d5839e273c1a18acd010e39a4022806f07760ee41d883bd06fe0e1427090f103aa2ae497e80f3018e29fc01484e905163db21a1c0871cd2011403780cb03ce138c7318ea3051e23b404d81a306860f4c1ac90088687199c32f86db00720dfc20a834307062d3c58f838b0d92298220ac03907760ee41d883bd07020dfc5ce8ee9167629545ad43d380de18f41e983830a8e2f7a1c1c38306850f4e2a38b6087071594274904b22522cca1a1c4e9172e496c5a341cf80de0eec1de8343122a017c17481ce86870eec1de8343124e017a1a1cab300a6273c56684e900de0eec1dc83b107060ef41c28e691c7a022497e905314fe0d0c01484bd0a0e062c3f343438c7a2bbc55984e9007229fc25e901a8517021c03786690cce157c7d784fd256901c60388b9105162ea403784e9082a2c0c021834315aa398c75180bf051e2d2c5d8913b165e15940d8912917490d0e0388b9105162ea41a18a99097a01341e9441587760ef41a180a300be0a2c5d48a99097a01340388b91122a2b541e9c79f06eb0aec7e1434380e22e44171879e851701c48978b9080e301c45dc828b06861cdc33e8dc116050d0e1a18b030cfa0a2a1a1c78b00e2084c5dc4071868639e40384343851601c413c803906862ea403790f710610d0e27184f701aa143a145c28b175201bc1a18ad507760ef448a91a900bd0d0e038827901160c1a145c27900e20a2c0388279060e00e41b484f90186143a145c4df060d01c6333865f07020dfc0fa8ba900de01c456a8df920f207ac12b81e9174a1b6c516407183ea2ea401c802d011e1cc443c8de10e2a0a2c2e887b703ea2ea4016808f0e6221e46f087150516174413c83bb076201c49508bb9136a0c3c1a182ed21d90d0e01c8881098a132478140718ba200e41dd83b10d82184446b888913ce0bb4038930a851701bc135828b05ee18641c0837f0d8210544b0821a83eb136c01c911683cf035c6fc4185818237e20b6c8191d41041e2c192148073194401c40c5867a402203acea11b66371a01cc64f018a01d45d4864517ae00e415d863b11850316322807517ae00e415d863b07760ec40628b37020e0bb42fe8da115be18dc5e88f690e52461490a4107810e2ea45eb8055062a0d4c3cd8eed1b222b7c0188e68818b00e42fe8ff280eb00e415d86450c760eec1d885fd00ea0bb406281071fe62a22083c63b1d623fcc8a38ab8818b0eec01c83b10c7619142fd85fd00ea0bb413c806f046e0aec1bf8eb10b62010c8f684ab098a131c73580c5020e0614184840b03ea00ac73b86c102da068c12a81e683eb29fc013916083cf00ac6c8887d1cee1cc433b8e5f06a60d5c225894f08fa423c3e287f10f4e175c1c685bf14bd061603782230b5616bc2a88f32820f43ec56a40c587760ef402f407580de0eec1dc82e3018a13ac08380370cfa476c4408861068639ac0388307204e23246c888e900ea1ca45a58f5b1761041e17183bb0772) (ReplayFast.packedGroup 6 0x1e2406b89ad1ee60744041859f1a3e35241a1c02f0685167e3c480d7135a3dcc0e88bb71b421a142e8805309d23cfc2cf84bd223e243431d86db0d5a127c383459f9826412c6104597854e1654271834501c2165c89280d31e1a3e7c20a85310a7a36842cf85b90b6a175c1748dcf0bb2410c04045d78af214f4298834501c20ae42dec4fb1d3916e65bb82b91ad1167e5e582b91b29165e2c584e3068a03848178da1176e1a142988597072e2f2c68f8d671892365445c82b91a91165e5db85311b421a141a2902f0b16014c27180e10b2e312c6168a9f12ba0ae461045978b16014c25e802909c60d140708da1176e1a1429885970b6a257488581551a422cd415c8cf88b2f02145bb91631ad116561a280e1018240bc7b9839706623d622c5c4e919d6162c3c480d7135a33a47b98cb503a2330c8258045009a42f4601458b9612138c1a280e1199a162c8928f0d1f3e35e420a458ba05e300c65a804d0052055478785b5072e33a2153c63d1d760a9c817857d0182035c6018cb5024633322bec34501c23dcc1cb8da10ba215f40e8833119d238ec66142a7807a138c1a280e1018e034c7868f9f19d22c246d08cb50ba200bc135929f1c7620944148fdf1bd2431c3bc82f70abe0a241f882bb1c520a9c882457d8c7a3d3488f8c2d0b6a31222abc64905d2037441681668a8f13b4192887f000a00048ef82f288970b04225450f897a3ee2284c3e905560bb2275c5770dd242cc2d7418f831e1cda210cda11d722eda1dbc3151071041e27f8420807f041c694803f1d6231d201fc1071a5244bc69784e9007e306c25e804d004a0edc8cc82bb024318ec196403f820e34a475881071a5231d417181211a5644bc2f186371a5e34c401f84e90c86024439887291dda21e43f3850921da34cc90a84d58b064302258c0e51f411266470917a88b31904365444b8c7e3592083c10718ea02145a28b430896458c699444f8c86113a225c10718ea04846958da10ba20f4e1ea8dc6820f0f4c699810718363a8477687e71836112c697845589b6394a225c121211a34aa1e9c1211a56041c60d8ea106831cc438a917a820f04846958b451686041c6978fbd0b1a32f2083c037020e34cc0908d2b168a2d0c84486430e62397c7a884fb0c8a1bac7758804820f00b40908d2b0c7e0d0469790891cee1cc43948eed10f21f9c6e38a6d0ba221840838d30868300dc0908d2b07a617447d241218682306c174844b1a5211540698bb709c637e47b98da1010214a417f81a30ba2053c0908d2d04d633cc1c588bf005e4bda22ac34118363c341a08c1b18ea112c694802d011e1cc46f0803705d211543fa81751fe614fc00c85d104d6404c096445598ea112c694802d011e1ca439a8f8b03f211541a08c1b05d2031c65e86511162261c4b88dbd06ce1ac44d544558682306c0638cbd074234bc2258d29005a023c3948735006e2d145a1863d1a663d440ef8dbc882b034c20a444b88960364679444b889631d401583411836031c65e83a11a5e13b47868d311ed21cc4394887908aa34b436492a11e9e34cc26481df10fd115639a83411836031c65e82db05f64b72225c34123ae306a1a0c3a11a5e12f41a044458d9e1c221a0c44b088a0e8469784eb068231d4698845508b20bfc69686c9207e4a8222cc455074234bc1a08c75030a32f489680470fca1cd48184455874218f4697444b9a662d0c5a283411e7631d2222c341072e31d2210c5950b2e1d0a1b6c4ff06d90d061d08d2f0682009425e8ea5074234bc65e84ed21be46d431d8d3309f6406c40286eb09a612242d48e270b5d0d061d08d2f011610841a0857c88430e8421082d51a65108627086490841110e85380670a92053c29b85568843021c5a28b430da510566fc88991ee50e8627a8f42868331d40638e49004a023c39487cd18ea34c40638e491f1601040e38b4516860d0488d8d330bce3d4474d41739d423bb43f3908c807f00fc2e88ff31f1500fe63a8643007e34a443d9088807f31d43218615104a20bc6f48ed9071a34cc2f1864318ea0e847c58399007e0d142808b451686068c30a8fb7104a20bc65e8de91db23a840478e49000a0bcc1878419224608cc16f829b003e09cc0b98fd087a7136c255438d933e023a1c1d0b501690a561bb844d1b8a0a5200ec2430b16007484a435988d6488a14ac67908360e32143c5770b51052e0a590e4846b0014049420d9bf248bc7b9416782ce016402b926682cf01ec03e82d702cd077e1878e82825f13cc34f40e180e204bc0708e01039f03844df81991e1a2f440e78b9909aa0b6c20f82fb0ba203e40e58758839f066407080c7005a077c0e78b5483bf2c347868bd1070226a45bd906b0e521cd448d9028839f066401680e1018e2c347fa890516f503860cc80c701c2020c7868381070a01bc5bd8b0d166e2f44015906b0e521cd47fa902911522d52070c03901c104be0fa80710332273c0e7812f041a077c54a806f097a4a447d78ba283bf01c40cc812f041a273c0e7806f0196077c047420d83322a84012808f0e621c541068235050e2d52145cfd922390a1e4e78b9904d6328417b8bd707ea4b7c07c423587020e142bc901c841b0e0410688cd16a908364e78b990e621c54914826b154208343948199004a0b540268bd70e1603cc59b8e3f0992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94475090a71586322c3d98005004e319c48285230c2e18541798f570fb20d5c03586c50d8616fc188856107b204d433949058e6a190c73f8ebf1b26315c6439139007d1ece84687e71dda3a846458ac309d21f943c5864308fe018428080ef22c2148c39a8e7f1b26315c01f909b07e223323b6c76d082635843d988ff9ac62dc4469c08511a523c612890a700ce04d428bc26b0a2e26d23d9cb6f16d600a402684e9097a46d431e87e70fca1fa48b087cd1b26094415e82c3214e019c09a83238f16221c4da905f206a3afc19186ab0f651db63b68eb11aa5148e3ec8561110e1f6430b86150ac6148a476c31f0e89148e362852291c301bc46dc3350a41235e9148520864300f47a884e3010a0cd427f832109b1234e03791628a3b011c276802922963b6c283908b057a0b0c3f387e5110e1e2c39a80a50266115c388826b05ee185c30a86a50cee174c40b870d0a3a1f623dcc32523be084a35bc203045a0b1401f432189c600f48088da10d6e05da18fc04709da1f943f4873504a2029c05290d51fba0c8418f81330f710b8687688410c8a201417088d9210622c2463ca910a0d230e28082d4916f0804880483d818e0b54619449981ce228a1bec315058212621bdc37b06fa1c2a343c6891c610f962b28e8e823302fc8ec41138a5221d2001c1190006044a1ebc05309e20f5c0018ff485230f9414886868a6b03ac70e80ee856f038427089b30b6e14d42cd42b185620adc010446d88da0aca284c3d90a1220f2454c4bd1ba5226e810855a913300ac06f809289ab135486348978852049244ad11b25863a82448c565205922362da8e2a9113113c30a487f9eba12ea43dc3e11c9921be37486fe90c71b9c792401d883a0072430c5651f01217678e80f8909b1a5468a84d090731a5c2a9482d8b4a182240fc24121252076205830c9033160c3d5480b8c7a327a403c3050139200e18a832519c10e0e1c18df08ffb322c3648c868f7700bc6d64513818e144a376c0c70dd90b4619b82d086ff0dfc913465d804a1eea056c0ad0cb91fc631e9202814300bc05047bf85d649623dbc7791fa91ed6278901a8ad70df42b547b18c7a48323cac4c723e90bc601382f08f1f00b4948478980523c220afc74f02bd118e21586b888bf117c231477f804a12f47508eed0f751df627885148ec746ac39b461f8e6a1f3430f475581e613c402983d68ea31a241d142c79f8a1e0416343efa0ce0fba391c26b05822d7a37ec4fd010e1bde2bb8d708dcb3aec65546cb992a163464e46c798fa31bc0d88ca68837218c206841b134d056e3aa815a8d63314460390a518851a361998e8285cb2edc6d085290ba2201c2c842d381a619e417282d3104e4c1a33cc03722091186230824f0941096622f836104b23bda33ac30120f1199e0448057246d0d662bc84fd265505061f5845f06b20f2c0a085b28cbf118422f80b88a1304cc22687a886bb0d74284436387d20d8c250443187c610c425041cda32a07343b187b4801b48c40064653932a12d44c946319d0202ea308c695056a0f2a2ebc643190914ee31882b50c69148632486eb100a4ae474145158626328c002800105e636d442845138a2a0aac72b44f7806e37ea268c6970ab513360668dd88927099c923426581be302c132803f1c9206fc610853b21d1097e111825e855b125c384426581be302c10fc1711f4d037e08281b9035a00fc10f80df04ca0ab48c74341811e1cc443c86430a41099678680de84bb023c26890c4832b00dc8c540e38682422206fc0df035a071c6a681951a86190c0714195838e06b40dc803f043e020c61240e3838e06b40d181b9007e022c0828195043e30945ae8b5b0056023c39887291cbe1cd401b817b1c6e331c81482031c8611c4247848306ae0aec86640df843e06e40d6803f038e041404581a301c6065461280df16ba2d6c0bd808104ba099428982bb08e2124c24784610c76350c413807b006a34ec6f5908881c7087c0dc81ad007e00ac07184cd09ee03340478bfb0e5221a43468c2689ef13748ba8f0717f613dc0478db9184d133606f907a81c706e40d6803f043e068c7868c1f01c6367c16cc4cd1dc1087e46981c7035a087c6a681b9007e0b64663856f819a13e477042d9835a071c10f8d4d05b2350c0158047011e1ca439a8ddf08aa354216cc1c7043e06b46a68653037206b401f81c7043e4a4c6a6421f897a06b42b781c70056022c0828b5d16b606540dc803f0346175c31e86431aa2350c24a821f05b2331a2ebc02b21b515be0d681c50346175c5a78b511b3e15bc2b885b88baf06e40d682ad007d16e64d9911c85b3023c394873509da011c8a88efa82530b640944117871600bc94f85c3022d167e18788428b2f47741a9459587661b922c5c4e9097a411a296c1dd0a5910064ac840112f9047e08f915e87f7114c1fd82110ed21ed22bec57903350a9e758906909c60a9c2be8d550b2a335c029858b224a3c347cf84151b4235ec2e885b51e9a175c6be458ba05e162c61b4595818e1bb4817804d0b1734341cb8155004e35ec2da8f0e8afb13a43c480d7135a35ec7b98d0d0346074469b85650fb21a7c39b876107220b14101858b19ae031c772857d1af9162e079834501c2162c1318c368b17014c0138dbd05de1c5a153c4e9054e16542c580530b2e) (ReplayFast.packedGroup 6 0x2740358bfd186225ac0838c2b11862532083ca8f0c82041c6d04195872e01ac0ca80d3013a2ff4618896d11872a4c042806f1186458c61948c39b821cdc81a8565118525b60ca80d300d630c404e8bfd129a25ae6198a9311a5253661687958c7a25a46e0452fa3e61e54366852f0b3514e66e09055236906560ca809d0a023c34076411f8746047c29c855c832b0214037819516e2458c4a6495b8af6250a4a6c09d1996358c7588ebb1aa506560ca809d0a0203b40b785850bbb13b402985dd128b216c39b88870c8638ac7c085830c2d250e7a8901107fe1b3c91f458589c600c404e806f15fa33442c28927007d161632184e9128905be0b7858509c63d2447fc64310b61cdc44386148b0b138c321809d19a6253401f8a6919920c544da8de9110220947a5416f8c8602745c08cd11ade138c0b74195813a1404076819511fe138c6b0821b0d9218f47588881176e354c2e885291e9a184c41288291f3e48543bc8d030b0a256a0cac09d0a0203b40ca864312d6250c6d085d112da1b2430d885f104925b6758858d1aa925ae2ee8943813a250a4b2c643118d06564b184e3013a06544b2864310b625a653c873692cb138c3218d6916e605ba4b1c4e30c8602746688ccd19a63afc41487791d6222045db8cc90ba214a47cf8caf0392256e45f800b022d23c60db82e58c860b922eeceb10b1a35622a1ce7f206a1cda172c6c905c906563218b8119a235bc0b7c881020f1744444409d80d6140408380c7107a03048e0800f008a027461884e51bfa39547ca869d181a30b401f8c2907ea03cc135802f1db902760358107018e140441e8db100de05bc61682ff013905be2749221045a00fa083c1071e1a05bc08390a3061e3ecc10184ff1d6601544788f730346150c0ee803f032a15942748ee6832b01bc5c281948a8723c4285410791e23dcc0b784ff010a01ac0378a9312b6041c1068ba10a8617742db909912c348cc78c495b80d613a447884e302de3dcc27f8c3112b645945c181dd1852303401f826b2096159402290191ee9256e47884e302de13fc4ad88cd045a1bf481b8f2c92b701ac6168c3109d2488401f48f1872e23c24a7c579266923c6035816f017a23c401f803d09c62a4c03789279ea23e4a478cc2b18621594274803d09c6190c4a8902c90cb1af4203416f90ca13a44938f0d02de358c6b088f1129b138c7a48e3a82df3dcc6fc894d02de00f4271803f129e38ec4a8c5d10955253e0378b851e4525363218d6f11e2251627185651e9240b2493c8651ee637e4274806b1866249c6188eb10419249e6158927007e05be0ee816e924f48842b28c2d1eee0c046144915906647da478cb89007d2196274806b017a30ac619806b10ca0e5c618486590ca3ac46144865862a45ec7bb878b0abe159401f822d09fa1fc23b6c5d1026b485c462406b80d6013425e813510ca19243b688f1112a4c6c7e148f198ae2b2432484bd00de249a3b6c06b0eda219430e8029068a013427484bd0146245484488951f861cc4394872d0d1e0af416187150f9a0dec478491580d604d44328ac911c10d6e1ad880490cb04d43b684bd10ca24544a6911d263e25124a6c945097a1e3c8da8ac715860c9c64549458052013427484bd0bae323248accd30f1e315a432c1350eda00a4035804d09d212f428085d719310296026856d0f9602947cd413580d604d448a8649128613ec02684e9097a1ed437584d30b5e16a4052c2030a92029443290a692872bf44694927900a13ec3da86eb0a42122424d84d30b5e16a41979002922b01ac09a8649066a1ecc1b6c695255102768e0800f09fe0304324836d013a132486b465b9e36201209ac3970eda00a4035804d09d212f4493865b0c7a46d494b931d22c211fc3f387e50fd219dc2e982bd05861a3c3e68251214e019c09a8915211640d41bd83290a3648aa48ac63d09d22454668465b897a01bc5c68b871716334c28e863b0cb6125438386e909c600f4808465b897a2e2c5c3851d0c7601bc6b48b8d04f2138c01e8e3f2022342432d86e907160e8c3838a2f06ce23ba493c06b1237030427181851ee60bfc71f8f58921b1bac486462d8c5a181a193c02909d212f43f387e50e6a1f3430f8dbd2052429c8b08327065204e416187d9075e15945ec4915910e1f6475f8565199a230e296803e8edb1db4300806a8edb1db4035834516c62d9c64188c30efe3322461c06b1186356c19a8b690ff301bc290476d80d63ac43b6863d0ff2356a486c04d0e6a1f3487792512235241637390108ff32da446947b380de0c823b6cb6716c6138c1a2804d097a1d143f387e5110e1cd41cb8d590eda33248459029058e009c71f8d00858f11fc15484bd22c23b6c1ee82c68edb061417f8ebf054d135e26b84c90da516f6037856d0b7a1b4a2f0c2dd1e4e20143da85e1092a183436d4673827219cc108469184221584339c7670ff2152a035c04d09d212f40358673190a00942eb406b8c8646e487c806b0ce618dc6414673872e01aa21fc5bf087e1a421bac029265d01ae02684e9097a1db4035802906ea32142ebcfc323322254291c2bb0c76179c30343758052143c16085d722c101ae02684bd00d632146a990f90c7a358c2f1837521d901ae27484bd0c86423423f87e70fd61f943f4868f1dda221c3c58e5f0f9a)) (q (ReplayFast.packedGroup 6 0x4aea194c7351bd21eac81482f70aca080c1f88628830f04dc1fd4147824a051c1748365028e3c34194812500d6140441e84b700a613a42c2802d21121cc4394826b0e2a1cd438582f70f5640a4078818707e2157c1018629834200fa2c2c5471ab512de6698cc912de3342194c09d024a051c174832906ca320a194c09d024a01ac280883d18ae3aec64642878c7a014c27491b502de422c3f387e5065240d439a87cd0ac240a433984b6828f04940358501107a02745f58bfd0a8e30ca092c287028e332c2c2806b185601bc5b881250a020274075894d1aa6422439487351b7a0c3c81482030f9a014c01b8f5109d21bac7b741478b0a0a1c04e812500d618a40a346bf82ea39c473946298a0203ac03785e30c5225341718c3e8c531df45fe459f84060c3c7b741478c861614035806f028e1384786911d0a6e2a4c61484678ba2177c2ec85b721121cc443c91190b31051e2c282870a02027407581250de6085c17081470c86023c39888791e95051e170850101d6220426384c5011e1ca46db803700de3a74233859f028e3bf441d8e8c828f080c0a382c51d1a08bc01f459f8efa3342233c08f0e521cd46578a3f2051085e01b8e3f0a7e3fcc0ba8e4f22a613142648e7100ae01642fe85f9025a435c10b90b885c300b40158d00850f01ac1708c2b00aa00dc037812509fe2dc4143806f05c204940358c2b006e3c342c28d530296422468187291b6e01bc5b88f511ac213fc043873285c301ac04e8585024a0b847868055006e190c037859f201a36ec17185e30bb60b449458881098e1324196884d0c0a3e8c8e68629220608ac23387530d7e02443608e668b3f01ac04e8585024a0b84786803700de052c44b90890e621ca443c8e5f1b6e226c4b1859f0d2e1a4c35b85ac8b3f190c7a584ff00de167a4b1c055006e13fc0438b2707063d44477c6450dd640ac461c6350162262a44dc0371e1a225c84487311cbe21e432184ff00de2e1444d859f90ea191487685ff057617bc1a9859f1f45226e3218f4a912f13fc043806f16d235646808f511b221ca46db87338dd640ac35b898a8297015401b84ff010e3e7c0ba853f1fe61ccc3fa84c905ae17f42fc90d7042e15641e585cb02950b8628080ef0c861bcc0218637201a178c618853f0956303426381c705c11bce32185010d2b03bc26ac64511b210f67938805086e0c32143d00d05c6176c1688ea91f4647342a886f3050d10ee9079021239a4a042d241258b0a230c0928ccb0a8e358a092c585118623bc03584d51e1a258c280809d01d601bc4b68dbb10ee0b8c2f1900d109e43fc00c8059029e05d430288810a5215441c38125112e10ec21e85e70d2a1314263889b033e25c490e87531a7e229418e8cae92c742244b7872910d23342477c58511861df466948c392c6358c035858511de01547868d6112de354c31e84e92516230c681496f8c7a00b48448e770e523bb479c9214823700dc171807f0bc621d408d827304eb09d45df496380d616144778f0d0c86015427489630bc60b8c8068ea9251622042a884c5098e18142f3896f12e225ac00291f892e3190c2748d071b221cc441b8f530b5125be6b78d091ed21ca46db86b70b55258e4b180e312db3c346ac896b00563a24680496b8c8613a412e8893011d258e78680551ab635bc84487310e521c546db84fd1d12342435b925491df30ac61984d58c8613a426a8c290c6e178c6188ff3181a230e01591371ed2224e4498e7689ab00b4844825d0e621ca443c929f09aa174488e8c308b0b0274035806f0a022fac56488c30b0a315c07588ef129b178c2ed82e31b7621dc44088751b1243fc26384c9024a225c1f3843d104e3e8c37986be91df32142c68c828b0b02740358beb11861614462c5e324f516166428c830c86231415d82d705d6165c1878ac90b0923160378ac9006e3d4427f805500fe05ac0bf900721da1bac0bb48c3813a32140358beb191a230c4628c571cfe0c7439e88370bc60b8c7f68624918b01ac04e8beb00aa230c6468c850c8600dc27485e305c618dc2d8807f1916154418a86050bce3d8c2b29041007d230e035809d17d632146418c8d1e1a322c45fc4e922f63ddc38a8de90fd62094862858325411ee63f88795861e299a2c2c06f0a023f4420c41cd8f16221c30b90610fb20bcc17b858906220732285cdbd09db0c3c290438d9dda1e2c1c6440187ea100222ec0530f71065617489890101041e1d188ee813b0e5c0ca81070a1602742768795113e11742c2477b87161dea22ec6c909c601bc17488810c9238a42e885df0bb24b5c30c88250e6a40a46de8203061e4a6c1b8845d05a516160ca81070a1613b46fc82ff00de2ddc17486490b0a0b4a3cacdf905fe41746b38d59113e4c342ee8d068ef744943b6c75111dd17761c58f730346138c174888101022edc2e8814f0a5223143bd800289db02740ca81070a1637e417f905d09c613b42ee82a70d92488401f930d0f2a34246ad876d110117766b78ebb1ab1142e0ca8f7309c602742858b8322ca077401f85dd1ac2354c8888d028a1706542854585866612241b8416fa59e46d204ec107032a027466884e909c637e40b7905d05fe3324666826b24423d24364803f0c324c344148caf0ef222fa0b7c09d020e332c2c2809d1996041c0b78962820f) (ReplayFast.packedGroup 6 0x138c44085d10b6a13a4057889f198215948128e128a0b1f9c3f2878b0e6a0bdc81483f125610dc60378f9309f6183474f9010864316d49998a5d1f9e384a169cbb709c6220401880bd00aa3c7c03d85f90a6906560c2806b06420b4c037858d06e218ec31e81950a0a0ba42e2d2d71e7506566c780d3032a37e469382ff0bba36521b8c06f09c622042e8858d0bbe176475d826b0c2a209439a8de914ba40a417b820307e20dc428280d305d219240ca8e2925ae4a6c20a4505810a2ed48b1437197c6363c6a880d305d238a494d42d389c622042e8806f173e23fc6ba80d305d2373c02b80590a0a18ec31e8d831bfe0dc419982d28a0b2e7c0428615104a1cd46e08672896b13a4321888a8913191448f432389121712190c18500de0c8c5db84e3110212d41908ce301a606546fc8cb905fe17746744321818e0c845da863d0712363a25ac4e3110217445db80850c860c8458a826b0c2a20946f491631ba233c2190c031017a015419043238062336c05e80c700aa35d432184e311022edc190cf1f00f617e42fe85511232242c25a8910852713a432190c506221f9a11dc37b0a2d0616035806f04760614149832106463aec28080a307aa01ac03785b50a0a17b6364803d09c62edc25585290ba21be43a64505810a312c54f916287ab14b40ee80ed1ee50c8e029895d06463aec613432380de014c4ae8a8d1e750c8602985b512ba30744468c350a5a0a9c3648323187a18f489887e71002221c1904323952e3cea149c4bd0a720a4a190c74d0eea184a149c23900a612f42c587e904a23f6c82687e720ae0214274806f05260c846898b2b22c50c86101926d20e90a4e042806f1a7a2d248b142398b161f9439a8dbd0f9a446c154868f097a13a485387e904a21f9c400904d0412082c02985b5005243547ee837b058608e44c6418580d608ec149818500d616d489887e7110e11020c2c03d09c601ac04284e900de0c8c1ea85050fce45a431d84ab0ba206142f6806f0cae0c8432cc33506d9195e0428a9b22c506162718c451812061471f82ff18321bb42acc6c902691416282878b010a13a4037826b136a0bdc520830f07e215642f6ca8722c515669468c1f151a1eca282c78b09d2311460480c104d60bdc52083f1119a309a1eac4e90c8601ac2da90c50fce221c7bd43118f16221c13586150c2e26d43ec82f71482174c2ea86c30622158432c4323987a2a5c46942938b6a140425e804d0b161f9c3f287e90fda20043c587cd04a21dcc88d8fdb0bce1a3c149850b005201a403382bb05860af40a9832307aa0b540b7902f195a14b45db85ed19690f5681783d51976192430343d587aa2cf428b43d58c920f52191c4bd0b161fa4128804d0052019c0a98069057a0b0c28587e50f9a446c3478fdb0fce1e2c282816f0c7a40bc59683228a0b40bc59685168527162c02684bd0fd209447ed87e7100216d428085050ab20b540b78cb1197e14b414982a70bdb14a43a645598b16013425e87e904a23f6c037855887ab030419a8db107aa3dca2acc4e31c7e32c46898b2b0641141602684bd0b161fa41288fdb09d200f427185b51c7e12ac8de8d0a87ab068c8a7837084770214035806f07aa199c11d8aa91d76458c628423b80a613a403784bd0a361d148da85050c7608ec04291630a9713ec86c8e9c847700a45f184e3007a38fc8088bb71a4e1ba42948fdb02aa1bfc3908f5f0d9e01b411d85591b29146e25e8053005213a43f287e90e6a1f341bd82511b7a4554899911b214e435434782a905861ebc41187fb0a96195c28d92150bd91bce2c68c428ccf02140378c3b173e199c339d1631b05199e25e853887ab01ac280866707aa19cc5548c0705aa1ecc6284673810a01bc48d8b15205e32e4091863d22c633c21eac08500d601bc3398aa91886138c01e9163095631442e883d5253d19ce04284bd0ce609443f4908d236a2ed48b18d8e8ce7013425e8fdb115240bc68c46678a0230ec5cf8cdb0cce0b543d98d828ccf138c6ba8643024638fc68842c780a646d431e87e521161cd416390288c53004c6a3458597e2086c2858c908ab30e2c00145358aa2243a285c58b0e4e22a221ecfc918b10e2601880bd0fa10dfe187891e85c30b7c8824147887a4bc2092c4fd00aa01bc28082bb05d60b5c1a98fd1061e14d405a409d9f1e3a0a035c125028e192403582e9065a04940a3806b013a192417492d7018e0dfc170808f0e621c541c489b5061e1fe21c4c2e1011e1ca439a806f0a1633221bfcf0d0c920ba496b80c7006e3fcc7cf853f02ea1fd42e884c50032015c02c8e73025a068c1c380910e621ca443c8de106fe00b41c4437f8e6a33246ac8dbd061e1864364837f1aa904a67a0855880d704940a3806b05ba178c876406b813a01ac6148129028d0ca61c586c9116a1a0c4534129805a13a4135808f0e621ca443c8715136a0bdc3d583f10abe3f9c1878c3102522ff4029832901e21c2a094c565251a00fa04ec125028e192404e806b17d60ba4196809d00d6051c0928beb1906031c62b805305d200dc564864909d201bc135812918ce0d0c01f8607241e055c3338dff100912de17483fb8c921822094cf0d1916031c62b82e9006e2b24274806f1fe63e7c29f81750fea1744263801900ae04b419488250c321ff4094839525aa))) (q (q (ReplayFast.packedGroup 6 0x13a428080430bc6045431e875b0f6244c43f387eb106e148c08d8bef18f20154171822d0af221d403f8a670aa2161208dc06b0a021d6c08d863d0bc6010c27e844f11020154171887500fe131c294814f0aa215541168a670b0b16cc18792008aab13b4632444f89fa03bc227411b82362fbc5f48af722722fc208dc08700aa046a291c4e90f6214043ad863d09fa0184091847f01de17a42918c6b18ca2bdc11688cd18da02e479891088a4716d489887e7110e14043ad863d0a4631e475f91390435148e31e85b522621fac41b86231cbe1f9c3c58887062a478489087d90c2e189c1aa86770ac615843ef8ef2822b178c02185b5010e13a428d8bf7018e0154171887500fe142c08d8529029e45a463987e70fda06f4036878b0ee6092408a82f304061e5228dc5e3009a162c3f48251071e3fcc639445981423ac404384e900d61404655863d0eb6327402185e308b22fd4440805505c621d46dd807f098e046c294814f0aa231c418a84ed0f361f9c41982a506aa46d489891f7045a02c412185e703f2194a276c06d0f1612de6e88115800a045222cc5e30c7a048c7f98c70889f2dd45f444418a4e2732050c0a100de10f62708537223a12a441c8fe8863f14a400142a589fa1ee20acc6450da504066f48825088102be99a8c26815715b427e84d8814301ac0ac80ab015e04040504239861a473a080c10100de146c18f806f0c9208e480b830f06660ba496b82a5096d0cce5418520863f014c4ae8ac109da405a080c06f00a6257463b8ad10b6a38ac647864902022fb417484b7054a0ccc33c836110090406647864915962b3c56880a3097a162c18f87e500463d4421e40a180d602bc0ac80ab089e01bc28d82390a0a0ba401b805312ba11640448ebb04d62bcc3288607257a4b4c74485c70bbe0ed41df82b118e643340788101029e19ac05086e9194a1254383451b8b6a028c28080eb060e2352285c6431015141675d8bf688b33aec640444f82b201ac05585b5015e325c1dbd159226102ae03580af02b2113c03783b70d9619245758c9500a613a40558c7f096e405c18782a5806e3d447c984a3054902ae64a826b15d600dc7a88343040e31c40558ff30a7e0c3c15243b795d632545fa84bd0a360edc846863b193a20143da852106ba18b2227c0af192a1b940ac4283992a18f45728ae900a6377c18e844f111211649508737229a17442e985d5050609f435090351fe61c342b58c70876f146c3a243719f460a9443a42d3896e00dc7a886491f26128c1528333065e4842152c4fb0c6605dc2f986f5242107660ba80fb03b239ca11dcf27100a10e44574159815e0b4c0ac82a518b201ac0378371006e2adc7a88c59156a2ac411d8c5b096e174490d88251bd2077e0ef89b4847716d4274823a86e301ac2da8c63117e3d3462d83218ba22402152c159018e00dc03582d3015e0a94647832106e2061464f43718b6a44c43f3878b09fa253a190c0c700d616d4274806f18f206ac3d88c9f029607e40638311860e260a152c15905a602bc03582a5006e0c440c2c4ff00aa031c03785010af208b420c8e9f03090c4627486430b6a43143f3878b0fd620dc1168a67061e08b42bc84fd23ca325c31386dd06b10a9603582d30b6a13a486287e7015e29042da84e9218a1f9c57b8643157e31dc55d831084772bdc149415980d60b4c2da80af09d205645f28c59097a162c01487e522921f340a78155214e0dc4629415980d60b4c05782a506420edc0ac8a8300d60c8447083b682b318742da84bd009a162c3f387e50fd21e2c3e6825122363f6c2f3868f1d3613242828029229201a40ac8153057a08ea282ce3f18d10ede2da84e917de323c25e858b00521f948a487cd029e05541db43218b6a13a43218af7218a1f9c1908bed14fa2a041884321868a14040778643097a191448542a58b6a1404190834505aa2fdc5768c9715e212f4026858b00521f9c3f287e922921e2c3e6825102b2054c88d8069054a145a190c5b509d20c845f78c8f193e12f42c580290c7a1f948a481230f9a053c1dbcc6b214e0dc629f8554864313a457b85850b6a13a457b86430642142c53e8a8105250c862748bed192e048c3d88c69227231da169c0af00d631841698bf5064201bc01b8aeb0fa22bac7a884ff010e23ba190ccab192a031c64e864309d245ec1db83151bd2179c2cb88250576371c2e8860485a7325463084e9009a00a41698cab06421e2c13589b505ee062c18783f1251a31fa190c04d097a1c843e787e700d2446c291874485a700a4280875b0c7a46dc64e419587c60e720c2d103066e05368e690210b4a153c07f814c815f01ac0c28195015e0b4c190806b09c6220444685b5006201bc75d826b0bda171429681dd0a0a19142e885b509d215e41b886eb040640a439b873b110e1f643b886190b12092c36084710e0114162748bbd0a0a45a431d90110d9e21ba2e2c21b01a60ba46e7865100b21714969432180de227c4468321169a021475d85f9a2c63512169c32109c62204169888d0ba216d4042806f0bda14d42968b951e9a17768b18d768a6b0a9c10d42d38b6a227c7158d34815f06540c284e300d616d401884e900de220416985d10a6a02bc7a685ed0bba14b4582895b19c9177610d8ceb05d219442e240af8ba202ba29acbb70a52) (ReplayFast.packedGroup 6 0x101c47c41af84f206661a2851a83171dec6a44151807a0a4c04581af068a035c75b819920ba0d340a8849f0ca23c046c185390662336a0a8c293205e04040a885c51a910546026802f09d203cc135818b06863b745af87130e421f9c1bc83f505860af438a8067236a2f240a88516820300bc6128c4901e609ac1fa82f71dba040402280530d610d360d780d71ee6068c82e803d1d6e0a4c81784e919fa305c68f8d11009a0fd413580292252062c17b855f0f9e0404853906f1a4d06be14981af1a8630942098eb11a7506be14984e90aae06bc1a685071d6235d2283c027009a13a484686430a461f9c3f287e908fe447c2b48567110e1f341bd82510d1e16fc30b90a700ce19dc3fb434d988630ec321810d0b2e141c6038c490fca02fc1fa8e93201106be2ab84e9035e013420982a70686046467141af8aae310c0d7858d0232301a0d7c02f01e613a46218c490c8606bc1c585070fce01b41a64557a05e13a468c8c170826423468887e70b2e1e2c68f8523021a49d42af8cb9107e349a153c027009a03cc13587230e26086c38a83f505ed0a4e0458115052617742c280d7007a3adc063905d01160664271902f09d217842c585390bda17a45a48557054d17b65a885571a9517a6817905d0ef5178606384e9164633e467a8cad118e405c82982e90c760c3c95645858526022c0cc803d1d6e035c82e85dd09c613a42f088c70b0a18ec31e8b49054e127c48287068bc302146108b511b42174498e91631a951616149808b033200f475b85dd0bc240bc1c585848bc340bc04284e9164633e4463863d22c633fa2eec03d1d6e0d1427485348b8f1bb4601458581ae417401e8eb70b0917161c585848a6b488429a42939d620a4a2cbc1e90ce915563bd821a88c71e5c3ee42938526022c08a84630aaa022c28d81148aab08dc81785551a6a171466080bf02323dcc10d81a30b2d17165a68071010a0a1c2fc45558aaa171422e8cd48b8b155481781b100e202142cb821b02322c148b1816f19c9165e5db853d08160e2c1d18585133a025c517455580e202142aa8b8f172a2e4c61a8027058e17722aac05309d20d0a231c08b022a04342aa851b08c5162e65f81071985118e271803d08c632fc2098bfa8b0b1db45db45558aca13a4291c64320a1041e440838b0bbe041a28dc0d108b113b60178ce685273ac404582930229118e05f8119100d11666fc91d906090a4e22c902f052611746594293a05e13a432185070fce221c46386170fb215942c18cf5163a2c84149445d817e04648e34459a05e13a422c806b208e2f1c3f2885f19ed1166029902f08b213b4817808509d2118c283864308b9118e06887e7110e043427191d904361b247a7445980a640bc22c846309db18f40b7908b063a33da231d02f08c6104c84686431a261f9423f87350bce40a41018f4488c740bc042845d80e22cc48b18d1a88b340bc607858d1821113e9108c12842340a46de85a3215a115c1548139042220843b3416782ce089477843278d1e0c9a21fc2ff03de41e21fdd22104350d6e30e835a87f313ec37b43b7846e0a1a153c2a7244234f21adc41304eb09d48464123986a1174600411b89fa443208ac0a100d60454758812302360b8c2f183fb00de0b8c2f18c3f129a140407584e906b50e3e184905886b701546dd82d10bc60b8c01a85b500de3fcc1ad8e7d1c4a053c196884d0c7647348b491030fda080c1fc435b8bc60b8c01a806f05a201546dd8e7d02fe21348e680ad2205046e05081151d62046c03581230b6a13a403785e3071e0d6c3f287351b7a0c3c19984e91b322fba1c7c4bd00d6048c2c587e50236028408a85e3008612ac26284c90c8a463208dc06b024616d40508eb109d2046c2c585e306b743149028bee823701ac0508eb10fd209442f1835b17ca01341c7811a86b7028408a8eb10246178c3f287cd0fce13a427f835b05ba0cd41db85e722361f64520855f17d208b49468da300320114427819b0976118c93543b785ba19242f1860286b701ac05081151d62048c3f384e90a0203bc1ad8bef15ee190c5f88a4117d2204c4668645085623621adc7e904a2048c05081151d62187413c806b009a0e3c1ad827518d50d6e06c80a08247028408a8eb102460d6c5fa82e3076e2bac037850101d625321dbc64906590d6e05081151d62048c6308aeb00de12f41db8745211a18ec64e85e106b614821dbcc61097a01ac02984fb09d21f943f487350f9a094452e9029214e0e3c63f82030a9231c470b85790b663d1c35c41238142045446280a1022a3ac4035806f02460cd4575852082472fd464e86430246036463842fb900a0d8429042758c8606ce3f388870c2a185c36287e50f9a1f9c3c5843f223506462bc8f9a822b028403581151d62113c22c85b5076e01ac2da80a10086146c2f18bf705c613b42918ca505f606440d982748a47178c17184e9178a2b12276ce2b193d116622780430a0232ac2f18539097a12b45fa8ff305c631c495e852901d632740408e7f029e13b439b444f808614046308c630b6a44c42f187e7100201b42278be505c621d4294874d18ba116477f82fb18a6213c14b81bd00fe0e1c0a7800288b3318c0758c5b067e0c54472444f8bc618f4091811b9fe6314a04cc1dd0602026208ac06b08b216d40508eb109fa)) (q (ReplayFast.packedGroup 6 0x45e32181010a020a9c34a90890e621ca4274802d04ba05cc08b871510f200b432182e5154e09ac30b9219136a0bdc3d586770d4a17442e9830f07e23fcc937928d182e011406f856b1f610b9632182b99032185a08bc643020214040748645043e2f7420388b101be045a153c1730c8613a45ff8c3b239601ac7b0926505c9048e05081230a6e36bc88e88390ba2177c2ec82b923623c340808071191e2fbc6358c790b6e367c0f682a6857346c429b8f0d09c2040422783fb14fe2f9c2db8d9f0b3207b4360813517e1048e0cc80a102020ae462d81011c6e2fbc6478f61043e499463c82a702450ae6050810109d20ae4209843302f638dc2688ab30a2d10ce5fa8be5043e088c5f3826b17ba2fa42b2904b21623dd215cc0a10c3a040464a8c591c6e09d45f6419983323c3415c42ad8dae0ab215cc19908660de488e85d10bbe176427085370952008c00980710a02040405180e90a0e422439888790a3a01ac7fa88fb1536307c29382b88a3b14dc27088390b6e367c2cc81ed0d820c34873861a8a0f30d45c98b8f0efd10ce0cc80a10a02040405180e90866138429b911d236212a441c85df002600442b685271b3e27340f68acd157229fc1538abc889f104c1fdc10117da31a463b84bd0a0d06661fd844f03320de46ba90890e521cd4814820309d2014c053830f0f9a2ed4038851c87f7155c22783fb03311556101864508fd147627d86450dd6210c6d481e90bce3ab42d943718c6a18cc37885ef06e10fee1fd90890e521cd4814820309d2014c053830f0f9a00dc28e806b07ae07042b3864500e22d342aa4567a1121ca439a9029040613a4029826b200a3ec43d5855987e203c4441451d82f614721fdc071006e2e547a880a3020213a428086eb0a2e085c1fd806b1a161ca44424217842e087c075455786f2113a2aacf51123d14d60bd84d10a2d14762ad854924c212ea227c1990142113c0808ad900e2145e0bd86e2889f0404083858d19290fee02987350f9a029c2cf90288227174408941e9898e15d44d988808333014c2748199034607a41fd844f186a422401687291f5a1cd410180a7096b1914187847f9082134c48f444f833207a41bc83fa886b3e8c2ae44078c8a2364186843525650fee2808101014603a40508bef0c8649941868f1083d3068c0f489d90eae1ca431d890c83d30404050821f17ba2014793843903fd06662808101014603a40cc81e900d604541bc8c4303820c1c24c41e9843e140408080a301d2014c27481e906f230d47df802d1f5a228c10190f306190de62748514865300ac60741e982022fb42c68bee833312f40cc82371e5604520ccc199043e01aa0ccc06b03320756932806a833312f408084e903d2048c0ea8413193a066410d41d58202324464781d5192907a675080251dda219a091c10118d6104c634411797f2104c6584101872e0402083c05309d22512080ceb10116045408b80830116041c08a811701ae00f475b8287068a048c25e902f1876040460b41178246022c0838115097a045c0f481191062301c3798c3a822f022c08a851b205e041c6d08bb70d0a0e8c29485d10246022c08a84bd1876312460b8c430716190c1948f7311e6068c0e88c2501e6045c3228c508653190c0918107097a36842e8808b022a13a405f8c070317014c44541238116041c08a84bd205e13a40c5812283330724194418b9b422edc06b91d90d0a0a1c04183a30ba2035c0c5819905ca171c47a834d8db6127c32886ad0e0d0b9660e9221186d06661a28053033215641a18c20833314d460e418b889e302a091c08b022a146c083808b022a12f4091902f09d20b940c581991802307c08c83fa833336842e88643033204644488bfa83330c140cc80bf1bf10c9e37489b283332fec0cc8c0283172fe4608811903150b966d084e3007a398c0e88bff150a300454390790af60c1445f894318110a4e1ff819e8247041c6d085d1097a40bc09188ff182230d48888c1e833315940e482e48317302c609856511e1048e051810709c600f46d0808b022a12f40e89079060a062c0708a9b024615ec4a18c448317014c2e884b4820f041c0458115050e041c04581151cc6062c0cc8293122e301a149c199020e022c08a8e630316338c209818b0332041c0458cdb1cc604520c5c1990116045408381d11ee6035c48b8e6303160a4c1938c09117e3002193c41326823392149cbff268233720ccc08b022a0664083828783a2035c74b4199821a066408381d109c600f40c582872682363a143c23700a60a1c0148293236a18f43f2847f06f60c9a149c0e101462eec5de8b170a3a404431d86e9043a427435986fe850f0a1c6bb4199820e028c0868917031606620eac4e912c906be39a87cd042106660918c4483172f7408341518bde182c2e74107872e022c08a829302a203446fc81070316066469d82fd1a8506660a88f9705260544083818b106207a406884e3010a35ec6ba80c719b60fd429c834d1b05062e0a88f970331041e0a880d1106207a4149902f04f206bc0c581af005e0544068883103d2138c149902f09d203cc1bc8407018e041c674805303a9041e13c8106880f09e4817855486f309e40ccc19902a106be0a880d1106207a42718293205e021467e8d1f035e34640638cb90a720fd4693834d87f2) (q (ReplayFast.packedGroup 6 0x47e035834501c20cc40418c0712de422460487310e2a48a40418a87068a0384290401d872a04b2008c01d002e138429b84a90022004c88e85df0ba236bc786802d011e01bc27481471072052c220811e82971cb412887290f9a013422141478a6e44742e88daf1e1a12f408f864909c214dc25480110b79047e328802d011e1cb479b873110f201ac94f8c1924ba1574625814f0f76002c982401d803a047c00b412580a600b4274808f23321ca430f87350f9a0dec2d1868f069208440d682e6823f0d14070802d0202447429b85df0bb220e42db8d9f034607b404687290e6a36f4187849f0ca2157412a811e803b049400e411f86160dba00ec017010600744e1811f009a18ec0168345093e4ba49528a390d9a447429b85d9056e24742ae411f8c7600b429b8daf236242245fc8bfb0e5a037c0798f37055a1574601814f2605007625e8017003a047c092c117002d047e281863b068a03840418a8709c244746d785370bb22fe429782ad0aba047c601825522f9007625e8017003a045e1a280e1066100761a280e101062a1c270911d0a6e119a00bc101002e007408b80a1191e04945f78029009a12f40808c9f236a1f943f487cd04a223dc8a241258202327c6478e371d76316a08bc01d002e045c0928d8f028e3114292806b033205ca0a3cd7721121cbc6f287711b1e2ef4038810109d2051c03581c10b6a472c31d8e8902960614294814d1c2635120c2c8750aa6177c2ec854d1cf621bc335414d890a00dc29485310b261b0438486ff08e21244374824b104e26cc7d182030bfe17c40a64147828e05ce10f8d1a828f35dc84487290e6a38dc6729029040605ec3978de50f9a1cc443c8d8f09d2071c2ad855d0a9214a48568147226e42ec2c985650d9235149449096828f13a428182b8824b007400b811702023c3462284bd009a36bc68d8fbb028e01aa08bc01d02e6045c0c28d75186a149403581990249061600e8173022e06120ccc04d097a13a40e38f6909721d5a0c2c78f12de12f4621411782e6007408b8d750c7a39bc10d84e9030a01ac3d88ebd1a6a076468541859c6e151c66a411782e600740c2811700d5052e100830d1305045e016807109d242244b7863d1cee1cc4394872d1dda1eac5d98baf176a1a8c43c8f370abe4a7c2e885d30baa3fcc08b8d19037215ac0a58111008a014c0a78e7d19c60bac16b8fd1054906160b9801d1c6e25bc2a38ce282e73c3400e817300d636bc88e85d1263a121c0dc8c1082e7007408081468297431c94f92a10d46174c2ea81170ad63b5208bc5190fe5008e2e89218803b008c00e80e30046007400b90890e6221e428781171e1a2abc55684e10c8614dc88e85d10bbe1764889861a822f052c08b806b006e42243968f370e521cc472f8879005a13a4321825d23962f847448d270372163467880551cc209ac30b90050c2a1eac35285d10ba6175443a856b09cd045e01b81171c8e1634678414b8a1e314408bc4e921121ca43988879005a190c15c825c803b008c00b811702e600740a5806b1b5e44747868c0f0ba21e1a0a5cdaf223a3c348d88c0f0ba2037c243401d82e61904274801d029601ac8e58c3b1d12015401b864123963444965802b1b22121c85487310e521cb477685d11cbe431c79b88751cc2157c29482a51ff208b469d414b803a38dc0b98c3b043e0ca44b5401d803a05cc32084e919b62ffc8e5896b12da00ac10f8cb0803b190427480531cfe0c7476287370e7a45342fb8eed110e40d472f90c501224a843538355230219dc00e411789d2190c0b98c3d1e1a360c8e5806b1c6e041c66e4023822e008c7868413020229fc21e4117822e008c00b80a10202104c09188bf1c6e2fd2091ce3717ed045e01180170202045c655828318c1045e080858d117e318a011c1010142008c64a8daf1e1a46c41fd40238202028400b8c97020e316471b8bed097a013432087450fca1f34883816f18ee152482040178246066400b811709c214dc2548023001e3c346d781010a02051c03580ef029613fc6f88307061e023c4688731097a1c544da8c34829730049968cb2828f01c427085370952008c88e85d90bbe174441c85b71b3e068c046873110f23a4428e411789c214dc25480230681005e0918199022e01c40a38037048e01ac00b814b176a338c7a884ff00aa40ac2638645108a210490790210f7e47320a5c147048e01ac01b8071020214042da81c1042e052c0c281f90621085e0758217047608e2123c0711c6e2c1428b4147820213a4280827700d603bc123810109d214942da81c1186a00b4854863b028d09de1538ce304ee310a153c4e9054e00b484487310e521cb438a87cd04a223f460084ff04461eac2af856523ca307a153cc3519aa09de4af8894848f35d4621802d097a01342eb4125843e342a08bc1010a02190c08b8037054e4224398872f1cbe1dc4172806b00de101c27f8055029606147c581f9024a0f241e386610cc63a7408182771be5049602a806f0a02049403f814f02fe05ac80384190406091c1838967068e25e2203c0eb09a90b9615390890e6221e439484e9005a09743218e370a6a0ae458942a7806e190c08084e9054e01ac03791cb19b62e7c27f805502963d4496580910e62397c37581250c8a211429d91cc854f38dc57f8b010a2d) (ReplayFast.packedGroup 6 0x9c47684c9098a18ec37381308253019c035810102522bac573851717e904a6033812300d60404083807115b2145c5f7412380ce187400882790202048c0948c5b04ea3182094c12300ce004408085e31fe604a464e8c710c86009c37091608253004402185e30956131c80680670bb601ac080835b00e22b640908fa28247019c0088101024623145f2412380ce00442ed806b0202010c2f1900d1c6e12ac298853d150629fc263866b02431bc46e5411f8a7e498a033c0690202019c655801102460b740908067020213a4035812301062fdc25e811f18c601343a2908b0fce1f9439a87cd205204a4853412380d204040338cab193e01ac091810718c5048e080850b193e004413c812303664232094c45702721f645208690823f2bbc198406780ce0296300801080cf01ac0348067014a12f408f80110bc60b8c61f841f008612ac26384c5020205ec7548639109e461c92f8826823f04045f28bf5020e2fba052c0670202029429c8c5a814b46d43f287350fce221c080850b09d239fc630816f1d7e315462e81d3067e148c18a86170b122642033c06700d318dc008406780220404274850b00d212f48e28bf517de403402185e309561314263822300ce154418a87f1148229e45f4928917e101a600891c5236a1f943e684e9020200442858069214e1524050c5e3008613f4111806680df074c1ff819c80d346d43f3878b110e2fd45f7816f1d7e2fa45f8821903a61f6418a855f023e0bd2033cffb0955005e0c790288023005c080801100ce01a464b8f89014101a603780110202019c0348c95025212f41db80a080d304a40808067002201bc25e84e900d2029464b406980d204a60338017068a004405080e102020cc462c40698202019c0088acb159e01bc25e8017068a36bc6348027058d019e094814b00de00440508017068a01a411b81010052013425e84e9043e3e240338c7319561c7c82581ae80d3038421e406780ce053c2688651093e1c1c37480688297005c00880a1020204a41a280e106623e24631412980de0d7c00b4069868a03840338069029e0aec2ae900b257901be00880a1002e0404037808317d9047e1f8819c80df005c00880a1022e005c1a2801101420384080808317ca141480b830f066500460a380170022047c0b9814b00a608dc03784e9025207041eb8187152e30742bc8189181e3fcc07e85d10bbe17643358bc30eb230da0c4c1c100563af47d6863d0406210461e418785d2460c029823700de13a43948eed0e6a1f343f3902922d2080c31d81868253014c61d82e9031234440ba86291ce6068c04882e909d21ca43e68651025106261748053046e01bc274802b037222147d6872904061f343288186829705cc11b806f09d214040c4819902962a5c5ff8c0f0eb613f471f8ff301fa30f426485df0bb219ac32483351d9d052e2da91c9046e01bc898814a833308dc0378ebd0c7618f40a58bff033230f20a5c0c7006e2c040a58cdc82533444303853f02ea04a20c4ccdb018e30ea0b9c4e1046e01bc786911d0a6e36bc54b85d10bbe1764607814d8b6e4004442411f8022047c00b806b02e6020c0c4802b02990626041808f0e6221e4328849f25d2201436092a1187905ce00b8345004a12f40298ea1112a1ca4776868f06f619720a6c21f181d047e00b834501c201ac0088083023e051e012804d120d047e1988bfe822709ac7d8814d05ed02be364874d022639b2008c0af023e005c0578011028e05cc27491cb0c7600b404787290e6a36f41878017068a03840d68185038200b404787290e6a3fd4814820300a625bc0c48c26835b0ba427491cb0c7600b404787290e6a40a410187cd068a03840298186831309ac7d88579029a40120c3c6071e824b5c30485d90b5a154c3748fa282e700b404787290e6a36f418787310e2a0d140708173155214841098c5082e700b404787290e6a40a41018dbd061e0d1407081870c9241c40b94187805a023c39487351fea40a410187310e2a014c0c38d510af209ac17b870b029b0fc47f24147815e005c008814d028d061e016825a829b005c035802d011e1ca439a90290e621c5402984e912de0534205826b05ee1c2c3d586ab0312061a0a6c08f0e521cd46de830f068a03840a68649030905363288083155e0d14070849f25d21c1c191834d0cca1ba4340867f086a05a46d3414780d6020c016808f0e521cd481482030e621c5402984e904d60bdc38587ab07e20624078855f03423092092d1d10c65047e25e88fb024902be05783750c763a8402684bd09d21292057c011028e005c08f8237068a038401684e9029a070483585b50e621ca485487150c7602bc0ccc335030b152c29040af8a020b5406384e90f5613f42af8565015d05362808017046e0b54063834501c22aa446d8c50828f005c008811f068a0384016814720d61cc438a896f029a2a1c46b8c08829b00b427481c10b6a42a431d906b0e621ca400b834501c20ba401b92d7029a052e7a8814a82e713ec01b8f5106e1052e174814a829b0ba4135802d09d242a431d8715068a2c6c58b89b505ee1eac35584510c0e4af42b092d30bce17441508e6d04e20cac362846282971a34290880506c244120a3c34501c2301c58a82e9006e422439888790e2a194495e85d1253e33c47a8837f1369))))) (q (q (q (ReplayFast.packedGroup 6 0x379449d859082b726c40ad892a835b02440cdc73110f22db203cce3709f6152c03c812b0dd6063c83984d70359063e6c58ced09e20a5203cd26500f104c6269896082570384586877d15bd01e65ee8079020a15fc0ff80791c6e13ec375812b09a6210418481050afe063c7808253114504ae0d681d10336390a03cce3700f231bc68b877d196d01e62bf80fd0a9613ec0bd8e370dd601e424b81e51c860d4409582251e3206b203ccf17006605ec11b806102620c24165854b02f638dc168824f1c060cec1dd83b5055601e2127c47f049e3c02168c2571e010b2e4c1892102b7056c2dd412b873604aa163c8cf0b2a230215cc3bd0776434213ac2750cd90ade39b80a885673ac428d416f82de3fca158c1e51ce90a9e6bf838b1a450a5614a8ca6854b48643d642a18016044214ac51519d90a0e2c68c5e84ef18fc1be42758e7e04ba138c6db1c16370a132c315071a3b3212ec33f132d06260c48e0d0112136212dc54d138d073692681cc83d315dc0f442559d620e3a125c2230d6d06663498198824315dc09040698ae201a2123c16b2501085e1dd821684773f4c0704219879e0a5210bc3c513a908462798c4683db072c48441d587ba0b2a0e9c3c707860cec1b641d188be06b20c7c18f01f1073635c8e351c1906ce20d8999134210444cd412b8a8204aa0d7c22b220506b629d833b0c6904c609880f8833711bc235863483331a0470c418f831e329c0e48c6e831f072c0e28d22826341fc0988ca683131af47964187844a1bd42d6417f9bf241e40e880ec82e708f4284416f8ba21f8a0a5c565036a379a092c203061e04920a3c02d0056343a098c1b718f901ae014806a825300ac953411596722cdc33541079e2e3502035c2c110a23f5c035873882030154171803505a24732052c5a5239901ae3db806480cf022407d80208023019c0a3806b00ce004431b8101014a041c2a38c50820f00442f1811500d6004431b80a500ce04042748515188502960528106822b19247e341078022178c7f981310022036400885e3008612ac26484c5020201ac31b84e9020e1cc4394816f10f21cd46de830f022a18ec781411580ce13a415c91368203004406c80110c6e04a42f1814b240a019c008806b0c6e305c0158c510c7a310c0478e770e621c54033801104f213a408a8100829700442f19205002218dc094813180d613a40988eed0fce1cc443c87290296311431e82b9226105be77687e702dd04c603580671b223064608863d1cde0402094c01101b2004430081290e6221e4274801100ce01ac09887e70bc6176c2d88173154a310c55486431f46185c360886282e713a439487ab00d615940a58c011ec2307a0a5c73110f2052c394416f8e6221e43948c11182e052e32182b9218904a603580671b22305c048918303aa04a2098ceed011e364404880051822305c96881cb0c86073208fc171023d041e03580671ed2041c60841299826072c60b4123836a099208ac115082e426a080c63d00ce004413c84e9071a045418a879b0fce20cc313862506a646041aa91310bd60b241218e1f212901c6159863080d70044038806a815b0904455407185b60d92035c01101b200440338123015a01c417185e3187e040406f81c5037201aa080c01105c6178c61f8637015a01c409180671a3206d40e581c119ee01ae10d806b05c605ec02c862923a902b609181a300ce004431b85e31102131c05681c701be07140dc8d9100d61ca48e2873505c605ec75486290c72213c0cd819f040610a48148ce8815b04a400886430246019c08084e90bc6220426382e30c6e068c09885e7015a47140bd8cb91d5218a431c81b50396213c65690c3196902b62f182e3187e1e7c31b850100d61d4c0e08cb900aa36ec754816b02fe02b4693838d122904c62f1923c8247052c09180a30022178c43a852905c6019c080850100d603ac048816f1b7621dc39690ff029e3cdc1c38002824700442f186370262019c2748173238a32cc6718f6902461ca20b9c0110bc60b8c31b813100ce13a403580910e5a3bb479b816f005621d42948881098e43b4304863b1d7a338c6c78055054a39f4116814f1ff2350a0b7c13109d2019c00882e30bc6024477687e70c6e34645e291688263004403384e901221ca439a87cd0262014c814820305c6178c44084c5098e3fbc2d541318262052e274806701221ca400885e302470b8c3e6817b1d520114091413189d2019c00885e310ea14a4171863701223bb43f390c50e5a3cdc3988e5f0c86040403585b5026200ac0a5816f00aa43fc36f8cc682df178c44084cb05c600d4730901f065a181494282b10c8a17d20a5c06b0a02178c44084c7099613141718c3f0f3e00d40a580eb220a1bbc11785ae82970b8c61f803500aa0e0c7548e6102d605fc80f80ad0c0a4a1409cc2b10be904c62f182e30c6e018413c90ed022a349a094c37900cd02b680380ad0831048e7f7855a822b190418a80910e62397c41b871506a646048fb86272136428468e8780821b178c1718f13071d0166171803502f63aa48668059091e0e4c1f74067802218dc03340698d9a1662033c067046e0452033c06900ce3e24035406980d2048c09484bd00ce004402185db0bc640347f984ab0a6214f408684bd002209e4080807115b22b4c56b8c6b0cd6) (ReplayFast.packedGroup 6 0x18622c2c3f51ddd15ee91083928ae313c40298524824b15b439a92d9024915ae3be83b6824b13ec092883b1dfa367229dc6eb0c9613ec29d92be824b192409244b58e521cd48148203096a36f22b4c3fd0401049639a9029040613ec2b685af024a18ac303412580a613c439a87cd205204946de4141828215722b3c565040e4c5a14cc05309e2216c8b8818b0e6e0aec2e8878b0532099c7fb45578b1a0d6a2a5c63b0315151e1bc80d308351516209839522220d422a0d24d10ca1362272c08509ca3e42285c28706fe00f475b850a8a731df421945358f5637d2297cff51aa1149e79b8ff8886315cc0ed80fb1782228c77b843121a60c32292c51108bd148e2c683928a43163475883608a3b392c8d081a0835306a407c42718d5e09c2257c4c90c1a182c51284ae8a373aac39b428b8356070422f428389ea375a10dc21b0d9207241c582830c3100160238504800313cc192929d000a000414545198372135a269c4d301250e8e7e583a30d122e8228bcfff1e0914465208737209107a634b81e88a1f13fc4614271808609c20b9c13302e50896270822484b715d412d4217876a085a080d1ef0201142e91080f88a13059c6b04213904a37a4109450782ce0dc2282c4f30e49140e1af839311720db2153c2c106c9004600882a6828f00440a343d180220f4208ac01102291406008880289d3004442e44e780221b1a26bc0111b0d08ee008823a89ab004466f44d3802247c2268c01116ad132e0088b52897f004455044bd80222a8a25cc01116b1129e0088bd281f3004407c44a580222b7a247c01115b9121e0088ca8890b00445704483802235b223fc011166d11be0088bd688db0044587446b80222de2233c01116f911960088bf288c70044644445f802231f2228c01117b5113e0088b7e888700445884441802216ea21ec011097d10e60088d8c886700446c5441f80222eaa20ec0111759106e0088ca6882f00445e8441380223492203c0111a450ffe0088c1487f7004463743ef80222ce21e4c0111a090f160088d168787004462743bd8022365a1dbc0111abd0eb60088d6a8737004467d4399802233121cac0111a9d0e4e0088d38871f00445aa4383802235321bfc01118450dee0088d4086f300446264375802230ba1b8c01118810dbe0088d7286db004461c43658022355a1b0c0111afd0d7e0088d0e86b700446494351802236021a6c01117310d260088b9a86830044571433b802232da199c01119dd0cae0088cce8653004466c4311802233b2175c01116190b9e0088b0a85cb004460242dd8022317a16dc01119c10b4632a8510826304c436a870485530aa41d742cb81a64cf2037c06f02fd0ace031888e855b3e2c0fc888e852b192478a41eb845a0a5402c418589ca07ac79090230d0215b404284fb1f223a744b04149830a20143e59045065e05246ff429d8d2611b214ac6b906b10a2e7c380a6835306a4103876320910a0e2e1800284bb0fe474e82538a6e13848088f550b71093e29b828a844b15146f1417b88ca05ea0add1d302b507a602185e50955079e4d984a680df15e410e806f0609071633f8f66835b1ba44c5419b887241e20c4c20707c905ee79686bb0311056e2bc88cd0d72372a095c2fd03cd04a606b91d8824f26cc7f9410d898e403a068c30f013901de180803103de0e648b6829d052e007c03b8126812f289c4c7809711c501e631f8b6d063a20bc3d0890280b315e48d740579e1a015c068807900b2041e0088c9a80b30164008807900ae0344649807900ae034471b828280f3041c02cc5e31102131403c803905c630fc0f4805900ad041e008810d1c6e015c03c8d731b163384016810701263b6432281291b1a35042b2812e80b3461c02c410d8022015c01b8079007205ec268810d05c63aa42f180590036120c1128e411c85043610f8e3700ae01e40868ced196e19140948f6919de33147118728821b087c71b812b0e521cd473f815b04a5034606891d880af38dc786810d0436004403c80391b16066c02b8c9a833701e431d8e6e831f1cc443c8ebe821b01e40c78f0d0c7604340ad801101f232a462f8ca712d239fa0c7c0d11b4217f47c2410d8022022c0868f0d01f201e431d815b043e04ac7378ced1b72365a0b3cdb9011d015e85e805701a23e1416b817b006213440b3415b8c8a01e2095c147211202346bf81c71a1d013e0278dde80f300441598078820f071c0da81071a2d04a610e817b251101e609480791e1a362a03cc12900f238dc0ad812b055a063a0adcf0d194d04ae71b80f9025605ec11b815b1e1a33b20adc15b034636e4048415b863a18fc0ad81c504b9056e31f806102b639fc18e863f0e6e1cf44438e5f218210741aa412b9e1a365a094c07902f638dc095812919362eb40cd84971252091c2ad87070e1212142a681990bb220b20cdc0f90396093a094ce3700f20cfc0bd823700c204a42058497035a317c654863f063a066a0d6c33f04a6200c31f819b949e292c4a585bb07b2205484f871b075904a603c8e37067e0c240948a29195104a607c8e37039606b4094819b04a71df4677424f9c6e33840298d8d09de05ec07c86c9049e345c09487310e5221e43e6855b0c3215242e8887e849f38dc6708f171a8215949a1812e835b06b469286c91e2e02446a7872f0aca)) (q (ReplayFast.packedGroup 6 0x44742e885d90bbe0d0c25e84bf029a0dd21a1d11d0ba2138429b8ea10e6221e47fe861885c300041de4263800200ac04783a1002e00ac1318fb50871098e1d0801704c61ca439a9029040636f427887310e2a1cb4023802b05c20e54092c1250c020d42170c01705c20ef431b834306a10b86079870f1b6e4822156c77d0871098e1d0826300561874156808305c20de42708537097a0d14177c0e1249d0b861d0826300561874156808305c236fc1b642e18742098c015861d0c020ab2131c3a10056005c156846f04c60f0a169c0830b2d0ab602b850707850976063875b0785093e16a84868477031c16a83c283e70b54241415b838e06d41cd40cb8196416c00c815a83e306f41ab41e58c7e0d547798626822b024408a873083a703bc15641cf885623340fc41cb89fa2dd20c8c45f0aca13bc08a87ac82b3117c1ad856509de3dda08ac3150c7e21e472f87151b8e0d4c6e885d1092501c6043807081bb15947f540d18016374200bc455002d025e02b80dd02b2079435f4017812e087c04b80d1002e05fc25a811482ff015c0e7826282b305c429f804100ae03747c288751ce20a44096413189c2093a08ac8991d420ffa00bc13102b2021427183f9007a025c02b80d101460e5c71f8bb71b420ae4298853d0bb23cec08a84a7097249a407981b10aca005a0acc097094a13c4098805708ca011c08380d108be0d0497788610835005e101801682633e2404b412584d61eac385855905ed03465ee8096813718041ad409788aa025c068809b0ad5034609280d10136025c3be837b03e20dc2092c097013615ac04b812503821cac04b8125038213c42bc80d1013610fc1b84125824a1df404b41258136038412e843281a3025c04d856b01a23c3404d8097024a0f5c3be837a824b0e0c2b888ba81a3025c04d856b012e03440e0872b024a034404b81c100a613c42bc809b06de00b4177412581a2025c0e0872b024902be05780f8824b025c045809b014603ac070841d129903467868097013614e204bc455024a025c0688131007a0642098c05309e204c404bc0890146026c04b8159007a138c1ea817f05723e4c1fc860b060a16d40d4cfa32592438a0acc09b020e056406c855682b3025c232809b020e014c2788579014603b4068857f07f606f40138155035205641ad82c100ca1c7c39a8a3f1e0906a607c820108ee22ac743888e82b312941a09244812f025c01b80d102b20646817805309e206a40c8847f14760e3a0d4c4b914760fba0c8c08522b9056602984f1012e04c629280d0812f034427881310112138c1fc8bb70a623e4c305902f0a7a04540de8da10ba215e404d80a302b216641c2838107620eec07089a5124608ec28e81a108c203e423b809682b3028c20e854b03a504c604d8107014603ac25283410af200dc2c6835b032221042a7822f05c1034622a80d1024b113c5bd8f3b08c50346092815901a204c4051856d0352367c272836903ed0566051809b01a203b40ac841b082e138c5c185a282b314dc0d4920b094a1392092c1250263106c25384171e7504961cb84a504b9034604d8f0d08361484219409b81a204c401f81b3024a0eb42b2809b036a13c429a412583660344227809b068a03847868375004a023c09287288263026c06881b303e60dd401280470116028c073834501c205641d68579089e13c409880f903961b2404987c902da13a4398872d04060c3c10091e910f21ef412880410a7e03ec1f8842508460e1c238812d029e019415d92e10c2d04c606881b3068a0384227813083e703440d9834501c2113c16941598112113c270815881a3026c0f9858b03821f2410180910e521cd40688dbc8b17162c0d985710f91162e0d98203040e1f2c1c145718346069c45e838289d306cc0738089068a038427d8499116a165418584c904e110fe51f813a815f07042bf808b0d92460c3e487310e5e080c3de8de500b20fc42118241015d07ce04d843f03e504c6375864b092a04c42ca443f838215e451f87c885df28fc7d641f3813606cc1a280e103e609741bc8ea10e521cd496c8f6483e706cc1a280e11e1a129c169409b8366026c0f9846283f703cc3ec87db0d3e1cdc3878761014e0bbc79a41f383660d14070844f1e7506ce26d864d222d026e27d81f30afe167c2b8808509c60fe421f80f909d238fc271803d010a07ec04d90790f260d9c1d185410366382c5db443f8afe227c1a280e1014610fc2d9858b073516ce2d988b909723cea2c5c0530b1516ce3aa837e8ae3167c2b881f28b3f167c2d985b58d2e06422d9c3450b63038479d459f868202241a280e10b3e3e4c1fc860b1f464b240f3459f868a038426483410b2b16540c84599806e249a0f9c34501c2028c2cc859f0b4606a420d8383087e081c07c90290e6e13a48d541a99da615b422f80531b3e13c40f981a88b47139420d838306f222e420344e589f613842b685371ee23a742d1808509ca2e841fc860b0cfe490433545a38ada367c27085371ee207dc36882528b3f3c3444f841a8b330d14070825d0836129c79d425d8af2022427d84e104b9143626d8f0d01ca143221fc4e3087e03b45c1435783560e6a0b9c06502e60d5a2cbce8500ad16562a7853a8b2713c47e045918f320d3a2c5c4f10a21130626092208b130dfc1e88391105e) (q (ReplayFast.packedGroup 6 0x106a002cc7b000e03842198007094e000400283790a8e00c40284005800e3ac40028360808f03ac2cb80e880770554088400b8aee1ad426c40078742001c0054033893e3812003c033009e001c01d857f205e02bc20a8375004e011c053803f0362159427981fa800f029c00380af00d60dfc023902f014e3ac4282850280d702bc027803b068a038405384f30062034c2b384b900a30ba40449104809f02bc81780a70792001c1cd403b814e013c01d84f3015200cc01d805101f207bc053804f0c7e028c00b833f063a13cc036806b10d2062c3cc85d106aa01bc07680770a4501be452824311c901b6053804f03c600fc1ba856504e90146037804f814e028c280803b009e03ec0eb8579033e01b41f8878b05e9013e05380a30a0213cc1bd806b0249001e2b284f30a2204bc003876125c900ee019803b01f204240968099104a20ac76f87ef0e6a029c3648079109211ac23383c903920e2c213842508ea11cc028804f10d904b608480330076028c1e2802f025a03b48928da10a52174404f412d821209e401d91c6821300ec07c806f1d620dba04ccb6d014d01be0538ec116d900ee084803b03c6029a01dc109007600cc053844b063a13cc00b80a306ea03b41ff806b037a04d41bf403b8066029c084831d002e028c096803b00de02640de813507260c0419f88c8826b07747bf409986be02641cd406f814603b409680a7026a01bc1c941358212029c31f830100620a6201dc0a7021218fc1b2803b06020a62096c1090aca150c0534109878a0424092c033076d042605384f30ace0dec057c06f014f005c092835102120e540008487015e029a054c3130af241dc807820307e2146c0544125802e00047588486821f0bf483c410989e2005c019848300a61442057d02f0015029e05380170a5a163421c40a7802e104c1a8809b81f2025e3648f7902690226328832280df01b4192800b110e1e2c4da84e31b4217446e386190d9203e42968a6906dd01b639b8dc080d7081c52082b68017000400580530066118c0358105002e121c2798341094a15fc0518a3b08be15e40378089064a029c39b84ed06b6180417180eb00d901be000800b00d6005c24384f30066118c0298a3b08be08a411780370682129405180970b4a01bc74640978002014c00b84870bc614141ad406d8cf238a40d085690af9002e000803308c601ac0de8017090e13cc247848508ca011c01381551476117c0058529201a0d6c04b806d00ca0af4161809b0406082c10480890f5e043c3fd87490e82058443c87350f9a1c2c25d80a704fa3fc204dc4f32052145c39b8581206901b6279800108c61c8438f806d0e6a0bc478282030111025e01380470212025c0328721206a1c342c3827f22d5025e140827b0e161c5c4128dcd025d002e0008017090e00cc232806b08c6011c0aa8027037a025c10190290e6e01b4088800b0421025e0008017090e00cc232806b08c613cc0238a3b08be055401381bd011204447048740811315e4078800b03420fc419282f91b8101be95e80ea80d700041fd80010a7e005c243900d1d760d6a019c3a1002e0004044806f090e025c083844b0c7e01ac2a1835b0dba159402185e308be00cc255409780de000404d806f0002005c75d848680df005c271806f01ae413c094869d050e03e4364854509e615ec6d085d104261862037ceb102fe025c01e84e3010a028c15c8ebb06920dbc2a190110aca01bc1c9409f81f21b240e4838b0c3220a479b87791139025e00b84391d6237741a8408982fe12fc00b83c309e60004232803d09c612f4051850b06e23ac48088da10ba23b442b2806f06fd01ae023831d229900ce10e898a8003000400b806b046e00cc044808b014606248d68fa080d700cc044806b012e380460c4097811201ac04b8e011a11025e0128047013e02240359295012e346c34d8b411d42062489787310e521cb431d8d1302da397c39a825105820c5c0b98f04812f3804044c033002e01ac20983c3004a025c24188351e2e0ef40448565036a164a04bc01700d600cc1e18025012e3fd40444097802e00cc1e1806b082608941de81c109e204ec10185791e8e03ec0d086b9131638fa019c03300d6005c00084131e1a025c1de848307ae0e540ec80ae80674bac000801700d6022c051812500ae03ac20984831c9e00cc0ba8f0d0a7e006404083bd10ea04b41eb829103b20222092c01700d6380434d85151a3502261ca8e0119fd01ae00b84f1024a059c1318089000204948978d5b029a011c0358d62829b098c044814d002e0004619414d8112053400b826300563c340dc85091add06e67b487290e6a37040e3801704c61cac6b1418989b6445a044c12509b63e0c044416789b63e0a044c08900564a72044c18902ce00ac83587290e6a40a4101812504c6022c05184db011213d47d08283222e15e493480e5007216bc84884f70d6a17247d14189802e0ab40dc872b1b1d059e00b82ad0056059c2978167002e06e40c4872b1a89059e015816720d638243944167855a00ac1a181671a850d0e0158ff4855b0494131808b014613d4286414da5d604960a68001002e098c2418189072a0ab400b82630906221439487350e621c5401584f100a640a4101812485c3133c26490110d6a16ba0a6c01705c2098c78684e10a6e) (ReplayFast.packedGroup 6 0x101c1c481bb04020c344bd40d5800e0354097c53f008d049618780fa81ab070c00380470076031c13c840b046e049405e8201025e394439888790ea219f4298830d12f60e2c1e286c916da063c0f68f4f082618ec332819901a904be2058237040200ec06381c3008e09e408383fb08ee0e2c097897b0d0e25fa097c03b018e2072092c007081608dc092803b018e09e48e3412da10e00ea092c0070076031c0928279081608e401d80551c9d04960df81c30835010602081bf0376119455583fa80833c34020806f04ba0cd427f80b9045601bc852805b066a12f425f8f1b0529010613c840b06e211dc02083ff07160c344658195119d048e74790bb023f1cb411f8526822b15943a58ff8821b3fe4084c565242a1d0207dc2330175038e75f856522cd036e793843710090356264850e8003000423640d38002110a064c001041d02be0008214815300041cc40a780020cea051c00119c902660008332812f0004195408380020ca2040c001062101f60008afa80f30004175407780020b9a037c00105c901b600082dc80d7000416d405780aa484c11880a480a30b7c16790e1052d013e0e384d6808f40e47868037009e0144892887509521314264803b018e015c18385d100c2011c002806b00de0d9453b806c80df00ec0638061005a023c39888790e2a486421c87e30c2a26d430c82a30c421a2c524406b820e01ac1ad406d86de371c1a8406b87a6121a029c519037a0fea023c67d006e01540bb80b10fa2011c03e4051809e169c2a9404f807619f401b8875095213142638e9f131616ac2a68326808f17f486b404183b610c4455403b8002010416e8eb10002010416e844305d60ca4023800100820b747bc803b07a60b6a023cf3b06650106000803b00ae0cac16d844305d600dc786831123061cc438a804105c60ca48bd89b506660c3c7a884888083000401d82db00ae0cac786831123061cb479b87310e2a022c0239153067600ac020832922f6486493e833280830004040814f006e00ec16d844305d6253480685e3066614a425b403b800200ec30083288077000401d8f0d062100ee000804f01f2010416e802d00760704049873110f20c846ea404f8002010416e802d00760704049873110f20ba424a8651257a17447c640418002475c19482cb01f2034c020833b1ef200046fe83110d921614777839907e204348b940418002475c19482cb01f2034c01d838b0376025c188913f22ae0e6201dc00101060caa002c0050779007616a8394800f000417284bf06f200741e1803b000e0dc4277863f009e0dfc2b287e1242a03e4394902f08ca048c85b930900820dd2027c00105ca46fc11685791e8e119473780f8800f000425f82e5003a00ec1b883c306f20ffc0038465038e00ac31f9135215e3da407c8729242a15942c1804f06fe03bc40981cf11a9013e00084ef05ca18fc7b487310e5220dc90a855f0a66372a01dc3310475001e000803d09c60b9427e8087097a12fc01d901120563ac45db86bb08b214a4466800706e900ee00082e5017e0dd401e84e309fa021c25e84bf2666001c116857905c21362003c3ff003a001c1bf401d86f200ec02780510039010608f836c803b00041bf846505ca12f425f801d061e0cdc19c804107fe14fc0b2855c808349043758565097e3da4423873104061c544208fab131626d42bb81e906d900761bf856508ca00741ff8555108d0076000846502460dfc1b882e509fa12f425f853f0082014c1e880f900d603bc20c80b71be208cc7e8816500320072035c22302e242fa029c56507221a7c04a80531ed605e410180f105621062029c75f0eba1c54397823505ed01460008f6105c9013e00082e51ec24b7c000837906fe159401d846505ca3ebc1ba81c1066a03e436483f50b12064c2e883ff26223a0a01dc4bd097e3cea018cf930c1606a2003c3790aca12f425f8007078613bc90a87410ffe130c9578e130eba1b041628bd5040608fc1f88ff909d600bc210836c802f009c01d400783e20e0c0d28406800b001400380170002338c21980c91f41005e0008007018e4bac188400780020de40028c43259a301a002c005000e005c758841b062a0d1400b803100ae0eb402a8007006a18fc1c6879b06a60aec3fa8e7d080e14640a7887d1b2204542e8872d070e12b479b831e806300041888017a25e001e000863f068a187400b8311000e0cfc06a831511cd005e31f83450c3a005c06485131e3e0c1c32788d8802f18fc1b08315136a1c546f487310f3242241a9841b05763c7a003c0010622336c63090890e6221e46e385d1212100160008007180e0de400b8bf50c7e001200bc4f901863612003c64f06f1001600280e318750016002873110f243046e386770e2a397c13c831504ca374484d8353230209bc3528411059221643c1400586f236447008c168003001463d8000800b00140188017000e0ef4279863f063a014c73f914d0e6e1cf436e8887106e29ec2f390cf0d5211c415d87030f221812000c031000a0d140038001083644bc36540319e1a0e5c00280170002432c2438465089618dc1ad4005800a0e5c0188001020e13d488a8004806300c400284e10a6e00041a082ee8063001426e8f82800b005c0038001000a0ef46c780db195500160038001000a3274003800102ce)))) (q (q (ReplayFast.packedGroup 6 0x2ae27380df02b6101a00ac22304b6048404d9269242649bc19b9067002a4044263883e802b49a400a89b302a210d204dce3703ea23a41c784bf0136129475087310e5221e438a8db7043e04c423f841701be1304052d26501f1026e474838f01c21dbc08c828f015501c602d8045001e0064111926909fa053c0b8817d014a01c407088e9071e026c3b781190157105c07c84d5012a496a052c6f5030e262c71c409b82fe12fc47484a508fe0e3c750802501be03cc3968fb104a20d3403282bb0f3d006e00d800f13663d4477a843481230dec95583c4803f03ac00f80e680af132402b407b8466478a039c4df09f208b4466931302f602e2036c3a106e9015e375850e808f18fc02340518bc63b1a023c02511263a8201ac3f501c500b615383b680430f141af837d0825007e063803a802331ec0088eb10105004663d8011072e0202008c4e318f638fc053809b18f600440378bb70a52138c71f80a7003e01ac014852d004204240544021807a3adc2968097237602a200fc63f002231ec1be806e802343f401d4005874201b2001c01101f202ac01d804700aa021c00180bd025a07bc0ee85311d62476c7458f1f05ae172c0b5810300e5000e01080ab007601540238003045a15e408d8005018e13f402a8e7d0b5e2f3479740058aa24102001c0210006001478680aa8007000c01080ab0076031c00f848702b2041a00fc0ab003e0a2c2bf80030042011c11b853f03f2051c04687310e521cb439788791e6e379401684cb072a13441c992151b8e43042b085630b06174c2ea871d0fa610f44d7402d8156011c29f80210a52159470980fb242a104a00fc0030156011c294803b018e0dec1b78565005a14fc1e281231109000e0558237003e3c340108005008e14fc02980030a5200d42098395005602cc1f2811f029500d6055803b018e007c00180211e1a0014023853f0a5200d41bd83c509de15941f2802b022a08fc85d4035815600840018047046e14fc7868005003e014c8c18ed9006a03741cd4035804202ac01d80551f3a034200fc0ab0076007c1169268803f0084055803b002203e400f85e31102131c01a91ef00aa031c116811b07820cf47978051055e390414d84290339007e055851f015600ec115801101f20ff40238035098e128c0d0819d003e0b8c72040038156000c01d8341018e00848f7804700aa178c44084c5098e046c1e091c320820b7c2a88e7c8007117c055803b018e041c0108487006a011c2948f0d0a7e001427383fb0aca03cc277921509861d043ff875d1c26449c11f8003070e0642010c0ab008e00ec02a867d012201ec1a080a50042440c0804021815600ec023853f0a6200840a1822d02050086055803b006e19f4048804700f60d04052808700aa0084139805681ab088414940a5815608dc01d8f0d008e19f403d8091068214fc01b8055018e04d406a81f9023a06bc07f8419066e029206ac135015608dc01d8091024a011c33e807b06b63c3429f841b00a60d0429880c700aa035420c9103061e0cdc1839021136a256473e89211bd20aec11e859081ab007c01d8037010e3e6406a8102826b02ac0238237007614fc048867d00f63c3420d8053006e0d043e885310a7a3c640438055004204d422f81f90aca04ec05884888277099c01d80c708320c3c1838157130a26042598f74826b02ac11b803b00aa011c048867d00f6031c1a081af01aa106419b90211cfa41942d240d5845a00ea03dc037010e015405e8eb11f66421c78f838900f6035408e8072824b00ec33e80c7083a0e2408340fb87ca08fc7fc409181f602ac11b803b008e14fc78685190a52101c048872f1bca3d8449f839a81f702ac01d8055046e3c3433e80470a7e1464059872d1e6e03ec909802b0a5204941c18ff9029e39f478684a7048e1692092c0ab046e3c3401b80470a7e1464059872d1e6e1cbc6f280fb005614a4092863b026a3fe4831823f07c904d601d8055242619f425c843a824b02ac11b8f0d008e14fc28c8871016503ee0558f610075034601580470a52024c398872d0e2a3cdc7fc811101a20e5206ac3c725f102ae00880f9000e1b5c2708f3c802302ac008836d000e138420180ab0a6e001a055c0470a6e04bc205803b002202ac02a80c704a902ce04991830056101a055c03b018e102c11b835f06de0d840de8477015602f4100835b1ed21cc472f803701660c344bf40b389fa015406380b300fe096407d8ef6816713f415d83e9069e049425040ab8076031c1b7847706c20d7c0de834d0692102c11b80ab040222ac451803b01660d8c33c40ab8076102c11b89130259010604380aa802300446d78041072e0042020c0d500de09e4205813500821a0c1ce83e30e12192c12e40418082004406a83ff07161194017840b046e04ec0fb84d30e621ef40dd84270d8215cc09a806f010e12f425f825d09fe1d0a020c13501aa01bc020833504b9010600880d508e208dc205813b03ee010409a83ff071601bc0a68a3104ba0914120864b128227041b5813d221d04ee06a83ff071606ec0088279027625ec0a6c27908160c2a09dc40b0d061d442ce413581aa0ffc1c581bb002209e4205823706e203bc23b804103ee229c0ca88aa81ab3c34008c279081608dc003803b008e031c06a8417000a129c29f87510022) (ReplayFast.packedGroup 6 0x1b43618563101101b68358729038248542b0870b04da09f440b86c51cd9018e90a85630ac2160c30c85d51ef9017600383a1012d0026004805d05860f3c142405d924a11ea024c3d902a6372200bc0530022001401c80251d4218fc7378e770e621ca439686c50d8621e472f8de104a23cdc30a807100c639948bc82c10ba60d4c18d8001002e0a14004805d00de012440b405d9d421cc472f863f0e5a094401288790c2a174c6f08e770d861b143948e6f00ba01262b09214802f00941e78049038201b43d4806f0f46205c33d852b01ea005a000c3a1000101261e7847d0f8a1f043d3867b0092001c03e4049875e0124761406380a618fc008800500723a8439888790c2a1c5403185c11ba1018e029863f0022001401c8ea10e6221e430a80251cee1b14207806280e30c6415f835280c7014c31f8011000a00e47508731106e397c0128e7710d60c54031406f88f21c44036c15322ed018e27781e480bb0094732917905821c7403283530f820f6418d847c80230044029c053000a31ec04c405380a6028c0b3809880a7022c1a2800701ca3e8404c4039800e01b41d08002806b0b341b940198afe001c0d1828b0b9a014a00ac03b00dd001e1d08007046e005400c8005006a05fc074806f004a023c3988e5f0e2a00e405481b50e5236dc260805d014a026202ec06b0c3a18fc280909b067e09948c088e507ee11f46d584408073001c00c8005006a01ac0bf806f002a03a45ee8099067e011c28088e4806b05fc003806f009a005400c8005006a02a478b80a7038e08742bc802501261cc438a86010226020a01ac17f000e01bc00c8005002a06d410f80a701e601347d880338c02020a00cc0070022026427d801901ae0214271812b050e04a44d680830152150407c80a7074623aa00dc07901a63cea00cc007002202649328007002202645ee80a90dd613ec00a80f9036e488436483f5006a18ec383847103a2294c3d24015800e006400d80050072005200dc01b01c20064003803901a601ac01986e904a500e6865801880370064865800702fe01bc750872d04a2009400c85371b4a05fc003806f009a0194160900d0105006600383a10101005600380790022061404c400b826602ba003c015001603841a283b9000e006405f8306802b002c1d883bb000e38dc070834505da0ee400a8019067a033423784bf03c20d3200cc015044613f46ae80c480170064003822324d2005471b84fd046e153c08b800b0aa240ec05f801b00720174726885310aa215c3eb88110e3611044eb8933087a018c4dd83b3012a097c4e989c5061a102c2158070812b12741ae863080e311f422489d080bb13f41119269000e006408b800b0aa2006c81d80bf060e272201cd03b017e08dc1e680390882203c71987d500ba24dc03883dd07b2122c1768a1280bb0f7c86e86710d320f841ed89350cde24b44978931073e24e201cc93307c2276a00dc22324d213f400c800b0aa240ec05f854f022e001c00a823700360f341d283a9015e1d9c3b58e330faa20542208039092e122c7e68071060643745184039807229ac1f0895280730f641ed89568037088c93484fd0032002c2a8903b017e045c003823700363934425885510ae1d9438c88110e36110402e8039026602bc064844708b6114c226818314de1024531405da07602fc11b849d092e095c7e683031462251c4c1810b0266057200dc01b044649a427e80190016154481d80bf022e001c00a823700ba294404a8a6b092e0c0c523409592ae04cc22680af0ece1da43a787d50f8e05740389093020a102c3a88a5b081a487c532405d844649a427e80190016154481d80bf0a9e045c0038015046e110440787d500e2122c02e4071876a0efc3188f2f060e29144a489e900c610f202ec237088220343b2801b022e005402e80af088e113419e8a4c80bb00640058551046e110440a871b044649a427e903b017e045c0038133012a255200dc22324d213f400c800b0aa240ec05f854f022e001c71b8237061e49bc02e848b00360ea409980711c9a255c4aa8441102a1c6c04ac81f08160c344a4407190aa215c408871b088200e64a9909308160c344a3401b88ae006c3b3876b0ed238cc3c288150f8e11040388039234e0a8c4ab8a6b14e20d1c0ea40719c660ecc85c82ed079a393452d8a6b06ee01c42408a73069617ec53a40718d1e0aa201cca1910f624f200dc457015d002e12d822324d213f4043855d0036079c2bb800b1b95006e0be825b044649a427e84c71316461c37490670c6226cc15582b50c0900662ad8015044616b437784fd0b5615d42bb811724d205a40be86310c223cbc4d98604800f088c93484fd010e001c0668eaf20b611a481990090032003c0fa903b0916098416c8dcb230e0a740b1801b1bee0b4432a9299019607fa00dc0cd2012088c23480150679001e80685370086005404385e3000e0e143348039027217fa003c223002a01444c586e909fa131c8c384c90bc63ac480680a10aa2045c2a78e37000e15249348435053e492419685e70be21bec1e5927f01f2013400d87cf1dda221c7508487020e2db420d401b897602542778438802b026c2b780710de2088c934801504b6006a038c22324d200546e5898b0aee15d4068801b80e2006a068c647099902ce70581c50db5)) (q (ReplayFast.packedGroup 6 0x1cbc047400f874200ec00c8063002a017407981a509c222143968f3704a21ca41d0801900c6000c0aa8027009a019446f84030095001600f84e10742000c030823700ce03840028017003a01cc03b800f0951007607083a100ce2c9200bc4e1008218bc07083a100ce001400a856d003e08dc75a859b0b52010c1d08019028a001427080950082182c2a686d903d2026c0fb401589c201041d08017002a18bc04b401780920e840018061046e0044039881b014214dc00b401b811a021a00cc01b003240bc01d4019a05e036400380190006006c1ad801d04ee121a00ec0070032000c030807300f2006c1ad82c1003a230402a83e91009006e01680d9000e00640018061011601cc0118349069a14fc71f8ff3098a131c26485d100ea006c1a84023800e00640018025005a422439880231fe500b606c804b2112001c00c80030e52019c0708061011601cc6d7853f1c7e3fcc03684c5098e1324016805d00920162016c06701c2159490a806f00371bac03c81770282201200cd02f08c604bc01c80d906ca00b40b740118022006a00ac0110029000600c800080430044010402d802200b202bc0570001010602080008123004404840a7a64a0002052c01103a5028e008821a8143046c000409d802211740004005800a2be204dc011041902661258000812f0d6400040958dfa0002046c65f000102267988000810f004477b40859ec20002041c13f00010206717800080fb40cc000407b800a1aba03cc0b7000101de6f8800080e70044077407181760002037c011087101b6008843280d7004420f406780221072031c0110789017e00883b680bb00441bd405b80220c1202ac01105d9014e02a8000809700441b74049845a0002021c0b1000100ee0088106806b02f4000401f89fa000200ec3070023001c0008167002200ec0f9401182ce004400f804b00760e52008c03b02ce010c2708e3f0002031c01c801d009a069c012808d0e5a3cdc128872900220124079806511be18dc01a40438002031c01c8167003a01340d38025009602343968f3704a21ca4228834501c2010c02982030c0200d402c8011009203cc146405981fa38fc0d6812680a700040b3801d018e00e40d38025011a1ca46db87310e2a0f94008818d01f2194424a80fd02ce012c228834501c21114093404b8002059c3ad4031915e00c4447403b8c920d140d980e100760bec00081b300a5007600092cd0ca2012c003801c806b016c000401d800200ec060834501c213f4819807b042e0f2c00e80f905fe12348ce401d8002030427e821700760d14070807b20660f2c00e849b006900760008059003a016e16a8350803b000400e81f3018e00e413583f505ee1e3479b878905aa40bc209401d8002007c00e405980020304029c03b068a038432d404b868a03841a0800700960524000800700960cd4231801f08be0d041a280e1083606ac32d809d0dd64b7c101870701f207f41b384008097093c00040498002031c01c81f302aa004200fc001003e1944003803b068a038427e822d0af241041ac86e901123bf42a68d9d2079010e00083ad0eb60ef201ac00101821a7417e84c51c3600d201dc00105aa1964228401f80020fcc00f4033915a0acc4504031848a22aa00fc01f0002001432a81f509f2033c0188007045a233496d881306b207ac05c8197085e003c99b829c8063000402d82270169007e00080c300e5006e0e58000802f00f42d091fb085a45fa00ac001045a13f400384191c2202ea008c00107921d6c20940098002366c01c4005810e00061d080090076000400a801b000a001c04b906d0e62005c04186450e2a26d4187801100f2034c48f860b2485005e01d8011000201e40699244802300ec000857f01f21b2400b864b003e004404284e305fa13ec1388031015207341fa8a3c8063138c04283f900f2034c0184011800e005c01d8001003e005400280250022068c04987310e2a03e43948db7098202a436488790c321744021857f00f2034c10084af1d060c3c19782f305ea099c1f8806700b208a402f401f8076000407c801700221b242bf80830036001472880070e62007c100871503be0c2c264860d0166237200dc03b0036000200bc0f900760054035800700ba03b423b801701060b0418282c6802f001c008857f0bc63ac47f98200802303e40038097038600ec00b801106161262008c03b0002004483c92c11ee5005e008810f002200ec00080f9000e025c0e186c90afe01e40698015000a007c8368873116a1cc439487151b6e13ec26082710152131c2648fe101fe14ea008c0f9000e025c0e1803b01da228c7b983088013020403c80d325dd000600080090022005c0038033096201aa019c3a10065002613c80170072004400280250afe017411b906b03821cc443c80490012102c89a8dd50c7617440c4806b003e3fcc95e80a7227a22da024c3a100ed002601c8011000a005c02e81c1046e014c00483a100d603e400f84950ca2233c95988aa80130014012805d20d61cc443c80490e5a09446f0800907560e9c15e8269009611ec03282850f8a05548cb4009800a009402e906b0e621c54004844920bd012636285d50c310026012906b0e5e1dc439682510e62378443c8729038201240048065058611ec3e287c10f860ebc0318249026e) (q (ReplayFast.packedGroup 5 0x12a00bc00f002d004600882370742000c017801f001e002400883a10006001423b8019046e11c403e8027004a07e4018804b00520f9c45088a7249622ca008c007074211c4002800f100a00241d6801508c63da4398883710f21ca4241863f21821b0490a84ef0e06159436e803f0c4e00441878039004100d600784628053020c1f6804a801300241d0853709c201a441c800716f6094a004d0cb0052002411b802f801e00e2014c00f20f614dc2708019046e01047b8907d0dae07dc013c08500210026024800f0012000c02780150056023c0078009009e000c00a802b006e13840028731095618dc2e8921906c9008602180a0801f003c63d80051d6202742278b7b06ca008401a82771e76120a010cc7b001e3ac404e84e3007a3dcc6fc809b0346016c1d681dd007e15941b28951002a03cc017826b000a4864152875f0e26396402282030101003e00784e3012a0e5c4028f27176e382c06d819a801f31ec2718003000a003c0aa80230c7e0144010400f9d6231ec0018055001e00a4271803d004e1c843bb89510511009e001804d00c9003e001800506a2003c31f8315004e0d4c3cd879d0f1609442028dd080ab000c00282c10006003c013835109c600f4002839709562edc1b085d10a5206f46e38825105237a479b82a11ba1014e01c804f8006118a00dc007003e223c00d88aa809701840c0403980c201ca006c00d007101261698038806f00dc01c4035806a00e2021c0530071008600c8020807715fc027402d846e1462012c0190155008e00c8412803b0064203401780320fea00ac0190791003e00c835e801b014c03f400587420014003805e800b00341d080050006018411b801500e601f4042800300da00ec836872f1bca1dc43968f370e5208dc0308073009a006403181bd02aa009c03580a500ba07e4048818107d60f9478580ad001d00561d080670b61003e2b28249049a08142c7826f04d60862006c3a1000a00640018061046e003400783a1000a01bc036801900c6000c0aa802700a2012c00a8529002e043402e40178742000c0308237002e01cc008401787420014036801900c6000c0aa8da103ba1744051400d87420014037801900c601b40de800302aa009c03380e1002e00f42718eb11b422edc808804b0ba2177c2ec8529013e09ac02684ef2096017406a80f10019005e1d0806f000a01b40018061046e00ec039906d0e520044711805c801f138c007401587420064002800300c208dc5db800f80e600440fc4005801e14dc00284e100822e842e4801f0c1e01ec7b8400f8742005402e801900c6000c0aa80270076003c2948ff90e8e) (ReplayFast.packedGroup 4 0x3a10012006400380050016000c006800f0836014c0008020801b002c001800502aa005a005c005000e00d2002c0090022001c00f80050032006c0218003075a005401d802b01261cc4394872d1cbe36dc79b8099010201c418783550c76004c005800d007e03cc0888529006e12a431f8057090500360088009000e006c00183ad003200ec00a802b01261cc472f80430e5236dc04c8005003e01c4187800d06a9004e0088009000e006c00183ad003200ec00a802b0116024c3988e5f00861ca46db8099000a007c038830f06aa07e4006c0850c7e120a005c0110012053c003801b0006010c1d68015003200ec01580930e5236dc04c87311cbe001400f8071061e0d3c15d800b007e029c009800c8017004400480070036000c02183ad002a006401d802b01261ca46db80990e62397c002801f00e20c3c1a783dd0aca064c74c80f708a6002c0af876680370024008808b000e007c00c803900fa00741d6801516f6113c01d8f69004e1ca40fc8db71156006c04c808d029e02241e583e9006500760048011000e022c01c801f000a00640168025029e055400e802703f222bc45580331146011c046836301b6008a012c009003200b4003808b0072008601381f900370044455807d000e006400d888f0922)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35445 : (runProg 6 (evenMask 217) (s35445,get4 s35445 0) p35445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  intro h8 h21 h22 h35 h38 h47 h52 h54 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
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
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z723,(R Z5349 u124 124),Z723,Z723⟩,⟨(R Z1494 u85 85),Z6736,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R Z192 u100 100),(R Z4042 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z898,Z5955,Z898,Z898⟩,⟨(R Z1631 u64 64),Z6930,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4852 u8 8) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z6116,Z1138,Z1138⟩,⟨Z2011,Z7188,Z2011,Z2011⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z612,(R (R Z5092 u22 22) u100 100),Z612,Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6325,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2330,Z7544,Z2330,Z2330⟩,Z3508⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3787,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z758,Z5417,Z758,Z758⟩,⟨(R Z1521 u22 22),Z6768,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2815⟩,⟨⟨Z298,(R Z4752 u8 8),Z298,Z298⟩,⟨Z936,Z5998,Z936,Z936⟩,⟨Z1653,Z6984,Z1653,Z1653⟩,(R u57 Z3106 57)⟩,⟨⟨Z498,(R Z4906 u22 22),Z498,Z498⟩,⟨(R u21 Z1162 21),Z6171,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2093 121),Z7246,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3352⟩,⟨⟨Z670,Z5125,Z670,Z670⟩,⟨Z1356,Z6393,Z1356,Z1356⟩,Z2380,Z3551⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3837,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z787,(R Z5460 u22 22),Z787,Z787⟩,⟨Z1547,Z6821,Z1547,Z1547⟩,Z2869⟩,⟨⟨Z382,(R (R Z4784 u8 8) u22 22),Z382,Z382⟩,⟨Z1001,Z6040,Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z7056,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3158⟩,⟨⟨(R u91 Z548 91),(R Z4953 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1198 u85 85),Z6227,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2159 108),Z7335,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3412⟩,⟨⟨Z686,(R Z5209 u22 22),Z686,Z686⟩,⟨(R u91 Z1388 91),Z6502,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2497 57),Z3614⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R Z827 u112 112),Z5648,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u91 Z1585 91),Z6895,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2936 121)⟩,⟨⟨Z398,(R Z4813 u8 8),Z398,Z398⟩,⟨(R u116 Z1030 116),Z6071,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7110,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z591 u44 44),(R Z5063 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1235,Z6286,Z1235,Z1235⟩,⟨(R u37 Z2281 37),Z7428,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3449⟩,⟨⟨Z707,(R Z5315 u22 22),Z707,Z707⟩,⟨(R u27 Z1404 27),Z6667,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2582 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z729,(R Z5356 u112 112),Z729,Z729⟩,⟨(R Z1499 u85 85),Z6746,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4354 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z906 u22 22),Z5962,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1641 128),Z6938,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2982 121)⟩,⟨⟨Z469,(R (R (R Z4861 u8 8) u100 100) u112 112),Z469,Z469⟩,⟨(R (R Z1145 u85 85) u118 118),Z6128,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7200,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z634,(R (R Z5099 u22 22) u124 124),Z634,Z634⟩,⟨Z1321,Z6342,Z1321,Z1321⟩,⟨Z2339,Z7641,Z2339,Z2339⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u111 Z763 111),(R Z5427 u22 22),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1531,Z6779,Z1531,Z1531⟩,Z2837⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4756 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z954 27),Z6008,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z7014,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,(R u57 Z3118 57)⟩,⟨⟨Z507,(R Z4914 u112 112),Z507,Z507⟩,⟨Z1168,Z6178,Z1168,Z1168⟩,⟨Z2117,Z7293,Z2117,Z2117⟩,Z3372⟩,⟨⟨Z674,(R Z5141 u112 112),Z674,Z674⟩,⟨(R u27 Z1365 27),Z6462,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R u111 Z2429 111) u112 112),Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z799 u8 8),(R (R Z5507 u22 22) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),Z6833,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2892 116)⟩,⟨⟨Z386,(R (R Z4799 u8 8) u22 22),Z386,Z386⟩,⟨(R Z1013 u52 52),Z6044,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1892 101),Z7068,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u54 Z3178 54)⟩,⟨⟨(R u91 Z557 91),(R (R Z4963 u22 22) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1208,Z6240,Z1208,Z1208⟩,⟨Z2170,Z7347,Z2170,Z2170⟩,Z3418⟩,⟨⟨Z690,(R (R Z5219 u22 22) u124 124),Z690,Z690⟩,⟨(R u91 Z1392 91),Z6511,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2519 121),Z3619⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u1 Z833 1),(R Z5734 u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1592 91),Z6903,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2943 121)⟩,⟨⟨Z402,(R (R Z4823 u8 8) u124 124),Z402,Z402⟩,⟨(R u116 Z1034 116),Z6079,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z7122,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u108 Z598 108),Z5075,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1243,Z6296,Z1243,Z1243⟩,⟨(R u37 Z2296 37),Z7442,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3465⟩,⟨⟨Z711,(R (R Z5324 u22 22) u124 124),Z711,Z711⟩,⟨(R u91 Z1425 91),Z6715,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u35 Z2606 35),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u47 47),(R Z5366 u112 112),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1504,Z6752,Z1504,Z1504⟩,(R u54 Z2764 54)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4734 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z924,Z5970,Z924,Z924⟩,⟨(R u128 Z1645 128),Z6948,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z481,(R Z4879 u8 8),Z481,Z481⟩,⟨(R u21 Z1150 21),Z6140,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2061 u112 112),Z7209,(R Z2061 u112 112),(R Z2061 u112 112)⟩,Z3323⟩,⟨⟨(R Z642 u5 5),(R Z5105 u100 100),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1331,Z6354,Z1331,Z1331⟩,⟨(R Z2354 u38 38),Z7706,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u111 Z768 111),(R (R Z5436 u22 22) u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1537,Z6787,Z1537,Z1537⟩,Z2853⟩,⟨⟨Z334,(R Z4764 u8 8),Z334,Z334⟩,⟨(R u91 Z977 91),Z6029,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 Z1764 98) u100 100),Z7039,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R u121 Z3137 121)⟩,⟨⟨Z511,Z4926,Z511,Z511⟩,⟨Z1182,Z6188,Z1182,Z1182⟩,⟨(R u108 (R u98 Z2145 98) 108),Z7301,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,Z3378⟩,⟨⟨Z678,(R Z5174 u112 112),Z678,Z678⟩,⟨(R u91 Z1378 91),Z6470,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R u111 Z2433 111) u112 112),Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z809,(R (R Z5569 u112 112) u124 124),Z809,Z809⟩,⟨(R u27 Z1564 27),Z6872,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z390,(R (R (R Z4803 u8 8) u22 22) u100 100),Z390,Z390⟩,⟨(R u116 Z1019 116),Z6048,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1897 101),Z7076,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3194⟩,⟨⟨Z567,Z4989,Z567,Z567⟩,⟨(R Z1223 u22 22),Z6252,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u108 Z2253 108),Z7386,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3436⟩,⟨⟨Z699,(R Z5251 u112 112),Z699,Z699⟩,⟨(R u27 Z1396 27),Z6606,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,Z3645⟩⟩,⟨⟨⟨Z173,(R Z3974 u8 8),Z173,Z173⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z5771 u100 100) u112 112) u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1606,Z6911,Z1606,Z1606⟩,(R u57 Z2948 57)⟩,⟨⟨Z406,(R (R Z4831 u8 8) u112 112),Z406,Z406⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6095,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z7161,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u111 Z3251 111)⟩,⟨⟨(R u108 Z604 108),Z5084,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1252,Z6304,Z1252,Z1252⟩,⟨(R u101 Z2310 101),Z7501,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3472⟩,⟨⟨Z715,Z5328,Z715,Z715⟩,⟨Z1447,Z6720,Z1447,Z1447⟩,(R u116 Z2624 116),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R (R Z5400 u112 112) u124 124),Z752,Z752⟩,⟨Z1512,Z6762,Z1512,Z1512⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z294,(R Z4739 u8 8),Z294,Z294⟩,⟨Z932,Z5982,Z932,Z932⟩,⟨Z1649,Z6971,Z1649,Z1649⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z485,(R Z4894 u8 8),Z485,Z485⟩,⟨Z1155,Z6162,Z1155,Z1155⟩,⟨(R u57 Z2070 57),Z7232,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3337⟩,⟨⟨Z665,Z5115,Z665,Z665⟩,⟨Z1350,Z6370,Z1350,Z1350⟩,(R Z2376 u112 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z778,(R Z5443 u22 22),Z778,Z778⟩,⟨Z1542,Z6798,Z1542,Z1542⟩,Z2858⟩,⟨⟨Z350,(R Z4771 u8 8),Z350,Z350⟩,⟨Z985,Z6034,Z985,Z985⟩,⟨(R u35 (R Z1788 u33 33) 35),Z7047,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z531 27),Z4935,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1194,Z6204,Z1194,Z1194⟩,⟨(R u108 Z2155 108),Z7312,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3385⟩,⟨⟨Z682,Z5196,Z682,Z682⟩,⟨(R u91 Z1383 91),Z6486,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z820,(R Z5601 u112 112),Z820,Z820⟩,⟨(R u27 Z1571 27),Z6887,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2929 57)⟩,⟨⟨Z394,(R (R Z4809 u8 8) u22 22),Z394,Z394⟩,⟨Z1026,Z6056,Z1026,Z1026⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7087,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z3203⟩,⟨⟨Z582,(R Z5058 u22 22),Z582,Z582⟩,⟨Z1228,Z6264,Z1228,Z1228⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7405,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3443⟩,⟨⟨Z703,(R Z5294 u112 112),Z703,Z703⟩,⟨(R u27 Z1400 27),Z6623,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 (R u98 Z2570 98) 116),Z3661⟩⟩,⟨⟨⟨Z188,(R Z4002 u8 8),Z188,Z188⟩,⟨Z883,Z5907,Z883,Z883⟩,⟨Z1623,Z6920,Z1623,Z1623⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4839 u8 8) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6110,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1988 101),Z7177,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z608,(R Z5088 u22 22),Z608,Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6317,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7514,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3491⟩,⟨⟨Z719,Z5338,Z719,Z719⟩,⟨(R u21 Z1467 21),Z6731,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u116 Z2677 116),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z724,Z5350,Z724,Z724⟩,⟨(R Z1495 u85 85),Z6737,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨(R Z193 u100 100),(R Z4046 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z899,Z5956,Z899,Z899⟩,⟨Z1635,Z6932,Z1635,Z1635⟩,(R u121 Z2979 121)⟩,⟨⟨Z455,(R Z4855 u8 8),Z455,Z455⟩,⟨(R Z1142 u85 85),Z6122,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2028,Z7190,Z2028,Z2028⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z618,(R (R Z5095 u22 22) u112 112),Z618,Z618⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6326,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2332,Z7555,Z2332,Z2332⟩,Z3509⟩⟩,⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨(R u111 Z759 111),(R Z5418 u22 22),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R Z1524 u22 22),Z6771,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R Z2827 u53 53)⟩,⟨⟨Z300,(R (R Z4753 u8 8) u22 22),Z300,Z300⟩,⟨(R u27 Z941 27),Z6000,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1755 98),Z6986,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u57 Z3111 57)⟩,⟨⟨Z500,Z4908,Z500,Z500⟩,⟨(R u21 Z1163 21),Z6172,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2100 121),Z7266,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3353⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨Z1358,Z6394,Z1358,Z1358⟩,(R Z2381 u112 112),Z3563⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3839,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z793,(R Z5462 u22 22),Z793,Z793⟩,⟨Z1548,Z6823,Z1548,Z1548⟩,(R u54 Z2875 54)⟩,⟨⟨Z383,(R Z4786 u8 8),Z383,Z383⟩,⟨Z1003,Z6041,Z1003,Z1003⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z7057,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,(R u54 Z3166 54)⟩,⟨⟨(R u91 Z550 91),(R Z4954 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1199,Z6234,Z1199,Z1199⟩,⟨(R u98 Z2160 98),Z7337,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3413⟩,⟨⟨Z687,(R Z5211 u22 22),Z687,Z687⟩,⟨(R u91 Z1389 91),Z6503,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨(R Z828 u112 112),(R Z5656 u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u91 Z1586 91),Z6899,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2937 121)⟩,⟨⟨Z399,(R Z4815 u8 8),Z399,Z399⟩,⟨(R u116 Z1031 116),Z6072,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7112,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z592,(R Z5066 u112 112),Z592,Z592⟩,⟨Z1238,Z6293,Z1238,Z1238⟩,⟨(R u37 Z2284 37),Z7432,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3456⟩,⟨⟨Z708,(R Z5316 u22 22),Z708,Z708⟩,⟨(R u91 Z1421 91),Z6668,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 (R u98 Z2583 98) 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z732,(R Z5360 u124 124),Z732,Z732⟩,⟨Z1500,Z6748,Z1500,Z1500⟩,(R u101 Z2738 101)⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R Z908 u22 22),Z5966,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u128 Z1642 128),Z6940,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z471,(R (R Z4864 u8 8) u100 100),Z471,Z471⟩,⟨(R (R Z1146 u85 85) u118 118),Z6137,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z2058 u100 100) u112 112),Z7203,(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,Z3317⟩,⟨⟨Z637,(R Z5100 u22 22),Z637,Z637⟩,⟨Z1324,Z6343,Z1324,Z1324⟩,⟨Z2345,Z7661,Z2345,Z2345⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,(R Z5431 u22 22),Z764,Z764⟩,⟨Z1534,Z6781,Z1534,Z1534⟩,Z2843⟩,⟨⟨(R Z326 u5 5),(R Z4757 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z967 91),Z6021,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z7025,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,(R u57 Z3124 57)⟩,⟨⟨Z508,Z4917,Z508,Z508⟩,⟨Z1173,Z6180,Z1173,Z1173⟩,⟨Z2124,Z7295,Z2124,Z2124⟩,Z3373⟩,⟨⟨Z675,Z5144,Z675,Z675⟩,⟨(R u27 Z1371 27),Z6463,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R u111 Z2430 111) u112 112),Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z801 u8 8),Z5538,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),Z6837,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u128 Z2894 128)⟩,⟨⟨Z387,(R (R Z4800 u8 8) u22 22),Z387,Z387⟩,⟨(R Z1014 u52 52),Z6045,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1893 101),Z7070,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u91 Z558 91),Z4975,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1210,Z6246,Z1210,Z1210⟩,⟨(R (R Z2193 u44 44) u47 47),Z7351,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3420⟩,⟨⟨Z691,Z5235,Z691,Z691⟩,⟨(R u91 Z1393 91),Z6512,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2523 121),Z3620⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3882,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z5735 u112 112) u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),Z6905,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2945 121)⟩,⟨⟨Z403,(R Z4826 u8 8),Z403,Z403⟩,⟨(R u116 Z1035 116),Z6080,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1961 37),Z7126,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u108 Z600 108),Z5076,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1249,Z6301,Z1249,Z1249⟩,⟨(R Z2299 u47 47),Z7462,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3467⟩,⟨⟨Z712,(R Z5325 u22 22),Z712,Z712⟩,⟨(R u91 Z1426 91),Z6716,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u35 Z2613 35),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u47 47),(R Z5370 u124 124),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1506,Z6753,Z1506,Z1506⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4735 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z927,Z5972,Z927,Z927⟩,⟨Z1646,Z6951,Z1646,Z1646⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z482,(R (R Z4884 u8 8) u112 112),Z482,Z482⟩,⟨(R u21 Z1151 21),Z6146,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2062 u100 100) u112 112),Z7213,(R (R Z2062 u100 100) u112 112),(R (R Z2062 u100 100) u112 112)⟩,Z3325⟩,⟨⟨(R Z643 u5 5),Z5107,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1344,Z6355,Z1344,Z1344⟩,⟨(R Z2355 u38 38),Z7710,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u111 Z770 111),(R (R Z5440 u22 22) u124 124),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1539,Z6791,Z1539,Z1539⟩,Z2855⟩,⟨⟨Z347,(R (R Z4765 u8 8) u124 124),Z347,Z347⟩,⟨(R u91 Z979 91),Z6030,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u35 Z1771 35),Z7041,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R Z4930 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z6190,Z1183,Z1183⟩,⟨(R u108 Z2147 108),Z7305,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3380⟩,⟨⟨Z679,(R Z5191 u124 124),Z679,Z679⟩,⟨(R u91 Z1379 91),Z6471,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u111 Z2434 111),Z3591⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3862,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z811,(R Z5591 u112 112),Z811,Z811⟩,⟨(R u27 Z1565 27),Z6884,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2904 116)⟩,⟨⟨Z391,(R (R Z4804 u8 8) u22 22),Z391,Z391⟩,⟨Z1021,Z6053,Z1021,Z1021⟩,⟨(R u101 Z1901 101),Z7080,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z3196 128)⟩,⟨⟨Z570,(R Z5005 u112 112),Z570,Z570⟩,⟨(R (R Z1224 u8 8) u22 22),Z6261,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z7399,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩,Z3437⟩,⟨⟨Z700,(R Z5261 u112 112),Z700,Z700⟩,⟨(R u27 Z1397 27),Z6608,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u54 Z2548 54),Z3652⟩⟩,⟨⟨⟨Z175,(R Z3978 u8 8),Z175,Z175⟩,⟨(R u65 Z859 65),(R (R Z5844 u112 112) u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1608,Z6915,Z1608,Z1608⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z411 1),(R Z4834 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6096,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1974 37),Z7173,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3252⟩,⟨⟨Z605,(R Z5085 u124 124),Z605,Z605⟩,⟨Z1253,Z6305,Z1253,Z1253⟩,⟨(R u101 Z2311 101),Z7504,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3475⟩,⟨⟨Z716,Z5329,Z716,Z716⟩,⟨Z1450,Z6723,Z1450,Z1450⟩,(R u116 Z2627 116),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,(R Z5401 u112 112),Z753,Z753⟩,⟨Z1513,Z6764,Z1513,Z1513⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,⟨⟨Z295,(R (R Z4744 u8 8) u112 112),Z295,Z295⟩,⟨Z933,Z5984,Z933,Z933⟩,⟨(R u128 Z1650 128),Z6974,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z489,(R Z4899 u8 8),Z489,Z489⟩,⟨Z1157,Z6163,Z1157,Z1157⟩,⟨(R u57 Z2076 57),Z7236,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3339⟩,⟨⟨Z666,Z5116,Z666,Z666⟩,⟨Z1352,Z6372,Z1352,Z1352⟩,(R Z2377 u112 112),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,(R (R Z5447 u22 22) u112 112),Z781,Z781⟩,⟨Z1543,Z6800,Z1543,Z1543⟩,Z2859⟩,⟨⟨Z352,(R Z4772 u8 8),Z352,Z352⟩,⟨Z989,Z6037,Z989,Z989⟩,⟨(R u35 (R Z1791 u33 33) 35),Z7051,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z541 91),(R Z4937 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1195 u85 85),Z6210,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2156 108),Z7314,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3386⟩,⟨⟨Z683,(R Z5201 u112 112),Z683,Z683⟩,⟨(R u91 Z1384 91),Z6487,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z824,(R (R Z5635 u112 112) u124 124),Z824,Z824⟩,⟨(R u27 Z1572 27),Z6889,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2931 121)⟩,⟨⟨Z395,(R (R (R Z4810 u8 8) u22 22) u124 124),Z395,Z395⟩,⟨Z1027,Z6058,Z1027,Z1027⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7089,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z587 u44 44),Z5059,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1229,Z6270,Z1229,Z1229⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z7409,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩,Z3445⟩,⟨⟨Z704,(R (R Z5295 u112 112) u124 124),Z704,Z704⟩,⟨(R u27 Z1401 27),Z6624,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2571 116),Z3663⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4006 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z885,Z5946,Z885,Z885⟩,⟨(R Z1628 u64 64),Z6921,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z437 65),(R (R Z4842 u8 8) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1132,Z6111,Z1132,Z1132⟩,⟨(R u111 (R u101 Z1998 101) 111),Z7180,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u108 Z609 108),(R Z5089 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6318,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),Z7516,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3493⟩,⟨⟨Z720,Z5340,Z720,Z720⟩,⟨Z1470,Z6732,Z1470,Z1470⟩,(R u116 Z2680 116),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z725,Z5351,Z725,Z725⟩,⟨Z1496,Z6740,Z1496,Z1496⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4114,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z904 u22 22),Z5958,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u128 Z1636 128),Z6934,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2980 121)⟩,⟨⟨Z459,(R (R Z4856 u8 8) u124 124),Z459,Z459⟩,⟨(R (R Z1143 u85 85) u118 118),Z6124,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7194,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z628,(R Z5097 u22 22),Z628,Z628⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6328,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2333,Z7635,Z2333,Z2333⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u111 Z760 111),(R Z5419 u22 22),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R Z1525 u22 22),Z6773,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R Z2829 u53 53)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4754 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z945 27),Z6006,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1758 98),Z6990,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 Z3112 57)⟩,⟨⟨Z501,Z4909,Z501,Z501⟩,⟨(R u21 Z1164 21),Z6174,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),Z7270,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3355⟩,⟨⟨Z672,(R Z5131 u112 112),Z672,Z672⟩,⟨(R u27 Z1363 27),Z6450,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u111 Z2420 111),Z3564⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨Z796,(R (R (R Z5470 u22 22) u100 100) u124 124),Z796,Z796⟩,⟨Z1549,Z6827,Z1549,Z1549⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z384,(R (R Z4792 u8 8) u112 112),Z384,Z384⟩,⟨Z1006,Z6042,Z1006,Z1006⟩,⟨(R u101 Z1889 101),Z7060,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u91 Z554 91),(R Z4955 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z6236,Z1201,Z1201⟩,⟨(R u98 Z2161 98),Z7341,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3415⟩,⟨⟨Z688,(R (R Z5215 u22 22) u112 112),Z688,Z688⟩,⟨(R u91 Z1390 91),Z6504,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2511 u33 33) u53 53),Z3616⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z829 u112 112),(R (R Z5690 u112 112) u124 124),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u91 Z1590 91),Z6901,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2939 121)⟩,⟨⟨Z400,(R (R Z4819 u8 8) u112 112),Z400,Z400⟩,⟨Z1032,Z6077,Z1032,Z1032⟩,⟨(R u101 Z1940 101),Z7116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u108 Z595 108),Z5069,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1239,Z6294,Z1239,Z1239⟩,⟨(R u37 Z2285 37),Z7436,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3460⟩,⟨⟨Z709,(R (R Z5320 u22 22) u112 112),Z709,Z709⟩,⟨(R u91 Z1422 91),Z6713,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2587 98),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3758,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z735,Z5361,Z735,Z735⟩,⟨Z1501,Z6749,Z1501,Z1501⟩,(R u101 Z2740 101)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4666 u112 112),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z909 u22 22),Z5968,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1643,Z6944,Z1643,Z1643⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z475,(R (R Z4866 u8 8) u100 100),Z475,Z475⟩,⟨(R Z1147 u118 118),Z6138,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2059 u100 100) u112 112),Z7204,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,Z3319⟩,⟨⟨(R Z639 u5 5),(R Z5101 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1329,Z6344,Z1329,Z1329⟩,⟨(R Z2351 u38 38),Z7665,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u111 Z765 111),(R Z5432 u22 22),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1535,Z6782,Z1535,Z1535⟩,Z2845⟩,⟨⟨Z331,(R (R Z4758 u8 8) u100 100),Z331,Z331⟩,⟨(R u91 Z971 91),Z6022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7037,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 Z3132 121)⟩,⟨⟨Z509,Z4921,Z509,Z509⟩,⟨Z1180,Z6185,Z1180,Z1180⟩,⟨(R (R Z2138 u34 34) u44 44),Z7296,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,Z3375⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨(R u27 Z1372 27),Z6464,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R (R u111 Z2431 111) u112 112),Z3575⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3859,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z803 u8 8),(R Z5539 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),Z6857,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2895⟩,⟨⟨Z388,(R (R Z4801 u8 8) u22 22),Z388,Z388⟩,⟨Z1016,Z6046,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z7071,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z560,Z4979,Z560,Z560⟩,⟨Z1219,Z6248,Z1219,Z1219⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7371,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3432⟩,⟨⟨Z694,Z5236,Z694,Z694⟩,⟨Z1394,Z6525,Z1394,Z1394⟩,(R u121 Z2529 121),Z3642⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3883,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u1 Z840 1),(R Z5736 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),Z6906,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2946⟩,⟨⟨Z404,(R Z4827 u8 8),Z404,Z404⟩,⟨Z1036,Z6093,Z1036,Z1036⟩,⟨(R u37 Z1962 37),Z7146,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3246 128)⟩,⟨⟨Z602,Z5077,Z602,Z602⟩,⟨Z1250,Z6302,Z1250,Z1250⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7466,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3469⟩,⟨⟨Z713,(R Z5326 u22 22),Z713,Z713⟩,⟨(R u91 Z1428 91),Z6717,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2616 u52 52),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z749 u47 47),Z5371,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1507,Z6756,Z1507,Z1507⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z284,(R (R Z4736 u8 8) u22 22),Z284,Z284⟩,⟨Z930,Z5974,Z930,Z930⟩,⟨(R u128 Z1647 128),Z6953,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z483,(R (R (R Z4886 u8 8) u112 112) u124 124),Z483,Z483⟩,⟨(R u21 Z1152 21),Z6148,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2063 u100 100) u112 112),Z7227,(R (R Z2063 u100 100) u112 112),(R (R Z2063 u100 100) u112 112)⟩,Z3326⟩,⟨⟨Z645,Z5110,Z645,Z645⟩,⟨Z1345,Z6356,Z1345,Z1345⟩,⟨Z2362,Z7721,Z2362,Z2362⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z771,(R Z5441 u22 22),Z771,Z771⟩,⟨Z1540,Z6794,Z1540,Z1540⟩,Z2856⟩,⟨⟨Z348,(R Z4766 u8 8),Z348,Z348⟩,⟨(R u91 Z980 91),Z6031,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u35 Z1773 35),Z7042,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z522 27),Z4931,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,Z6192,Z1184,Z1184⟩,⟨(R u98 Z2148 98),Z7308,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3382⟩,⟨⟨Z680,Z5192,Z680,Z680⟩,⟨(R u91 Z1380 91),Z6472,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2450,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z814,Z5594,Z814,Z814⟩,⟨(R u27 Z1566 27),Z6885,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u128 Z2905 128)⟩,⟨⟨Z392,(R (R (R Z4806 u8 8) u22 22) u112 112),Z392,Z392⟩,⟨(R u116 Z1022 116),Z6054,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1902 101),Z7083,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z576,(R Z5009 u124 124),Z576,Z576⟩,⟨(R (R Z1225 u8 8) u22 22),Z6262,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7400,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3439⟩,⟨⟨Z701,Z5264,Z701,Z701⟩,⟨(R u27 Z1398 27),Z6621,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u54 Z2559 54),Z3654⟩⟩,⟨⟨⟨Z181,(R Z3982 u8 8),Z181,Z181⟩,⟨(R u65 Z866 65),(R (R Z5847 u112 112) u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1617,Z6917,Z1617,Z1617⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z415 1),(R Z4836 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6102,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z7174,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u108 Z606 108),Z5086,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1254,Z6306,Z1254,Z1254⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7506,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3488⟩,⟨⟨Z717,(R Z5333 u112 112),Z717,Z717⟩,⟨(R u21 Z1455 21),Z6725,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2646 u99 99),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u111 Z754 111),(R Z5415 u124 124),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1516,Z6765,Z1516,Z1516⟩,Z2806⟩,⟨⟨Z296,(R Z4749 u8 8),Z296,Z296⟩,⟨Z934,Z5986,Z934,Z934⟩,⟨(R u128 Z1651 128),Z6976,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z492,(R (R Z4901 u8 8) u124 124),Z492,Z492⟩,⟨Z1158,Z6169,Z1158,Z1158⟩,⟨(R u57 Z2083 57),Z7240,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3341⟩,⟨⟨Z668,(R Z5117 u100 100),Z668,Z668⟩,⟨Z1354,Z6378,Z1354,Z1354⟩,(R Z2378 u112 112),Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3833,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z783,(R Z5452 u22 22),Z783,Z783⟩,⟨Z1544,Z6804,Z1544,Z1544⟩,(R u54 Z2862 54)⟩,⟨⟨Z380,(R Z4780 u8 8),Z380,Z380⟩,⟨Z992,Z6038,Z992,Z992⟩,⟨(R u35 Z1825 35),Z7053,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),(R Z4945 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1196 u85 85),Z6225,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z7318,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,Z3388⟩,⟨⟨Z684,(R Z5205 u124 124),Z684,Z684⟩,⟨(R u91 Z1385 91),Z6488,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2461 u44 44) u64 64),Z3603⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z825 u112 112),(R Z5636 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1580 91),Z6890,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2932 121)⟩,⟨⟨Z396,(R (R Z4811 u8 8) u22 22),Z396,Z396⟩,⟨(R u116 Z1028 116),Z6069,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1933 101),Z7093,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z3211⟩,⟨⟨(R Z588 u44 44),Z5061,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1232,Z6272,Z1232,Z1232⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z7423,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩,Z3446⟩,⟨⟨Z705,(R Z5313 u22 22),Z705,Z705⟩,⟨(R u27 Z1402 27),Z6665,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u98 Z2577 98),Z3665⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4022 u8 8) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z887,Z5953,Z887,Z887⟩,⟨(R Z1629 u64 64),Z6924,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z441 65),(R Z4844 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1133,Z6112,Z1133,Z1133⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7182,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u108 Z610 108),(R Z5090 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6319,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z7520,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3495⟩,⟨⟨Z721,Z5341,Z721,Z721⟩,⟨Z1476,Z6733,Z1476,Z1476⟩,(R u116 Z2686 116),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z726,Z5352,Z726,Z726⟩,⟨(R Z1498 u85 85),Z6742,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4246,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z905 u22 22),Z5960,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1640,Z6935,Z1640,Z1640⟩,(R u121 Z2981 121)⟩,⟨⟨Z462,(R Z4857 u8 8),Z462,Z462⟩,⟨(R (R Z1144 u85 85) u118 118),Z6126,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7196,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z631,(R Z5098 u22 22),Z631,Z631⟩,⟨Z1307,Z6341,Z1307,Z1307⟩,⟨Z2335,Z7637,Z2335,Z2335⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z761,(R Z5420 u22 22),Z761,Z761⟩,⟨(R Z1526 u22 22),Z6777,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R Z2830 u53 53)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4755 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z947 27),Z6007,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z7010,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R u57 Z3117 57)⟩,⟨⟨Z506,Z4910,Z506,Z506⟩,⟨Z1167,Z6176,Z1167,Z1167⟩,⟨(R Z2112 u97 97),Z7281,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3359⟩,⟨⟨Z673,Z5136,Z673,Z673⟩,⟨(R u27 Z1364 27),Z6452,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u111 Z2427 111),Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z798 u8 8),(R (R (R Z5491 u22 22) u112 112) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,Z6831,Z1553,Z1553⟩,(R u116 Z2891 116)⟩,⟨⟨Z385,(R (R Z4796 u8 8) u124 124),Z385,Z385⟩,⟨(R Z1011 u52 52),Z6043,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1891 101),Z7062,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u54 Z3176 54)⟩,⟨⟨(R u91 Z555 91),(R (R Z4959 u22 22) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1206,Z6238,Z1206,Z1206⟩,⟨(R u98 Z2163 98),Z7345,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3417⟩,⟨⟨Z689,(R Z5218 u22 22),Z689,Z689⟩,⟨(R u91 Z1391 91),Z6510,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2516 121),Z3618⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z830,(R Z5691 u112 112),Z830,Z830⟩,⟨(R u91 Z1591 91),Z6902,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2941 121)⟩,⟨⟨Z401,(R Z4822 u8 8),Z401,Z401⟩,⟨(R u116 Z1033 116),Z6078,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1958,Z7120,Z1958,Z1958⟩,(R u128 Z3239 128)⟩,⟨⟨Z596,(R Z5073 u22 22),Z596,Z596⟩,⟨Z1241,Z6295,Z1241,Z1241⟩,⟨(R u37 Z2294 37),Z7438,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3463⟩,⟨⟨Z710,(R Z5323 u22 22),Z710,Z710⟩,⟨(R u91 Z1423 91),Z6714,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2594,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z746 u47 47),Z5362,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1503,Z6750,Z1503,Z1503⟩,(R (R Z2748 u85 85) u118 118)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4733 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z922,Z5969,Z922,Z922⟩,⟨Z1644,Z6947,Z1644,Z1644⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z480,(R (R Z4876 u8 8) u112 112),Z480,Z480⟩,⟨Z1148,Z6139,Z1148,Z1148⟩,⟨(R Z2060 u100 100),Z7207,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z3321⟩,⟨⟨(R Z640 u5 5),Z5104,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1330,Z6353,Z1330,Z1330⟩,⟨(R Z2353 u38 38),Z7676,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u111 Z766 111),(R (R Z5433 u22 22) u100 100),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1536,Z6785,Z1536,Z1536⟩,Z2847⟩,⟨⟨Z332,(R (R Z4761 u8 8) u112 112),Z332,Z332⟩,⟨(R u91 Z973 91),Z6024,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7038,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u121 Z3136 121)⟩,⟨⟨Z510,Z4924,Z510,Z510⟩,⟨Z1181,Z6186,Z1181,Z1181⟩,⟨(R u108 Z2144 108),Z7299,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3376⟩,⟨⟨Z677,(R (R Z5150 u100 100) u112 112),Z677,Z677⟩,⟨(R u27 Z1377 27),Z6469,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R u111 Z2432 111) u112 112),Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z806,(R Z5568 u112 112),Z806,Z806⟩,⟨(R u27 Z1560 27),Z6861,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z389,(R (R Z4802 u8 8) u22 22),Z389,Z389⟩,⟨Z1018,Z6047,Z1018,Z1018⟩,⟨(R u101 Z1896 101),Z7074,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z565,(R Z4988 u124 124),Z565,Z565⟩,⟨(R (R Z1222 u8 8) u22 22),Z6250,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z7375,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3434⟩,⟨⟨Z698,Z5247,Z698,Z698⟩,⟨(R u27 Z1395 27),Z6526,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2537 u97 97),Z3644⟩⟩,⟨⟨⟨Z172,Z3885,Z172,Z172⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5737 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),Z6909,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2947 57)⟩,⟨⟨Z405,(R (R Z4828 u8 8) u100 100),Z405,Z405⟩,⟨(R u21 Z1053 21),Z6094,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z7150,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z603,(R Z5081 u112 112),Z603,Z603⟩,⟨Z1251,Z6303,Z1251,Z1251⟩,⟨(R u101 Z2307 101),Z7477,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3470⟩,⟨⟨Z714,Z5327,Z714,Z714⟩,⟨(R Z1446 u124 124),Z6719,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u116 Z2621 116),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,Z5372,Z751,Z751⟩,⟨Z1510,Z6758,Z1510,Z1510⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,⟨⟨Z287,(R Z4738 u8 8),Z287,Z287⟩,⟨Z931,Z5976,Z931,Z931⟩,⟨(R u128 Z1648 128),Z6957,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z484,(R (R Z4887 u8 8) u112 112),Z484,Z484⟩,⟨Z1154,Z6161,Z1154,Z1154⟩,⟨(R u57 Z2067 57),Z7230,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3327⟩,⟨⟨Z650,Z5111,Z650,Z650⟩,⟨Z1347,Z6358,Z1347,Z1347⟩,⟨Z2374,Z7806,Z2374,Z2374⟩,Z3540⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3824,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z777,(R Z5442 u22 22),Z777,Z777⟩,⟨Z1541,Z6795,Z1541,Z1541⟩,Z2857⟩,⟨⟨Z349,(R Z4770 u8 8),Z349,Z349⟩,⟨(R u91 Z982 91),Z6032,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z7045,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z524 27),(R Z4934 u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1193,Z6202,Z1193,Z1193⟩,⟨(R u108 (R u98 Z2154 98) 108),Z7309,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,Z3384⟩,⟨⟨Z681,Z5195,Z681,Z681⟩,⟨(R u91 Z1381 91),Z6485,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z817,Z5596,Z817,Z817⟩,⟨(R u27 Z1570 27),Z6886,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2926 57)⟩,⟨⟨Z393,(R (R Z4807 u8 8) u22 22),Z393,Z393⟩,⟨(R u116 Z1025 116),Z6055,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1903 101),Z7084,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z3200 128)⟩,⟨⟨Z577,(R (R Z5039 u112 112) u124 124),Z577,Z577⟩,⟨(R (R Z1227 u8 8) u22 22),Z6263,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7403,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3441⟩,⟨⟨Z702,(R (R Z5270 u100 100) u112 112),Z702,Z702⟩,⟨(R u27 Z1399 27),Z6622,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2565 u34 34) u52 52),Z3656⟩⟩,⟨⟨⟨Z184,(R (R Z3990 u8 8) u22 22),Z184,Z184⟩,⟨(R Z878 u85 85),Z5883,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1620,Z6918,Z1620,Z1620⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z417 1),(R Z4838 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6106,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1987 101),Z7176,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u108 Z607 108),Z5087,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6308,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7510,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3489⟩,⟨⟨Z718,(R Z5337 u124 124),Z718,Z718⟩,⟨(R u21 Z1461 21),Z6729,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u116 Z2674 116),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z755,(R Z5416 u124 124),Z755,Z755⟩,⟨Z1519,Z6767,Z1519,Z1519⟩,Z2813⟩,⟨⟨Z297,(R Z4751 u8 8),Z297,Z297⟩,⟨Z935,Z5988,Z935,Z935⟩,⟨(R u128 Z1652 128),Z6980,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z497,(R Z4903 u8 8),Z497,Z497⟩,⟨(R u21 Z1160 21),Z6170,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2086 u33 33),Z7242,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z3351⟩,⟨⟨Z669,(R Z5120 u112 112),Z669,Z669⟩,⟨Z1355,Z6380,Z1355,Z1355⟩,(R Z2379 u112 112),Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z784,(R (R Z5457 u22 22) u112 112),Z784,Z784⟩,⟨Z1546,Z6818,Z1546,Z1546⟩,(R u54 Z2863 54)⟩,⟨⟨Z381,(R Z4782 u8 8),Z381,Z381⟩,⟨Z995,Z6039,Z995,Z995⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z7054,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,Z3155⟩,⟨⟨(R u91 Z546 91),(R Z4952 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1197 u85 85),Z6226,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z7332,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,Z3390⟩,⟨⟨Z685,(R Z5208 u22 22),Z685,Z685⟩,⟨(R u91 Z1387 91),Z6501,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3874,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z826 u112 112),(R Z5644 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1584 91),Z6893,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2934 121)⟩,⟨⟨Z397,(R (R Z4812 u8 8) u22 22),Z397,Z397⟩,⟨Z1029,Z6070,Z1029,Z1029⟩,⟨(R u101 Z1935 101),Z7107,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z590 u44 44),Z5062,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1233,Z6285,Z1233,Z1233⟩,⟨Z2276,Z7426,Z2276,Z2276⟩,Z3447⟩,⟨⟨Z706,(R Z5314 u22 22),Z706,Z706⟩,⟨(R u27 Z1403 27),Z6666,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 (R u98 Z2581 98) 116),Z3666⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4038 u8 8) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z892,Z5954,Z892,Z892⟩,⟨(R Z1630 u64 64),Z6926,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),(R Z4847 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1135,Z6114,Z1135,Z1135⟩,⟨(R u101 Z2000 101),Z7186,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u108 Z611 108),(R Z5091 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z7540,Z2329,Z2329⟩,Z3496⟩,⟨⟨Z722,(R Z5345 u112 112),Z722,Z722⟩,⟨Z1483,Z6734,Z1483,Z1483⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35445 ok35445)
