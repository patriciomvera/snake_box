import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s26219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080989267981631588) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 5903597691702104670220) (lf 31338833158153) (lf 31338833158153)) (lf 14027399365) (lf 1974511)) (node (node (lf 9740205152083657170950) (lf 1112503466297262088) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855780697969049742) (lf 87970459942926) (lf 855780697969049742) (lf 855780697969049742)) (lf 5839167571) (lf 17114833147)) (node (node (lf 31338296188937) (lf 846764698862321696) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 7674584212968361459744) (lf 8120639541) (lf 8120639541)) (lf 12913153246644708950046) (lf 3244303)) (node (node (lf 105014166282395) (lf 13960110160) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 130855037943876) (lf 17114325151) (lf 17114325151)) (lf 1080990369708572840) (lf 3375461))) (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 8707556834106585333772) (lf 101716705222793) (lf 101716705222793)) (lf 1925325) (lf 958563)) (node (node (lf 112160656171146) (lf 1112485874379390988) (lf 112160656171146) (lf 112160656171146)) (node (lf 1080969475564880040) (lf 8781532962685419290638) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16443416773) (lf 16980598973)) (node (node (lf 6789122479188201341064) (lf 1112497970618089508) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559963) (lf 8781541979780278698016) (lf 105016045559963) (lf 105016045559963)) (lf 59930162520133) (lf 3211553)) (node (node (lf 10625612834976808796184) (lf 6936606350433440595976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953559201) (lf 1126030764565946594) (lf 3441009))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (node (lf 892989) (lf 8781388846397831544844) (lf 892989) (lf 892989)) (lf 15906480269) (lf 1728691)) (node (node (lf 14161240211) (lf 806234502782550030) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 7231916391796985692180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14430150809) (lf 17114833137)) (node (node (lf 15944730714125) (lf 12013928496) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389140541) (lf 7674737337554715590692) (lf 8389140541) (lf 8389140541)) (lf 15906676901) (lf 3522881)) (node (node (lf 319523) (lf 6051252706886319079432) (lf 319523) (lf 319523)) (lf 11953940559313576148996) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 9597689991) (lf 8855446071655795523656) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 8781532961585907662860) (lf 34637904994319) (lf 34637904994319)) (lf 13893165199) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 12013699092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515699) (lf 90170288537626) (lf 1515699) (lf 1515699)) (lf 745499) (lf 3326211)) (node (node (lf 103914386137229) (lf 1071960077420576828) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592315) (lf 8707800048277673082928) (lf 4362592315) (lf 4362592315)) (lf 16040911047) (lf 3293515)) (node (node (lf 1026913085091496068) (lf 7674638242969750470664) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 13423370312)))) (node (node (node (node (lf 548883) (lf 102264782405656) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 7305550241306580729868) (lf 97318121824421) (lf 97318121824421)) (lf 13490495625) (lf 16175194289)) (node (node (lf 900812293645844612) (lf 16577003528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959783715618958) (lf 8707601871202370748430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698586323) (lf 17114816747)) (node (node (lf 10805780631) (lf 10737836064) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 7674638256163890004000) (lf 3825541145) (lf 3825541145)) (lf 6510223393) (lf 3178773)) (node (node (lf 105014032031887) (lf 1112519963803762768) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806208975238779568176) (lf 8781587036667273412678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1925227) (lf 3506533))) (node (node (node (lf 872488965) (lf 105564793733166) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 7231844329804901122060) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1925327) (lf 2023669)) (node (node (lf 1216014783430770703) (lf 891811141905858572) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131954281685160) (lf 8707800029585975410702) (lf 131954281685160) (lf 131954281685160)) (lf 1098995421161226388) (lf 16980484285)) (node (node (lf 10404369013426366930962) (lf 12013830180) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 129753110380576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 64328208785445) (lf 3408169)) (node (node (lf 10625756967207516209176) (lf 76974940848136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12953460897) (lf 8389533805) (lf 3391859))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (node (lf 7315267621) (lf 7674638245168773726220) (lf 7315267621) (lf 7315267621)) (lf 7449747535) (lf 8121131061)) (node (node (lf 46731190509587) (lf 9529876494) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025301) (lf 103364025614356) (lf 134702591025301) (lf 134702591025301)) (lf 15101239497) (lf 17114734785)) (node (node (lf 33537319477269) (lf 1071955129416925232) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665309) (lf 8707800041680603316260) (lf 103916399665309) (lf 103916399665309)) (lf 134706081079493) (lf 3227973)) (node (node (lf 15235080355) (lf 7305631303900850290696) (lf 15235080355) (lf 15235080355)) (lf 8412634141899923931268) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 10134610055) (lf 806221308240166920) (lf 10134610055) (lf 10134610055)) (node (lf 4228243471) (lf 114358605185036) (lf 4228243471) (lf 4228243471)) (lf 12396716473473078771784) (lf 2023655)) (node (node (lf 10671562903) (lf 1071955127537877012) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 7674728324857902694426) (lf 2023609) (lf 2023609)) (lf 16846119067) (lf 3178761)) (node (node (lf 846764701413179532) (lf 13154803780) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228341807) (lf 107764756545596) (lf 4228341807) (lf 4228341807)) (lf 131407143297191) (lf 3244369)) (node (node (lf 3154452519) (lf 7305757404690416893960) (lf 3154452519) (lf 3154452519)) (lf 44535120453641) (lf 1974385) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 6051198665889813790732) (lf 11879653543) (lf 11879653543)) (lf 14027399305) (lf 16175177905)) (node (node (lf 1155211) (lf 806225706555179020) (lf 1155211) (lf 1155211)) (node (lf 7583703087) (lf 8707655914397899292686) (lf 7583703087) (lf 7583703087)) (lf 1744981) (lf 16846119099)) (node (node (lf 10805780629) (lf 1062937480237834272) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 103364830920736) (lf 12416622761) (lf 12416622761)) (lf 15101206689) (lf 3408153)) (node (node (lf 855771350710796430) (lf 16577822828) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691421873) (lf 130855843250256) (lf 106115691421873) (lf 106115691421873)) (lf 8255299691) (lf 3457383))) (node (node (node (lf 1409392645) (lf 102266661453876) (lf 1409392645) (lf 1409392645)) (node (lf 401445) (lf 8707583855704349605900) (lf 401445) (lf 401445)) (lf 1925339) (lf 2007219)) (node (node (lf 927837191354310794) (lf 12013633548) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 417811) (lf 84672327663636) (lf 417811) (lf 417811)) (lf 12618104419007622332438) (lf 8523833455)) (node (node (lf 8043492070650799079562) (lf 1062947929356861476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575931) (lf 96768029491236) (lf 4362575931) (lf 4362575931)) (lf 15906676963) (lf 3391797)) (node (node (lf 1008894837821505688) (lf 78074452492296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 680003) (lf 1135039063399416036) (lf 3252619))) (node (node (node (lf 1105927) (lf 16107110512) (lf 1105927) (lf 1105927)) (node (lf 4093943821) (lf 7305757406889440149516) (lf 4093943821) (lf 4093943821)) (lf 5302181903) (lf 7852433461)) (node (node (lf 83417800140907063963435012) (lf 1062947927880466446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 108861583835156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008923978503880856) (lf 16175079617)) (node (node (lf 88521223397517) (lf 12616958003) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 103365904662576) (lf 139101174472885) (lf 139101174472885)) (lf 9003074083391570215076) (lf 3227975)) (node (node (lf 55528088969251) (lf 6493992579054663139336) (lf 55528088969251) (lf 55528088969251)) (lf 56630687899719) (lf 110621361578709332299202606) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 806229004821676040) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 8781713105571002810380) (lf 61027123585039) (lf 61027123585039)) (lf 1513271053890756680) (lf 206716307161144)) (node (node (lf 10671546503) (lf 891811142845382682) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 114359544709146) (lf 1564839) (lf 1564839)) (lf 6510305311) (lf 3178765)) (node (node (lf 18144022421519) (lf 13288128563) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 129754989428796) (lf 12953575599) (lf 12953575599)) (lf 15504023721) (lf 3375445)) (node (node (lf 15503532199) (lf 107761266884616) (lf 15503532199) (lf 15503532199)) (lf 13490512069) (lf 62129722499121) (lf 1597560)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 8707529812508821061644) (lf 11879653541) (lf 11879653541)) (lf 1486246157188972610) (lf 1974449)) (node (node (lf 147336437276676) (lf 1112479277309526028) (lf 147336437276676) (lf 147336437276676)) (node (lf 7583703081) (lf 8707709957593427836942) (lf 7583703081) (lf 7583703081)) (lf 1531287650685304852) (lf 1711436586065756268)) (node (node (lf 101715631349897) (lf 846775147242684452) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 107762877497376) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3244315)) (node (node (lf 53328528793625) (lf 5460866824533992112136) (lf 53328528793625) (lf 53328528793625)) (lf 106115557171377) (lf 15906726115) (lf 3162479))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (node (lf 499749) (lf 7305649320498383061004) (lf 499749) (lf 499749)) (lf 15906513101) (lf 2056403)) (node (node (lf 1812127763) (lf 1112518859728715788) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 7231862348601457147924) (lf 1466515) (lf 1466515)) (lf 118211661586583) (lf 17114816751)) (node (node (lf 1286173) (lf 891811144321777712) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 8707709969688055742500) (lf 8389107771) (lf 8389107771)) (lf 130307497681061) (lf 3522871)) (node (node (lf 1008911880453062808) (lf 6493947543058389352456) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1728707) (lf 1135039063399366860) (lf 3449251))) (node (node (node (lf 4764803079) (lf 7379508369780556333096) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 7305793435686459179020) (lf 1433647) (lf 1433647)) (lf 14027448519) (lf 16443547861)) (node (node (lf 99516339658901) (lf 1112479277846396948) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 130851816718356) (lf 516153) (lf 516153)) (lf 123159531028632) (lf 138554573062336)) (node (node (lf 103914386186381) (lf 1062952873400696883) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898730676) (lf 8781532981377116962864) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 13208400242012121219110) (lf 3162443)) (node (node (lf 6778429477) (lf 7674584199774221926408) (lf 6778429477) (lf 6778429477)) (lf 8486466157489772093634) (lf 140203773452463) (lf 13087653934))) (node (node (node (lf 9740061028098481635332) (lf 846775145363636232) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 84671925010446) (lf 131404458762415) (lf 131404458762415)) (lf 1080987069898670284) (lf 8523833451)) (node (node (lf 13745439023113) (lf 806234503990509600) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361316282518) (lf 130852219371546) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8523571287) (lf 3293453)) (node (node (lf 2080563215) (lf 1062958375723958342) (lf 2080563215) (lf 2080563215)) (node (lf 12819325087) (lf 108864805060676) (lf 12819325087) (lf 12819325087)) (lf 16175112361) (lf 3162463)) (node (node (lf 8486285992611741450374) (lf 8707800026287440527368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027399367) (lf 16175194349) (lf 1080950779504255006))))) (node (node (node (node (node (lf 155653) (lf 1135032463510175844) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 6051171644292049518604) (lf 31339370061833) (lf 31339370061833)) (lf 14027399365) (lf 16175194321)) (node (node (lf 9740205152083657170948) (lf 9127223304) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176731410598) (lf 8707583856803861233678) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6107603027) (lf 16980599019)) (node (node (lf 10330428900450345598996) (lf 1112492472791433248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 90170691190816) (lf 4362543145) (lf 4362543145)) (lf 12913288357932333383710) (lf 3260687)) (node (node (lf 88521357582479) (lf 16577593424) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 8781713136357328388164) (lf 1581121) (lf 1581121)) (lf 126459139653800) (lf 3391845))) (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 6051252709085342334988) (lf 12416589993) (lf 12416589993)) (lf 1679499) (lf 1007715)) (node (node (lf 1171471) (lf 846775145632071692) (lf 1171471) (lf 1171471)) (node (lf 131953275027624) (lf 7674737325460087685134) (lf 131953275027624) (lf 131953275027624)) (lf 14295802005) (lf 139105067180221)) (node (node (lf 1269787) (lf 936847139790258212) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 114359947362336) (lf 138001394393243) (lf 138001394393243)) (lf 55531981545509) (lf 3277089)) (node (node (lf 10625756950164884652056) (lf 7231754255613330292744) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288670369) (lf 1941613) (lf 3457393))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 892941) (lf 6936768482219049484300) (lf 892941) (lf 892941)) (lf 1695823) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 806241099852414990) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 7674638249566820237332) (lf 103916265447589) (lf 103916265447589)) (lf 15101255881) (lf 17114833121)) (node (node (lf 33537051025429) (lf 11812134960) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 108862657576996) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3547567)) (node (node (lf 811043) (lf 6493974564656153624584) (lf 811043) (lf 811043)) (lf 11953940565910645915652) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 10134560903) (lf 8855464099248444571744) (lf 10134560903) (lf 10134560903)) (node (lf 61027123601455) (lf 108861046964236) (lf 61027123601455) (lf 61027123601455)) (lf 16040714383) (lf 974951)) (node (node (lf 1677910035) (lf 9933086740) (lf 1677910035) (lf 1677910035)) (node (lf 1564857) (lf 96767358402586) (lf 1564857) (lf 1564857)) (lf 6107586587) (lf 3514795)) (node (node (lf 720662262378037388) (lf 891820490371940420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592303) (lf 129754184122416) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3342667)) (node (node (lf 8412526037914533249156) (lf 96766150443016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1646665) (lf 9372026984762365821102) (lf 14228676692)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 78074720927756) (lf 92919941079177) (lf 92919941079177)) (lf 13490495625) (lf 132507191877809)) (node (node (lf 7379454317793297612932) (lf 1062947927477813256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 7231916388498450808846) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14698602707) (lf 17114816731)) (node (node (lf 10268893321) (lf 12013797408) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 96767761055776) (lf 8120639529) (lf 8120639529)) (lf 1843409) (lf 3195157)) (node (node (lf 7010483411371519295630) (lf 15838576691) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806208975238779502624) (lf 129755660517446) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7449976939) (lf 3359079))) (node (node (node (lf 1409359877) (lf 125356003328046) (lf 1409359877) (lf 1409359877)) (node (lf 385059) (lf 7305631306099873546252) (lf 385059) (lf 385059)) (lf 1695883) (lf 2056437)) (node (node (lf 783713206178758790) (lf 1112497969007476748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 129751902421006) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 11006828580) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 130852622024736) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13134604257418382426148) (lf 3457321)) (node (node (lf 123705863954589) (lf 8707493781512778776584) (lf 123705863954589) (lf 123705863954589)) (lf 7121298999747529801888) (lf 8389501029) (lf 3473779))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (node (lf 4094042125) (lf 96766418878476) (lf 4094042125) (lf 4094042125)) (lf 5436465167) (lf 8389566565)) (node (node (lf 46731190542357) (lf 12013649934) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 7674728321559367811092) (lf 103915996881045) (lf 103915996881045)) (lf 15101239449) (lf 17114603713)) (node (node (lf 33537319477261) (lf 1112519961656279088) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 8781587017975575740452) (lf 139100906021045) (lf 139100906021045)) (lf 134706081079461) (lf 3342661)) (node (node (lf 1017911383462019235) (lf 7674566185375712411656) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 8412670170696942895236) (lf 110621361578709332567834702) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1112466082901360648) (lf 11208351879) (lf 11208351879)) (node (lf 7449600047) (lf 8707800028486463782924) (lf 7449600047) (lf 7449600047)) (lf 1513262256791076936) (lf 2023639)) (node (node (lf 10268893319) (lf 806232304564568090) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 107762474844186) (lf 1564851) (lf 1564851)) (lf 137453652033690) (lf 3211529)) (node (node (lf 1302559) (lf 16577495108) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 108864268189756) (lf 4228243487) (lf 4228243487)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 6912548903) (lf 103363220307976) (lf 6912548903) (lf 6912548903)) (lf 44535120437257) (lf 62129856946257) (lf 15302418532)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 6493920523659648335884) (lf 11342766217) (lf 11342766217)) (lf 1646729) (lf 16175177905)) (node (node (lf 1171595) (lf 1112470481216372748) (lf 1171595) (lf 1171595)) (node (lf 62125695688745) (lf 8781442890692871716878) (lf 62125695688745) (lf 62125695688745)) (lf 46734814781461) (lf 9372081034554964132026)) (node (node (lf 101715094446217) (lf 1062937480976498720) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8707709967489032486944) (lf 12416622745) (lf 12416622745)) (lf 6913040483) (lf 3490073)) (node (node (lf 1318945) (lf 15973376110) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 8781713142954398154832) (lf 106115691323553) (lf 106115691323553)) (lf 909419) (lf 3506535))) (node (node (node (lf 2483134469) (lf 105565196386356) (lf 2483134469) (lf 2483134469)) (node (lf 499761) (lf 8781370831999322030092) (lf 499761) (lf 499761)) (lf 1925259) (lf 2056439)) (node (node (lf 7600842271574514024582) (lf 9396215820) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 6051252713483388846100) (lf 1482931) (lf 1482931)) (lf 14430134471) (lf 69827243663423)) (node (node (lf 8043618172539944263818) (lf 1062939679999754276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 8707655926492527198244) (lf 68723839311931) (lf 68723839311931)) (lf 15369789637) (lf 3359031)) (node (node (lf 8265006124671624773784) (lf 8781289765007005958152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 811075) (lf 1080994218402152652) (lf 3375481))) (node (node (node (lf 1006706695) (lf 9371954879332323426328) (lf 1006706695) (lf 1006706695)) (node (lf 7315365925) (lf 103363488743436) (lf 7315365925) (lf 7315365925)) (lf 909391) (lf 16980549861)) (node (node (lf 83418980732527781374738436) (lf 1071955127135223822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 114359142055956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123159665344664) (lf 139654890127584)) (node (node (lf 103914654638235) (lf 12617932860) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 8707709976285125509168) (lf 139101174472861) (lf 139101174472861)) (lf 1892455) (lf 3342663)) (node (node (lf 3557105701) (lf 6936714436824497684488) (lf 3557105701) (lf 3557105701)) (lf 98531217821735768226848834) (lf 110621361574202983892762670) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 806232303356608520) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 6051198666989325418510) (lf 97318524477583) (lf 97318524477583)) (lf 8855446076609906966728) (lf 2056315)) (node (node (lf 14429708439) (lf 12013748250) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 8707800036183045177370) (lf 1564823) (lf 1564823)) (lf 8523620439) (lf 3195149)) (node (node (lf 2214846479) (lf 13289021510) (lf 2214846479) (lf 2214846479)) (node (lf 12953575583) (lf 130854501072956) (lf 12953575583) (lf 12953575583)) (lf 16175128745) (lf 3391829)) (node (node (lf 15503515811) (lf 108860778528776) (lf 15503515811) (lf 15503515811)) (lf 13490512069) (lf 1657386792662171728) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 98966650126366) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 6493947545257412608012) (lf 101716168319113) (lf 101716168319113)) (lf 1695949) (lf 16174948529)) (node (node (lf 85771370446980) (lf 792710503654096908) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834161) (lf 8781496933888400261134) (lf 7583834161) (lf 7583834161)) (lf 14295916741) (lf 14020088513050675347516)) (node (node (lf 10805780617) (lf 882803944261713956) (lf 10805780617) (lf 10805780617)) (node (lf 864792845361676440) (lf 8707745996286051516448) (lf 864792845361676440) (lf 864792845361676440)) (lf 15504007331) (lf 3277083)) (node (node (lf 53330676293663) (lf 5903588682303826657288) (lf 53330676293663) (lf 53330676293663)) (lf 106115557171361) (lf 16846266603) (lf 3211631))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (node (lf 303117) (lf 7674584201973245181964) (lf 303117) (lf 303117)) (lf 14027432077) (lf 2056371)) (node (node (lf 5570256915) (lf 1071955127001006092) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 7674584206371291693076) (lf 1482805) (lf 1482805)) (lf 1108003719927611542) (lf 17114816703)) (node (node (lf 18143888236565) (lf 1112497971423395888) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575925) (lf 8781496945983028166692) (lf 4362575925) (lf 4362575925)) (lf 125909316706469) (lf 3350935)) (node (node (lf 1335331) (lf 6936669400828223897608) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 1957999) (lf 3473785))) (node (node (node (lf 1543626759) (lf 8855247895680004816936) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 7674728317161321299980) (lf 3288719375) (lf 3288719375)) (lf 16040730831) (lf 16443547829)) (node (node (lf 6641530511650192507012) (lf 806241100255068180) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466983) (lf 7674566195271317061658) (lf 466983) (lf 466983)) (lf 1794139) (lf 3162371)) (node (node (lf 88521223348365) (lf 1062952878165819452) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 108863462883376) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13208400238163494748198) (lf 3195211)) (node (node (lf 125906229469349) (lf 90169080578056) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 140203773255855) (lf 13087703092))) (node (node (node (lf 9740205143286557491204) (lf 891811141637423112) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 6051252710184853962766) (lf 131403519221903) (lf 131403519221903)) (lf 1080987069898670280) (lf 8523833435)) (node (node (lf 18143619751945) (lf 1112479278651703328) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 6493992592248802672672) (lf 1515577) (lf 1515577)) (lf 6107619359) (lf 3326221)) (node (node (lf 4228112399) (lf 1112518863621029958) (lf 4228112399) (lf 4228112399)) (node (lf 17114325179) (lf 114362363281476) (lf 17114325179) (lf 17114325179)) (lf 15369576617) (lf 3211615)) (node (node (lf 1384489) (lf 129751499767816) (lf 1384489) (lf 1384489)) (lf 1646791) (lf 16175194349) (lf 1026927929504596020))))) (node (node (node (node (node (lf 155655) (lf 1135039060579942512) (lf 155655) (lf 155655)) (node (lf 10920724719606218145828) (lf 6493893502061884063756) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 114912455598217) (lf 16175194289)) (node (node (lf 756688309476966532) (lf 12013600776) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071953480082833550) (lf 6936714440123032567822) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5704933395) (lf 16980599003)) (node (node (lf 88520954929301) (lf 882803943993278496) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543129) (lf 8707601881097975398432) (lf 4362543129) (lf 4362543129)) (lf 12913288357932064948254) (lf 3293455)) (node (node (lf 105014166282383) (lf 1062963873282097232) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010401) (lf 114362497499206) (lf 35738222010401) (lf 35738222010401)) (lf 131956832010408) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 98967723868206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653513) (lf 6493974566855176880140) (lf 11879653513) (lf 11879653513)) (lf 1695939) (lf 1007699)) (node (node (lf 1216014782356905990) (lf 1112492471449255948) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131954281685166) (lf 108861181181966) (lf 131954281685166) (lf 131954281685166)) (lf 16443416725) (lf 16980549869)) (node (node (lf 10404368998033204142098) (lf 936838890433151012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855787295844221082) (lf 8707800039481580060704) (lf 855787295844221082) (lf 855787295844221082)) (lf 64328745918533) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 7305541231908302716936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953526449) (lf 68727060930661) (lf 3482023))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (node (lf 4094042149) (lf 7231916387398939181068) (lf 4094042149) (lf 4094042149)) (lf 5436465223) (lf 8389599349)) (node (node (lf 15944596496403) (lf 846775145766289422) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 96766955749396) (lf 103916265447573) (lf 103916265447573)) (lf 15101255833) (lf 17114833089)) (node (node (lf 33537051025421) (lf 16577331248) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 8707755005684329529380) (lf 106115557187765) (lf 106115557187765)) (lf 16443547813) (lf 3178821)) (node (node (lf 11208532131) (lf 6936696422425988169736) (lf 11208532131) (lf 11208532131)) (lf 8412670172896167502018) (lf 61030076833839) (lf 3277179))) (node (node (node (lf 11208302727) (lf 1080987063925211232) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 8707754992490189996044) (lf 61026184060943) (lf 61026184060943)) (lf 1712209) (lf 974935)) (node (node (lf 2080579607) (lf 1062947928283119636) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 8707655920994969059354) (lf 1515687) (lf 1515687)) (lf 8255135771) (lf 3547567)) (node (node (lf 846764701413228692) (lf 936856486645727300) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362592287) (lf 130853695766576) (lf 4362592287) (lf 4362592287)) (lf 15503777959) (lf 3178833)) (node (node (lf 1026919682161262724) (lf 8707655911099364409352) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 44535120453701) (lf 9372026984762097385646) (lf 14362894422)))) (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 8707502790911056789516) (lf 11342766245) (lf 11342766245)) (lf 1712329) (lf 1974509)) (node (node (lf 900812294652502150) (lf 1071955126732570632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1450033) (lf 7305703364793423233038) (lf 1450033) (lf 1450033)) (lf 14430134419) (lf 17114816699)) (node (node (lf 88520954912905) (lf 10738393120) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 8707655924293503942688) (lf 8120639513) (lf 8120639513)) (lf 15101206689) (lf 3227925)) (node (node (lf 855771900802187414) (lf 15839158380) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11806208975238511067168) (lf 130855172161606) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 893035) (lf 3408231))) (node (node (node (lf 2483101701) (lf 131953073193006) (lf 2483101701) (lf 2483101701)) (node (lf 483375) (lf 7674566187574735667212) (lf 483375) (lf 483375)) (lf 1794243) (lf 2007267)) (node (node (lf 927828394254614662) (lf 936847138179645452) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 434227) (lf 130851414065166) (lf 434227) (lf 434227)) (lf 5839151175) (lf 1139548161054703804)) (node (node (lf 102815008776339) (lf 16577232932) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 6936768495413189017636) (lf 1548349) (lf 1548349)) (lf 13134568224772871192612) (lf 3506473)) (node (node (lf 123708011454617) (lf 6936615357632695353352) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 13429788193594314408036) (lf 3506547))) (node (node (node (lf 13221666949) (lf 139653278580836) (lf 13221666949) (lf 13221666949)) (node (lf 7315365937) (lf 8707655913298387664908) (lf 7315365937) (lf 7315365937)) (lf 647239) (lf 8389566549)) (node (node (lf 46732801155093) (lf 9530433550) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 107762072190996) (lf 134702322458773) (lf 134702322458773)) (lf 14295834777) (lf 16980517089)) (node (node (lf 33537050976269) (lf 882808893070671932) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 129753378816036) (lf 139100906021021) (lf 139100906021021)) (lf 130307497435301) (lf 3162439)) (node (node (lf 1351717) (lf 87970057289736) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 13355835527) (lf 806222407751811080) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 129751768203276) (lf 7449468943) (lf 7449468943)) (lf 1513271052884099144) (lf 206716307161204)) (node (node (lf 10671546515) (lf 806234503587856410) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 7674737332057157451802) (lf 1466535) (lf 1466535)) (lf 6510305367) (lf 3227913)) (node (node (lf 18144022454287) (lf 936857586157355078) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341871) (lf 8781541995173441486908) (lf 8523341871) (lf 8523341871)) (lf 16175128805) (lf 3293521)) (node (node (lf 6912598055) (lf 8707709954294892953608) (lf 6912598055) (lf 6912598055)) (lf 1477224663142154308) (lf 62129856946225) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 10201530392) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 7231790286609372577804) (lf 101716705222821) (lf 101716705222821)) (lf 745551) (lf 132507057660081)) (node (node (lf 1269899) (lf 1112477078286237708) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 7305757407988951777294) (lf 62126769446959) (lf 62126769446959)) (lf 64327135043605) (lf 2072701)) (node (node (lf 10268876937) (lf 1112519960582537248) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 8781496943784004911136) (lf 12953526441) (lf 12953526441)) (lf 7181475939) (lf 3162395)) (node (node (lf 18144022470681) (lf 16577839214) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575601) (lf 130857722298476) (lf 12953575601) (lf 12953575601)) (lf 1007723) (lf 3539303))) (node (node (node (lf 4630618117) (lf 109963242962996) (lf 4630618117) (lf 4630618117)) (node (lf 401421) (lf 6493992581253686394892) (lf 401421) (lf 401421)) (lf 8634058124478226382986) (lf 2023651)) (node (node (lf 1204243) (lf 16577036300) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 87970862596116) (lf 1532083) (lf 1532083)) (lf 14430134423) (lf 8523735103)) (node (node (lf 8043618171440365453450) (lf 1071955128611618852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 7305757420083579682852) (lf 4094124085) (lf 4094124085)) (lf 15369789605) (lf 3424567)) (node (node (lf 1008911880453079196) (lf 6051198663690790535176) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1614019) (lf 1135039063399416012) (lf 3408249))) (node (node (node (lf 1543577607) (lf 7379508363183486566428) (lf 1543577607) (lf 1543577607)) (node (lf 7315169293) (lf 8707709956493916209164) (lf 7315169293) (lf 7315169293)) (lf 647183) (lf 16980549845)) (node (node (lf 83418980840616371656237074) (lf 806232304161914900) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002839869819446395028) (lf 8707800032884510294036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 117661972889752) (lf 139654890127552)) (node (node (lf 86322065875085) (lf 12617441340) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 107763951239216) (lf 139100905971869) (lf 139100905971869)) (lf 61029808365639) (lf 3408201)) (node (node (lf 6778331173) (lf 7231862342004387381256) (lf 6778331173) (lf 6778331173)) (lf 98530627489893313900199942) (lf 140203907735727) (lf 13087522846))) (node (node (node (lf 1122313) (lf 806234502379896840) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 6936642382528994508814) (lf 131403519221927) (lf 131403519221927)) (lf 1008921229322191048) (lf 8523849851)) (node (node (lf 14429642887) (lf 16577151002) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 8781587012478017601562) (lf 1368215) (lf 1368215)) (lf 6510272543) (lf 3244301)) (node (node (lf 2080595983) (lf 13288529990) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 8781713131959281877052) (lf 17114341567) (lf 17114341567)) (lf 15503794345) (lf 3490133)) (node (node (lf 11745419399) (lf 8707754990291166740488) (lf 11745419399) (lf 11745419399)) (lf 110514274869385) (lf 1657386792662171696) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 7674539165976971395084) (lf 12416524453) (lf 12416524453)) (lf 1679555) (lf 16174948529)) (node (node (lf 918820095354028164) (lf 806241099718197260) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446953) (lf 7305793436785970806798) (lf 62126769446953) (lf 62126769446953)) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 12416458905) (lf 1112496871106445348) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 8781532972581023940640) (lf 1531963) (lf 1531963)) (lf 8634112179769926238370) (lf 3326235)) (node (node (lf 53328528777241) (lf 6051162634893771505672) (lf 53328528777241) (lf 53328528777241)) (lf 106115557105825) (lf 16040943843) (lf 3285391))) (node (node (node (lf 9463472261) (lf 131954281152576) (lf 9463472261) (lf 9463472261)) (node (lf 892965) (lf 90169349013516) (lf 892965) (lf 892965)) (lf 15906480325) (lf 1859795)) (node (node (lf 10403094675) (lf 806225706689396750) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 90169885884436) (lf 33538661720085) (lf 33538661720085)) (lf 15101255893) (lf 17114718399)) (node (node (lf 18143888236557) (lf 936847140595564592) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 7674728330355460833316) (lf 35738221977629) (lf 35738221977629)) (lf 16443613413) (lf 3375425)) (node (node (lf 303139) (lf 7674539163777948139528) (lf 303139) (lf 303139)) (lf 1613893) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 2617368583) (lf 8855446060660679245876) (lf 2617368583) (lf 2617368583)) (node (lf 7449485359) (lf 107761535320076) (lf 7449485359) (lf 7449485359)) (lf 14027448463) (lf 16443416757)) (node (node (lf 7822122132367603810436) (lf 846775146168942612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516135) (lf 87971265249306) (lf 516135) (lf 516135)) (lf 745555) (lf 3195139)) (node (node (lf 103914654638229) (lf 1062952874139287612) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429913244) (lf 8707755012281399296048) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16040911075) (lf 3244363)) (node (node (lf 810740302977712260) (lf 8707601867903835865096) (lf 810740302977712260) (lf 810740302977712260)) (lf 8486430125394151096454) (lf 9372026984762366017742) (lf 13087752250))) (node (node (node (lf 9740205152082650513412) (lf 1112497968739041288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 6936696425724523053070) (lf 131403384938639) (lf 131403384938639)) (lf 1080987069898653896) (lf 8255266875)) (node (node (lf 31338296188949) (lf 846764694902824992) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543157) (lf 6936714450018637217824) (lf 4362543157) (lf 4362543157)) (lf 8523571231) (lf 3162383)) (node (node (lf 88521357615255) (lf 1071965574978715718) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 8707800059272789360708) (lf 12819226783) (lf 12819226783)) (lf 131956832239816) (lf 3318163)) (node (node (lf 26940786663433) (lf 130851011411976) (lf 26940786663433) (lf 26940786663433)) (lf 13490512009) (lf 132507192107217) (lf 1080971125033140276))))) (node (node (node (node (node (lf 548871) (lf 98966247473176) (lf 548871) (lf 548871)) (node (lf 10920724719606218145800) (lf 7231763265011608305676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1646789) (lf 16175194321)) (node (node (lf 900803497552822404) (lf 9127780360) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410574) (lf 90169483231246) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14430150867) (lf 16980598971)) (node (node (lf 10268893333) (lf 1112503467907874848) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 7231916398394055458848) (lf 8120705081) (lf 8120705081)) (lf 1843297) (lf 3326223)) (node (node (lf 87421577519247) (lf 1112518864292118608) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221944865) (lf 8707800060372300988486) (lf 35738221944865) (lf 35738221944865)) (lf 131956697792680) (lf 3457381))) (node (node (node (lf 1089541) (lf 102266258800686) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 6936696424625011425292) (lf 12416524425) (lf 12416524425)) (lf 1794255) (lf 111830139851395718072385586)) (node (node (lf 1216014783430647814) (lf 1112496869495832588) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080969475564880040) (lf 114358739402766) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 134704470204565) (lf 16980549821)) (node (node (lf 10404369013426501156891) (lf 11006271524) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261234) (lf 8781587015776552484896) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 59930162274341) (lf 3375401)) (node (node (lf 10625756967207516225560) (lf 7674476113383164837896) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 12953526433) (lf 7584194661) (lf 3359091))) (node (node (node (lf 11074117765) (lf 131955757547606) (lf 11074117765) (lf 11074117765)) (node (lf 3288637453) (lf 7305703363693911605260) (lf 3288637453) (lf 3288637453)) (lf 663631) (lf 8121131109)) (node (node (lf 46730922074131) (lf 1112492471583473678) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 8707655917696434176020) (lf 101716973625493) (lf 101716973625493)) (lf 14430052505) (lf 17114734817)) (node (node (lf 18143888187405) (lf 1062947930162167856) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 114360215797796) (lf 106115557187741) (lf 106115557187741)) (lf 15369543845) (lf 3195205)) (node (node (lf 15235063971) (lf 7231844327605877866504) (lf 15235063971) (lf 15235063971)) (lf 7822338331541218279556) (lf 69826438324271) (lf 3391869))) (node (node (node (lf 13355786375) (lf 98417297514532) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 8781541968785162420236) (lf 3154436111) (lf 3154436111)) (lf 62128917192777) (lf 2089207)) (node (node (lf 5838675991) (lf 1062930883906732052) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 103364428267546) (lf 1515671) (lf 1515671)) (lf 14698569883) (lf 3383707)) (node (node (lf 846763051944411276) (lf 1112503470323793988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 8781713125362212110384) (lf 8523358271) (lf 8523358271)) (lf 131407143526599) (lf 3211601)) (node (node (lf 1026919682362613892) (lf 8781442887394336833544) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 40136939708425) (lf 9372022478413690945710) (lf 15033524320)))) (node (node (node (node (lf 1138821) (lf 117657945423896) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 8781289767206029213708) (lf 97318121824393) (lf 97318121824393)) (lf 14027399305) (lf 16175177937)) (node (node (lf 900812294652502148) (lf 806222408020246540) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719401) (lf 96766553096206) (lf 3288719401) (lf 3288719401)) (lf 8043744303020015894674) (lf 16846250171)) (node (node (lf 101715631349909) (lf 16577200160) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 7231970441589584003104) (lf 12953526453) (lf 12953526453)) (lf 1843361) (lf 3277077)) (node (node (lf 855771900802154638) (lf 15838666860) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11806208974138999439392) (lf 129756331606096) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 7449960547) (lf 3424615))) (node (node (node (lf 4630585349) (lf 11677925422) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370914) (lf 87970325725196) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1925315) (lf 2007251)) (node (node (lf 927837190347636870) (lf 9395658764) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 417827) (lf 8781713106670514438158) (lf 417827) (lf 417827)) (lf 5839052823) (lf 2089087)) (node (node (lf 6862900449933387776138) (lf 1062939679261089828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 7305703376888051138596) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418382180388) (lf 3195179)) (node (node (lf 864779649745649816) (lf 7305550239107557474312) (lf 864779649745649816) (lf 864779649745649816)) (lf 581699) (lf 9298240007368016167116) (lf 3539315))) (node (node (node (lf 13221798021) (lf 131956831289446) (lf 13221798021) (lf 13221798021)) (node (lf 7315267597) (lf 8781442889593360089100) (lf 7315267597) (lf 7315267597)) (lf 7449731143) (lf 7852564565)) (node (node (lf 46732801187861) (lf 16577052686) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 7674737328758622568468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101141145) (lf 16980385985)) (node (node (lf 88521223397525) (lf 891816092325429308) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557138589) (lf 130852890460196) (lf 106115557138589) (lf 106115557138589)) (lf 134705543946405) (lf 3211591)) (node (node (lf 2751766563) (lf 8707583853505326350344) (lf 2751766563) (lf 2751766563)) (lf 1630279) (lf 110621361578709332567638062) (lf 3441023))) (node (node (node (lf 13355901063) (lf 806225706286743560) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 130851279847436) (lf 61026049777679) (lf 61026049777679)) (lf 1513271053890756686) (lf 1693419988264583224)) (node (node (lf 14429642899) (lf 806241100657721370) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 108861986488346) (lf 1466519) (lf 1466519)) (lf 8523620443) (lf 3326217)) (node (node (lf 2214846491) (lf 1112503470458011718) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 114361826410556) (lf 12953575611) (lf 12953575611)) (lf 15504023753) (lf 3342673)) (node (node (lf 11745435815) (lf 7674728314962298044424) (lf 11745435815) (lf 11745435815)) (lf 1477220814650114056) (lf 62129856716849) (lf 16107724912)))) (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 81373255860236) (lf 97318121808009) (lf 97318121808009)) (lf 876635) (lf 1974481)) (node (node (lf 1155085) (lf 806234502648332300) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 103363622961166) (lf 4362477609) (lf 4362477609)) (lf 1531287650685304900) (lf 68727732019261)) (node (node (lf 12416393365) (lf 806241101328810020) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 7674728328156437577760) (lf 12953526425) (lf 12953526425)) (lf 7181492323) (lf 3195163)) (node (node (lf 53328528793629) (lf 5239505895649074839560) (lf 53328528793629) (lf 53328528793629)) (lf 12953575585) (lf 16040960235) (lf 3195245))) (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (node (lf 892977) (lf 7231862344203410636812) (lf 892977) (lf 892977)) (lf 14027432133) (lf 2056419)) (node (node (lf 1812111379) (lf 1062947927746248716) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 6936714443421567451156) (lf 1466531) (lf 1466531)) (lf 14430036119) (lf 14093884496544902529086)) (node (node (lf 8043618172539877081226) (lf 846775148047990832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 103365099356196) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681093) (lf 3473719)) (node (node (lf 1008911880453079192) (lf 81372987424776) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1630403) (lf 1135037413930598604) (lf 3424633))) (node (node (node (lf 2617319431) (lf 8265042151815214858270) (lf 2617319431) (lf 2617319431)) (node (lf 7315365901) (lf 8781496932788888633356) (lf 7315365901) (lf 7315365901)) (lf 7449731087) (lf 16980549813)) (node (node (lf 83418980840616371656237060) (lf 806234503185203220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 129752305074196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123159665246360) (lf 139654084690112)) (node (node (lf 103914386186389) (lf 16577429564) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787683484) (lf 8707746005082144538672) (lf 864795044787683484) (lf 864795044787683484)) (lf 61029808136231) (lf 3490121)) (node (node (lf 55528894308389) (lf 7305649318299359805448) (lf 55528894308389) (lf 55528894308389)) (lf 98531217785703672605851654) (lf 140203773485231) (lf 13087604776))) (node (node (node (lf 40134926082057) (lf 806241099449761800) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015240155279) (lf 81373390077966) (lf 105015240155279) (lf 105015240155279)) (lf 1080978823360118984) (lf 8389615675)) (node (node (lf 1253401) (lf 1062947928685772826) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 129752707727386) (lf 2023591) (lf 2023591)) (lf 8523620383) (lf 3260685)) (node (node (lf 4228112411) (lf 16577511494) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 7674737355146901635140) (lf 12819325103) (lf 12819325103)) (lf 16175112393) (lf 3424599)) (node (node (lf 15503581351) (lf 114358336749576) (lf 15503581351) (lf 15503581351)) (lf 14027399367) (lf 1657386792527724592) (lf 1008889885857701912)))) (node (node (node (node (lf 1335443) (lf 10604183582) (lf 1335443) (lf 1335443)) (node (lf 11342749833) (lf 84671790792716) (lf 11342749833) (lf 11342749833)) (lf 1794253) (lf 1007733)) (node (node (lf 112159649513604) (lf 792710508217499660) (lf 112159649513604) (lf 112159649513604)) (node (lf 105564995961000) (lf 107761669537806) (lf 105564995961000) (lf 105564995961000)) (lf 117112149942421) (lf 16980599021)) (node (node (lf 12416393353) (lf 891811143516471332) (lf 12416393353) (lf 12416393353)) (node (lf 4094124059) (lf 108862389141536) (lf 4094124059) (lf 4094124059)) (lf 1876069) (lf 3178785)) (node (node (lf 53330676293661) (lf 6493884492663606050824) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 16846282987) (lf 3309935))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (node (lf 499725) (lf 8707601870102859120652) (lf 499725) (lf 499725)) (lf 13758931085) (lf 1859763)) (node (node (lf 10403111059) (lf 806232303759261710) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 8707601874500905631764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14430150857) (lf 1148555360443678910)) (node (node (lf 33537319477275) (lf 11811577904) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 107763145932836) (lf 68723839311925) (lf 68723839311925)) (lf 15906676933) (lf 3440961)) (node (node (lf 6644080675) (lf 84671522357256) (lf 6644080675) (lf 6644080675)) (lf 11953868501719538221060) (lf 69826572574823) (lf 3539321))) (node (node (node (lf 4764852231) (lf 8265042170506912530496) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 8707745985290935238668) (lf 26941189316623) (lf 26941189316623)) (lf 16040714439) (lf 991351)) (node (node (lf 7822230218758660702340) (lf 891811142442729492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123072213014) (lf 7674584209669826576410) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1007707) (lf 3227907)) (node (node (lf 103914654638221) (lf 1112518862949941308) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898681500) (lf 114361021104176) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 15504007367) (lf 3260747)) (node (node (lf 1026919682362613922) (lf 7305703361494888349704) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8486466154191170060422) (lf 9372026984762366017710) (lf 13087801408))) (node (node (node (lf 79791760605869319544422404) (lf 936847137911209992) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131404458745999) (lf 7231844330904412749838) (lf 131404458745999) (lf 131404458745999)) (lf 1728595) (lf 114248139091603012690067514)) (node (node (lf 31337759285257) (lf 846775146974248992) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 7231862355198526914592) (lf 3825639465) (lf 3825639465)) (lf 12913288357932333449294) (lf 3211535)) (node (node (lf 88521357615247) (lf 1112519963132674118) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 129755526299716) (lf 17114325167) (lf 17114325167)) (lf 131956832239784) (lf 3514795)) (node (node (lf 26940786647049) (lf 8781713103371979554824) (lf 26940786647049) (lf 26940786647049)) (lf 13490512009) (lf 132507192107185) (lf 1144021520219095098))))))
set_option maxRecDepth 524288 in
private def p26219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb4313475d8f56189a20cc75f08311d6e3ae84188eb31d6c20c47378ec2106239ac75908310b7e39b82de8dbb1cd416f400b8dba002a370c6e100151b7e36f800a8db71b6c0054cb182a2027420f8130976b11445da4caf80860f22614c36d185130ae1da8c2a82670254099412f812a04ba09ac095026904de04a813687c30edc1f043d9876e0f62055c09301552e860498ba08167024c059432b856a0caa35fc6670d7d04c604a8130891f0ee424740a18122028204dc09101350f1e1da83c685a70acc1694b9d8cd22e722b5c6690ad50f7e1db83de87b70edc1ed451d877614721e2c3b507890f361da83cc87970ed41e543c9876a0f220e5c2b7039502b604980ac88fb024c23e409f8122027a04ec091013912ee33584ba815f118c0574365876a0d92656c2f9021e0b1c06d4cab8e8e1baa654c6190dad329e22f8434994b05d4052479f84e60be23bec77d0f3d328e29985430c85323e0868c8e990f104c6434ca180be0ebc37586ff0e9e01ec03e80a5014e0f54073836b03d2324264fc6eb0dfe01ec05280f702d606c264ac063192932761c98c9b84f20a9a64cc51f03f6325e2a98580992b019417c4c8f991e0372649c58b0b9d3246620807b17830c245e04c8f80320212178c2f1040932361f28035191a11b2377c73b0ddd134625580f709a132363b38c8b8de60262644c3e908d9321e08d808f844a0236046800d011d316e02c8c4083cf087417c41df83ce004c0ef40af812601ac13e80ae95b7061c17c4a2d889a316a3a1c413010d089e11382f881071d0c0a580828e8728b40a28ada8e730b7c3a187388e2f1f0c38b4c858b0e161428c856a9907010410f81e699030ed421b83c698ff2c4409e8ae698fb1bac379c7c30de531ee4a9895705f131e61da804f0791181e288860718e131de63b814b027e287a63bca2f028a2b72194c2b5065131d62a381e28f1f1ee43c74c73890e190a3d4c7a90c4d28760228155017a0382385c51f0aa615fa041c13f143902063e1870a8003020c000808098e3103423d4c058c2e3012386c7b10e1931be05b81288eef1ee43bb4c6d83de0a0a193c2b5064d1c5638a87c10e3d31ae0308bd898d3018401e808898cf06a43b787258e761c92632c43518c7167c2ce86428163024c0584c61870e069262fc00d0036078262ec3b5008610241e44c5b888e114c5c44aa3888e2a8a62cc0f701b92a8e22a8aa298af1a1c1934c558776190a629c2c701bd105620a8c1c98a3043404346fb8e761bea627c6010d72178a391c79d0e4531260488c48989b0ed421f80490a8e0f22625c093189301840564c478842106c2b08c458c0a1782621c14118393106014807c8e371e7438d4c3f8086022a353c6a10d4e190a61ec1f7050530ee25180dc9873180436c4397872e0e9c17c4423883a108c61bc2b9056e009261ac56107e60f72608c035182130ce1138113011530c60188147013130be0c1818505f130b60f58b969857013c1e54c298cea19842e186b681b30acc06c831305a5309e28786d88dfb01ec37e87c10dd11d8e3b18418984b1d1c3b34c238df61cec3b746ed8f621bb23cbc7c30f2d30861f589e28f9b087c0ee47cb8f9a1f2a60fc4e102ea049260ec0b70249306e001812498331bfc3a3c7c30e8d305e3018472982b1bc404c4c1397561bc2608c099077e303e37d873b0e9530363a887b10e01302e5d780a49813045404342c1819a0b02338c65f0ce1301e2988642980b10342394c0384762d22600c11b010d0afe15686490cbe0c0415f4bff86fe17825e0c20505be2f043934beb8cae0b52160c2ad05811dce3e4877286a30acc1a8830f0cae0b4a103c30b0cbe081a3dbc73f0f4f1ee43db42d785660b5a103c2070cde1cae39587a50f750afe33782bf0e621ed2371c4810dc61dd424c474183461c8637987c30e411b9637287408f231e943c846e78dce1e9c31347318f921cc2399c6e70e660b7a3c5c7cd0f151e8e3d287a2801f005c0078bea97fb196c16a4bfb8236022a5fcc3e510f52fde09e8ab48e271b8c3894bf5856a199c346864285a30acc16842d585660b525f9c11501152fc611d823d14992fbe599824314692fb6209808897d7104c04549a783aa0812178c78b0f9a1c9a143c9a713460f944d24285850a0bc41434be9838a07e2387c79d0e1d0b3e15982ce864b0ad41924be78caa1ab21c6c38d0e7b0b7c5e0873c97cb011c5d34be382b62f86048804501392f7e1d2839505f12f760488441008e027a3a4c7b10e910d96024836487bb0edc1ee4bdb8122012421f809e97b3024c0574bd7812602b40578089010e03cc1be831917492e9e0488ba697ab0eb4293803b07812f4e30a84788e5f1f0c3974bd184ca029a5e7c45d08ed2f3622d860308ed2f2e30785b2979300ec0ff83e7178f016403e4bc58036004c5e1c22501111d363e0874c97831f343994bbf86e20a2a5dec259177717a41514bb9842e02225dbc0fb03452ed602f80a69767087c0444bb188b611da5d7c6f1175b1f0437e4bab8f821c525d4c7170f861bfa5d3c43b013d11f622e80ae88f711ec20d847c974b19a40f882f89747193c2d38b9a9743118c0594365887e0f220cdc36503360e325cfc6670bb22e760fb856a9737144c2954b998446084417c42fd85fa0cbc1c44b978a261562336c65f0cd9) (q (ReplayFast.packedGroup 6 0x357e2dc85b30d06357a6ffc35103bd37f636f86f49bf714fc68c4df989ea0f526fbc3a9037137d61d482a89be733f43b24df18e0e1dba6f7c7350ec937b6377876e956f08ec55b4deb80b234e60148d389bd31d443b44de388aa378a632c3b718c9379e2b282f89bcb2eb40544de382e602a26f0c0190115377e2cb85e2998f1c1c3b14c19805e11441f38cb718320f0239bccc70e6d04a620c81289bb70f9c0178dda8e8704543a143298d0e0ca26eec1fb0545354e2278d529bb72f242938caa9bb3011421f8d969baf017c22880a49bab12dc1ed4c59805e0efc03d849118b1374e209808c9a63102c6984d97880e365a6dfc4a31b7d3126624837d18d5319622f8c649ba309940544d79826a35e409847c187fa118403383dd0f820f6a6ddc0671b752f4622b8bd086030c0432f4dcf84da2ed26e6c1bd001537266e480d29b970fec5fb4dc9800a01ea6e3c37902691cf637f8717183d152639e83888a6f14dc2a486429b8b07cc2a381ca882b014c20a4dc38056014c6b886eb0dd21c5c5d684149b8305b465b4dbf87e20f1a6dec1f30a36072a6ddc3ff17ed089e10982269b73047c08582f88f3f02b43cf8bd89b6f0c4c1694db5816e368a6d9c5930ec51e7e1be879e9b6301040308bb89b5f10d409a868f064d36b637586f3198536ae1e383c91b5314cc6894da78a8e30aa6d2c2e30319368e0b78da189c2049269cc1471a7235c2629c11718a5367e13f80b09aef15ac2bf4adb88c602b23c2c43d1aed1dd60c48ada89cb04d40c4878489c7138c27284990ebf1dd43af4d9d83d60bc43d54cf3887a33ca6cdcbad1b053666026843d1b2f128c1e347158e2a068a6cac0531ae9364e0898c948bcf178c2b685e69b23045c08382f89b1f361c04c4ca7876e329a6c6cd750346362e391870297e700fc5f94d8980e20be26c3c6f11b0b2eb46bac4551ae910560b684150149360e02f84511ae9360602f845102da04f45d7c0a5175e02626bfc5530b0535f613680a89af704d46bcc3790f0935de2a68d1a9aeb05cc0524d7380a601ea607cc0f013135c607d807a97ef117c5fb4d6f8a7e0d926b6c03d013935ae2208d69808e0272653c597194d359e22080a08e1f1c3c37b4d31887a34c2681c0411a05359641a81d31045358e22a81750151312e23180af185e312a660c4631981303e60783c09ac3166c6afc5990c85357605b8141183d356e1eb82590aa617826acc51f0781355e3ac877a9aab0ed421e84349aa7164c3ac4d5183f601f261dc04d1875353621e8d4c9973165c22f85f91971329622a8ca49a9f007c0f04d4d8a9a31e26a5c5411a9308642c34d4787ae30345da4d4580da11845cb8bd904e630bc1d1811d0371350e27386429a8332d413d80af030a060c6178b9907460a9a69fc51303d61564327878d0f0614aa66cc17f19b134f610c8d3b8096078400f80dc9a6f34dc04c4d3998fa026269bc6f50dda01ea69acbad1a5134060218d009a671a943214d318a7e32ba697c53f080e0d92696c3f307910f36027854d079934ae287868d8db21b5c34086be86f70dec34686be980f14f4603475d8a561e1c3ae4d2988ae3242693c41b0f2310a42d942df8f220b7a692c04d0a7e347a691c27705f13486056806905f1347e25183cc9a3b101c1e44d1b8b2e17fc2d94cdf88ae337a20cc71b083134662cb85f90b65345e6848d158b361664689c49b0942190a688c74b0df60262687c03507ce316c686c1d50781342e30885410b6533ce02184a319e5342621e86110a7e16ca683c04501c13416023809a9a07087c0424d0187ea019c0434cff8a1e1362078c0ed01e2009267ecbad014906c628781b099f719642544cf98c7a154267bc56107b133d6345864299e710241e34cf180ce0092677c4c107b533b62c68758995732ac1e04ceb82360232674c4f70b9d339e1d48ce58c32338e10c82a899c310fc024809c99bf014c5e84cdd8d7e1b5229ac1c70a69336e28784d699b3053c6624cd788c201b412c80b299ab07140124cd3893e190a668c3a9199f18241534ccd8a76153c3214ccb82f21ce2664c5530af932b60258cac998f1df42e64cc5817a04c2661c0290131330613d8bd8997f2e641534cbd8b1a1cd265dc45f197315842f04cb780a60292087c105021e0be229ac5350aba147265ac27b08c602c2659c05319493246029826d014d322602980a698af118403680b2989f1a341bd8326986b09945da4c3382ea307c00280a4985b162c13285ce980b0fec1ee4bf78ac20f725ebc06d0efd2e5e230806d01591f2612d8bb48f8f13843b147c584b6029a3e1c02919211f060308bd68f73111464447b18a1630123d7c59f189d1eb601f8c328f57198c61647a984622fc23d2c14117ed19be3318b968ab7198c2ad45598cc615621dfc3ad077d0f0e1d683c287830eb41e0465f8cbe19ba258c66509611ade33086b687a70ebc1e943d7875e0f5a1eac3af07a90bf61b082fc8f0b0ad462b477f88be30d236ec7b90db91cee3dc87848dc31cec370471d8e761c72383c73b0e0d1d663e1875880171f0c00547758efe1dd23abc77f0ead1e1e3d287868f3b1f243d447998f921f1a3c1c7c90f0519fe3ce867e8dbf1ec436f47518f621d4239ac7c10e691b6e3e086da8ef31f043cc47618f821de233fc7c50cfd189e3d786268ebf) (ReplayFast.packedGroup 6 0x15047afc4130b0d3d7611f89509eb703a40c74f59846a24fa7abc4591d8d0a261b882889c331d9c7964df99c3237e47444f55843e02327a9c115011d1d0e01f8742977301045dc436f829e060466a836f036537f615882af006a37f471b4bff97fe17720d6c411011e186c11281ad08f53d460c0839303693b5e0258ed69e9f0eb46084f4d88960eb415882af00a60fac017846d0dc21dba156c2b1055a3d2e07d80d0995f0fd4657470f8e1e03427a4c0591cf53d1e22283e91d753d1661284689e87054c1908181025d3d0621c861508ed314601f8c509afb112c5d68d7c9e7f36e40454c0180c2300279ec04308162f0a79dcf2d1cde36d279cc3e517a93cde098842701593cd62068ec69e6709646444bd388722f4a64fc053193d3cc65cc82a89e5f01b46e54f2d888e38126d7ccc506f236ba62ac3b918a93cae0b580ac9b6b04ec6da4f29880e3132793c0591ae13c960ff8ede9e47356c3744f21889217ac2364ddd84b2377278fc4bd07b12ec63058bb09a3f013468f4f1d887a0fc478dc53f07890f3621e83cc9e33010c1fa83c69e2f1d143a58749175a1bbc3b480a700fa0a4c2364db3875a36ca78ac45501493c4e286847a9b1b018466045e582e636322efc5e50852177a788c441013904a618f85930251335605e812e8bb70edc0388cd48baf175c2ed84349e1f050453643398c960ce233bc1ed0b8219ba19cc5ab0cee0ce434d4f0d860e19c2785c3030c9319243db4f098c8a197a783c65705a13c1611e8a309e07090c58241ad835a0aa26d6c44b1817302c6614bf78052014c6d6807c85ab0c4432d81db05a91b761fc8bf680b7016c02e86dc9ab711446ad4f018c263bfe35485b49dfb2f7c36a47e78fd21f9c0124cb182fe0544658809d0032106c0564c09807e302277dc31905f13be624384ba9def01b401247c58f8a39c65d68e709deb02dc39e4cb388aa32ca779c43b17c53bc628484709ddf0c641144edf80b20fa476f87b89d6b03ec75a4ed380da1db4769877d082e172a776c06701113bae230879e9dd309ec3264def9bde11a20b8c05b02e20292773c11501193b960dc81b500a603dc0b58cfd99fa01ea771c18517313b86225805308da3b7e6f6807c9dbb0fa43dc8ded18b511f6030847c974f00f45d340bf817e05f40984edb86220b3a76cc15f01353b5e16581dc9dab01b45fb454b8a9614e43214ed388c21db43b2877d0ec2140c27f816b095602cc1f082590aa617420d5c1ab172d3b46223846e9d9f09b473b4e0f888a383a706c41f1c193b3602183ca8ab7144c2ad4ecb82e63a12622c46304f63112764c4490bd611ba763c60f087211da268c6f50dda1bc43a68059089e01ec26883d49d8b11242364ec38b1616443ae4ec18a82110468c4d5b80be2eb43a68d5b014d391601783eb077d31266358c491c893afe01a83be9d7b30bc0db4ebb80b20f5a75cc50b08f53ade2a085b09d6b07fc0004eb398260262758c6a90b613abe1cc8215055131e61f98c789d5b0fcc6a64eab8606069a6c4c06f1b113aa621f83c69d4f30cc37841a983521c846184ea580a6112c701ce0300f53a8e02c83e700f53a8622783d49d3f007c00980de9d3b0814395865e9d37120424c4e99827a38da74bc06d08c20f6a67bc45f19ed3a563c187b49d270fac2354e918c36161a747c4490bde11b2746c04b01be007c0f14e8b866220ca720c4511c813a26225846a9d0f053404c4e8580a633f403e4e838ac217841408e8180da301273fcb331499064607481909cfb00bc6558e7b87d600bc03d4e798896029a73bc44b0dfb014c37e80a69ceb230402988749ce718042c34d0785660ae46834e718eca11b2619cbab175a11546194e6f8e361daa607c5fb1c492ce601a8c0e81df03bc0124b2d84ae09545964b3396722d4c1288b329673092c1238b389cdb091451f4e6b889602a2734c44b08d9399e01c83be860319241804e658f4e1e82731c41309ad3986222846c9cbf19a433385dc9cbb014c03e4e5b80de0f7272cc04b01b5395e2f88e269cab02dc7284e53975a2ed2728c73d1ac5393e64a808a982f116c60b4e4d8b16112439a4c0b80a6302a725c03d010d392602f83d69c8f0df41414dc38276370a722c087011207bc6dc4e43807a1a1223ac45d08e9390602f83d49c7f11045f04c23984611ba71ec02900a632240528c4100f60dac072828f03d21f0a162c113058a036a71dc05907a938e661283be9c6f00d404c441581f604ec05b80d30e122eb45d584148d0b110404f45b98c8e19b22d8c5b1084216e203bc077040d1a0e3418685086938d61b686b69c67003400d81e49c6309fc717c185016138b61f2846a8c9b01b42308bd8867f19d435b42c18c9a0c1419f82c09c57143c2694e298be21ee2713c44b08da37c40534e258b2e16d2711c60f1c4310e42394cc782ea138466380a49c3f17fc23185e09c3b37a43dc4e1b87021afa247c48f1abd386602f80a49c2f011c04f4e158016384e0de81c3838607047044e019c020782708c6ed18b1371e6e38cc49c130814704852a9c1f1d9c7024d418c0a3502706c4310b65382e28f855303f615fa704c7830e511ede32f87b7071135c60158d7099a7129c6694e0782aa3312702c50908d5380e6f6846a823b047408482f899fb33f43744d3d8a8234f2700c1bb0015))) (q (q (ReplayFast.packedGroup 6 0xf42098fdb19ad31262098c489f6f17bc3f74f3f82c2026a0ecc1d9057d335e01e8061012631243f08c36983b1d24538c7691e59086e66b821b0f531ea451f44178bd23d7a10dc21f19ae29343bc841714e23a3c3b6877d0ece1d1c2f7821b14ca1114030841317e6286401c83c10a3e160c5f4c55310f9105e0208cd7116e018420b827d04fe087c3e0441788c6335c518821b14ca22dc0308779174205ac10f8be91e7e105c79687670e2e104c5f98fd7143230745104f3f843e010422288b700c20eb479687651f4628840c487c099af1de411b8a2519ae28d4769c52700763d925f9c41317e5379e44e87751f46286a66bc21b046e291c2228a250ef2335c2f58a4f1bce3cb266bc237043e01842098bf3142600e410d8a47088a1de41d68f930ece1db43b287470efa1d341e0851f1bce335c5274de78eca087c209889d075a118c7eb8fdf1435367e0ab813499af160c2c5855307a6172c27c8e4c974b03a417c47c188263cfa096cfa50ec903b6076812c8437018404983b7043600f461b87c0843711840308779043629346dd83ff14e20f7422485ef1d1e154c4bdc76d0efa21f210dc21b0ef208dc51a8bd51b763f9a10dc461076e3f2c10d83fd1891215e1ff87ad1bce0f7210dc21b149a36ec5278779075a162c2248a250bd63bc43b28fa3143614241db8fcb0082118403083ff043e0f6c1ee808b0aa6159408f84c51da61dd442b84fd1c99086e11b8a3108c201843bc83fd07b60f742558553088e1424796876d0eca1df43b085011442086c53885ef10fb164c7e7421b88c201841fe83dd0ad20f6c25b83b71f9601046cf808b04362e943ba887c924305ac66b487d84fe315a3bcc779124224ec43e888107ce25ba43ec3eb07ca21f249dc4611f6d24863bc89830cd619a41f1806107be0f94455897b127631a410f82491241307609d8c1c9fcf1d243b48fe7149e28947f5c5eb1da13f9e3a487690be23b447ecc24914451de63bc898107c6024c1f583e51fb2222c43b886910f60edc0368c37008e092443a4fd98c7e18c41de809300c23f644548979007a31a461b821f123e15447f2c5270fd53f660308093076e3f2c61b803d116e227412488968ef31de47ec8fe51fcd3fa61208b6e9fcf2e141f389f69fcb0f8c7f2803d1fb93f967ec8a689fc7084c2b185849fc339343b241e7841a079a7ecc3e507d61de47ec89f29fbf16347d14fd99fb200f41f18fdd98923f6e20d809e9fb30f943bc8fd914c93f5e03080411fae022a7ecc237148d3f5e10f80611b3e09f45f4c56317d1367e08f8db90eea367a3bcc7791fab3f445c7450182de13842804fd389c210646da4fd1846e2d7a7e6c0bd02aa03724ffc0bd02ae39623bccfcd07d6278c1f5846107c601b41ee85531daa3f444e7877913fd3f4676a846100da0f742a989fd0b1617c47e989cc9c8f2e5c723864c9f9b0f8c2308c490f520f8c2308c4900da0f742b285531daa0eb47e88a4f149a28d451285eb0892162c020821f0116142408f846f0eda1d943be8fa50b9a3f3450d4fd187c61184624806d07ba154c76a8fd1146229c43bcc4490bde164c3bc4fd388921de612e87789fa30f8c230806d07ba154c76a83e3189228bc2c685f1088e3b443b6877d14de3f3e12e85cc9f9b09647e6412d86f204b40c64c4980c200f462447798b9a1de47684fcd8eea02c270fc5971c3d3f2e0498061008230da7e4cb2315e236d45694fc784ee02c41b982a48f4b1e947e3814715b93f1e3d28ab09f8b077c1a882a89a9f00446a74d5185660adc0f24c7f80a2354462f40c19f3204d40608d6098ef025c63b8c7e9f87052c5914fc18476248a7dfc14b1f693ef620f84310b693eee035879e9f7301b45cb81830f3d3ede334866b00da0f82771c6110a8208647c081df05663b8a7dacb11029a2ad259dc23b047e2cea7d9c277030a02aa7d8c23b12693b8e6938ee304e609dc6908faf8746088c1544ee397b202c415180691dc53eb613d85ff07520a92590c449088a2c827d5c66907c13d7620d8f5c9f53113c71d4fa7847e27aa272c0bd09ca33127b2cf651e593e962238fa389c21cd27d0c0f703f600027cfc0fb1ae200140684eb78c223ada7cec2151f093e6e270816f024d2f0e030803f17853e6615c82b502693e5e05681870f3d3e5630784110b0d3e4e1f2846c9f230f947304f8f8436021223ac50d08e92f2e21c8bca9f1b02f40ab804b059603826a1c4e91a853b462848ed09f170efc612cc2508e13e2620f84310b6d308e284844718453e1e61180989f0b0b0c0ef4d21985e34827c1c66b01e60be27c0c6690afd3dfe1cf82a49efb10347a04f7b8bc63de636282a09c3f158470f47798ef21d927bbc45d08223b1a7bac03507ca3d947304f7381d21e7a41cc8250b9220e2785c2cb03bd331e22a8cc69b57101c6d54ecb853a3c2a73ec4551d9530b61f58e7c8bdb17b46164f7188222f0a156c02b05593a1e01c8e868c8f191c32f441580561052596c24f16590b1601f82c49edf18446714e1f84f6387a754c411178939262288e489b2f01346cb4e3188c638c26dfc04d1b7d16760248ea88a6b167429a4f5d885216d27accf591eba150411d89269ebb3d747b6c6111d613dae7b2846c9ed30e741544f678db61ba403e4f65984a0f027abc3f91ead3d8e11286111ec3) (ReplayFast.packedGroup 6 0x39ca4f2c23500d5277e0208bb293af1bcc70c49b98a3e161a435c0471db107de036846107ba19340fb8e468eb701046004737987232c2246c4531f4501ae246806b1fa11c7608885d582b6036a246c06b171d0b3625282cd01bd060e2ea85d90afd01ae03583ad1b3a060c1f183eb07ca123439b800d007a30e44ef89e513723014797864d088e13842a989e704b21c7239bcc0113c51c762f5858b0e6d123624683e507d60f8c3ad800d007a011c435871d0492275a435c3eb13f51d6e24683e507d60f8c60089f300da1c762308b970c9a0f740c28c3c8d2f162c2e6448d87d60f9424683e30d2e00f402382491e5e275a34bcc010d2d12361f18eab007a30020c1c06b1b3a3a3450d8afb0306011c61c858d088e0eb46ed8b310e8a2f520c1cafb143621ac2c6844719620eb45b28ae31bb617ac27087450eca1d6c3b18e4508d21d4438e84910a0e060c5cb8b5b1c7612ac27a8e2b1a0e0444562418399622b8c0b581831a0e2b14088815b1c56136406e848d07f612ea683c0b7024a04e404d4afb846e286e5b1886b10fa2bec61c886b143530e6006801102fe054479b4afb90d632c443e8a1b888e0eb42368765172a2bec57b486b90d6286c61c8047047a2cc261cc86b143630e403680af1c6232c422383ad128a25045718b5b023a13842c68ced1bb61d3c3a28d06987302bc7188463015a060c658802f075a25144a08ae31a4216347d2874517aa0f04598851f03ce3e141208b50943708dc435cb6310d617a40578e3108c626444c6811d1a42143c1d38f2f05ce1b5c61c81b90d72057c3568be70c5e12ec715486b8b7621ac0178edf0f7207fc50d4e8d80d6367474689e300d6381c6ce4ec380da3fcc3264eab9e5e27d2746c23713f6381e01e8413180136767f78a4a980b11846024d3f97921bac37487470e9a341e7228e3b092212ac715458f8b1e3b0a57dc5931f45046602081191f1d1de6030811b1a051d7e1b8828280d701ac7ea46b589fa1cd21b4c2cb1dae007c72c42c783f63b5a10dc07b00fa03dc0fd8e8c80d7086c3bc806b088e1d7c69f82c706d208f457d43699e5a1d9c3a38bd516610b1e3af8b0b0ebe34fc6ce804713c600bc1d680931e5a1d9c3b687650ed21dbc3a3877d0dda1c9472283c10922147c5b286b51d562b141b480bd02aa287462c8d07058e016472684db1c0e04d40c483270c661dd42ed8b5a9d57162c6edcfa315c51ad62c585eb005e0f0429085251c8a0eb407d84931bb635c449f8943000201b423083fb00aa015c28483dd1c9a154c26f85cb0c4e1ad427e8eab0e7136766ce875f1a7e3cbc58584470b763fc479687670e8e2f547c58b2e9fe316ec0e68f2d088e2d6c7c5c02f0ece1d1c1e087690dda1d943a680591d763d2403e82f18f5607ac08082f09bcf09642ef4ddb81f63d245ad4d9d8ebe278a69fc75f16c5290e09f831f1f35286e02c8445005e1d9c3b287690e8e1d343768e4507823aec69f807c8ebf08dc594875f046e2252452c6010afd22561188b4c91270fec1ed476b83f63b7a3afc2370cfe1d7c3b58f2c90fb17bc5ca476b8ed608cc5b8476b805e1d9c3a383c10a3e1da43768c7f0ed61da4376876d0efa03ec5ca8f49089217bc5c5846107f621f42a983dc8ebf19fc796802f039a16ec3b2874d0ed21bb43b3874707823914327875f10d73cbc5c5476b8ece1d1c722802f0782147c248836915ad1d7e22280591d7601f40fe8fe68e17165428485010d6712043af8e9a8d2f3cbc4f9467f846e27ea1b4c04702c20b2c13fc0e1003e0792126c0c70db501ae10d877900d624ec435889511722284455802f0be238a402c8ddb1dbe1d9c3b4889903f61d1c3768e4507823d246b884910a3e03dc4498e8d05960934452406b84361de45368fef133e28940358a35005e149c7b2406b84363fbc4cf802f144a227c44d8a6d0ef20eb40e6806b088611842318a47149e01642848f2d1eca17ac2c58f8b0eda1d943b4876b0a4a148476f8fa309221df43a686ed14363aec71d8f491ae207ac359848101ce040450985cf040a3e343938a430e661b9c1b4869709be19fa035c1cd04363fbc4cf802f144a227c44d8a6d0ef20eb413f8a4f0bd611242c5846d0ece1db43b287690e8e1df43a686ed1c8a0f04248851f0a421c2c028806b00da39ec03e8d71148e03dc0fd8a131d761acc74685cf058e09646f380b08e171124236876d0efa227c44d8bd904b217342e785530d66301452346b3805e112423687670e8e0f04722864f0ed21bb43b2874d1dbe38ec7a485570902039c08082050e4e1ccc35986e684ff086c0578fef133e289444e8a6d0ef216346ce800d003601a40368a470e1602c413f81e71e5a00bc7f887669b3b02bc056870b1b96291a385c5bb039a11146ce85e91e5a00bc1d687670eca1d1c3a68de707823aec10e870a9b3b111401783ad1dbe1ee43b387650e8e1d346f383c11d760bec6ce4e8188c23a027f9c4611c8e07dc6024ff18e8e0f0428f81e09fdf08dc536426384c61ac42e74fed8c9e3f9e5cd866f0f161e0210dc21b128a08dc4c84fdb8d5a1b527e5c4130b05086e10d8b5f04363f2c7ed8fcf04922d1a7eec0610e853f6e10d8a689f97086c535803d130a3f2a624c46318913f5e27081289f9f104c10f8c689f97104c7ee4cd7882631a210dc7790436)) (q (ReplayFast.packedGroup 6 0x25647b49084835f00fc5928985130e0574086839d053e02140d7801900ca018c1be82c505f12a661128a990c2234ee7b489591959333e0288bf2995b08ec5814a9995322ce4112851f1e16090c01a80990de61d9c73485e91ed2309254cc22520aa089409c8a991917090c612c23b16092a66086839d1ed206bc14f85e902d6096480549ed820a090c11289ed1532244c5bac54118be3a324f6c225125e257684089598a823c2a497c2431555244661283c0820f2ce404c8bf70de607548084105820a090c4978b6f12220734025821920ba2a5c4ac86110a823adc7b781e11f0215140e281c717be1a7c3678643096a041c24e84d292b3112c01a895d13da25645578c8b20212446082892f16de00d4489844b122218445ba80990de21bd45d686ed1bba27aa5baca85155f112c01a819507263a4a488cb6f048624444f6492fa0b64204843892f12be26ea554cb3913bb147c75849bb8476276a4afcf590c22112c01a8195155e3a241e0839301322fdc37981d520f124be12189dd1223112c1218035207a06542f48e89155e0f041c9809917ee1bcc0ea892e8727065c0ce8cfc821f38342738c06820b24445b78243006a2aa40e68219020a29f458989c511fa2404225861120220a8c55786f304b20efc04c8e77092204e407b8d3c820b08645b78035152e04143088eb7021e0e4c09c814f01323a9c4dd4393809615040f081c70a8a3e0482e81111a76127471e410f8432012c5b781050a8207840e286111f02112c82e8035021e0e4c09c80990de21bd45d686ed1bb90e4e7ac81cd16de00d44af906e821f043c1c982a892bf112c3a3895520210416225804b043241740e68243006a257c4ae89ed12b24044379874701320f0409c851f20de07846a780f7020a07147678e77195a2dd412c8393199d38f634f864295fb08ec57e4aaf8e8a1d2c5d686ef1bb92aa64888924950b08ec4e9492584762cda489c23b1509244649282cb039a090c01a821903be147c2a083c10e8a1d2c3a48bad0dde1da455483771226273c5928911089638f21bbc2cb009608640ee81c502ba3da480e839d06ae18141bb4aa98432090c5418aa9155e3da283fce690bd237723e1cd7308963a2405280f70a0e1f0a492d07f1249421611d8b00a10718447448507073e1aa436c4ddd9cba37746444bbd80a639742258e69014e07ec5de49dd8476277253dc23b14f5249601a83c10e8e42048418f59210a08ec4ec892508aa4042843c23b168d42163a3844b047641e2841c747048608ec497cb49089624ba840c23b150d2abe2f486051d8a2aba83fc51f1eda24ce121907a925f24cc497901113b941f63088d26a0f708ec5a64a8984762a2283cc9db125640426c9c03f0112364c04650779c92154c83ac4130b0141ce28f8f5e9bcf154c6f350719c8213d46eb505385f2414c15383750bc53b9e2098ee6a0df0f041df851f092234ea836c61913720f02835c27304ee36e2834c06717e5414e13a9052a0cf147c11286191ebd39ce2098e72a0cb055c662506387223252830c39f0551417e2098db0a0bb0acc15b81dca0b70e7c67250598c3a3ae282bc6690b093d4e2088f52a0ab3b5c00d8e8ca0a709e417c4f739ee602b2828cbb50b823922827c147136d41360a589ea9f1710347c5504b97320a8a824c399054d411e5cc85869f4310347d0504587f2116423b50418c364102821c14715794106206858693cb0acc4f2401f806a3c2c1658ed70a3e007c1e08e590e9603dc3778d72a07f0fe42394199996e0664744503d832a39a2387c14701f634e461880050e1d40ee28f8f9ca0731864816472183461c8404c50378c3215fa81ac51f20670fec818c6190b0d40be6098cc2a05b0e7c150502b9e1635663a38d58832b112c3b387650ed21bcc5d686ed198632dc0ca8d72a05303a40904fdb8c5218cc3338fdaa04f18641535025891a1d92811c6191f5d40260a790089d3b0c2c74e50218d2e407e3be876d1e4140761ce829e8b0715442c1501b8036004c0434db78cb636da80cc4e10832357280bc06707bd0dde1bb828a99fb014c67e45df8cce177a7f0cfe11e4140561a58134a027007c00980e0a0231bac37f8e3ca01f141c744500d85660ad41ab500b889639a46f880a8a01302f46564ceb87c6085c67550078cce1b5a137c45700a61bc437a8bad0dda0294053826f00f540160dc80e90369400e3b48f209fef186422f85612006396c7fb8b98a00718647fc50018dae1b647ffc68106fe1afa7fecd43026d38e671c846c9ddb0ffc7764ffb9fea194c2c345458a8a195c0ef4ff98ac216127fbc2790d7a177a7fac5870b0a14642a847c382d606ca137c0e506d609bc3e14ff38ac215fa7f8c6190a2314446384fd5884a107423c4fd180da0f6a7d0c6171d713e3e33086630b953e2e30b858693ff0b2c4ff4f85927625da79bc1410131312e22985008233018408c8c4a9d670aec0ef4eab8826277a746c1151a0538ae28786d68e23040c38887730931316e1f38c5a849b093403d4c538096314a3c4c5130c9e1b8e29586e30f11341e09e8eb31a0d38661dd81c7004916462c884df0e69376e2838e629a0f04f46d14cb183f639ca61ec2c306351a5e2248696987313647d085869767154c7a349e5861e0be2035c06b13ca2bee1218b629437275c04c49e7843e) (ReplayFast.packedGroup 6 0xf043a586ef1cba35cc0fd80c50dc2073c59b8f6916050a7e0298d390352007c121828d086641f40a0829f12be14345e9429f827210e468d86110b620a7c65682d38432410214fcf691f5e0e7410c821117d60a941ab829f06420a2a15dc01f136e041c0d480c90c22007c01a82bb0a3e15041e08b390e961bbc72e81fb05a63da411d904315650b4e7f88fbf15910aee0d484390c22007c2d88d1b04760aec0d682190a8a0b4a15dc611087216cc68d85b11c1a00d435582bb157a08640ef8f8106aa0d2c06087a501321bc45d68d2915b10aee3088f6904322af20d6c23f156d041e0d480c9003e26c430881070a3e150459c81ad028e144454041078c2200d4083823f04762a5c543821903be3da415d870f1501041e308823f1d6229d2064c0c9124a03240d4810711c61844121828d13ee10cc09c814115e2239484340c9820e007c0d488e30f8603244d6890292bf014c2198d391f69240e481823f1509240e121828d00a610cc69c814d15f903260d4801f1f4e090c14680c90866053411d8b37043215046ff8eb6886700d41d6890285a708640ef835108660b4a3e1c107003e06a447189ad137626b43e1895f19591f0e308839d019208ec4ed82190a823adc0ef8d4f054238341aa834b04b204d44df81411ca903263088035075a014c4c381390f8603224d6c611043215047e28eb691ff051c0a68a7c91c7238c11f8a9691c7184455486110272050453c823b11ca2a1a219c2a103870b9447f4107838606a400f843315a63d644db844b11c62ad45578106886710cc56948e584322392083c035020d10ce4ae89b7073a184401a898702721f0c219498788962fdc66181fb0de20a845d68f3292bb08fc56448e58a823adc37ec1df1a9e383480a41c3803e29da0d6c23b14e506a600f81c30dfa186c11282a305520dc4208808d062e0e0c23d850701ee415c121882311ca06b40a381a8835b06b459448e591ca32545dc8abf03aa074c4218bfd106924be83983c08dfb090c37e8b8e924b08fc5b746fd803e1bf411582431652244e4eb8c30882f147c20b48e7a0e62ce237ecc870387090c4fd801f038624bc0298243045634e4594422b84862b5a064c3bf019603246b9822b1ced070e7f8801f125e090c4fd8b8f00a6090c01a83ad051a112c37e8b39182202645fb8dfd03861bcc0ea88e720211bf612186fd073a2b5c0a68b708dfb04e42258035075a014c3e183bf0dfa2b5a481cb391822070e04c86f50dda1bc4327805317ee35cc12681d501fe070a37ec0cb019235cc37e822b8dd608ac00547c380a61d143a58749175a1bbc3b487c29203116481f48ff85c60a2a47ec51f1ed9231e2d886ab1abd123e3088510886727741e043918a3e325a162c22520d102165d6874d20e1007e11f80850722185400f8225020b10441548f4108f61b3c7ae401f8722021421c8615003e041401a83ad0866123c6088b390132124428f86f11a3616c45d6874d118e012c10c8d4f20ba15147c082c50956390447e83f91d2123f64f48d2916d9231e59d8d291509123e21984390c2a00d41d689ad118e23146088b390132124428f86f11a3616c42d9874d1536244c2cc859b0432353c2a28643058a12ac7d484b3152910ce21c8615032604e449282190a823adc6858d4f20fa38347c08545086610bc63b8daf01810e4600f824316e10dde22a8cfc84df397c829401f803e3d4c042401f820a021400f81fb04320844111826f06ee26ec21c861b006a39745fb86eb0dd204e409e8747175a0f041df851f0922346c70685b10d560a7c05e8f991b3e3314190816b1f0632dc162845713290dde10c908084df0ddc00fc01f12b225744dd8105010a00d402990410a3e0f046c28744803f090c49789331e16147c59c8139003e27ea082c085020a09bc0d6890311fe089430d841105460aa41b88d9284df0414137839104322bf2137c105010a090c01a828d0722271453e8b1311fa240421c848f02722ce45fb80990a3e07541378d1b1629123e0428243020a2c4c21c8a7d120223f401a8afd039a150468d8b1508ae09b437e901101ee1d1c83743919fe20212082c085020a00fc11281ad0c3610447548f710552415c76b83910732325411d88f8820b021408282191fe232b20cbc51f19550416082861b1a7504160828243032e04e40ae89cf17ee2ce40fd851f03aa3c2c5824197832e0dde10c8932832f041430d82431ed2273c00f8c24820b090c08281970c3608642888a7a858b383424741978c3625647b48a7a820b2a0c1bb8a88810b04144f68197010906be28f8f64832f090c01a819716de2dc40d78139143506be30880351436064c01a8c77183a02f41e0851f1c1a16c46bd8cc4832f089401f83ad035e18440cb813918222ce4248851f0b620d5408a82c501bd065e1128959032e421a162c01917e5065e3088aa9006a112c11289590c2200fc09e829f058a1d143a48bad0ed23a240cb8ccf01490b1605e83c1077e147c2488e0d0b6204d41a580e0853f08ec57041af844a090c0d78b390a3e3c2c83d41af848604f457b823b169a04544ff410d84762d12042c9ed020a08940d78b6f08960a7c30880851ec62bf2042c03f006a0434151808504b2014405386ff0de61d1c04c83bf02721244647429f8486321c58941af844a090c54c81af0c22)))) (q (q (ReplayFast.packedGroup 6 0x101c2c345818aa616024f6c3110432150430881df1f020acc4eb8eb1047e2c3a188c10d062227b450c8abb1602276448e8a3a943304341f28a19133a2844511805913d128660868b0313b6247455e49ed86220ef403f89ed04760c44510810d047a26ac02c83e513d22862510c10d1352184401d89dc943701641f289e991b235c24eec3e51e5a261e02c83e50ece1d943b487470e9a1bb41e08f471c1601f247dc3e51c1e1d1c68788d98dda29c2188c98706222d1c08689db07d2016446c8a11144603ec015807b0dda400c4ee48d987d223ec6f588d911ae275c1218abe91f723ec47c8f0313af345c4dc4311930e0c444eb89e913db08ec5174581880e16024f4c02d047608f41f48059080e27746b8807d143207ec308853f0b0d277620386e90e9a3d1c2a98a6d0c2214fc2be49d7847629a23bdc16f1b6a13843bd4311930e20d418889c5821a2732188c9c5021a26a418889d58a7e3db2188c033021a413c04c86f30ece0f3c2dd816913aa39844db89eb0bd20af4203853f062221524eac3e3087a0f3c2dd853f1372126c25086110b0e15f410886690ad618fc6af431185ae0b3c188857f0c5a0b942b549c5821a26a4086825513f5231e21e853f0c2226e424d88c6937310f42038f1a930f04344dc89d5167a2ae457f8987146d26e64dc807f14ba2c641f48deb159926e608689f0930f0fa46f5495f80b237ac52d85eb1ae237b4762491d87ce37aa03fc89916f6240c03f80450d0a2e3a03fcb23106a2e3c22080a1027224740ac8af100b20f9c1d78ad3007603ec05b81bd0db61ba4384874500fe03440eb83c0923b08e45b74903a10e29a244ccfa1047a2d1a41ac10d13ed11de206861b08ed16f630c89b887a70c2c102410da0be018479e810d011e16f41e988a68b7b0434047823b12390436086809300c216f440cc3b5008630da40bc427026d16f604789688a2313840b7813d08a6341c04c80090de21bcc3b08fa50ece140c2de8ed08577010c20482ba8867308c61842bb9b72021a0fcc03702920af4068410d8c320894209808d103236e41398510811f3f7482f8d8d03f2023c15d810d07a62902047c08f07c60894634408f877a10cc1f18db1021a225c44c88350c9a41ac04742bb990e205c1e981f9021a0aec82f8a3a85770aec481806112bb08945f6490383f204340138041144617ac77887670e8e419c1e042bb857604345364469816e04a20fcc1f907a7089466b41f983f236340868a6e83f3321c1de8433044a043453481f907ca0f8c046811f0216073415d83bd091e08f415d810d00c222dc7758a6483f30aec08681f9047a29aa0fcc1cd05760ef4209848f011a2f14085811f05760434030823d116e1e7c2308a19021a111c15d83ad116e28c453285090b263f4c51081f904e6348a0fcc3ad00c202ac3ba81f90aa62eec23487670eda1d943ac877d0e9a172c27c83d291ff010482e48e7847229423bdc7170ef6140a471c4531fa5228e11c88a2857708944738c6b04ee09cc721810d057624ec1ff88e28577239c63584130575239e2308d8d044a1844151907d0a622e74472c4130b09238e04688b11b71210e0b48130906b28ec1f28a38904708946e9481980c209dc0558373054d205e1de8432821b0ef40868433882210ca3e1c31b05ae18ac32b8cdc8f4b2b240a28ab08b0708ec498447d827a2bc2221c6131efd0436209810c8697184c830410d990e08940468bc31b620d2c1218035077a043413982770886184482b8db90566242c2c3851f07821d2c37d8c311aca235a221c08d091e36e415986310c7e24c42a888431046075c41a410d844a043430882a2821b0d2c121806117b2110c3268225178636c4387810d184a0a8c2f488231eea32340ea8147157d0d2e1de83e3069610ce23e827308ba3d046d88d8d044a186c046848f08f632142628fd086970f8c112808d1b62018408f810b069624ec230879f047624a21a5c3e3044a3634219861120ae0d2a219c3e3044a02346d883bd1b1a10cc1398277091e36e4318863f173a154430c8580891f19a431486350b0510ce219839f091d0436121810c8e1f090c601448f844a409a219c3e3044a02346d883bd0866123c49d8b970c9a09cc1be82251b7218c430c8ff4891f123c30c8511844a0a8a247c3e3044a3634139861920ae3212219c3e3044a02345e18c871b62184482b843308c22e5c3268fd106fa03a4139811f098a36e404b8169091e3f0440b84671031123e7df8c7a8577089430890571b1a0aea219c22507c6184482b8d8d06970a8c15dc27319090416165804b020909fe6db81dc8413077c6a79014839f085410482f8835b08fc58941a996e2052c594410587820efc28f849104fd03266a78c58818306a430880c1044a041406081a9003e073c06481ad044a184415d814711cd0aee11286111ec232b20d6cad3035a15047b6895c835b06b401a8f6d0a3e0f043a4876921050a7e11f8afc839f030411281a90c22007c64381cf14ee23fc47341cf8c22321c53b8a81028e2aa2083c4451c59032664380c1819206a408382bb039e03042a089ba818310e430888891f4e08ec70685b11a3616cc35589db13fa08640ef845704da123c1aa834b139a030461889bf0de205b46f241cf835218441218035075a0a340298d3908660a7c0a6851f0a82) (q (ReplayFast.packedGroup 6 0xe0462b40d388c20fcc7e884b700da17a41ee85650aa624ec61886f70e461bd438686f117561be43be86fb028e162c2dd8959034605ac05982590ba6198427e86b10ec60ecc00483b101a60344328879c92b3141c7e4898111fa2f7c171868c845725641158433821a10cc1218998886704344d485eb086508ae4ac81ad045627a61218a62845708ac5668a5d12bf03ec03684610bd611242c58c31028e1be437b86f30efa1c8c3b3846d08de0f8c28383dd0aa61a5c2e582590d5e315c0b581a1070632a2115c5eb08920fac0178243047a11b43b387470782147c4af822b1421257e01783eb0bd6112423687670e8e1da437680fb000207ec81a83c092b3090c53445bd87c616f247ec77505f209dc05946e397be1a3214fc51f0457086481941ad835a08ac022868500fe2ca40d6822b008a3cfc03f8a70835b01fc11588fd035a28bc59484e5195906b647e807f04560f3c2dd8959053e012c10c86e30359256603f8a2e91fb01fc394c243145d01fe394822b00fe0114342810d11fa27ea48ec1551a0923f60228f3f021a27a2394c22b00fe1ca408689bb00fe257a394c21900960f3c2dd810d12be090c37189fa89a31d1c08242d58a8216640f081c51aed01fe16a822b1bb20b54115807f008a1a1479f8b7f065709045b442d5845623f444c82d5065623f411584d10e5224ca268c4a3080e240c2a3891d09a21d9c3798cc304aa06a2268c02907d2113c790846b0352141c2688cc2923b2cdc12b8b4c865723f41158899045623f448e87290655255611e8a3c92a3151c481491d9206151c51e823d04722952481c04d0946101c1e548fd845601fc47e8a5d12061394489c23b167d240e03f8a5d047e2da247eca5d11f7090c5bf47c787c6366216ac22b00fe0b543e38913113310f469247c78f8e08fc2728b6e8f8f296c387c54d087a347a16ac07f04560b543e3870f14d11f1e5bd87298432151c78542d596de08fc534407f84560b5403f821b808a3cfa03fc2d5045601fc10d802f07ce23f47b2421b84360cac47d824316990cae51e823d14d9086e272821b005e0f9c195421b87ce0164707874704350cae5368f21043240ac3b3407f85aa0ef4115807f0656139610c895884370b2c01783c1077e041428f84910272086c63e8e36865729a41218b8e85ab08ac19580450d0a139416a872916e208f459b472984820c4611c8b4c85ab011434283e70186113c1d78d05027205541888593005e25544a88b7115ce3c843b3874705aa1d62188c593089e0ebc120831115ed1396195822b008a1a145b784e511322e3a272cbdd04822e3a195c32b1206110c47d823f166d110e529823914790cae2c9802f07ce08ac22783af0656110c1218e0f047e1bcc3ac8b710132136c75b813909ca31da221c3cf0886012c2dd82190dc715040f081c71239110e529824114d90cae0e683e70456030c22783af16de29a41218fc30655106610c905c85ab391416a83c08657304471b8b390de2193c3a68ebb1f5215543714311863e138420c8f9a85ab149429084e28457043416a89cd05aa2ad4115872905aa0c445818059005a113c1d78593037a110c3e3832b15b91f1e0ac8d671651110e16a8729160608e4588432b816e1b843e3431185aa1ca411e8b0285ab1ca4188822b14fa0b5454a8aa907d201641d7802b1ae21bac19581bd001608e405b8bdb16d22bac5bf834b82b2359a195cbdb167d0b563948a7d14362a2408689fb045611040508611021a08e44f5834b1d6205643548443073e0b542da827706b2166c1954a1b86220f94394802f14362af455887b91dbe1d9c3a38d0c95630c4454cc5e913bb00bc4ee4a7d84561ca4188810d14fa2a641f48a949533043411583110e522a6453e8aa997b62b3254cc10d14fa17ac5398a95821a2f6c4f84a89821a276a53eca7d150b08f455e4a7d87ca17ac5398a7b847a276a539c0590f7237b46b8472984561ca45ee8b2904561ca46828a731a0a0564538c241162124760e2856b206d1ca6086891d136e24741158bdd15ae0c441f4891d04563ca40e685eb1e421d9c3b287690e9a1bb47a38fa90aae2b343a383e900b20a340178e451cf60f0476f81010a4a081439487731d352476115831117ba247408689fb04560c4448e8d0514e229ce82d816494e33414086815913d309044f5491d80b20fa44f44311862208ac48e8bdb122527be248859c923b0c441de807f80fe2d1a489c07f16790c461158bdd171e416c7f4422b845629a41158835062208ac591891d15a50c46188822b021a244c51b89ee9227244c115831114e2151c5bd4a7187c60864818491386220864115891314322b2a489cdeb164608ae489822b12bf04344d4422b922608ac4af8a1b142d257e517891384560434188895f136e0f9448989c492bf0f94121805912be34e44d68ad692bf090c594854112bd268e3b387690de61d1c3768cc31c8a032c7a4495f8c223ac411f8b10845708ac188895f021a28dc4d14a15843229d24afca7104560c441f48a73146e297c4af8a1494eb101c8184a738432150430881df1f020acc4eb8a5c94e308ac51749ed8ed21ee2115c31113da08ac0868a3713e108ae1f48deb14e20fa46f5822a94e308642a0861103be3e0415989d7159928de10c8a198c3228624f6c9ed1443090c5944a198a8e) (ReplayFast.packedGroup 6 0xf941e08bd50a3e08940f189288317112c5d681730122375c65b88f1090221c2091c8b105d60bbc091818b131a1064048816d089611f45d68dc11bae22144b98481807a0c8a23ec0910dd21d1423e8885007a0c8c4b98bdb076225a479c892888fb014c07d8dc3082a39ec1f184910b3a25a220cc16d0c7618c415a82b308fa00f440e881b11c23cfc356841912a511f6470888502da112c65b8bad0eca3cb41f58dd912d1106619b882086b3011c20c43558eca3b2200fc90b017211f400f88b111960d540138035006625a4240892886ab04f47538098803f11f44a0890b0172007a189c1731195007e00f831306a723cc097c2eb05de0ad415c818f025d0c4e06182ed05d60ad415c816302d20c4c09b841f06aa0a2c3098fbd06a60a921aac5ff0d523892189c2eb05de063a162c6a906b1007e00f88e1058a1f1c4b442c587d622141f28313058a23c2189c3e5012a0c4c4b9401f803e0d54442896919e62382240c2b7056615340f24355818222c200fc01f1196014c458896906aa238200fc481117a007c4474481805e22c455783ed013111f605c890b1c86120425888850986390c44285a31196014c23e8d748987130c788850311c20554479450389863c4401782b7056623840b088cb12a6112c0b68e8503f608e40ee89288987011447044b18902390c1f58884890312041f18d6f12d112064b48e430902221224bcd850ec912064658e43009202441da8c3700a211046ba82ed05de012404883b5186e01cc02887010dda35c46df88e088fb00bc1f583ad00a61bfc38087470dda39141e08e7b1cba125406380ff1c2910ce15b82b318e90fb6014844b0de21bd43798bad0dda1d9c83f43b387d603021d8c21711fd02e605c890a86ab013415982b90052128c06f80e101ee04e469b412187d62fe2067c2b5056621c443a887901770af418f88308173250423282eb05de033c0c68cb5172e264c03f8972801313840b78509088e00a42888d07027a002405d80b919861bc437b86f317561d847d187230ece3e6c28085030cfa069479683610d6e0fa43e787770961036e13d84630b2e17fc2f040cf8a1225040868355076222c406d80cf11c205545f0841f1f31033e4428509088e0b8417782b50566030c07d81211022201c40484c90986203440a880f019e194424083010f6a1efc3b986e5092e0bf46338e9281b7221417082ef1082036c09088e101f6202a06dc2b30572055450e80450996036a1d8c10d110a142422382b505660ae4014846b0ece1dbc3798725186202644708139029633544a9816b201a0e0c0d3823b01ee39644944355821a221428484470126119431d82eb05c20bbc1f183e907d625cc4b483b71d2e01b476a8c370d7e264c026804901a6048447088b1131a03ec618814713721bc437b84bd0e46164c42987f70d6a068a191c2b705720edc6784313876e0adc15c803f19e10bfe06e831301c10b2610c85411d6e0d540ef41a18a82161a08bc13d15dd034e06981a081db04f416440d381a6045c17f850900da11841f983dd0aa63f441db8093009a30dc49d85eb0892162c76487670eda1e5c3be86970b9609643578c5701e615942af804d0bd6162c6df84a3120612cc20f84210a3e150c2b685710b5a190c34a8693054203b41bc89e5031a04ac07042ff848604344d4811704863fac52e85eb0eda1df40368c050aa61a5c12c8c5711621d9c3a383ad07d600bc1e0851f05fe287c0c4846107f63f4425b893b173240c217fc58b0259045e0d68b85022e20d2164cbab091a00246d1422b817a0c8c6cf411794d200a40698117045611f404c86f10ec211841f8806d07ba128c02683cb076e024c61b85650ada11847e884b7095624ec2dd8af117be0ec42838c4a845711841f8806d07ba128c02683cb0a320edc04980bd1b8a009208bc02901a6162c08b847d013208ac3784117930201b4230893b0b4630141fd85651fa212dc47e811705fe12f430c82c885ff01b4602856508c20fec7e884b70b7618641d9422b95e22eac115848c859301b423083dd0aca02f47e884b7127623f45ef8c5304460c6c1648ff484570eb40048da315d1034e06981a1835a27a2069c1a10866034a0d0c1a10486285a0d0c22b01a6257c07d806d08c217ac224858b07e60f742a985091d920bfc3b6876f02761df439286970b96096462b816b034e0e0c23083f31fa203cc357893b0b7622c450f81891732068217fc5eb1d921db43b787250efa068c490869681a7043406989f6855b0e7c36a40d395a6034c53441a18c3201b423083f307ba157c2b28fd1096e12cc1f684c50765034e06981ad1709034e229822b028e30c437a870d055a1bdc39186ed0de22eac37c877d005603ec2c580d31a7200046e48f9f000e015c02a865105fe1cd4241806d08c20fcc1ee8553077a162c0d08f8f0b9617341b687330ee2125a0d0c06d08c20fcc1ee85530b1616ec2f481a1034605ac059825909fa174a0d0c46107e63f4425b806d07ba159449d895881a701b4230822b07e60f742a98c310dee1c8c37c877d028e03ec2c580d30b961734357825918ae05ac0d181a10706186428386d681a708ac0a38c310dea1c34156802b01f6034a1f6c2f90b0e1b5418d85470a861a9c16b43b392762f7c1d840d3877a06b41f680d30ea90ec634686d704ee))) (q (q (ReplayFast.packedGroup 6 0xfac2f485ef126a25f45e481970afd033e44286310c8212a400f850f05c20bb4114864105de12ec26980f712e601647a48c2d0dd2147c3a68bb31149033615982b9008a1752054c98d015203342a082b70566033402581e4819b033c06686b4819f033424086f8819b007c15982b9008a1c7205cc44117c502a635880b9015204843e386b1131a02e405480cd019e1dac2a084ee8ed704841d688bb10d2227445484491d8a09742c987670eda1d943ac877d0e9a19462e784f91f5113be3b58776819f1dac24087cc819b0bb405c82eb05061ac44c680a902421dac00f863b05661cdc5ee86bf088e11b43b387650ed21d1c3a686ed077e0cdc06786510f263d1c7a484ef019a20e2277c8d70472237219bc15f1acd02a61768e47075a1f1c1f58877111a21b419b84490b261fdc23784ef0eb21bfc3cd8ce9015113be2c988070e0a1df427785ce900f13c405447f78b261d9c3b687650eb21df45d685cf09fa02a23e3c8850fee234c3e389488fef11247628765175a3244465419587d63a3c6f88cde81731ac43b5898d032a02e23e3c44b00a61f123b5c02f007221ba05cc6b1131a1f1c00f82b505661dac3e680b9065f057c19740b98d6226343b582e105da08a409082b30fee247c46f80b9129e17e415e885a8fef26342dd86b105661e4c437887510f217e415e88368f2711147c987670e8e0efc1e0864f0ed21bb43b2874d075a007c0c980591dbe3d1c71d8f4906121eac0f584af0f263f9c38981d1049a040a3e6c869113a22a479288968ed71ac44c687c70ed5125624a8fe68ed70acc2a08ec103be21a43b588a88f8f00d424081950a821dde15981df03f608d443b8edf12711d5679782811975065622f859705da0bac0ca470d81260adc15c83b71ded1bee25d8cda8d6b120444b46b1931a390c35886b5112e1be6118889c8d6b1204358c2b306451a5608d841319fd1a4e5f1809d02a202ee49488f312a602ec4704651929e247c46f80bb11e11686086806a85570ad415982aa804f009c4c64583887e11f60a88d6c804f10f4013847c86af10f41ab40b9817224e22a6c4071a99033e067886e896324dc46d80bb11dd11f629f8d1c86af14fc69642c5803e0ad415982c4804f0124027847d004e223c11d88c085570e741ab4027855612c4013804f0b05140e72084f508d5009e21e8dfb009e010c013801f09020ad4159839d06ae04e404c823b1f621bc469a887489630aac0278049116e225c29f82311eda2272155c049116212c423e804d009e009c155823b1182219c46b89190896053466186f10de62eb4644825b04da24d428183e91941140e027800d0efe247a258c04f00860124434887504a221e223ec47d0086013c02484b110d1130e21e8dfa896308ec43a447d809a013c024847d112208ec46b447d88fa0124258804f0986225a05dc2b5056602ea261c01f056a0acc4518231113a0b161ce82c48963013c00f84b1172e05ac0bf823b11da13840a0902f188512c600f800d009e120429f8d0920fa02b42c4817f0476247c47683af1f4a05043788cc2890308d411d891688fb013c0248583116d108e11a88b6866f097419b43ed8d7e1b4a1d8cb9f0b090e1e0178986866f096c46941958bf63a0a00fc01f032a22c200fc235003d0c8e2a08c82832b0c8c19b8195125200f415b82b30a8207920cac01f07da0c8c19b8387032a0ec448d891f126223041aec3e500be0d721d8c03d056e0acc3e64387807a0184211435d8be2096c71343378462007a197c6a906b90c8e00f83b1003e0a3417582e108fa0eac1f6863b0c622f741978905129a0e1c191432f97ba007c146846505da0bac035828105da0bbc0488047090230dc00f828d17ba1194035807300a20bac170847d07560cbc1f5887310f221b41c38336865f007c146846500d60bac17083ab0c7e18ec19784b104b6168445f88c511a20e1c2f8860110790cbe15a82b3104a209c414832f12b6395c46244b184b6097446986011975120600e80470847108c04f447d808e0acc15b81dd03ca007c2a08579065a0734159847d0be2263223ec851057e20da1f6c2b7056601241f6854703c910661f48a7287db007c1d8c23112510e4e1f48d70866f096c41443238d5a0ad4159883310760cdc41f4123911a07fc49a40b990f607fc48f401f928202e4485801f0245065604884808247048c465412f89461672091c123025e05b409e8dad0329078e1f280c083170e7c356412f825e048c0c581958486222c1d885828317112c01483e9032a0fb42358393198504be091812f048623da097c18b024604bc0f186f1175a365444241e3827230c4661886f1116055c12b88788317048c0c586f103c6025409781390132009c01983230762247a0f1c8f704aa0ec4476418b975a35d44c6800708960bac17782b5057223cc0c7813709b632f2091c63f0c6222c404881e3024600f419183b11b0a014402f8819186e25e448f85511fca258a091c12311620d4c0f18091056e0ae40c581591b0a014402f805310f6222c43c83b7004a011c12988748317048c458818b03c722c409186e90e12078c1a9813911e622140aa815900a623844a98d7101f600ac1f183eb12d21674626849112520af406b41e38e8a22c40488123007a0c8c479812f02aa2f6c15b82b3131a25cc47089690072) (ReplayFast.packedGroup 6 0x168c01382b70c1e248a211c237056e08c449842b7856e168c5ee80270c1e08d445642b7856e025c21142b7856e0acc5748579116e0792574c2b70566077445bc047046e22da211c24f0845225e12188968aef15b42bb80a895b7011c6a84abb87d63b8249ec02712792ae60af8ce08b3f1dfc00683f319ee10842cf83c70792121c651438f87d600bc029844b0b4e11b4713883d1dc21d940f48309175a0e3c0528727156f0dac072873295670fac41e4ab180a630b2557c61b18e12aa65bf82370486291254ac3b5077610bc2a8860d14fb0ed420e85b50aa125e64bc8a73846a29c611d8b30822f2c7c08b8a62841701041054709975a1c2252ac24f161524461f589109457112c1f58cfc91df08dc4774a1d846e292a50dcb6104622d22508cacd028e2c624f7c23515f525f610b897c934f2b5c7878af6907b112c41e479b8f3629b44ccc2491479263611a88ee8417082c4a7498788aa40624c2c21f12fb317c4ef42f785ee3eea4bcca4b046228f22e1c5c31c6921ce4398a4c92d318342d84963846e2d524b0cb190a122dea4afc4410b5d256e5b4823316a925665a88953829a2b12316c28115b60a0a0e5c62d0395146e28d83fb0ad5253e0e281e0929b0e1c796472b8e562b24573814114a5252651981ad1455020e0418b6e8f4b199c369472b8e56285c0a18a1e8e5705343d243d387a61914395866c92730f8c4f749378236019c1fe8e4a926b104c11388f092530f942e349219b0e30c202dc3ad00b51ec621387b0923f10ec3d8437782e60dda43dc05f08a221ea48dc45d17a5242e0b9880681d3118c03080af010e022419780e91df5140e22587450e922eb43a687690a06375a34dc32d0d3524163068f5e91ff17f471048fd91fa3584352853d0b6123f62d985b50a7a14c471e48f7881e3ae231bc62b0c6e154240dc5bb173905860b08e3e8e3f1bcc47b871e8ef7375c6f881068e3f1d9c083471b8e8e384233cc13d0cf1144628480350a210d5672683548cf330cc3788e988b8f017c24b436d9aba2ea4659413b80b2206a02dc16d089602dc09d85091b6a30cc7e9877b1ca21c6c38f867906da171c38181a31c6a35d407e805b0f9d10ce2af843291ef021437848f1811a02240328db8906b108441a479389d2139c651438f83d20a3c4d3438d83de1e4a1c5c663060607ac1c642d9871e0b641c548ef97e22fba476c06707ea010c6808089098215c480b4497892e3cb2474c3af00b20fa47b348df9aea23766f88ed091b700b40ff8bc68e2b051c564416f82de1c52439c23f10e501fe0c9807e859b012c16642c592760b12469c15519c121061d78d528bdb115c2f645398a722102155c15f0555234605e8dc6918b051c4854631888218c2461c30b1e1122f601389849177114465048a98d721772451c17f172d22461d48c26911f1bfc3a79070911b0ff4604488b8896014c6f98e9290f7178c2ee82590aa6351a43cc51f03f63fca149c05307d600bc1498f4710f21d9c3b287690e8e2eb437683c1077e39e461a8bc90c9e097c7f34879805e0fac1498f470aa6112c71d8e2d0f7213d42f48cb71d0a1bfc0fd8d590afd0a4e02987530ea21bbc383876900fa39e414987b890ef118c0578e311a411c566da8509027603ec38a46978bd61a5a42bc06710ad21ce121823516a521c61fa8067043e151c61f8caf1d9a106c677486f97d202a2436c06713bd21a608d84131ea9219e5ee85a090b701940318db910b32f7c64d485380920d5a420c1c70ace10ca41fc5eb07d609b4713483d88da37b46b94839880e161241ac59f1b5520ce1d48619184d20a60ad8d04904f3304034827b0c0a3f1c825482587f63fda410c02f0dda1d246868e5c903b1dfc0068356903711141f48e02903310445e6481597fe0a02408c3e71ab5203e2558e62901b116c3d8471d809a1c72405c403182d20261fc8c16900f115c6e846178822185c78947f7981a39023e6cb2d166506461be81908f8f006c00980888f37091c1278b4c8f270df47c1477794b2017c503476b806a34441e14741888211f238ec40109463202115c4e904551be60188c4318263cda35ac1470e8230c2126c02b04991ac613d8cd08c83019c1ee8571011118fe37f874f0ece414473446318d52303a2eac02f078113be2f7844908dd12c60ac8d68890305b46eb40eb80960b2c0f240e981d203ac05644338b321472197cbd906fa02b2162c4611f71065e0298f14824738747a340cf809e086421940a980da11841ee4027804e02a44b440bb88963222054c98d01520b1405d823f12a5023e04780c08177033c09188b1003e359c0ad815f0175048e00f88b102a2359a067c2b3019b08642a081de8153263401386b1015203344a085ef019e2f7445d8ec11161033e11a8940819b221417082ed045217a400f80cf022203344a085ef0d6a007c08880cd07d6120445d81211152111469f412187f63fe2067c88507d60b8417682290bd2007c15a82b3019e0fec09085ef0b0a158409188e9126a216415e848112c20cbc45d412187f617a401783eb05da0bac2c385850a3e15841e089490e8a11245d682831922193446140cf910a00bc1f582e105da08a42f4801f0c7e033c2b581211292245c49c857f0a3e0f043a28bad0e9a414424088c3113a1cdc19b84b0824318fc176856b005e)) (q (ReplayFast.packedGroup 6 0x1f5c14683e300ee0ec40f487d8840f1fcc30c86d30cce1b641d483a50046008400a801d0fce1f5c3f787f111861ed43b98645051a10742128477026e269c18b84c70fc20ec423387d903d2230c3dd87a3051a191415c8206898f133426387e30fca13d474d87d5018640a215cc3b5076e17dc2d28aa716462dec15c8b84934f005400e8bec86530c0c1b08333065126361b08333071125f62858fd492d30f9c7074947805e3a8a297c59b0a5d0bae1d782ea927b00d41e0451b8a8e31e20f9c1f30a3523fe22d88fe8f8701147e644f988be13e2171c2e30f8522ee01488ba9273114c7eb4923888a323248dc02b1e95034e0c980d28b23114c2c84317803a109418b8f7287630eec1db83b0923305d456e480587d627ca400c8010b562012488c65509510c36186864684430884136825d151524065aa825b153d23e6333868118a923d611a8a5891e72eb43a6905091df07c42b548e18fda16fc3fa471b8dfe1c6c38048d78cb61f6a46ac41d002a027a130c1fd040600bc3d883c100be112c2f88e291e9a048c71387650cc61eac1308bad0f2a332c65b47a98bde3e4a3c3c3e508a200d41df8e390e8a0a44729471f87ca1c7c71b431b823a0c6a34ec11b0826392a34cc1bd03fe23a2311c509089b3b241bccd7d0ec90c661368e6a861f113402f8173014a362c63042cf93fa26c466089e285771ea41bc814b0292285a110cb5904b62a82107c2cf0442083c64a82ba859f010c20488f083230c640c840f58f6a1e643b987bb0f0e17a42d286d90d3a1a64187832d0c4603d429580c3059d20f60188a4a859f073416747a99f6a28ba356c6870d591cd611a8ac48e2b090c56a437986f21c5452943799f6a289a194c29d071104ae095837906511cae11e89fa8c4336241f0461b8b2e17e42ee452f8c1a1a7c2d7452d8a5a1884297447591de26343d4434d8cd6135a0c8c1ef069903ae165901301d5050607984ba80630504018819115c500c60a0814715ba00c464389be832305040a38add012e030c01889bf0826186c1238ae10082087c2a08c5f17f5001e5d6858b0e6a001c5e840c58cd619a41ec40318282064441e8af1028e2b740188a7911aa2bdc21c840d08e900c60a0819115c6030c04b861b107a0504578819115c6051c56e850d081a388c214803103fe2b842a08bca806305040c88ae300a620f45788031028e2b74286872b081a10e460b8af917a21c0437686ff12022bbc1d78c5b00f22bac0628401001606f4570472b828220f4578819115c6030c04b860f0c37093c4d34191907a0504578861b012e030c395814702822b741ce883d15e204e41218af7054a14340dc81b51236064241ec8d711c2050447a88f311f204e40a08031028e2b7404b80c30e56235c470891915de248c1f5891114f2112c41e80cb1c71244647a88f3058a3514283823b122240ec570492391e617a44918aeb07d60304498cfaf0589246646b809701861cac470814702822b741ce88f511e604e41f489190bd2248c57589a3020e141c06082a91f5e06d41088c2e924723d447989d69233235c470814111ea23cc3dc89a311f3275c57548eb87421aa461348e1828208d457148d7812e030c12189a691ab093c57148cb8aa63a02462c2911ced23062ff8e24917f1aa44b448b78d3e1a9462a489d808a0554788489782b233822e4c1ed0b9219ba3e3c7490ed21d2c3778745175a2ef20eec2251dcd03662079058811b085c4be87c7011a077432d80d8910b019c1ff808a90eb09245a8482784da18923d8c053089600bc1f58f168ec7122c27547218e7a32ca349c547080e30aa29ecef519650d6621c860f0a7a0d642da440188023532312c3eb00a620843808e788c3f0cbc0c64569805e32ac72e44f980e215a41ee447b9d1e3f9c7a3447389f2324a22ccc170ac23c7a227c411085710ec5e64405886e2032201c463104d0df602c8f2300f90c8e165832286b31a8c32141cf97b201a41518fc7039d0d361be8ba481eb187c312849881df03d40774329869a0ca21a9c2251dd90c4e2258449141d0bbe1f38eba85d7164c2278762857305cc60c41379f4204dc0138980826f04dc15ac2b7081a3ae2155c6f1175a36520c7c58b08ae1d8a09bc981026e250400f8359055608f41208918826f090c45840cf819e321c4a040cf803e260415b88f680672504019807380e6321c45b4073856e101475c403392821a4c15b8897086e00cc03980cf080621d446b8bcf1cea1a4c15b8437179e230423d88c51b1e23e2039c71d112d00ce4428897056e11ec44b8941113a1a4c21b82eb05de0ad415c818f006622fc38e88d506da23ac3d88136806725043498897113a0c4c0398032862704e409e835280e70adc44b8941080610dc283847308560ed444e82ed05de11640398c37009a0ae415a82eb0d26063c2138137119623841b688f2806700cc18980fb0e3a2382189c3130e41227621b82b71139225e4a08981004e1a4c04b80cf04aa225a48bc58d0aa611242f585cc916f007c4c04875805200cc43a489d88022f3a349c6931f42260223dc50d080211ea20acdc312721052349c01f1162012421f82ab06b21a4a211c43917990ade30c82b70846251c45b8917048622740238adb0af2417245bc2b70c32108c11e89468847186415b85a30c1e24f215bc2310846) (ReplayFast.packedGroup 6 0x29c0528e5d1ae609a413380e517810ae623282af835a2c7a14dc4630bf2165c13d82191ef50a5e0a78cd4852b0abc15886da85130dac072838a84c302542748c64845b1964639421188ba3cd206bc02f0785035606b800301a9081e6f8890a83cb0fa446d41db80da19342308259122e0f820ecc02906f9075e129887483a711140838de907ad067e83d8a6c833700bc5594191835a2e2a095c24113f503d61308ede80ef0564788402380460f9c1f289f8804727d41f58b868043089c2c3401d93920f944e54015802a03d403b842f07760ee421286cd0d86064400e85530bba1fc418380230566195c01087ef0fea23841b3812b07120cb40cd86430d0e076a0cdc2e912963394783412b8e7e1e9c0c88f0d0fe1008e00a80770d861fd40c8801500ee1b3410887db03220d9c3f883070676192200ec7f1003a01dc00a86cd0fdd00763f6801d0046064400a80770d861fd43ed87d706ce0cec7654023803a06442b887db0fd60cec0ec40218322005403b86cd0421007600a80770d860644334865707760ee415986430d0e08b433983b7003a1ecc3e587f50b861adc40d87d8803b3c340c8401591aa074c0118021002a00743f380f5051a01dc09587db0566195c47c8ca8825703d43ef87f1060e01dc18087bf0dca066c17e87d50fba04ac3e9819f067a0b620e9c0f50fbe03d40e9900700ee0eec1dc8211026e1a9c45b81d70cae1ab410341d783a608441dc80f5200e01dc1dd81370d4e2d4445b8023002a1b5c47c865303ca0cec0eb87fd0b4e1fea0e9c0770d82074a116c36706c21ffa108c29b0fdd081e5a881db86621f720e9c1d30fd106463ef80f580ee008c00a801d00421b1436780f4828308fc5a8407783221f5c03b8141052e1f7a0a0c1db0046005400e80210d921b4407ac7f502821f9a03bc7f303221f5c0ed8023002a007401087f1061619c43d987bf0f961b9407a83d3040e1f9c03b86c903a71fd40a0c4f70faa13cc0a087e480ef008c0108015003a1f9c0c887d70fe20c2c3f980770fbe26343ee834116a20b640cf87d30692074a103c7f303b61b4436387df0fea0d9c1a0838883b706441dd83b9040e08b40ed87d70fe61fbc3ef83030daa1fc433887bb0f7e1e8c37283290fba2fd41bd865b0b7608442fa41db883a10bc10382890b6a0d14010842d069e04d446a822d00ee0e843f981db0fa62c34526813d15c90a26144822d00ee107400a809f0fe6076c4394289885e10742da4207840e08b60c887d705321fba103c191040e1f5c0e9c1d30fb5081e0c887d70fe61fc43ed83010f661f2c07a83d283e317ac527419185821fcc0c881db8b521fba0c8c07703220b04217841d0b6a235423a41d796e21f347368e7e83231fcc0e6819103b61fc40eb87da83231fcc0f882c107760edc0c88207045a2e7c36a422d839a1f443ef87eb0fda0c143258b9b0f061ed432387f0840f10bc160841d0b5e08b40f881ef00ee0ed4103828900d62d5c5c18fb716f9081e0f88371062a06440e687f3058201dc1dd83b70fa21fac3258295173e1b4c3f887f50cea0c3428787b507561e6434d4191845a10bc160841d0b5e22f40f88077040e0dc40c842958c9616ec3f68b9b0fe23f9c3c182db0f6a19c20c8c1ef085e0074212862d18da397c0c84207845a10bc160841d0b5e22f40f881ef00ee007436a866706fe081a116c2c112f9081e0c8862c83e30b04212842f03e2178c10387f30fea1f643f787ed18521f3c3c787a70cee1fac3f883010fb6076c32d8a9483e30b043f981f10d960074011801500421f643f387f1045a19143f7842f084a16ec2f085750ae219b43f087eb0f76119c2d287a30be508b61bd822d0fb9081e1dd83b711dd07c63f982c10fbe1f643f7829506c610bc21287f10c8a0c1c15c85e103e215d42b8865f1cca081a15cc3070c8a0dec15c87dc858315e416083150da21b243fa8573056e008c00a801d00421fb43f887eb0fce16e43d9878b0b9213dc3ec84f30faa0e343f242c180ee107400a860d0582027c23a414187720edc0a042c1839a15e42b987f30fda1fc43f587df0c8a0c1c2d585130cbe3a5429542b986661eda108c8010b52169c40141d786860afa03bc7f30c321fbc2d48077051a1fcc30c82110fe2191433687bb0f46075c10385710fda08643f7842f077617d42dd88e10b821f641bf86bf0c5629f2103c7ef07760edc3f5857d0b4a15ac2dd85f483af01dc3f987f10c8a19b43da87990f761e8c30c87ef051a15ec2ba87eb0b4a17d42dd88e106720dec3ee40f587760edc16e81e903d60ae43ec87ed0fea2e742dd833e80ef1fcc3eb828d07760edc30c87ef0fe2230c3d987bb0f961e8c03b80f50fea30a43ec85a90bea16ec5ce88e081eb1f5c30c87ef0fe2230c3df86e50f6a1cc41dd83b9076e1b2c3ef82a706522e7c3ee85850afe2fd426784c90cb61f443f182c10fb501de3f987d70c321fbc3f888c30c8a0a3436c86d3073e0e9410387d100ee1f8415c8e9d039a0c5c2b787eb03ae1f6c168865d01ea1f8a18bc7f30c321b6436987f10c8a0a343eb82b91d3a0c5c3ec8425039a0e543f788c30f761e8c1da842f0fda15fc2f085c10bea168c31b86be862f073430c87d7085e10741dd83b5076e2e7c2da857f03a6235c2a842b987760edc0f481eb0fb22e7c3f640778fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac31e88fc88cf104c1f284358c1a2112217ce4314790c2e185802f007600e44e889b5133a058411989d28617023c1858a9913fa17bc4f1441d949617bc537430b87ca3e443b486ed067a0c2c0b08363085a01645e48d7115890c2e20e830b085b08c44f1430b87ca11147b585231f221da437687650e9a38e432783af00b22f2476f8e3b128624fc5b281d1061510965a88bc913d510765988233166d0d8e4ed8abd01f6251a19eca4b147a2f244d4408f811e2c7a16dc40b0a8e161a078c2790545039e3028586811f023c07380f1044a286404780e71a62322c19e80f101ce089404782db1432288a16dc08f01ce34c419e8f0481cf039c19e899b05b6090c4e742db81ce0cf44cd80f1011e0b6c11d89c0868b0f4c27540f186c6090c1a24015802a03c2077c01501dd0f4e00a86828777005421a4025802a00921a2c363011e039c1dd8345081235341e1c23516190d161a28d31048e2c121ddc23513850ee6205854713090ede205854713cd0ed62048d4c86732fa47e542dd80be111437f874f0ece37e213fc21700823aac0ee8823003609fc62f408f96320d8c1f282dd011e0ce21d8cd5b0e890b7616e83628757150445f4395843e15042fc8f5e871b087c1c5c54112090d9e3a3893c86c70cf45174361842e043430885411ede0a8c1058bbe869f17bc1b343498e7a329219ecbdb163e0ce401e83490d0a0cf41a78b1916520d8c82d8b02869f0ce41a4833d007a1a1458c8b2906c62c0c682841301190d26585834f06920ce41b08b0a8687112c1a1438987ca0daa1becbad0e9a375c27d8e4086d7373c6f88f2086cf0994713436387ca0ae21b0c33d163e2c641f2850307ca17e47608413160600ec1e0851f0f921c043a88cc91c910cf619e8a8086bb39c43e4434f867a2c7c58c8a8106ba2ca21a4cb0b067a2c8458f8b1915022cac1a1cc351be21ea219ec0e7138a2f6c232833d0b4601ac58c433d86720d0c19e43459a622c321a1cd3116510cfe05b8938867b039c232833d067e2f744338b1a867f2c2c1188b02867b270c4e78bdd0462270219cc0e713990cce111904886532eb43a683291bad0c5e33485de8583330400684630c0a100c04f84211cbd0ae62818f3881cf0ae411e80e685732ca418b82b909860b040738b1f06660ce429f8611003e0cf448a89d6867308ec500433381ce0b04232823b12910ae6160831701ce2c7c15c802d07d20cfc19987c70672165c308802d00b20fa483e8d5b10f61ba403e81fb03060a8a19fc61100b20fa413d846301b6377c2a98f470e9e1d4c3a386ef00fa07ec15086c50b620ce628f83c116310ae618b80e705822c7c1f482b906660ce4308802d07d21f1c19e851f078208ec514433d805a01641f485b1067a23cc374807d03f60a8c15482590d8a39e438087511e8e16fc0ea884c867b00b476f81d510950ce651980c116390cce50080c114fd0ae616082b91655093601687670eca1da43a386ed07820efc03e81d104990cc60a1853c865313d471d4317862e34bc5944317963e0b040738317165200b41f483288537005402c83e90eca1da46ad829b0dda109c2eb807d03f63de2194c4411a36147c00f8b19121e0f04201850315010c5e58f82c101ce2c642328b2b035a2a041f4831710421c0218bcb2b035a373c54040e781ce2c0c51b82c085b71c3c4d6429b80b22eb43a68e791bce3d1a0f9c01f04cd039e58c80e703e60a6a16ac44507d20ebc3dc81231ed638e476f87670a2614943d58ced0f1a120c26f879c85371ca459441f39606039c1608b1f0a8218441f481f30207040c4d641f38a8241f430882190b2e073c06082a31402060c43d41cf85363ada081c04b0205039e0738b18837709ec23181ce81cf00bc58f82c105aa039c2f48b03008e0fa423281bb0b7606b42f58a8305b6040a0ddcb1f05820b5458180e70bd22cac10c81f3165200bc146844507d224244868a810b1a0294749821903e62a04017804700b20fa41d78503198e0f041df8add0a3e021424881e1114a1ba40dd8553128e3d1c07b874f0f86002c0638ab483e709ec1514103843207842bf81f32061039e581828d04322c641f484450f721d943a68e3b0ed21bb4091804700b20ebc0178f6b1c72251c76f851f0612039c0f581e1040a06ec3968713049a040a18ac44507d23dac71c8f9102463b7c289864f0ed207ac3768e090612251a16ac2c11606011c22086111a16086476082d4861b04e429e430b849a0c1e2c886b2860b016422283e9075e1ee476f8f6b0ece07ec28f8e0085fb3dac7f68e3885830b0417e4303814a1ee217ecb29046e2c2a174c74d0b023d1a160c2c1145e0b7611a8b0a83fb07f423d42c19a5e0b0458f82dd0b2e17e4174427d8bf2165c231861b0bc209f40c18eef09a50ba601681cd088a0fa403a8b1916162f2437586e90dda1d1c3a6876907820efc7a38e3b020e147c24880850aa612ac2838a8108c6229426985e103de3bba16ecec116050b0669782c085b7147c16cc3c111e61d12160c2c1163d0b5e0f081a103e615fa160c44507d22c645958b0b0f5217bc3b3876d0eca21043be874d0b2609743284269857a0b5c42a4267802a012441a843f012209ec2318435087e01242038dab06ca1a2c2f340e58d3e34ca053c4d9045a135a052c05308961d943b48bad0dda) (q (ReplayFast.packedGroup 6 0x129c67a41cb8bb21b52074c08f039603a47948047003e171c1f283e912d627c410f823716aa09a413c841311e103a6794801f03ca0f8c1f283e9153e25ac07489f083cb072c023808f003e079410f82d5021a181413488cf04f209d413f8eaf192a1f0216ac01f05aa2a7c4b58c4885ab11944338237151d07960f2860505822a7c4a689b083cb16ec4b185a308ca01ac46688c913622a3c01785f105a9072e04781e5039509a610f8605054507967948ec10679072e00f81cb1d822aaa0e5cf2908ca3b044c88403020701ac5bf408780c2072c081808714160794537854706d60fa44d4821f14ea28720f2ca0b14de0e2452e4087811e3ca41348047010e07941c4823716aa34141b583e320b602320f2c38903ca27c2043c05f010e2e02134ca9f155a0f9479087670e8e09a4185851f078200e453b821b085f090454b430b843e317c755426987ca3c843b486ed0eca1d9c3a3858b075e26c418580591c8a39ec24880f70f86123453c4103839601841348103085b1534536410380c2072c1348a6d00c2072c134854114de282c52e83430206292a105c20b038e15ac83a41038c22040a134cf29011e2f7419e8aaa839701840e5846514de06b4525823714da150411988bf14a5074e01783e9088a3b7c0f582fc83973ca40e585a3011e119413485eb035a074c76887670eda1d943be874d085a3f3c4f8442d96aa17ac22283af07d238ec212c25d08e633b2134c1cd08ca2e04284886700d6041c4fe828d0ece1d94134876883973ca42328bdd03962dfa134c7470e9a1bb413442d9821a27f214dc441087e2dfa0f8cb810bde2d520e5c0a3053601aa01dc03b07ca0b640e541d3835a01aa0e5c44507ca00ec7b5413b80b20fa4222802f020e074c09d87670eca03ec3a3874d1c8a0f043c483d4818717c40f840618186018451e823d03950f4608a80bd02ae30ea1c8c7b50b71083e38b8db48397030c53680618396023c030839107a208f410742a78a121792107c01f125a08dc59882251e7a018c03284250bd217ac5a78bdf054e09e410743d1872208f41e8442580be237a1e8c929167d0e465ed833d80be2dfc043c3e5092d01860e5808f067a01845ed833d010e2a7c086823116a9021e1f28ed280c300f42328a87021a01842d08b31167e17c421f840b18ba167463480870ae215e4260884f108a0f44423433d807a007c23289911556043403085a116c62dfc21f840b18ba03a42ce8c69010e2e542bc84cb0bde142442441f384f60c5a0e5c08f03960cf40f9437781f60dda19ec33d0e5507ce02f82d113b507961f4836a8397072c04781f303ca08f400f846513222aac14d826716fd0796047842d07d2236402c83e91ae207945628dd916a90d8e1f48f2c83e711944ed8b3f125a2a1c5a68363035a07cc5a74363887e2cc42f884191b2e2af2178c5950eb109a61f28059005e04ec7a3807d05e20f020e5c08f03960f942e3808f04d20d8c30283e51e5a1d9c3a38f39070e27ea1b1c465047a0a6e5ca81ad155509a61f2808f08ca276c54381ad169e18144a641cb87ca072c2dd826905350aee0f280850dd10a6e232806b07ca276c5988a87169a00bc07ac5f101e9072e232806b03960f94134c5c702d311940358aab04922a3a06dc0111bc1030e061808f02d2390c0868a3d14161844698805f14ba0f9401d80db14de0f940868a0b00be0894222846508260a6c7c882690e8a24ba14dc7670eca1d1c3a683c107220f5a134c1ad11e6282a0b4c0c3011e007c14d8a3d116a26a41f4805906c6036c52e8407087a365c4dc88c7057605a450b84a104d2294a06dc0db092e282a06dc0db0aa614240e943639352119453781ad067a282a168c3e9092d0a6e047801f08820b4468d851f05820d8c00f82c1088223042ff8597012234bc2848b3f13e22a7c01683e905363a221b1c3e50b8e0f944d8830f805e3d92168c08f08ca0b441878d2f13e22a7c19ec3e900b2125a187c1ad17b62e02168c08f05a20f943088f2d011e1d945d68d83070e26c2185c9b11e4e29da168c3e5075e11940d68b4f13fa1a1402c804515b2093479641cb969e2cc41a18a868187030c0e5808f05a234c452e801f082617e42cb833d1a622d5454f850906162b343188b6902920c3a185cb55167e05841228b6885a317e41688a5d135228f452584070a7e0794374874d19923d1a168cd2f16aa2cfc122863116d1072e06182d11a62072a168c0c305a229744d4841d080e0fa421a42d19a5e072e5aa81af84622cfa061c08f035e072c1688a3d07ca030c2e38a0a81870f94796803b0bf20f943b387650e8e1d841e083bf0a3e14a429180c301ba285c20982bb02d2294c15e88551db63d7a06ec51f117d030e2488093115e22cc22283af0186037450f84e30e161d62168c30b05a10cf62318e5f01d10b46209801f07ca24b407485c7150d03a601e80e8839706bc04781cb07ca236419e41cb811e072c168830b87ca3cb401d844107ca1d9c3a383c10a3e3462168c3e511b20d8a0e5c08f05a2072c4f142d185a20f9479681610ed21bb4122842485a3276c0e5c5f913b906be18581af007610ba06ec06117e6084c20987ad022a00fc05e80df01ba00940ab81cb05a106be185842f035e08c452541af87ca023c11881af08262514220801f08ce17a47af857d0426) (ReplayFast.packedGroup 6 0x27628f8cb080773be466d4039807600e40018097079e021c39b81511ace08f4555408584662a5a01dc0390006025c1e78a870e6e021a01cc097079e021c04e800302a200ec6b382db000605446b3809d19c22dfc1348ad700722d3402f8445075e09f4126846b0a0e327c3a380851c89027611e800302a200ec6708129088a2cfc01783a90a1e3b9201dc03b013a02fc00180e982a2338205fc0e916a9027611b803b8006054467081c1013a02fc5b28b55166200ec0178269158a017c22283af049a11b447986e903aa01f205fc0bf0383000c0e089e30e822d8a0e0c09d00be07041a78b948383017c0018741069e27f204ec09d038234bc5b141c1813a34bc44a409d813a02fc04e805f04d211141d78b5516622b14126850308d639140428386817f06bc15881fd00be0ebc0e0409d800602742c18d2f13f5027604e844116c6000c0a8809d083e02fc2208421083627ec01e844506ba009c2f48e5f10f61af449a409d800611f44f1844506ba000c23e89fb0c62027400885e9000611f44f889fb0b2e0ae401c81511c4a16cc6bc851f084e0ec41e0409d8006054404e42b984d226da042c085018e1ba44a3429d8a1236d47378470841f120410786fe8383093415d4143828624e20dfcb6317ba2cc2001cbdb000505a611c8b508007025c1e78003010d027e01e829b013d000e0018169047a2cfc0bbc86b065505a60018b7f024f2f7419b80ff967e03e611c8b68806f00dc6e64003812e0f3c04380f919ce03e400180ff046e2b8a07fc5a308ca01ac023826901fe29dc5478039016e17c44348305067903fe07f823710d20b3c4f140ff84d208dc56240f9800603e411e8ae081f3000c1d7816901f2162c0968f2081f309a40938a85051a04dc0e080f9150e2d3c4968d4081f301642228039016e0ebc2938f390e8a1d2c3a48bab0e9a1bbc3b481070a0e30b471d8f4700fa0a5436d80f701fe03e433281eb037e15643ca873902ee368409c8df68383070401e810d1db210ba0e0c88913fa35044d84169800609a454282cf0006049c11e8129990e276a093c5a308ca01ac0938169150d049e11b80e985722cc2001c269075e009c001804701d22f7476c8d0515ee264456b8b71027202dc01c812713f60c142f482cf155606ec49c8b94824f09a45ee8ad7016e341409c846510ce070455540e9800609a423280e902522bdc0358b63016e049c555412997ba000a074cbdd15ad000e0018af715c20cdc11c8ae6800703a4001802f00b209a41d7812915ae2d3405b827d155606f427086e111d20bac0fd86b1172909f61d7805904d22b5c5a6824d020e00bc1a4412981d2000c01383af1ace0cdc09c8129016e0b3c13e8a87166e0b0449c8b4e84fb0164094802f016e0cdc1d784e104fa0b0414e81bd0dc20baa14ec3b916e509f61dc8a9682530cdc1348abd04722b22074c003005e016403a844501d22b8c57b8ae1179207fc37586e90dda3b7c3a38bad0e9a1da42f78e4507820f5c1ea810715f2124428f90710aa612ac283827d14f103a600182b108ca03a403582cf155503a6001838905620e4c5438b31066e138459b8143125a02dc001802f00b2009c22283af063e04a463780e9169e1c6443b8e310dda0e9c192807d053a20ea1c9c3af00b200bc2708393066e2d441dcc143016e06f418f86df0e3231ba1c9c0b7005e1a621c4c2cf05610e1e0178059075e0d266e6888e859f02dc01781c10a0605d472280cb14550ac6017805900ea09a42228ad7157a2b145e481ff0dd61ba43768edf0e8e1d343b485ef1c8a0f041eb83d5020e2b6404284910a3e154c255850704fa29da001c003190e26fc1348125016e27ec3428d67066e003409c89eb051a0ebc0e08939059d070602f8348824b2b5c72189b6800704944f18ae304d20ebc5628b63016e110419b8d6d16a204e449c80031c0e2a3a092c1251c0e1194035833713b609144f5412780720d0c02f83af0f921bfc380874700161d4473383c1037a070424a8e48824b04944d8803d0d0a2aaa092c34300be04940ba8ca500061dec38084410a0e1d444fd8e410236203a092c9bf02361f243808bad0ea21d9472081070956376a001c50300be09a41d78175194a331c27086ff0e021c5c3a88e491c82198c28b81251ada04e460f812700060ac405b867d077e0f0432786b2824b27ec4db89fd016e18c4092814313d507f601787b10f9239141e08701175a193c37687510eca07f472e42bb8576041a1b1c249048a2dc219ec67f13c50c465aa85f100be028c4808e27047a0f8c7aa8b3e861708f459f42e987ca0fa44f842db990e27ea16ac24116e50b461888b7084d3025c1e7808703cb056c022809a81d300bc0918edf03fe074a043c061010e03a404781e5141609a44d4821f072a29b416a876505b618142e383e505a10b6e52583b90be23e4452e42d59b36282a168c2db14b909a6030808701d20794505805f05a2023a0f2c061010e03a423281e5021a087c1ca806b14ba151c73941e580c2021c0748445011e007c4d483e903ca09a416a8a5d1c0a151c10c860505d21d9216ac60513ba26a2134c5a31352119452585f100d6106452e8951142d07964d481e506c626a20f2ca6d0bf2165c02c8463012614d445a87650ed21d343768f470726154c50b85dd070e29741e68d55093e))) (q (q (ReplayFast.packedGroup 6 0xedc03042018456334c7c641ed876a01820eac14b16e505ee10f80410826046c6818e4f00ca0e6c161831a823305ec5bf817b0231074611a800a823304645c0417b82f62d8c005803507ca01840e681d504be0a445da86ff0e8e24f428f81d083ab11940bd803883a3002c01a83e500c2087c0e6825f0bd20a445da87010ea241da0bdc38d00c104661ca806082070eac03040c39ec60182043c54100c1002e1e7800b0326021a045c4df05e1002e001808b0016282a045c08b07d2040c22283af05ba0464676400b81860a3409b806100160f3c04780af196a18241d4850f200e1ac410a8c2e82330464744837d0ec9046627884ed02f5040e0018a6d00c2030c0058597020607440e6828d005e0c542f483e502320f3c04785030782147c693881110f61ba472e81fb0752060c1504103800629b4061800b079e023c03081030bfe085c6fa41d183aa030c005806100061e1452e411980060f3c047800b018604647d68a0a8233030c146813700160f3c0478003067a2832061c00b0b76000c061808b07d204645258a5d01eb00bc07a82928233000c061808b0016018402785350a9a151c203869312060f2424d84a11fde0fa403081cd00062504450889b113e284c321802b0606108420d85e90d7221ea045c3cf011e018400189a90082087c08d8413011600ee0318413023600ec34a40c38006282c08c85a3000611940358a5d0232030c00580610006151c20389031496285c2f8802b19623b7a08cc00b079e023c030800308ca10b408c85f9149623ac1198a5282330aec52f40c380160f3c0478061000622d44588a0b023226a2005c00314de0f3c047800b018607440ea85eb079e023c643810300060c7c50541d183aa17ac222806103da3c843b2874d03a2043414681cd00060ebc4d48059024638ec2ab8f210ed21bb43b387470eca162c2f5848d14ba287c676802f1c8a05fc27d8f6b00fa193c74e881e83db043400183e9135107462f580610a8e043410c8003080e26a46bf81228187002c1e7808f0006030c1f28a5d01860fa41f1810300c2151c02783cb079e046c24d8d0300c61bea061c0c3000607440f6836b140907b67908765175a000c61a8a0a83a3000c506805f149a0d3c50640c380c2000c06183e307d21d6c4d440c3800611940358a5d00c207440018a4b0006075406183af088a26a479087650e9a38ec3b6877d084a1d9a0e8c40b0eb5002e0018a6f00c207442d181cd075e07b410183e900b20804146826300f609a40178f49062a01f418488f30e8a1d9472283c11d12193c4478e130015098e0e8831084030744101805907d2000c10083108407000c0f6806104060d844d44203800601842a0844508ca0f3c10183e5050e1ddc5038a45043e17bc5e887050efa0ce2101c0030622017c100c34f149507b62a6806083a3000c5378061079e023c77181d10b4607b4001841d005e0fa403081cd000611143dc8123062a3b7c71c8f6b0eda1d9445788b30aaa155c101864f0efa1d342958e3b0f0212bc25686e70e66163c13141ed80c2153413441d1879e023c030877900060184771899f0c1a23ac11989a0836b14dc1e2417b8fee375a0bcc50f1bed038e2fd8eb0818f0b64556406180060bac0308a3c80f70fa437486ed11e627b2030c305079e0bac0308193036a01ec016805907d211141d785030782031c5d6874d052a0ca45da8dd71d7638ec083817b02f2198c0f684fb0ece1da43ac86ed0b8a01f4337820105bd031e1f4802d0a060f04722864f00b20ebc37487651e9201f4083820103a2223c005c00b01c6031c242871080f706d4182828f079e0bac0308003069229743088407005a01641f4828d026e000c222828908d60ca445a86e907522244715807b00fa1a0407b81fb19fe36a453a4289805a01641f48193051a11141d787650ed22eb43a6829506521bb45da8dd71d763a9403e83a90a1e0a2442f431f87d211141d781230f721d945d6874d176a375c71d85c509ea13ec6f741b5879e0bac030828f00060c4418f80030b7606d41a4c23d03a90cf645c8d40863f0a3409b88b5063d06d630883a90a1e224471582e911d60dec7ff8fb3030a00640db81b50162044440b8166863f350453743118006282a182c28f079e0bac0308003190e26a2175c28f051a111423282eb07ca090c01a80c104760c1402c831503d638dc188807f12d204ec3a3819d1d7e24f42fa8e7b0f421ba439d874d17463aea188c23b05d60a3c1468243060a0f3c0478035062a24cc11f85e911d62cda0f5c3e5088a1bc437a874d0dda1d2475d8c5b1e923afc49e81eb0612144c3278e08860b08ec14782eb07ca2a2406042fd95122a1a175c913051e08ec1468137048624b44eb8b4c85d30ea469542db8c0a09ec18b8d40859f22fc5a842bb80d6283212fc3e5088a3e443b28bad0e9a2ed4724825f05f90ae611e8a34856320f4562428f800625e213ec69f0da909a60018a5c849b142404741fd8a5e190a0eac00314d902fe05f8b6283831da43768299188104a676e87b90eca0a3c7294103800626a205fc255166100e60818aaa8007000c01c8097079e021c43483e3189a0ba2001c039012e0f3c0018087013f0544682403980720fa41f28bdb13e2027c5ed803907ca0f3c1f18097010e0fa44f8811b007a300454f8c870621) (ReplayFast.packedGroup 6 0x301c08741e18122110465384e709d224ec2fc8c071c19074e038804e823317e40f0811903a602ec0488441194e117c2cb8cb903d715840e481f5009d078e1f88e9683c302ec0488441194e046403681c988be158430d83e10d161d8a08cc5f908be165c72f80bb0122110465384e709d2168c0138c070b65043e4af810f0d4a350a087c45f0ace14740e4804e8177043c05d8b46821f046479785f908be165c2b08bff1972043c11d80bb115a17e422f859703d5043e14080711b9502ee09d810f13b6043c00e8b43147a00a40f08a8703c62cc465c881d04b22cfc05d83eb0e022eb437687651cba0a6473441e3803a2d0c1d9881d167d0786087801d1e5e2d0a087c13b021e078c0f0888908be168c01385970bf215845ff824d07c613e472d82f90242088c12f424d903a27c4126825f848e278a126ce1f018107860f1810f03c2093412381d304c5093665c82590c490786087825f03c6043c12681e1048e2a3a131c81d16a9097e797881d153d093670f83b284130f8c7fb420180a2372a0f5ce5f1049078e087813b135200b40f08a0b00a632e42fc881d04b2297473c83eb0dfe1c043a386ed078221e472e41e19e5e043a0ecc4b3180d074e22f85970bfe397c2d18027197615841fd81d283a3372c03781d083a709e472d81d1973204820e7c61f015904ee6dd813a8397019c44641c19b7a0f820d0c01d170904ee721813a833b2eb412d8e6a827704ec00e8b42827704ec00e819c827704ec11285f9073e1aa447281cb205904ee00e813a833b08ec1188a4680ef00f403b417b82f62cbc1198b3482f708e41188b50827704ec51c823f166904ee11d88e6807724dc01d869c825308ec598824b166d046600e8b43021f007411d8a62820f121c254407b89d2043a00ec01d00f60a3409b81070582046200ec1070c62130c001817b16f6041c00e889d000604a41f3802f16460ddc5694129820e390c09d401d80062dbc083844100f6346c28f8e4302521bfc38b8747003a175409d401d879e0f9c00e8a43137905ee0018b6f020e11047218d6717c6054409d8ad306622bc209dc00313ed041e0018a6900f604ec08384e5135904ee0018a690006421a094c0f51bad04660018aa6820f000c49240f582e62462065cc13148503260bf829681870dfc715407b80f6000c11a8b5e810f087c0d0407b80062d7c5348ec100c308c45a34025812a02f4012404f902a1782005c23316bd000e005824300c2000c2a3807b03a228545b14033812a02f41468033009e0b2c1008e190a7638ca03dc0610a9a000a02cc235028100c610c85bc8007002c0618031000623ec06180310006002c03080591d6e08fc3548b6880b3030c018800307d2017c005844508ca2d5409481c10bd211ac4b088eb02f5000e001834300b1000e00580a30006078c1f48061039a250c5b1893f11760e3c1b3405987d203d2001c3e90146002c060800b0e3e04e41f4805f00c2021c0018059009607445b2863f00f61d1c62d8c5903f6353a02cc00300163d642d18059010e1c7c0648ac5029a0b3a064c00b0e3e00a41f483430f0e2b6406588c48007002c7ac85a300b2021c2f4871f02720fa402f80610006165c083804b1a4e07646ad81fb0dd21d14064410782321c7c08389588233165c2f483e90532349c0ec41078b2e17a438f813907d2349c70685b103b207ec1048299056100c606180a30062002c4f881e3001600c4075c23513c5030e00580eb11f6041c0758a9f0232030a083c0eb001623ec075846501862a7c0d68b81039e0182075c0c3051a002c03081cd006a090c07583150bd2041c09d819d043237d20cec13907ca090c01a83cf011e06a407384d112d104ee06183e5001603ac0608061079e074c14683e50016090c0838f2d00c207343b486ed027606747a44107801601840e681eb1c6d03ae1f280c30016090c0188061079e26c44fd81070ece1bcc3a38e371d7e24f409c823f0922147c4f580eb209e074e771808e820f0184018800b048627ec0838ee303c1046677180608187002c08c80c316aa05ee1258b688187002c121817b01860464232803900160f3c7ac80590bd2021c0e88b51151e05340a58145158a023c5718e0d19b105ee08c817a8187002c23281d30b46030a0e9c119049a05ee005803113c6092c4f541198016074c0bd811903a7018423283ab0071048e08889fe80b30164005803507ca01840e68445075e11b471c8f7502461d944d1864f0cc6074c289874d060e3a82126c00b1c6e1bd4376892307ca01840e6805918820a640f5420b8236135a018c0310486002a08cc5a30232002a0f0c3cf049905ee1278b5482331194061c06b049e2a3a018c0c300c2085c50c80308207126c1e34031801600c4061810d04bd030e01881d116c500c603080c3042e2dd401840c3806201842a0821f1e16002c0e8814080630f3c03080c30b760464081800b079e07840a681470062023c0138061043e15040e88b51128a353c7a1817a83c31cd40054103818616ec08183cf00c2046610b80410a82184410581e0820701841da8061043e0464081895a8233002c1f28923082e2ce2073c14715ad030e08c80c3172a098c08c8061042e151c20580e684c7002c08c810d0186097e0f18b7e8407017c49041ed828e2b6208cc203023207b45ca42038232)) (q (ReplayFast.packedGroup 6 0xb414cc2c3048e2d22110c0031471072611081c8845b11141f28f451e71041e0018aa4802f075c698801707fa019c0eb801d18a2041a0a1c0b70285005e0eb801d002e041e287811b082633fc083862b0caa0b5c1f64017807e0afc00b874283af00845b181d705da0a6401082fb000607845ad41d780420bec0018b5b151e075c585827d05da0a6421f8dbf158a08b44f1805301f6338409c85e4845b00840018b5b03ae09f41768299009210fc79482f10bd608b2183c34103490a660108b550042075c5af8b0b00d60a64159c509151e0c1c4f1429980d600840eb831116be2c2c2848a8f02e6113417841d785da00841598b5f026e0b641f8859d09360d944a28f290532075c59842eb928624fc0528a8e85670c3c0108b5506222d7c223806b1842278c54782b3005e17ac790824d1c721da428f849105d50c4616c8b5e861f00ec17642998a660a62183c17311150ace1598b64860b0574082430387e2044425184d88603000c52340439a02019c1fa804285f700845af42f78cd20f7a17ac3eb193d0bc66dd8b6485db00841218a4a85b3000c5ad42b1805e2aea0d9c50903650a5e02988de844f23447ad89fe8427087c442402d843e010408d8d030826003c00d8296804300b411b802116fd081e4bd84ee804308dc45e802d00722e3c0018b8b004227ec0ca82b3172900860018b8b00420a5459481b31b762e52010c00300422e2a0d9c20709dd00861fe811b0a1e336c1588695069a12cc01083fd0236143c1a68695056236ec8348213044e0e5c16b82d9036605745f3402192220b5c67d802085d71bb416ec50f07f630e214bc4d9052e135a16bc6d906ea1b4a15fc50f0236104c34a8e6320360a5e24380ee84d3000c52c422980062de2030cdbb14dd001e16e8006805b00b411b8061025f000c5c5402d805a0a5c016843f046e0184114887d00c208dc45e802d07e616741348295025e2124265881313f62b5c07d8b2884d30fcc2ce83650a66313424d8991169a0a641b1424b8ac209a2016c237005a21c41258231147d092e11b824b00590a562848b28849721c416b41b38dae1a341c081b2805b08dc53682eb00c208dc01688bd049617bc14a424b80c208dc223846f048e1d9c379885104960cb415f883713f62ca45a68cc30596039a175c2eb00c217bc11b88bd052b0a545ca424b84962dc2175c02d0a1e212216bc2471699092e1258a6c805b018411b88bd0a0e14245368b29052a2e542f7802d04962dc2016cb9507421b6471586a11ffe386c62b802d155508b678c8caf07ea0f3c03a83bd1b7e08b443083ef0eae1ef416b42dd8bda13f44034043808623b426082dd195d0b860018a6285bb106c1ed42bd8a1228ba030c061171d06065a382bd15a5038e0c0832101c50a5e21f829680873c6420d804307ea19041e541e180921c340f0406185ba3ca403042df9a2633fa16ec24f14d1013e210804e85b31aec36b42d790ca16e4338830110c60bec5fe885c858709241278a3a85670fec15942bb87fe21b2159c561024215f40fd851f050d0a661d0829885630fec08484b719b508a628d83f309f2048411482e105290a663538c26845b019c25e84cb07be15c444241e1812210fc23083f30b3a0d9403683dd0abe3a5c11684c10a860f4c25e86d30d1207841dd429798ba23b478c4295880e1dfc67b856108be003433584b30afa20d44548ca284d313e40274265819a3482126c02f07d63daa105c3fb1d2d060e02382190305079e49d897e83930a14416410789b2041c10541838a820b5a0a9c3fb049a09a2099c4b307b1038e0a98132812b0974416404b83920c9404a83ba805b0994416401d805a150402580e30306007476081e685270fac18741d583aa2caa147c60d11d508b6335822c850f0fac2b440cd85da0332106c53106b1068633286b2811b010404640cd85ea0bda025c287005a150483e81a1005a03342a085f904323e0475b83510096253c4f285450a6a168c00e8183041a1a7c36786431b22127425a84d285132bbc6198aa4850f0a240168ec1050e00740c181e6851300b42a080e2850f00b42fc8ce2843b2e144028b78841b009c4b641e783ce2d4411a8a5083cf08cc11f8a4683c3199c34586430916122426a40ef81de12ea0c1c02d0b2e117c2fc856117fe08340c182b305da03343aa41838bf2117c2cb856117fe186c72f8541197214e436186c50306078410e81e709721882106c5f90b2e00b42a08eb708be1584797804f041a3fca140c06707fa2fea13ec5091615058e0b183471ff909a66c48dd505f1098e0258095017a176c804424d8cd63eaa0fac27d1a661b520f5c1eb066a3a2a0f5c831067620ea08cc06d023202a20f0c6d90d7234ca0d0c5ff04f21af46ef40bb8a122732016c02d01760682087cbfd06bd02ee05d845f0ac217e42cb8bff1cbe07842fc845f0b2e15845ff810f05da1d520f0c28d026e074208cc4bf07c100b6016801d02322d0a0e4c691064d043e0e4810f03d507260488441194e01b40f081c882771aac321402d817618c408c813b003a27cc08c801d005a08c45ad402d803a04640fa802d0176110468d851f154a130c5bc83eb0f8e0f020fac119017600742d18027058205ea0f5c0910882329c22f8597197217e40f5410f8122110465384e709d2117c2cb85f91cbe) (ReplayFast.packedGroup 6 0x118403680031f0a3a041fd85650abe3a5c25b84b3195a059c28f829281c7038c0ed40e7972a11240bb8b29005e0fac14a8e930ece1bcc3a38e37027206a40738105033d05de0018b8b172a00bc1f583ad11462e5c57b816b09c2164c11f819f0df212345b88ad70e8a0c12083c10f0022002409b810682cf18445ef9047015a0e040d8412785ca0b9c2878166820f29b43088a6f020e28bc0018a6308c201b445a802f07d63a041fd85650abe3a5c7b284b70966147c5ef81b1208e02b435d8e1a820f000c531802f07d60eb40c98593020e1ba43a28765077e0f0476284910a3e045e2f482dc821f00241f5810f01820b82087c00907d60304008800907d6282c53680530242043c24b8a2e821f0a3c22140118022090c170401180120044087824314dd043e12183eb075a11942c580d31e421d94083ca2f1146123450f4011848629bc0048243062600bc00883eb0bd60a7c7b5401184862552004c01100122d52008c0090022041c5b1800310a62d6a083c00900062d6c008843f047a146c59840118012292c0018b5b0476090c5988ead16c50026004801113e1040e0b986228023002400880b281ff090c4d240b3800627ca008c0090166004207cc58b0bd63b243b3876f0f2e1c9418385ac81d308f41208b36816710fc28d8a7b10a627ea008c1370012004414b89fa8023090c4d44009801200440598229026e03a4083827b0c0a0c5c13340e99bb2000c568800300a603a404780fb082a2bbc44b8b6b02920a9a074c0e915722bbc1988b6a816704dc11380108093012421f845f07e2040c1b280c504c1004600480b3002200245ed811716fe0a6c0508e17167e03e408780fe81f30cdc07c4117847a2cfc0bb8d050656043e0ac820a81672f6c114403380062a72008c00900222f6c2328a9f16fe014c0938b1900662274566802b01f625846ca81730bca1c04381813902921bb43918d6b16d201e40d3861103f60e0c15081c30d52043c7b64033824e2c642258aeb1b821bfc38b816f159a05845218b6880232f6c54f8b8100a617ac00888df163100460088aeb013e0c2a008c1e5159a02dc11e8b3f1a0a04e439040098022000c01980091e5e2de2004c0110066000c232801d17ae2e2c09b801105da00cc5eb800905b6023c284827b000600a408b8ad101f630c435a86f502d61bb45d080510165045e20380030946369c053c2551685002600182db011e00245774033802204dc0198003044e2de2019c2ed002204dc23280a7000600741618aa5171625dc04782ab1986095c12a8c31022e2dac5a1803315a10bb600882ed026e000c52c88a710490bb609b82c305c10ba61d4861900da3ecc34641b986061b52008c01114ba000c5bc88fb0c220fec6a58912821318647154011826e004408481b9000625dc4eb41db80063b8c11d8b42837304bc0dc800304aa28dc5a141b994c629bc23281ad116a06e420d8619075220cc71582e90d023ecc0068daa837329bc23281ad0c320ea44198e2b05d23ffc7174109821200420b1ce9707c6407c0ed4109826e04240b141678c261b8a0b1c29705d9042609b824308ca29bc0698a2f058a08f451e83a311460fcc2a380a91d2e369c7ce84c1097a06e4084816680230044170800302c6090c5c5416385c2000c11d854d1685004609b8163026e0bec1218a0b00a629bc2f588df145e0e742c58619002220cc7158a1f0d42386c0ba87f9198d0bee17d8a3704aa095c59b42fb94a628dc1298a3c82c70bec0b142f78cd60bda17dc9d505db29b451b907a82c7058c17d85e90a7e3c741f8843d0a5e15f4334855f1a250a5e29f83f120fa03144eb416385da27542238a6d052e00440b1430386f61aa41ad42ed85da0bee5b8823f14d90bb6176823f12ae275a176cead0885058e5558af706da32cc56b8bad0eca058c237429795560a5c594419781ea065a141c28306e20b7e1bf81b18c1a07d20a7c14f022206c20dac43d0b3634540da42d7803a00ea125c60104950b2623285e903ad00b6225802c84c333342a7826082c7141c1814131864e1a3c025410987e2013425183cb0ada3eba081c3f10205004630c839d0a1e20cc1749007002102ae05580b10032205a059c07903f61814231827b062e02cc00688350bc2157400c84070f5e40c46898793108609ec18b84630166006400683c7079620d420f85430a663114832813102c615c415040e38c2224c2008c6a101c63d0c20f8010814f143c30483a9200e101c71586bd0d720b2429980a7021204745cc856310710b2630483a91c561ae435e84070a1e401c823857d0212157416f4011802236aa161c45f07e2031430285610b3e2ffc0e8420b84160afe230806d096e073a0b2c4410d0a028402281648447088c0a942998bd2060a140c825011d089e22f83fb042703147fb41d983b23a5a090c61107f6352a05fc2c9017d046e10c8605024102fe75b86110a82086437e4067844e419201dc60103ad005e01d8299002e292c08d8067002e02fc020821305b102fe00b80be80cf005c524801704862d82016c4491525005e01d802d002e0a0408d860d0006298c0338a6d1a062662140c0170c1a00b4001879b0082087c140824f171500b601d802d0533183400b402d8a1e046c14c8a6b049228ec020821300590a6608d82bf00ce340c14c42bf8a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac1598b0a8003012c0168011001200bc1f583ad08ca00745858b65089209f474982930ece1d943b4851f01021d1c37683bf00aa2b1407d8d71000200140fd82cf029207e40688eb316610156232801d16ca24fc02a889d15c501563278761089212342c8851500a9012e0088447001200bc1f58465013e01ac5b182c9009611b204fc011005a168c19b8169037d012e11e82ea805b00445258011005a119400483eb16160acc1498f2d00d6147c3b386f31c6e052c167402d813e0a3c0088a4b00222d44004802d088e000c5ad80a5028a2b8c4a984610a1e044466c80c906de107c218804a814b000c5ad83eb1c6e3d3c59c86f50de6124428f86ed0ece045c236402d813e0044004828f08ca00740168003151e2d6c52580530a1e2d4401783eb026e25140528ae301ce2b14743814d0dea3d3c59c86ed0922147c30682dc81cf04440a7836f02fa098c09440a582ea05145d7409f8022002423281d70bd211940358b6307d62a3c22580530336389c1588f4d08da09340f483090eca149c1028bad0e4e32dc4a18ab680af19a431486350aa215fa02acf3b03421402008c05508ca000c02b8011003a039a008c057002201540048137013d009619780f3172d0056230806d127602440228015004a3e5a04fc00307d6027c0528b8b011e1104342850905263cb4050800d008a147c3b7813915a21c9407d907d1e56068a052c09f07d60eb45cb816b01d202946828bdd02722ca414a8f2d0b261d943b7848d0e4a2bdc0d1815501f62b5a074cb951656110434285091e5a0284022876f02722b643928bb6814b1934139846100da0cbc5cb809f014a03a46b3815901e70634173815281d32ca4149851f044640ca052c64d04e61184036832f172e027c0018f85014a061c3ba82d1074a022a052c16505a1027e2238003075a1cdc052809f17162e3457780b91ace0cdc2708ad1027211a45b540a58e6e34145ee882910d604e45ca8af716e20cfc56b409f858a1cdc22383eb075a027c19b8b9515ee13842c987590ece3ebc2f48ec4813f0b141d182e700da3ecc0018f8505a2022e3088f3080af0154004813700ae3ba465a800307d60eb4045858d030a06240478aef025a3cb2045ccc100d202bc13d8ee91f0a0be4120860506662daa02bc01100aa002402b808a804b1184036804502aa02f417f80251b7a046200ac06d08c22e5c0e780f303820052045c137088e022c10d809f1c2e341420d8159014a000c7c2802f07d60eb42c585eb1e4209343b287690a3e1bb47ce8c7f0f3e02b40798163091a2bba04fc3eb013e056404d80a1001a106c5ec825901c608f45a740e3800608f42f5902111962d0a04fc3eb013e029657c8b2b02de2b6204fc23d0bd62c0c55e829d15c1022e22383eb075a04dc0748e170836022c16a8e17083600bc0018f8507d617ac790824d0ed2147c3768c7f17b20cbc0568f9704e6061c10a81df13ca3392045c00301162be4577806d172e058c07981ce80af04dc004801100aa000c1f58f8500ae3b640af80a1001a106c7d9902304c9015e39b8003075a015c682808b15de06ac174408b89c23f8416a4057875a0b5411e858b1e4240945704055800601540088009026e015c46788251549015e1f5813700a6022c09b805708ca00740018b8b1322209202bc053005e0fac02b809f0f8e0f043028219054609642d38e26813f000c1138b4280af112c017805300060fac2938bd5050e2ac47b587450e92015c0fd80f70bd22eb43b4813902a2327465b8e791d120a240b582590a0e06dc18b83a31b12372a045c08b092e014c090811b011d022e1f58465003a014c087808b121e0a02045c44b07d6149c5ea8ab10e8a1d245d687690331015e225802f07d61d243a38769201e0bd202ac0e3002200241f583ad026e0294556809f15020a4c796851f0ece1d943b480810dda01545558057150e35ac09c85931f4a29e444e8a7701f635c4000800503f63acc48d405788820fac04f8a81052600bc79687670e8e0efc32787690dda02043b2851f119e23344648091075a148c308907d0b6616c41e985890b321a943218f6d01163e9423f8a970dce29e43b8889d020a29dc00280fb03f101561f58aad013e2a04149802f1e5a1d9c3a383bf0c9e1dbc39287690dda1db43be87650a122334464800301c60eb411e858b0bd614845438219197a022c26e86270dce1e743b8878d020a015c02a855b2042172c12c826b09fa40e439c8a97070a04040d341059ae2126204fc09f15562f7419b8a8704722a5a04fc3ad047a162c7908a870eca027c7d28a78814b00241f58053002202940828107021e184441381830243125c581410f892e2ca2082c49716550296052810517ba20a404f8d0515ae0c3457b410580a600bc1f583ad020a11046b386110f8e05441e0851f0b6616240878827198e2be2087ccc715c104165ca88271699029601783eb047a04141fd80a504321f1c83640a5805e0fac052410780a620fa052cb4f1256249c0524105805e000c1f58b8d154a25c44ba80a5814a3c82071c44b08922ab2008c0090022038c00183eb08ca0074060824301cf3ba45c540e3802204dc11382e08023043c0088009026e041c07380e3020a000c0908b430a823db411f8b6a8243023c001802f07d63d9428f8f6d04a22daa082c0e30242) (ReplayFast.packedGroup 6 0x1401e8353051a033c1128061008e023c28480030826208c085811f011203dc02880650bca237c09c85e91ada106c210826f17190186000803d06a608942f58047011e237c0288bec808700f41a98047011d00160008465000a1684021800300c2281450482bb0492280a030c4650002010c00b800300c20aec180808f036600ec53340618086018411e808c80c301840d982b880c3119400080171fb22892021c00108ca00142d0804300c20252008c0110551018650580010136040c03080010826000c020828d019e08944558a670c0a40b41cf827504f236e461e8e4e8137000408182e11b76090452b40958002119400285a1012a08f45014095800202540818042812b0184170408d800208846dd8a408087011c5174005800e000422380391452010c1648a451da2000c3b6876514b21df46dd83ff14c200144378a068087001c01c8a290a1200040868a07008605cc6dd844d14c102160468d04809708b42f49060808f321c0004043800e09a201cc00108ca321c00b401f881208943028f3d1046415c42d4013850a0252003c013000e000c5c58bdb13d1004e698800080230e6483140098eca05cc0ce400780860002002cbad000d00060008009046e000c0028b8b0022000400180051a5e2de2008c0110a9a00140008009000608c45a14011800a0004004800311e900160088005087e146c000800900262252002c001001200140098011003e2aac0e6828d07e6146c2a3841b0842092c146828504b620ac2968783072220ba00fc01300021e6c004401380220fc421e802706ae14fc78e800d0026128424d82f7086607f2002c011000a0fcc1b280a90ada0782002c0050022119400e800100120a341f981f6802300045bf801117ba0004004828d15520004004801f08ca007401c828d0bde18340e44039846a298200fc0010012007c1468aa8803f119400e800100120a347614011800206bc00440058002002411a8a6c800300e40008011010a011c4fe89cd000627cc00285f10402237a002c001008e000c4f98889002227f400f80050412004400089fd0072011c4e6800313e6080424b404780020044023846500960a3401d89fc810b011c00089fa8073011c000846500720a340358011007626ca01cc001000a04dc01c80850582000c11389ae810b00140008011018d00e6000809f01650006000803900a6112c02383eb00421f1201cc001008e1194146806b002200ec5564021851a11942f480208023021411b8085009600e400889cd01763b24016c17306f100460088039136100460018011005a012c01c83bd08ca021405281591a0a026c050800d08362f6412c80e307c602ec764876d0efa1a5c2a980a9043902960258085000600e44f982bf02c5021601c804713f500e6023800108ca065411b828d077a00e2016c085005a011c23280a5051a17bc03580c3132e266c0b988dd100d030e11a80a580060214023809f01fe27d2042c047010a0002016c047005a02144d48235005902160ca8465051a01ac02dc2351415011e001804713e6016c232801d0109016e023805b0bde029422080c302c226dc14789cd1da21d9c38b8db5137e12c411889da8187011c02d823313d5016e052804708ca00742d180050022012c0b080c30196220c44381251362016c30880c9137d032e02389cc819305641cf86a90371030e230806d1ace056415f8892814b011c4d48235013d02164fe8047808e000404280a50006119400e8b8d01920584001802f07d6168c1d684490bde3a3c1268e390ece1db4327877d01960734568897104ba030a065c3eb1d1e1da43768161011e000c5a18eb515a10326001823316d50296042804700020cdc5ee8003051a05ea042c003008e02945314047814a0004232801d0192021406580d10d0a011c1188b4e81a300bc1f58465003a283c3d880dd0781032e06480a5000206545058685008e08c45434085819202940008465003a02140658b4f17ba29ba065c1ff048a032c54d82910561032e312824515350216000819501090326000828d08ca0322061c4930185032600e8ec28187030c2c787590b9e173433d85130eb9030e33086630ba1029611a8000813f00044d481370012000400280110096027c1d68035014a111c4e68889136227ec05d8679137e20944fe85eb04aa0d547c389db09b604e4033904e814b01b405184650012000400280110096027c4e689fb01a6372c063409f9352119400e89cd13fa14444df80bf137501563028cbe80970044000802d10d60cdc53d89fa805b0004025828f002100566be86f0802300b40028001001204dc02a8011000627cc11389cd13fa00544d880bb02e6027c22689fa813f05cc4fe89eb06322eb43b282391da20a644ed408182e60de47684015800627cc4e6888913d6028c230806d002a2e5c1978f97136e05ac0a480bb074a02044fd80f90a4e339417e408188822f7430982a902623b6c0f54015923a005202ac02d000201544f5816502550156000802d00aa00244f589cd137e26a40658e3680ab27ac4e6813f137d00b600089eb005a0004095404b9352090c4fd402d800a04dc0088685001a119400e83a90c2637d415281ef005a030c145402d8a1e184c1d490071f6604740938ebc802300044d480011f4d00164f180018096004400484650002)) (q (ReplayFast.packedGroup 6 0xf0a08dc0cf0c2e2952053c021005a042c08d8b8b08b6180c2078bcd0842397c7f18c310de22eb44b989211bc6014412c85e30d7a36e468180a68237080c01640cf8146030430583e31762108422d80ce812b08d404a410b805a041612180ca805b00b430188f68203182c22d840f17621084067c28d019e0894411811f02163f8c137402d805a00ea073cdb500e900b601680d1007a015e14681370c0a0894209895d00ae23c4032806310b100b6146813701a2385c20d8421042e1814755827f1cbe0042010c02d1b76046c010825f13b50086146813708be00841fb8212805b00b40b48020805b36ec4d44021823636ec0738021020209240164101820a0404412411b8236059c6dd811c82cf059c6dd89a902d30fdc215416782360b5a0b1c4371015057e3178cf880e3180c404842100e105760ae836880e3116c2b081d30db9013e301845b0ac21b748228071009d055e059844f138d053e583824f163505361a283ba828b032c09fc23d002504c609e80748227116c1fc845881e303c4305821708b610444ef8f55103201940318113084209ba078c60b0822089424780f11b2504be6dd8040825b139c274854b1c19035638480d4825721ac07e406782ae019a066c2e5019904a647f801c824f17f400e4125841a2f2a090c60503a104764f1824f13f50006000818080170004005411980021c52041c0010105045e0008a1a821f0004492410780023f0a082c00110fd040e0008b928203000444040ff8002260a07ec00116dd03e60008b2681e700044c440e98002241a073c00113f1038e0008b4881bb000459240d380022d7a068c00114d1032e0008b8e819300044c040c780022df2061c00116ed02ee0008b7a8167000458b40a580022b2a050c00112c9027e000896681370004569409580022b0a047c001172102360008b0881130004591408780022bca040c00115e901de0008ade80eb0004578406180022bb202ec0011711012e0008ace808f00045a0404180022e1201cc00112dd00ce00089f6805b00044f0402780022cf2010c00113b100560008b00802700045a3400980022d2a003c00114b500160008a4880072a9c000c00908ca001400e80070006079c0008413021a168c0138b8d08c202a474b855f0aca12cc25b801320d2215c2b9802d18ae1d7c16f401380121194002801d002600840018b8d000e00042098e97096602a42b2855f03ce04342d1802703da00540b5828318ad00560048465000a00740008007002600840018b8d088e00542848e370dee1c8c378876108263a5c25984ab0152157c2d181e7004e069428283830d5e06c200ac009002900860008465000e043400b8009000a007459540138012011a003c009000e1194002801d1559002600084130026043400480050c1a29cc00280870001004e00480070002008400982bb21010086004800700664202009c003000e1194002801d151a17bc3068012801300040028e430002104c224846500420a342f7801705c20af400480a90aa6081a016c0050b46009c1c0837303e900860008009021a292a004ca0b000f0004003821f07160012003c009000e1194002801d04762d3a00ac00508ca007402e4009800200147218041000f005400380090bde29c2003c007075a00242f780150042112c00280011662292c0b9859306321bfc11c875916a2138403b8ae2800f002400a8465000a007400381f0802b00e411d8001044a00b401c802100062d0c83481732086005471b4039800200147218225147a00242f48021089623942a981730b2609b418c870504721df452985d30d521abc15640098012012c01c8465000a00745b2405d800e2e02004c0090041012e010800308961194002801d000200b401c804b006a2e342848f87044a41a40f6404b8072011e00080051c860106232801d14dd00e60408020805b00b411d8007167d00b60038001000a390c52e4021804208ec01c8b02804300e400280011c8628ba002c0050002119401685a11556011c0208021008200260048ed0808f01042328001051a005c0028b28808301040028b62808705b45d7404180020014021804100c1010e021800108ca00b42d08005009600d4001804715222d7422581cb158e051c28482c91f0d011e025805d0002011c002822520d208ec55f405d800200b423285a1000a2aac025804318621bdc39186f1175a051c000804700ea0cb4002844b02e236ec28481731aea1ad473581a500ba2e544c5898f01fa09c42a44075800a2dc400282511699012e021800108ca00b42d0800500962a44225800316ba14240b98dbb16ce0b241bc846e80970014000804b007a01861a9812e809700145364047800a04ba021c00108ca00b42d08005008e010c060804b165233ac000404b808600146128001190e011a021c0470002010c00280470002321c5184047800a00042328017161900b6002800716fd00161218237009608dc00282c90002011c01682f1000a0b62016c44b08ca000400b827d0059011e002804680970014232800100961684547404b800e2d52023c4650002005c585402d805a11ba002c0050067416c13f8000800b0184000810d000a00f41a98033008e023c0448aa500021424112804b000201d417e408980c20004086842e8067000401e8353021a001c01940618002) (ReplayFast.packedGroup 6 0x7c4d48053005e337c38086ed1eae3e2c53181fb004500fe2a082d280773e84009403585ce0bcc037815280470f9c03e401b8a1e18641d49000802f0ea40844015847203f2008c015000200d404780350056005c01a8011013601d408a89ff021d005e00b803508ae006c01d821720d20104044805f027a008c08283b5017500ee08a821702ba043a00dc01b006b036400b4023806a010a00bca730022005c04a89ef003f150410f8f94802f08d40a0832313dd00567d08015002e007c11d8076803f006c00a801304aa032c44c80150026095406580bb04a219e407e828f0111006e008809a802b004404d80170036005400f870f0209007e22b8075196613843838db30175005e00b810f0022026c091802a802f03fc06480110136006c0148053002a115c05180891b2a05cc38086ed002e03f4115823b0026019c7c689ff09ce129407b864300f2071c163401b8066090c00d89fb1eae27ca00dc24313f6006c7f8828f00b1006e075801f00361bfc37980a301820f8c21c8ec7085238dc780904d1399006e00d89f0803f373c00a401b80221c744db4015800200545c0801b0002007c051808f1326265422a823516ca008c59581730cf2302c57c823b048607545a78b9500ce18540964023846a2d947f8808e802b000400a401f80222b6200ac01115b21c7404740119f4208d4000808f0022007c046810f0022008c05983ad0b26261c56e823b0486005405f80dc803f30c43788bad003d008e082854d0055007e1368de28023008c12180110476032c2a680128023004401181048023007c0088d29004600ec37f86f31d0e0a3c07e403b804602ea00fc023003d00b600e808e805708ec0094023846a14342068ff1048629c45b184391c46183c2a08790803f0004047401b800227f2008c01b00223fc4019401b81d600466438010803306440814007855e03e2000c0070002006428681628033007401d8007080e007406580190046001c30285471a9100660688007003a3ca40a2400f97b60342000c007080a02240008019003a001c0b9800f003e04c400d401f8946013405e801f0272041c07080fd01960b2c011c2550025007e0b9801b88aa006a007c0190002007c007801d0195003e0b9807509c2003c020824f04aa41a406982170025007e003801900020f4408740198112000400c801d023205cc22a81470037302c01940198112000404d892100be04ba000c007000237640684001803203440448001032e1bfc38b80e701350006003801b112e03f400383f10b3a124404d80c901f605240248d950002035200dc08900360074003889701fa026c065802b06ee0f8c62682530025006600c80328037026c020820f00e9006616b800700e6007a007cdd70dfe1c5c6c0813d1835001e00d800f000e028c02740078036003c003828d026e182c22f83f7018a1b742b08cf702420064006813304f22ffc6238c631012044c262857d0cb6037a00dc00f07f6003c16b845f018a0a3409b8824801f180400740178296302a008c617002d003e0088fa103ae008c016800f018e0954013400f805a028c0608057005a028c06083e30046001c1128bf300360454007803f206223940af85190aa203bc25284d4804700b40518051190e02ec121802301810146016800700a2090c06340518146030402880578486008a028c0a3043203041f1905700ae03f401a80710a6a0a3409b81151d1a036c028806500c60b340418107175e05ac7fe8c4f0d5a3bf2041c09701ea020c5d7407181461144551405784320a3409b82cb1e163b5c28f81c5054609e46c883691d3e04e4248876a805b0264043802d00ae143430b80071de6116c0518603081a04a460b8a5f1356108404e807114c9027601783e710221ba43a28e5d013a0f0204cc02d000e021c02b8ef31439021e0168ff100af0b5c003802d022203440ad8178805b021c016805714b9021e02b80ba810b014c1f3871b1bad015e00880571f42022202bc08500ae001c050809f1f4203f40298d950dfe1c0438b87470dda02640528a43010d02967d0802081330a3409b8fa1008a055405e82270131028610d8006813f00b416b409998b20f9c0204085945e015c0428fa105ad0216068860b051a04dc20682271b2a1c043a8817308aa00bc53183e718320bbc64c8e7c80af004402b802d1b3a015c4d4828d026e03c4003405785ae00cc0ee80068023007420684230039001e003801d002210340944011800e142c00e4007800e004456640078022001c30380ba800f001c00880570056284404c86f1175a365458c4057802202ec22d891f14b900460088ad700ae001c008802d010a027c7f8823516c5027e0298921165102160088a6c80af032c008cfa10486026c00880d1007b04fc120812a8043090407e4011800e004409b802107ce010411380d2804300bc1bb808880230a3401d40078022001c4fd401184860044010802d88762032010c007135100460198007805a2dfc0088021005a015c01e80070c2e053a02bc021005a004401e80070c2e055c514403d807a2de402f824f12422b0201ec007089e2972008c021005a0404003c2d70186004401e80a50406001a01ecc870165004604f80a1082600f4302822500ae25740088084805b00b408580a7019e1cd2053c10b005a029c067811b0c2e))) (q (q (ReplayFast.packedGroup 5 0x1cdc00f8069030e33045cb8036803f000415a845d0066007c01880cd0c3a142c01e803b0dc500f63148633200e062c3d2403b8002142c22e861d08f2108415a8033019a09ec72f8bdf054900e65ef8054806700040348187015900c6000845d04ee0624058401f803e0002017c0930001009e0768c148047355c27f4011801a02e40058010801b2f7404d800b003a34bc011800d004e002403b83ad0285003611c8022801700340058022801b000439b801d0d0a003401b846112762e5c19780cd030e0a3409b8bdf0115008e6978023000200bc10880fc805f166c31d86390c66049422086a30b3616dc2da8127000215dc01740238062008c2148f348063008c07e8031006500de04781ad008100ce2cb802f8002390c0198441066e0584047802f09620224020801300fe00ea018c8bf0002032449d83fb03b1008e0008441004603f4018893b07f63a5c05484b30abe00dc2d985b7056e04ea01bc56d1dfd00c6721803302c20cdc1a5802f8176022404d804101ce03ec38c86ed128d008e10880019f420002001c93b007100060008002804302040d68060802305840b2400f801e00447d080d280230004008810d01b2000a008c033001e278c0088aae803f11747be40158026091c06840118a1600ca007c0010022003c0018ba700b5003e00a8235001e2e9c7f7400f851a01ac06580bb049e003a00ac2351c863ddc0684011800200444fd8033042226c2008c033049e09244d48be513b5000601b80010022142c55740018002008a008c01f00033e84008813701a6008403a80010f861244024803d0022008403a88d3017600bc00a80891b2a1bfc11e874700260efc01880d680030054008802100ea234c05d83ad017a0554000808f0b1603fc0228091007a1154088808902e6365437f8085047a1d64020801309b6176c4688d9080430044010803f9bb202ea010c01500020084047403d806e3e84008803303ba034a010c4e1075a063c383826d1ac500467d080110042003c05d4021802a0004047858b08aa00fc01e8089075a3f4c03a8043009a0564010404d802a04fc6828042807b005401e80428093143c0a88001051a0ea409b90051ea203fc1d4801b0c3232fa021c0111f42034201fc0150022285c04d8be5150900de11b80159f42005200fc011149500560118001003e032c04780c901fe00ec721803300a600fc37f872f002a058404d8d2f0c2202ec1d681bd0b2609b401b822f016a02dc18e807502b201ec09a403f9c8600cc0008d29011d00ee11880d2803f007c01d80cb17ba008e00880d0803f00ec5f2801114da00442008a5d000229bc01f8a4b0a82) (ReplayFast.packedGroup 4 0x4dc06880030012385c435841b000203347e383a91fb637d410a8d208013007c0a240038002000c0058461019a0a3409b806d0049000e0008003051a04dc00481bb007500260008003051a04dc005800900460062004c031145a00245ed80ba801300040048021000e003c1d680330e8a2f541f3805d0b1a00ac47180fd0436012a019c3ad1fbd00260008009035a011a018c00100060a3409b800b0047118c65a8cc1015e008c0348fc705f100ae129804680430004005802080470b9c6d2401f8022034200dc0370001005e2c980228017000400f8017003600c41fd861900063a0414681370abe3a5c25980e51d6e002c01580d08063007c00d801d002e00ea00dc01f0036002c12180d08037007c065401780020a3409b817f002e0b6c00d837b0155002e30c800a8007000400181ad03e603ca005cbdb00020a3409b80310066002c13d8cb5062e062401c400b80021cdc00f800b006f000c0d680f2801700040198031007a007c005828d026e2f7c672803704ee2e6417c90610082161c7fd863719b9010626784c90f860b8a01bc0010e6e007c01b403d80021cdc00f800b051a04dc01e803100662f7c36b8041200200de32680368083000413d86bd00a900ee01b800080330064000403380021cdc00f80af019a118401b40318002)) (q (ReplayFast.packedGroup 3 0x31a001c003022d0006000800300d5002e0018b628013000c069400580060012003ca4b0007001c7f88001000e00240018ee30025000e30c80090032001c00180e304323da408740098476000a003c0010016002456e8fa101d20a3409b84e10036037400e8611000e03e42308e8107f6003c22985650abe3a5c05d8035095612cc1d68bdf01ca06c436c86af0a0e005a00dc0030b462884004cfa100360024016401b80323e8406540198486000a007c001005e0fc400581e3096611847d0801b051a04dc21e81b51aaa14fc0a68f8880133e84004800b00e90026001800f0052164c09e802680073e8430c801f051a) (ReplayFast.packedGroup 2 0xfa10002000c00680168007001c0028009001e3ca40014009846e0022002c005046e001c0028be51129001e0038243046a002a003ca6d046e001a002cfa1001100060098015000a0044000803e802b00646ec801912a2005200cc0bb0002004400bc0d1002708d4004400f8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26219 : (runProg 6 (evenMask 217) (s26219,get4 s26219 0) p26219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h72 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,Z6886,Z1003,Z1003⟩,(R u108 Z1855 108),(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R Z166 u8 8),Z6000,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z7076 u46 46) u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u57 Z2067 57),(R u121 Z3132 121)⟩,⟨⟨Z582,Z6307,Z582,Z582⟩,⟨(R u27 Z1398 27),Z7403,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u47 Z2404 47),Z3385⟩,⟨⟨Z753,(R (R Z6606 u46 46) u110 110),Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z7757 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2696 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4782 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z6929,Z1032,Z1032⟩,(R u101 Z1892 101),(R u57 Z2916 57)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z6056,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R Z1249 u86 86),Z7135,(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u108 Z2157 108),(R u128 Z3188 128)⟩,⟨⟨Z612,Z6368,Z612,Z612⟩,⟨Z1476,Z7459,Z1476,Z1476⟩,Z2547,Z3470⟩,⟨⟨(R Z798 u8 8),Z6720,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u128 Z1648 128),(R Z2748 u85 85),Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4861 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z6957,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z6114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1330,Z7228,Z1330,Z1330⟩,(R u108 Z2253 108),(R u128 Z3292 128)⟩,⟨⟨Z676,(R (R Z6470 u46 46) u110 110),Z676,Z676⟩,⟨(R u22 Z1515 22),Z7531,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u116 Z2580 116),Z3619⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6779,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1735 u38 38),Z2813,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5770,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,Z6999,Z1156,Z1156⟩,(R u101 Z1997 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z510,(R (R Z6210 u46 46) u110 110),Z510,Z510⟩,⟨(R u91 Z1378 91),(R (R Z7314 u46 46) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u47 (R u37 Z2291 37) 47),Z3327⟩,⟨⟨Z714,Z6526,Z714,Z714⟩,⟨(R u27 Z1554 27),Z7664,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2626 116),Z3668⟩,⟨⟨(R Z932 u86 86),Z6821,(R Z932 u86 86),(R Z932 u86 86)⟩,Z1817,Z2855,(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4739 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,Z6892,Z1016,Z1016⟩,(R u108 Z1859 108),(R u128 Z2894 128)⟩,⟨⟨(R Z190 u72 72),(R (R Z6008 u46 46) u110 110),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1199,Z7092,Z1199,Z1199⟩,(R u121 Z2096 121),(R u121 Z3142 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z6325 u46 46) u110 110),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),Z7426,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u47 Z2444 47),Z3412⟩,⟨⟨Z764,Z6624,Z764,Z764⟩,⟨(R Z1628 u64 64),Z7774,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2700,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4815 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z6936,Z1036,Z1036⟩,(R u101 Z1896 101),(R u121 Z2930 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6066,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z7149,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R Z2168 u110 110),(R u128 Z3199 128)⟩,⟨⟨(R Z643 u5 5),(R (R Z6378 u46 46) u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,(R (R Z7476 u46 46) u110 110),Z1496,Z1496⟩,Z2561,Z3509⟩,⟨⟨(R Z803 u8 8),(R (R Z6725 u46 46) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u128 Z1652 128),(R u22 Z2768 22),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4885 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1108 22),Z6974,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u37 Z1961 37),(R u57 Z2950 57)⟩,⟨⟨Z466,(R (R Z6145 u46 46) u110 110),Z466,Z466⟩,⟨Z1349,(R (R Z7242 u46 46) u110 110),Z1349,Z1349⟩,(R u108 Z2260 108),(R u128 Z3299 128)⟩,⟨⟨Z683,Z6486,Z683,Z683⟩,⟨Z1532,Z7543,Z1532,Z1532⟩,Z2584,Z3635⟩,⟨⟨(R u65 Z872 65),Z6784,(R u65 Z872 65),(R u65 Z872 65)⟩,Z1761,Z2824,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5954,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1162 21),(R (R Z7010 u46 46) u110 110),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2032 u38 38),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z544 91),Z6226,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),Z7354,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2322 101),Z3351⟩,⟨⟨(R Z723 u110 110),(R (R Z6546 u46 46) u110 110),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u27 Z1564 27),(R (R Z7691 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2639,Z3691⟩,⟨⟨(R u27 Z941 27),Z6830,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1825,Z2859,(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4744 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1022 116),Z6903,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u116 Z1863 116),(R u116 Z2898 116)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6034,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 Z1205 22),Z7115,(R u22 Z1205 22),(R u22 Z1205 22)⟩,Z2117,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z604 108),Z6337,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1422 91),(R (R Z7438 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u128 Z2481 128),Z3433⟩,⟨⟨(R Z776 u111 111),(R (R Z6664 u46 46) u110 110),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1634,(R (R Z7806 u46 46) u110 110),Z1634,Z1634⟩,(R u37 Z2714 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4826 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z6943,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,(R u101 Z1901 101),(R u121 Z2934 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z6078 u46 46) u110 110),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7182 u46 46) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2194 u44 44),(R u47 Z3225 47)⟩,⟨⟨Z666,Z6390,Z666,Z666⟩,⟨(R u22 Z1502 22),(R (R Z7506 u46 46) u110 110),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u116 Z2568 116),Z3564⟩,⟨⟨(R Z825 u72 72),(R (R Z6742 u46 46) u110 110),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2801 u86 86),Z3854⟩⟩,⟨⟨⟨Z88,(R (R (R Z4898 u8 8) u72 72) u124 124),Z88,Z88⟩,⟨(R u22 Z1112 22),Z6983,(R u22 Z1112 22),(R u22 Z1112 22)⟩,(R u37 Z1971 37),(R u57 Z2956 57)⟩,⟨⟨Z480,Z6158,Z480,Z480⟩,⟨Z1355,(R (R Z7259 u46 46) u110 110),Z1355,Z1355⟩,(R u108 Z2271 108),(R u128 Z3310 128)⟩,⟨⟨Z699,(R (R Z6509 u46 46) u110 110),Z699,Z699⟩,⟨Z1539,(R (R Z7637 u46 46) u110 110),Z1539,Z1539⟩,Z2592,Z3645⟩,⟨⟨Z887,Z6794,Z887,Z887⟩,Z1773,Z2831,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5966,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z7034,Z1168,Z1168⟩,(R (R Z2037 u8 8) u38 38),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z555 91),Z6258,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R Z7371 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 Z2386 47),Z3372⟩,⟨⟨Z729,(R (R Z6577 u46 46) u110 110),Z729,Z729⟩,⟨(R u91 Z1584 91),(R (R Z7720 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2677 116),Z3707⟩,⟨⟨(R u91 Z971 91),(R (R Z6842 u46 46) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z1846 108),Z2875,(R (R (R Z4040 u8 8) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4764 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1028 116),Z6914,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6048,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u22 Z1214 22),Z7125,(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R (R Z2140 u44 44) u46 46),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z608,Z6358,Z608,Z608⟩,⟨(R u91 Z1428 91),(R (R Z7447 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3445⟩,⟨⟨Z784,Z6714,Z784,Z784⟩,Z1643,(R u101 Z2732 101),Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4837 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z6950,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z417 1),Z6092,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7205,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2211,(R u128 Z3239 128)⟩,⟨⟨Z671,Z6458,Z671,Z671⟩,⟨(R u22 Z1509 22),Z7519,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2574,Z3579⟩,⟨⟨(R Z829 u72 72),Z6767,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2805 u86 86),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5342,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6992,Z1148,Z1148⟩,(R u101 Z1985 101),(R u121 Z2980 121)⟩,⟨⟨Z497,Z6180,Z497,Z497⟩,⟨(R u27 Z1363 27),(R (R Z7281 u46 46) u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R u108 Z2275 108) u124 124),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z705,Z6521,Z705,Z705⟩,⟨(R Z1548 u86 86),Z7650,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2616 u52 52),Z3661⟩,⟨⟨(R u22 Z901 22),Z6798,(R u22 Z901 22),(R u22 Z901 22)⟩,Z1812,Z2850,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5986,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,(R (R Z7062 u46 46) u110 110),Z1183,Z1183⟩,(R Z2061 u72 72),(R u57 Z3116 57)⟩,⟨⟨Z567,Z6294,Z567,Z567⟩,⟨(R u91 Z1393 91),(R (R Z7386 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2394 47),Z3378⟩,⟨⟨(R u47 Z742 47),Z6590,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1591 91),(R (R Z7735 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2686 116),Z3750⟩,⟨⟨Z985,Z6860,Z985,Z985⟩,(R u116 Z1850 116),(R u116 Z2886 116),Z4239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z6887,Z1006,Z1006⟩,(R u116 Z1856 116),(R u116 Z2891 116)⟩,⟨⟨(R Z167 u8 8),(R (R Z6005 u46 46) u110 110),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1196 u85 85),Z7079,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u57 Z2070 57),(R u121 Z3136 121)⟩,⟨⟨(R Z588 u44 44),Z6308,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z7405 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u47 Z2406 47),Z3386⟩,⟨⟨Z755,(R (R Z6608 u46 46) u110 110),Z755,Z755⟩,⟨Z1606,Z7766,Z1606,Z1606⟩,(R (R u116 Z2697 116) u124 124),Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4789 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1033 116),Z6932,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1893 101),(R u57 Z2923 57)⟩,⟨⟨Z300,Z6058,Z300,Z300⟩,⟨(R (R Z1250 u72 72) u86 86),Z7137,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,(R u108 Z2158 108),Z3193⟩,⟨⟨Z618,Z6370,Z618,Z618⟩,⟨Z1483,(R (R Z7462 u46 46) u110 110),Z1483,Z1483⟩,Z2551,Z3472⟩,⟨⟨(R Z799 u8 8),Z6721,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1649,Z2753,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4862 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z6971,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,Z1958,(R u121 Z2945 121)⟩,⟨⟨Z459,Z6122,Z459,Z459⟩,⟨Z1344,Z7230,Z1344,Z1344⟩,(R u108 Z2254 108),(R u128 Z3293 128)⟩,⟨⟨Z677,(R (R Z6471 u46 46) u110 110),Z677,Z677⟩,⟨(R u22 Z1518 22),(R (R Z7533 u46 46) u110 110),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u116 Z2581 116),Z3620⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6781,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1737 u38 38),Z2815,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1157,(R (R Z7003 u46 46) u110 110),Z1157,Z1157⟩,(R u101 Z2000 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z515 27),(R (R Z6211 u46 46) u110 110),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1379 91),(R (R Z7337 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2294 37),Z3337⟩,⟨⟨(R Z719 u110 110),Z6534,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u27 Z1558 27),(R (R Z7675 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2627 116),Z3670⟩,⟨⟨Z933,(R (R Z6823 u46 46) u110 110),Z933,Z933⟩,Z1818,Z2856,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4741 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1018,(R (R Z6895 u46 46) u110 110),Z1018,Z1018⟩,(R u116 Z1860 116),Z2895⟩,⟨⟨Z191,Z6018,Z191,Z191⟩,⟨(R Z1200 u85 85),Z7108,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R u108 Z600 108),(R (R Z6326 u46 46) u110 110),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),(R (R Z7428 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3413⟩,⟨⟨Z771,(R (R Z6661 u46 46) u110 110),Z771,Z771⟩,⟨(R Z1630 u64 64),(R (R Z7784 u46 46) u110 110),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u37 Z2703 37),Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4820 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z6937,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,(R u101 Z1897 101),(R u121 Z2931 121)⟩,⟨⟨(R Z347 u72 72),Z6068,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,(R (R Z7160 u46 46) u110 110),Z1254,Z1254⟩,Z2170,Z3202⟩,⟨⟨Z647,(R (R Z6379 u46 46) u110 110),Z647,Z647⟩,⟨(R Z1499 u85 85),(R (R Z7477 u46 46) u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2563 u52 52),Z3512⟩,⟨⟨Z807,Z6728,Z807,Z807⟩,Z1653,(R u22 Z2771 22),Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4890 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1109 22),(R (R Z6976 u46 46) u110 110),(R u22 Z1109 22),(R u22 Z1109 22)⟩,(R u37 Z1962 37),(R u57 Z2951 57)⟩,⟨⟨Z472,(R (R Z6146 u46 46) u110 110),Z472,Z472⟩,⟨Z1350,Z7249,Z1350,Z1350⟩,(R u108 Z2262 108),(R u128 Z3300 128)⟩,⟨⟨Z685,Z6488,Z685,Z685⟩,⟨Z1533,Z7544,Z1533,Z1533⟩,Z2585,Z3641⟩,⟨⟨(R Z878 u85 85),Z6785,(R Z878 u85 85),(R Z878 u85 85)⟩,Z1762,Z2827,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5956,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1163 21),Z7013,(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R (R Z2033 u8 8) u38 38),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z546 91),Z6234,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),(R (R Z7356 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2325 u110 110) u111 111),Z3352⟩,⟨⟨Z724,(R (R Z6548 u46 46) u110 110),Z724,Z724⟩,⟨(R u27 Z1570 27),(R (R Z7699 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2646,Z3692⟩,⟨⟨(R u27 Z945 27),(R (R Z6833 u46 46) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1831,Z2862,(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4747 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1025 116),Z6905,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u116 (R u108 Z1864 108) 116),(R u128 Z2900 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z6036,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1208,Z7116,Z1208,Z1208⟩,Z2126,Z3155⟩,⟨⟨Z605,Z6339,Z605,Z605⟩,⟨(R u91 Z1423 91),Z7441,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2490 57),Z3437⟩,⟨⟨Z777,(R (R Z6666 u46 46) u110 110),Z777,Z777⟩,⟨Z1640,Z7815,Z1640,Z1640⟩,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4827 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z6944,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,(R u101 Z1903 101),(R u121 Z2935 121)⟩,⟨⟨Z352,(R (R Z6079 u46 46) u110 110),Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7188,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2198 108),Z3226⟩,⟨⟨Z668,Z6391,Z668,Z668⟩,⟨Z1504,Z7509,Z1504,Z1504⟩,(R u116 Z2570 116),Z3572⟩,⟨⟨Z826,Z6746,Z826,Z826⟩,(R u37 (R u1 Z1678 1) 37),(R Z2802 u86 86),Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5041,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1113 22),(R (R Z6986 u46 46) u110 110),(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R u47 (R u37 Z1972 37) 47),(R u121 Z2977 121)⟩,⟨⟨Z481,Z6162,Z481,Z481⟩,⟨Z1356,(R (R Z7266 u46 46) u110 110),Z1356,Z1356⟩,(R (R u108 Z2272 108) u124 124),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z700,(R (R Z6510 u46 46) u110 110),Z700,Z700⟩,⟨Z1542,Z7640,Z1542,Z1542⟩,Z2594,Z3651⟩,⟨⟨(R u22 Z894 22),Z6795,(R u22 Z894 22),(R u22 Z894 22)⟩,Z1786,Z2832,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5970,Z139,Z139⟩,⟨Z1180,Z7039,Z1180,Z1180⟩,Z2058,Z3105⟩,⟨⟨(R u91 Z557 91),(R (R Z6270 u46 46) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z7374,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2388 47),Z3373⟩,⟨⟨(R u47 Z733 47),(R (R Z6578 u46 46) u110 110),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1585 91),(R (R Z7721 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2680 116),Z3708⟩,⟨⟨(R u91 Z977 91),(R (R Z6850 u46 46) u110 110),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u116 Z1847 116),(R (R Z2880 u52 52) u64 64),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4771 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z6920,Z1029,Z1029⟩,(R u101 Z1889 101),(R u116 Z2904 116)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z6053,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1216 22),Z7126,(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u108 Z2145 108),(R Z3180 u64 64)⟩,⟨⟨(R u108 Z609 108),Z6362,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1446 u124 124),Z7450,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u121 Z2529 121),Z3446⟩,⟨⟨Z787,Z6716,Z787,Z787⟩,Z1644,(R u101 Z2734 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4838 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z6951,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,(R u101 Z1935 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z424 1),Z6094,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1307,Z7207,Z1307,Z1307⟩,(R Z2222 u111 111),(R u128 Z3241 128)⟩,⟨⟨Z672,Z6460,Z672,Z672⟩,⟨(R u22 Z1511 22),Z7520,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2577,Z3613⟩,⟨⟨Z830,Z6768,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),Z2806,Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5348,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),Z6993,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u101 Z1987 101),(R u121 Z2981 121)⟩,⟨⟨Z506,Z6186,Z506,Z506⟩,⟨(R u27 Z1364 27),Z7299,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2276,Z3317⟩,⟨⟨Z708,Z6522,Z708,Z708⟩,⟨(R Z1550 u86 86),(R (R Z7654 u46 46) u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2618 u52 52),Z3663⟩,⟨⟨Z924,(R (R Z6800 u46 46) u110 110),Z924,Z924⟩,Z1813,Z2852,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5994,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,Z7068,Z1184,Z1184⟩,(R Z2062 u72 72),(R u57 Z3117 57)⟩,⟨⟨Z576,Z6296,Z576,Z576⟩,⟨Z1394,Z7399,Z1394,Z1394⟩,(R u47 Z2395 47),Z3380⟩,⟨⟨(R u47 Z744 47),Z6592,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1592 91),(R (R Z7742 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2689 116),Z3752⟩,⟨⟨Z989,(R (R Z6871 u46 46) u110 110),Z989,Z989⟩,(R u116 (R u108 Z1852 108) 116),(R u128 Z2887 128),Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1011 u52 52),Z6889,(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1857,(R u116 Z2892 116)⟩,⟨⟨(R Z188 u72 72),(R (R Z6006 u46 46) u110 110),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1197 u85 85),Z7084,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z592,Z6310,Z592,Z592⟩,⟨(R u27 Z1400 27),Z7408,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u47 Z2407 47),Z3388⟩,⟨⟨Z758,Z6618,Z758,Z758⟩,⟨Z1618,(R (R Z7770 u46 46) u110 110),Z1618,Z1618⟩,(R (R u116 Z2698 116) u124 124),Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4813 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1034 116),Z6934,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6060,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z7139 u46 46) u110 110),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,(R u108 Z2159 108),(R u128 Z3195 128)⟩,⟨⟨(R Z640 u5 5),Z6371,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1494 u85 85),Z7465,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2558,Z3475⟩,⟨⟨(R Z801 u8 8),Z6722,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u128 Z1650 128),Z2764,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4864 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1106 22),Z6972,(R u22 Z1106 22),(R u22 Z1106 22)⟩,(R u37 Z1959 37),(R u57 Z2947 57)⟩,⟨⟨Z460,Z6126,Z460,Z460⟩,⟨Z1345,(R (R Z7232 u46 46) u110 110),Z1345,Z1345⟩,(R u108 Z2256 108),(R u128 Z3294 128)⟩,⟨⟨Z679,(R (R Z6472 u46 46) u110 110),Z679,Z679⟩,⟨Z1527,Z7536,Z1527,Z1527⟩,(R u116 Z2582 116),Z3632⟩,⟨⟨(R u65 Z859 65),Z6782,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1759,Z2819,Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5847 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z7006,Z1158,Z1158⟩,Z2011,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z518 27),Z6222,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z7340,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2296 37),Z3339⟩,⟨⟨(R Z720 u110 110),Z6538,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u27 Z1559 27),(R (R Z7676 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2630 116),Z3689⟩,⟨⟨(R Z934 u86 86),Z6826,(R Z934 u86 86),(R Z934 u86 86)⟩,Z1819,Z2857,(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4742 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1019 116),Z6898,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u116 (R u108 Z1861 108) 116),(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨(R Z192 u72 72),Z6022,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1201,Z7109,Z1201,Z1201⟩,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z602,(R (R Z6327 u46 46) u110 110),Z602,Z602⟩,⟨(R u27 Z1404 27),Z7431,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2479 108),Z3415⟩,⟨⟨(R Z773 u111 111),(R (R Z6662 u46 46) u110 110),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1631 u64 64),(R (R Z7785 u46 46) u110 110),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4822 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z6938,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨(R Z348 u72 72),Z6070,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7161 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u47 Z2181 47),(R Z3209 u110 110)⟩,⟨⟨Z656,(R (R Z6380 u46 46) u110 110),Z656,Z656⟩,⟨Z1500,Z7501,Z1500,Z1500⟩,(R Z2564 u52 52),Z3514⟩,⟨⟨Z822,Z6737,Z822,Z822⟩,(R u37 (R u1 Z1666 1) 37),(R Z2774 u38 38),Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4893 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1110 22),Z6979,(R u22 Z1110 22),(R u22 Z1110 22)⟩,(R u47 (R u37 Z1969 37) 47),(R u57 Z2952 57)⟩,⟨⟨Z475,(R (R Z6147 u46 46) u110 110),Z475,Z475⟩,⟨Z1353,(R (R Z7251 u46 46) u110 110),Z1353,Z1353⟩,(R u108 Z2264 108),(R u128 Z3304 128)⟩,⟨⟨Z688,Z6494,Z688,Z688⟩,⟨Z1536,(R (R Z7554 u46 46) u110 110),Z1536,Z1536⟩,Z2586,Z3642⟩,⟨⟨Z883,(R (R Z6787 u46 46) u110 110),Z883,Z883⟩,Z1763,Z2829,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5958,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1164 21),(R (R Z7024 u46 46) u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2034 u8 8) u38 38),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z550 91),Z6238,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),Z7362,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 Z2383 47),Z3353⟩,⟨⟨Z726,Z6570,Z726,Z726⟩,⟨(R u27 Z1571 27),Z7703,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2674 116),Z3694⟩,⟨⟨(R u27 Z954 27),Z6836,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z1839 u44 44) u52 52),Z2863,(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4748 u8 8) u72 72) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z6907,Z1026,Z1026⟩,(R u37 Z1879 37),Z2901⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6044,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,Z7119,Z1210,Z1210⟩,Z2137,Z3158⟩,⟨⟨(R u108 Z606 108),Z6344,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1425 91),Z7442,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2493 57),Z3441⟩,⟨⟨Z778,(R (R Z6668 u46 46) u110 110),Z778,Z778⟩,⟨(R u128 Z1641 128),(R (R Z7840 u46 46) u110 110),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4828 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z6947,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,(R u101 Z1904 101),(R u121 Z2936 121)⟩,⟨⟨Z406,(R (R Z6080 u46 46) u110 110),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7196 u46 46) u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2200 108),(R u47 Z3231 47)⟩,⟨⟨Z669,Z6394,Z669,Z669⟩,⟨(R u22 Z1505 22),Z7513,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u116 Z2571 116),Z3575⟩,⟨⟨(R Z827 u72 72),Z6750,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2803 u86 86),Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5117,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1114 22),Z6989,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u47 (R u37 Z1973 37) 47),(R u121 Z2978 121)⟩,⟨⟨Z482,Z6174,Z482,Z482⟩,⟨Z1357,Z7269,Z1357,Z1357⟩,(R (R u108 Z2273 108) u124 124),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z702,(R (R Z6511 u46 46) u110 110),Z702,Z702⟩,⟨Z1545,(R (R Z7646 u46 46) u110 110),Z1545,Z1545⟩,Z2606,Z3653⟩,⟨⟨(R u22 Z896 22),Z6796,(R u22 Z896 22),(R u22 Z896 22)⟩,Z1787,Z2841,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5974,Z141,Z141⟩,⟨Z1181,Z7042,Z1181,Z1181⟩,(R Z2059 u72 72),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z6272 u46 46) u110 110),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z7375,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2389 47),Z3375⟩,⟨⟨(R u47 Z739 47),(R (R Z6579 u46 46) u110 110),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1586 91),Z7730,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2683 116),Z3713⟩,⟨⟨(R u91 Z979 91),Z6853,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1848,(R (R Z2881 u52 52) u64 64),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4772 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1030 116),Z6924,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1890 101),(R u128 Z2905 128)⟩,⟨⟨(R Z295 u72 72),Z6054,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1219,Z7128,Z1219,Z1219⟩,(R u108 Z2147 108),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u108 Z610 108),Z6364,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,Z7451,Z1447,Z1447⟩,Z2537,Z3449⟩,⟨⟨Z790,Z6717,Z790,Z790⟩,Z1646,(R u101 Z2738 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4855 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),(R (R Z6953 u46 46) u110 110),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z6102,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R (R Z7209 u46 46) u110 110),Z1324,Z1324⟩,(R u108 Z2250 108),(R u128 Z3246 128)⟩,⟨⟨Z673,Z6462,Z673,Z673⟩,⟨Z1512,Z7523,Z1512,Z1512⟩,(R u116 Z2578 116),Z3614⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6771,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,Z2808,Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5634,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1152 21),(R (R Z6995 u46 46) u110 110),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z1988 101),(R u121 Z2982 121)⟩,⟨⟨Z507,Z6190,Z507,Z507⟩,⟨(R u27 Z1371 27),(R (R Z7301 u46 46) u110 110),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u47 (R u37 Z2287 37) 47),Z3319⟩,⟨⟨Z709,Z6523,Z709,Z709⟩,⟨(R Z1551 u86 86),Z7657,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u116 Z2621 116),Z3665⟩,⟨⟨(R Z930 u86 86),Z6803,(R Z930 u86 86),(R Z930 u86 86)⟩,Z1814,Z2853,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5996,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1193,Z7071,Z1193,Z1193⟩,(R Z2063 u72 72),(R u57 Z3123 57)⟩,⟨⟨Z577,Z6305,Z577,Z577⟩,⟨(R u27 Z1395 27),Z7400,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u47 Z2398 47),Z3382⟩,⟨⟨Z751,Z6594,Z751,Z751⟩,⟨(R u91 Z1596 91),Z7745,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u116 Z2694 116) u124 124),Z3756⟩,⟨⟨Z995,(R (R Z6872 u46 46) u110 110),Z995,Z995⟩,(R u108 Z1853 108),Z2888,Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4738 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1014 u52 52),Z6891,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u116 (R u108 Z1858 108) 116),(R u128 Z2893 128)⟩,⟨⟨(R Z189 u72 72),(R (R Z6007 u46 46) u110 110),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z7089 u46 46) u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z595 108),Z6320,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1401 27),Z7424,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2435,Z3390⟩,⟨⟨Z761,Z6620,Z761,Z761⟩,⟨Z1620,Z7773,Z1620,Z1620⟩,(R (R u116 Z2699 116) u124 124),Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4814 u8 8) u72 72),Z35,Z35⟩,⟨(R u116 Z1035 116),Z6935,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z1895 101),(R u57 Z2929 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6064,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R (R Z7146 u46 46) u110 110),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2163,(R u128 Z3197 128)⟩,⟨⟨(R Z642 u5 5),(R (R Z6377 u46 46) u110 110),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1495 u85 85),Z7466,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2560,Z3508⟩,⟨⟨(R Z802 u8 8),Z6723,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u128 Z1651 128),(R u22 Z2766 22),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4879 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1107 22),Z6973,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u47 (R u37 Z1960 37) 47),(R u57 Z2948 57)⟩,⟨⟨Z463,Z6128,Z463,Z463⟩,⟨Z1347,Z7235,Z1347,Z1347⟩,(R u108 Z2258 108),(R u128 Z3298 128)⟩,⟨⟨Z682,Z6482,Z682,Z682⟩,⟨Z1529,(R (R Z7540 u46 46) u110 110),Z1529,Z1529⟩,(R u116 Z2583 116),Z3633⟩,⟨⟨(R u65 Z866 65),Z6783,(R u65 Z866 65),(R u65 Z866 65)⟩,Z1760,Z2821,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5899,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1160 21),Z7007,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2028,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z522 27),Z6223,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),(R (R Z7347 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2320 101),Z3341⟩,⟨⟨(R Z722 u110 110),Z6540,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1560 27),Z7685,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2632,Z3690⟩,⟨⟨(R Z935 u86 86),Z6827,(R Z935 u86 86),(R Z935 u86 86)⟩,Z1822,Z2858,(R (R Z4022 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4743 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z6899,Z1021,Z1021⟩,(R u108 Z1862 108),(R u116 Z2897 116)⟩,⟨⟨(R Z193 u72 72),Z6030,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 Z1202 22),(R (R Z7112 u46 46) u110 110),(R u22 Z1202 22),(R u22 Z1202 22)⟩,Z2112,(R u121 Z3149 121)⟩,⟨⟨Z603,(R (R Z6328 u46 46) u110 110),Z603,Z603⟩,⟨(R u91 Z1421 91),Z7434,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3417⟩,⟨⟨(R Z775 u111 111),(R (R Z6663 u46 46) u110 110),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1632 u64 64),(R (R Z7805 u46 46) u110 110),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u37 Z2712 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6940 u46 46) u110 110),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u101 Z1899 101),(R u121 Z2933 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z6077 u46 46) u110 110),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7170,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u47 Z2188 47),Z3211⟩,⟨⟨Z665,Z6389,Z665,Z665⟩,⟨Z1501,Z7503,Z1501,Z1501⟩,(R Z2567 u52 52),Z3519⟩,⟨⟨(R Z824 u72 72),Z6739,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 (R u1 Z1672 1) 37),Z2800,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4894 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1111 22),Z6980,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u37 Z1970 37),(R u57 Z2954 57)⟩,⟨⟨Z478,(R (R Z6148 u46 46) u110 110),Z478,Z478⟩,⟨Z1354,Z7257,Z1354,Z1354⟩,(R u108 Z2267 108),(R u128 Z3306 128)⟩,⟨⟨Z698,Z6498,Z698,Z698⟩,⟨Z1538,(R (R Z7555 u46 46) u110 110),Z1538,Z1538⟩,Z2587,Z3644⟩,⟨⟨(R u22 Z884 22),Z6790,(R u22 Z884 22),(R u22 Z884 22)⟩,Z1765,Z2830,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5962,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z7025 u46 46) u110 110),Z1167,Z1167⟩,(R (R Z2035 u8 8) u38 38),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z554 91),Z6246,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R (R Z7364 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u47 Z2385 47),Z3359⟩,⟨⟨(R u47 Z728 47),Z6572,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1580 91),(R (R Z7706 u46 46) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2676 116),Z3696⟩,⟨⟨(R u91 Z967 91),Z6840,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z1842 u44 44) u52 52),Z2869,(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4761 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z6911 u46 46) u110 110),Z1027,Z1027⟩,(R u37 Z1885 37),(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z247,Z6046,Z247,Z247⟩,⟨(R u22 Z1212 22),(R (R Z7122 u46 46) u110 110),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R (R Z2138 u44 44) u46 46),Z3167⟩,⟨⟨(R u108 Z607 108),Z6354,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1426 91),Z7445,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2499 57),Z3443⟩,⟨⟨Z781,Z6713,Z781,Z781⟩,(R u128 Z1642 128),(R u101 Z2729 101),Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4834 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z6949,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z411 1),Z6090,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7204,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2205 108),(R Z3233 u64 64)⟩,⟨⟨Z670,Z6450,Z670,Z670⟩,⟨Z1507,(R (R Z7516 u46 46) u110 110),Z1507,Z1507⟩,Z2573,Z3577⟩,⟨⟨(R Z828 u72 72),(R (R Z6758 u46 46) u110 110),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2804 u86 86),Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5270,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1115 22),Z6990,(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u37 Z1974 37),(R u121 Z2979 121)⟩,⟨⟨Z485,Z6178,Z485,Z485⟩,⟨Z1358,(R (R Z7280 u46 46) u110 110),Z1358,Z1358⟩,(R (R u108 Z2274 108) u124 124),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z703,(R (R Z6512 u46 46) u110 110),Z703,Z703⟩,⟨(R Z1547 u86 86),Z7649,(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2613,Z3658⟩,⟨⟨Z898,Z6797,Z898,Z898⟩,Z1788,Z2847,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z5982,Z161,Z161⟩,⟨Z1182,(R (R Z7047 u46 46) u110 110),Z1182,Z1182⟩,(R Z2060 u72 72),(R u57 Z3112 57)⟩,⟨⟨Z565,Z6282,Z565,Z565⟩,⟨(R u91 Z1391 91),(R (R Z7385 u46 46) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u47 Z2392 47),Z3376⟩,⟨⟨(R u47 Z740 47),(R (R Z6580 u46 46) u110 110),(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u91 Z1590 91),Z7733,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2685 116),Z3719⟩,⟨⟨(R u91 Z980 91),(R (R Z6857 u46 46) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z1849 108),(R (R Z2885 u52 52) u64 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1031 116),(R (R Z6926 u46 46) u110 110),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1891 101),(R u57 Z2915 57)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6055,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z7131 u46 46) u110 110),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,Z2152,(R u128 Z3186 128)⟩,⟨⟨(R u108 Z611 108),Z6366,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1455 21),(R (R Z7455 u46 46) u110 110),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2541,Z3469⟩,⟨⟨Z793,Z6719,Z793,Z793⟩,(R u128 Z1647 128),(R u101 Z2740 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4857 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z6956,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z6110,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1329,Z7212,Z1329,Z1329⟩,(R u108 Z2251 108),(R Z3263 u111 111)⟩,⟨⟨Z674,(R (R Z6469 u46 46) u110 110),Z674,Z674⟩,⟨Z1513,(R (R Z7525 u46 46) u110 110),Z1513,Z1513⟩,(R u116 Z2579 116),Z3616⟩,⟨⟨(R u1 Z840 1),(R (R Z6773 u46 46) u110 110),(R u1 Z840 1),(R u1 Z840 1)⟩,(R Z1734 u38 38),Z2811,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,Z6998,Z1154,Z1154⟩,(R u101 Z1996 101),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z509,Z6198,Z509,Z509⟩,⟨(R u27 Z1377 27),Z7312,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u47 (R u37 Z2290 37) 47),Z3321⟩,⟨⟨Z711,Z6524,Z711,Z711⟩,⟨(R Z1552 u86 86),(R (R Z7661 u46 46) u110 110),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u116 Z2623 116),Z3666⟩,⟨⟨(R Z931 u86 86),Z6820,(R Z931 u86 86),(R Z931 u86 86)⟩,Z1815,Z2854,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5998,Z165,Z165⟩,⟨Z1194,Z7072,Z1194,Z1194⟩,Z2064,Z3129⟩,⟨⟨Z579,Z6306,Z579,Z579⟩,⟨(R u27 Z1396 27),Z7401,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u47 Z2403 47),Z3384⟩,⟨⟨Z752,Z6596,Z752,Z752⟩,⟨(R u91 Z1597 91),(R (R Z7756 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R u116 Z2695 116) u124 124),Z3763⟩,⟨⟨Z1001,Z6881,Z1001,Z1001⟩,(R u116 Z1854 116),Z2889,Z4512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26219 ok26219)
