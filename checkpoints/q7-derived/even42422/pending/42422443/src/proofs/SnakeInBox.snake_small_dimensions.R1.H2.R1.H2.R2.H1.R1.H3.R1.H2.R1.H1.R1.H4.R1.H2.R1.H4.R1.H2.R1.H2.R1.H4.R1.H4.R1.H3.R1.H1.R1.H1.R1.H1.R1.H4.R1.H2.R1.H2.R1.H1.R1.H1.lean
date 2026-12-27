import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 13289095228) (lf 57349)) (node (lf 55528357437477) (lf 1144021520219095098) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 8264979101420431556638) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 15972884590) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11610988677) (lf 3195211) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 1144046256076603504) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 990868890009813004) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333661736) (lf 9298122867041077215256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 712729) (lf 9298276004821570879540) (lf 712729) (lf 712729)) (node (lf 16980549845) (lf 87970862596116) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636831121423) (lf 783718703467708456) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711688377) (lf 1135006070465789980) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 9395658764) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747966) (lf 10737811488) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204363) (lf 3408169) (lf 130855172309102) (lf 1204363)) (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 9150611968144450551838) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803301) (lf 12617580604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805698697) (lf 3514795) (lf 10805698697) (lf 10805698697)) (node (lf 59926672416781) (lf 963853888912588824) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 9371954890327439704108) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 999907978323410956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 828750302635278484) (lf 1135014318682636312) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447573) (lf 864777994168942620) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255152219) (lf 9298276008120105762874) (lf 8255152219) (lf 8255152219)) (node (lf 136905641238713) (lf 120956211920916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87421577519247) (lf 954870334929666092) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 1135012667535654940) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338141) (lf 990873289868673044) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808577) (lf 127554087288864) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 127558113820764) (lf 10000375941)) (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241696) (lf 9150395800859894513704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 666609713886167052) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 26941189349391) (lf 6641584554839210524696) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 84671925010446) (lf 1007667) (lf 1007667))) (node (node (lf 981871590588432522) (lf 123154631229468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1515699) (lf 1080956277062172700) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 9372081002112122585152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 738675004505620506) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793629) (lf 1008913530592428078) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977645) (lf 1080987063388209180) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 3422945322) (lf 6913040483) (lf 6913040483)) (node (lf 3227907) (lf 130852890460196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11342520455) (lf 3522875) (lf 11342520455) (lf 11342520455)) (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865442498) (lf 9298167911833444024360) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 8707556834106585333772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 130854635823246) (lf 9297969744653746339864) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609976631447) (lf 7084387492795500675124) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 15570419726) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521685) (lf 878297595452440606) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543157) (lf 963865983540641820) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520908) (lf 9372063005305799114848) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792889672658419772) (lf 846761400931418138) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123708011454623) (lf 1080971125033140276) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 8264898036627138740254) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108474425509) (lf 1622195) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326223) (lf 1048618) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3408159) (lf 122058407919676) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 8265006123018195828766) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 1048695) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 25840603750407) (lf 3342675) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926672416811) (lf 1144050654123114616) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925315) (lf 8265006130714777223212) (lf 1925315) (lf 1925315)) (node (lf 110620845065368920025317422) (lf 108861046784012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 9298167903037351002136) (lf 417811) (lf 417811)) (node (lf 6510256153) (lf 8412670162993851039802) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 90169885884436) (lf 16443416757) (lf 16443416757))) (node (node (lf 86440483642843358226989070) (lf 1008898684836642856) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9150449853405299277976) (lf 1008908577555300380) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610245099679) (lf 1062947927746248716) (lf 122610245099679) (lf 122610245099679)) (node (lf 140203773386943) (lf 1044938478380875808) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3162411) (lf 130856648556636) (lf 1597587)) (node (lf 125906229436549) (lf 1026937276360065108) (lf 125906229436549) (lf 125906229436549)) (node (lf 9371810785588751483038) (lf 6420241649148895789096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1117024664621465828) (lf 14765064284) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10738581644) (lf 3408231) (lf 10738581644) (lf 10738581644)) (node (lf 103915460010125) (lf 1116976278524887064) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 9372062976718496792620) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 122055186694156) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 94567328481308) (lf 1269787) (lf 1269787)) (node (lf 134702859460773) (lf 1035914782559158300) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 8265105220901695832128) (lf 6376087579) (lf 6376087579)) (node (lf 136905708339384) (lf 130851816718356) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 122608365592731) (lf 1026927928967725100) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004372998078618) (lf 1026937269984591900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 12013748250) (lf 6510338081) (lf 6510338081)) (node (lf 70926889590897) (lf 1062939679261016100) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 1026943869671735392) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118368) (lf 8265006128515753967656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846282987) (lf 8117234002149041668108) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123601455) (lf 9150341748868272947224) (lf 61027123601455) (lf 61027123601455)) (node (lf 696341) (lf 9150539919346505515054) (lf 696341) (lf 696341)) (node (lf 2007267) (lf 90169483231246) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 126453166161948) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 837764092583575580) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 8855446078252865290324) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 990876586591207450) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342732825) (lf 1116999921649516590) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 1035953265466703900) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789603) (lf 2023466) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 393258) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3309885) (lf 106507) (lf 106507)) (node (lf 128105521160357) (lf 1117018065000661092) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 9298275998224501112872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 87970325725196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 8412553050711841521688) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 9150422829054728552500) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 5903651739295679725588) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537050976269) (lf 963877533244899358) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 1080959575597105180) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180221) (lf 15570518042) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 1135014320561684532) (lf 15101075617) (lf 15101075617)) (node (lf 139100906021037) (lf 8412490003615593103390) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705812644005) (lf 14765416540) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 1062952873400696880) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 12617515068) (lf 1138821)) (node (lf 99517145063587) (lf 1080969473014235200) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 9150548917749667250206) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 9933226004) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105864873598986) (lf 3244381) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538124898317) (lf 711652306021744664) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478226382986) (lf 9371810775139363586092) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192090855) (lf 1062926485121531916) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88520954929301) (lf 954870333587488792) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 9150620972045170425880) (lf 1466515) (lf 1466515)) (node (lf 991329) (lf 8412724206189379584058) (lf 991329) (lf 991329)) (node (lf 974951) (lf 990873288056373268) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 1080956278874701864) (lf 88521357615247) (lf 88521357615247)) (node (lf 67623924883483) (lf 1116994970222805020) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202699514015) (lf 12013649934) (lf 140202699514015) (lf 140202699514015)) (node (lf 1148553160883421374) (lf 120957017227296) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 130856782774366) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1135023663659057236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010417) (lf 7084333443002902364200) (lf 35738222010417) (lf 35738222010417)) (node (lf 1117024664621465768) (lf 15973023854) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (node (lf 103365704188044) (lf 6641539518842936737816) (lf 103365704188044) (lf 103365704188044)) (node (lf 12470404365078758055954) (lf 8264952088618760306734) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 70926084186161) (lf 9396289548) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 50031738740763) (lf 98965375057948) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 774711497837576220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 9298167925027583557696) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 8781641052375011262484) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 1116999921515298860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026781) (lf 1008923970718318620) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 10737836064) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525313) (lf 103365099356196) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 1080987068958376032) (lf 15503515783) (lf 15503515783)) (node (lf 106115624272032) (lf 8265096200508301541416) (lf 106115624272032) (lf 106115624272032)) (node (lf 68726792429613) (lf 693631311247785996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61027123585067) (lf 6862972505321892069400) (lf 61027123585067) (lf 61027123585067)) (node (lf 134155184283858) (lf 9298167915131978907694) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 990869989521489934) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 136348770959388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 1026915279751708700) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 9150593984532266614870) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019261) (lf 10335158298) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10625756967207516225564) (lf 878304193998700596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 1135033558256893980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 1466416) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1622058) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155211) (lf 3522881) (lf 1155211) (lf 1155211)) (node (lf 1044936279962468516) (lf 1144039662764933220) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 8264925065921484406828) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 738667307924226060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 7822284261949826400280) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 9298023803242437673012) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 891797398547021844) (lf 8389566517) (lf 8389566517))) (node (node (lf 85835946946058649289785356) (lf 1026927928028200990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8120639529) (lf 864790088797028380) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 9372081032898448162936) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 8191345245313766752282) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2886000675) (lf 963877535123947578) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971885) (lf 8264925058224903012382) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099005867797004452) (lf 1900595) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408153) (lf 14898937904) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3359011) (lf 1900742) (lf 1138823)) (node (lf 125906229436579) (lf 1135012668542779456) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 8855446048566051340318) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 108862658117668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13892837519) (lf 3162463) (lf 13892837519) (lf 13892837519)) (node (lf 26941055082509) (lf 810731499300290584) (lf 26941055082509) (lf 26941055082509)) (node (lf 129757137707148) (lf 9371909854331165917228) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735759) (lf 1044938477038698508) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715631349909) (lf 1026927927625547800) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568025198314593337364) (lf 774706000279355420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449786155032) (lf 9371954898024021098554) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023655) (lf 8117414150532183326740) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 783720902490964012) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559963) (lf 1008911876090232860) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 81367283400724) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841377) (lf 130852622024736) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 303109) (lf 3211569) (lf 1900672) (lf 303109)) (node (lf 2751782947) (lf 1008923977362178134) (lf 2751782947) (lf 2751782947)) (node (lf 70922862534705) (lf 9297942731852075089960) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255283307) (lf 639588121490604044) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877763625100) (lf 8412426949922274918424) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 8412553062806469427246) (lf 14698602707) (lf 14698602707)) (node (lf 16175186152) (lf 999876091680899084) (lf 16175186152) (lf 16175186152))) (node (node (lf 85232590957988797898440714) (lf 107215269134364) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516147) (lf 954855485616750620) (lf 516147) (lf 516147)) (node (lf 16846151899) (lf 9298239982621621616704) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 87971265249306) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 864786795295408174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860085) (lf 1135024762163740700) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095008) (lf 11006271524) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926620958785) (lf 120957285662756) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 1135030260728823904) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 9150548923247225389096) (lf 1859779) (lf 1859779)) (node (lf 13429788193594314358828) (lf 84671790792716) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 7896017195049270280216) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 9150620984139798331438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 13288718350) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 139647305891868) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023591) (lf 810743593928343580) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 9150666047623862812768) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 891816090647625754) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910169) (lf 1008905281906409524) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 1135043453861691420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315693605) (lf 12617932860) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 14898937898) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1206980094170578948) (lf 3260741) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 90068884478223274941366282) (lf 1117024658312331376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794253) (lf 9371729710346070769708) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 8707601870102859120652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671562903) (lf 83572212072472) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 9150539907251877609496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 794711) (lf 9298167918430513791028) (lf 794711) (lf 794711)) (node (lf 16712114405) (lf 693635715065659412) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1026919677798285340) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1114231) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548160517701820) (lf 127553684635674) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1017911383462019235) (lf 1080971125435793466) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1135012671898730668) (lf 8412526032412612132894) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13208400242012121219110) (lf 15839158380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277083) (lf 1048624) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 990900782289879100) (lf 155653)) (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 8412553054010376405022) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 16577839214) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758734477) (lf 3260747) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131685) (lf 1144046259834699888) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925327) (lf 7084387488397454164012) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 1062926485121482764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 434227) (lf 8412724187497681911832) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 8265006138411358617658) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 8117288049742616723476) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 864783496760524840) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416524441) (lf 1144013269854748700) (lf 12416524441) (lf 12416524441)) (node (lf 123710025097375) (lf 12013633548) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634616894) (lf 891816091050278944) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335435) (lf 3424553) (lf 122060555403356) (lf 1335435)) (node (lf 125905424130181) (lf 1008922874092453972) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 9150620975343705309214) (lf 12819226783) (lf 12819226783)) (node (lf 132506789388457) (lf 1622152) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805682313) (lf 3391845) (lf 10805682313) (lf 10805682313)) (node (lf 33538124849165) (lf 1008889885857382424) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 9298239971626505338924) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 1062958373106712588) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828746454143238280) (lf 1144021517937393688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 963857187447488540) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869851) (lf 8265096213702441074752) (lf 6241869851) (lf 6241869851)) (node (lf 136905708437736) (lf 122055723565076) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 122606218076311) (lf 1008900883859898412) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004373065261234) (lf 1144019866924613660) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 84665818284058) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743073) (lf 90163175047204) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 8264979106917989695528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726115) (lf 6936642381429482881036) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060971) (lf 6862945483724127797272) (lf 61026184060971) (lf 61026184060971)) (node (lf 696403) (lf 8855301942174068244526) (lf 696403) (lf 696403)) (node (lf 111830139851395718072385586) (lf 8117261024846317568014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621706) (lf 123158389325852) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 1116985074618007580) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 90170288537626) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 1026916381881040942) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977629) (lf 1117015860944044060) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 417834) (lf 7181475939) (lf 7181475939)) (node (lf 3260675) (lf 11006902308) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11342520453) (lf 3178813) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402149) (lf 1080989264223535204) (lf 128104447402149) (lf 128104447402149)) (node (lf 963883583311200390) (lf 9371954888128416448552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507057823949) (lf 693631317019148300) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1071961176664227982) (lf 7822257240352062128152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 7822257255745224917044) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 129751902421006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 878307491057238046) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 1008901980485435420) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703500) (lf 9372081019704308629600) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 114852675792889672658288700) (lf 13288816666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329817) (lf 1116991672963498036) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472891) (lf 9150341752166807830558) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 1622135) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178773) (lf 15570305066) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 15570796604) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1026926277485690944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 8855301933377975222302) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 108861047504908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961448981879698046982) (lf 3227993) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538124898341) (lf 1144050657881211000) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925339) (lf 8855301941074556616748) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 9395634188) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253401) (lf 837753102903230488) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 8486529178191163850776) (lf 1482931) (lf 1482931)) (node (lf 991317) (lf 8486457139288823463994) (lf 991317) (lf 991317)) (node (lf 9298276040562678857908) (lf 9932455956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798358) (lf 1008913530189774888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 1026922976333217820) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 78068748468238) (lf 140202699612319) (lf 140202699612319)) (node (lf 1148555360443678942) (lf 13288865824) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597603) (lf 3195179) (lf 14764998748) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1035944475614822484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 8264916056523206393896) (lf 1581121) (lf 1581121)) (node (lf 9150666052579048063144) (lf 14899282014) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10738581640) (lf 3424615) (lf 10738581640) (lf 10738581640)) (node (lf 130304812884133) (lf 1134990677302804504) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 9372080991117006307372) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202605) (lf 15570403340) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 107213926793244) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460757) (lf 1116979577059786780) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107586587) (lf 9150548936441364922432) (lf 6107586587) (lf 6107586587)) (node (lf 2056315) (lf 9933160468) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1080958477897957420) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1080980466318344220) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 10335739930) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590881) (lf 11006246948) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 106115624304824) (lf 9150449844055423057960) (lf 106115624304824) (lf 106115624304824)) (node (lf 1126030764565946594) (lf 1044916486805815308) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060943) (lf 6420241640352802766872) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820693) (lf 8486511175887282241582) (lf 6241820693) (lf 6241820693)) (node (lf 2007251) (lf 9529802766) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 126456924258332) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 864785690750451740) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 9150593983432754987092) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 1071941381091835930) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 1135002772938129454) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 1117018059967332380) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 129754385449002) (lf 15772475619) (lf 15772475619)) (node (lf 3383707) (lf 120952453464106) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122891) (lf 3350935) (lf 122891) (lf 122891)) (node (lf 128104447385737) (lf 1135032459752079460) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 9372080988917983051816) (lf 745551) (lf 745551)) (node (lf 132507057627309) (lf 8117288045344570212364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416622121) (lf 8486340027006813945880) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 9297996781644673400884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 693635709294297108) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237020685) (lf 1008893187278503966) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 1116988373152940060) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 9298276037806919712880) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067049149) (lf 129752707727386) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1008911880453079192) (lf 1144021519816441908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557138605) (lf 8855211861385427648542) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079461) (lf 14898937907) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293461) (lf 1622064) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1044956072446230588) (lf 1204357)) (node (lf 125905424130211) (lf 1080971125838446656) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 9298122870339612098590) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 108861987029018) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044522893318) (lf 3277149) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723179) (lf 756688302966538264) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906611405) (lf 8265096202707324796972) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 891816089708101644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84122774184073) (lf 1008889888743620632) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 9298194924635115274264) (lf 1482805) (lf 1482805)) (node (lf 794649) (lf 8486511182484352008250) (lf 794649) (lf 794649)) (node (lf 974935) (lf 999880487445331988) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 1080971124227833896) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665770) (lf 1135009369000722460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194702) (lf 16577052686) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 122056528871456) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106501) (lf 3326251) (lf 14899216478) (lf 106501)) (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 7822203205952626606120) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664621449384) (lf 1114240) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 129754989961380) (lf 6862900447727854010392) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430150867) (lf 8486313017503677579310) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 8191345237617185357836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85231410240267290920763402) (lf 107214463729692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 783718697226534940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 9371954901322555981888) (lf 16846135515) (lf 16846135515)) (node (lf 8255266875) (lf 990873290472652820) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140627843104918) (lf 1135001673426501676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 1026938369496236060) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838113) (lf 12013797408) (lf 8657838113) (lf 8657838113)) (node (lf 70926889394241) (lf 8707709969688055742500) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 1117015862219309152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115490054304) (lf 9150539916047970631720) (lf 106115490054304) (lf 106115490054304)) (node (lf 13429734148749317144620) (lf 693631311650439180) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026049810447) (lf 8855220865286147522584) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960574963860) (lf 9371954891426951331886) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023635) (lf 127552878673934) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 136352529055772) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564823) (lf 1080958476085461020) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 9150612004428334268512) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889558109) (lf 990876586591256602) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10625756967207516225560) (lf 864790093830291508) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570745373) (lf 1117024657037197340) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693667) (lf 974896) (lf 7315693667) (lf 7315693667)) (node (lf 3260685) (lf 129755660517418) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171595) (lf 3547567) (lf 1171595) (lf 1171595)) (node (lf 1044936279962468488) (lf 1117019164512288870) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1486246157188972554) (lf 8412499018511429255212) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104127393965) (lf 6936714439023520940044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 62125695672361) (lf 8265006119719660945432) (lf 62125695672361) (lf 62125695672361)) (node (lf 712789) (lf 8265096207105371308084) (lf 712789) (lf 712789)) (node (lf 7852564533) (lf 84672327663636) (lf 7852564533) (lf 7852564533))) (node (node (lf 85837127663781805736280084) (lf 1080971123556745246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639513) (lf 954862082686615580) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 78074452795406) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 1044956070164529178) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87650737709102135901454371) (lf 1008908580441292858) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 864795044787683500) (lf 6862999530218191224862) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1099008066820260004) (lf 1900723) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490073) (lf 1900592) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 15839314028) (lf 1204359)) (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9150593953745941037086) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803303) (lf 11006967844) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574514024582) (lf 3211615) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 59926672416805) (lf 837753097467166744) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 8855446056262632734764) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 8707709956493916209164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 783713199668314140) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 9150611983537613340730) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 1044938477575569428) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 810742500255236140) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528627387) (lf 1026926274868150300) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918370892693662) (lf 9932529684) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841345) (lf 10738466848) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 130857722298476) (lf 9463472261)) (node (lf 3154452519) (lf 1026938372113596502) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 9371729708147047514152) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315742763) (lf 5682263784414951669772) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8486213926217247342616) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8486340039101441851438) (lf 14430134419) (lf 14430134419)) (node (lf 16175169768) (lf 5682263785514463297550) (lf 16175169768) (lf 16175169768))) (node (node (lf 85232590957989897410068490) (lf 116557561364508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417831) (lf 1008898681950502940) (lf 417831) (lf 417831)) (node (lf 14967070875) (lf 9372026958916594040896) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8117288053041151606810) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 878307492130979886) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 1144031961552699420) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958095008) (lf 12013830180) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926084087873) (lf 122056797306916) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 1135030264486920288) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 827477) (lf 8486511172588747358248) (lf 827477) (lf 827477)) (node (lf 139104396091627) (lf 8117261023746805940236) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465350049934) (lf 8264952076524132401176) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283796) (lf 9298194936729743179822) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056371) (lf 108861181657102) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 139651063988252) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023575) (lf 837765192095219740) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 9298240000213807661152) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727329366109) (lf 103364428267546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954585) (lf 1008913530995081268) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714816837451367415836) (lf 1144050653250650140) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564517) (lf 12617441340) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 1900586) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1206988890263601156) (lf 3293509) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 90068884532267570048622602) (lf 1117024662070427760) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925325) (lf 6862999537914772619308) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 76969035513868) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893319) (lf 107212584484888) (lf 10268893319) (lf 10268893319)) (node (lf 91882494649641645491191848) (lf 9298113859841822457880) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120967255) (lf 9150620987438333214772) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 6051252713483388846100) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022454287) (lf 1144001176099864606) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 1035926877187244060) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 2023560) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139544861982818492) (lf 90170691190816) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 9150395795362336374814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1612353544697692198) (lf 16577822828) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3293467) (lf 999920069864292400) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 1062958376327938108) (lf 286725)) (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 8486340030305348829214) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 1048627) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3293515) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350187) (lf 1135043454868357240) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695883) (lf 8412553061706957799468) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 76974404222988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 878297595049787416) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 8855446045267516456984) (lf 483379) (lf 483379)) (node (lf 794709) (lf 8855301948771138011194) (lf 794709) (lf 794709)) (node (lf 16443547861) (lf 720657312829931540) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 864793387331960860) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 9396215820) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824415) (lf 103364830920736) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597579) (lf 3457321) (lf 15571058780) (lf 1597579)) (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 9298194927933650157598) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 120959567724636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 87970460827784) (lf 3457381) (lf 87970460827784) (lf 87970460827784)) (node (lf 59926403915789) (lf 1026904284635299864) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 9372026947921477763116) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 108861047439372) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 828750302635278472) (lf 86870746972188) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702591025317) (lf 1008893184392282140) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087635) (lf 9150539929242110165056) (lf 6376087635) (lf 6376087635)) (node (lf 1121531563521933496) (lf 15570468884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014032031887) (lf 1008913530458210348) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 963886874261880860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 846761400327438362) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743041) (lf 11006197796) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 1144031962425442390) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 8486340035802906968104) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846266603) (lf 891794099475218444) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 26941189316623) (lf 8264898033328603856920) (lf 26941189316623) (lf 26941189316623)) (node (lf 761941) (lf 8265096203806836424750) (lf 761941) (lf 761941)) (node (lf 2023669) (lf 8781343811501069385742) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 125353654517788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515687) (lf 1134999473395925020) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 9150548947436481200212) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 84665616908314) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 1026927929101942830) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311925) (lf 1135030259721961500) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181492323) (lf 1466410) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 103358119936042) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342651529) (lf 3244349) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402121) (lf 1080989267981631588) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035941177349128326) (lf 9150620980841263448104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 6936696424625011425292) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954846693886673028) (lf 3375485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 26941189365801) (lf 7896044216647034552344) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 8264979113515059462196) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 954870333990141982) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639449) (lf 1026916379263352860) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471756) (lf 9150621013826612281444) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 114852565098911132447113276) (lf 120956614574106) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100813465) (lf 1116999922052169780) (lf 15100813465) (lf 15100813465)) (node (lf 103916399665325) (lf 7895981169550786134046) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081112293) (lf 2023622) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195157) (lf 12616958000) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490079) (lf 129754989428796) (lf 9518673074317735018500)) (node (lf 88255274414894044227608580) (lf 1026927930309902400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 8265096195010743402526) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 9396355084) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593097067773902854) (lf 3178845) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 24741897609229) (lf 1144052853146370172) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794187) (lf 9150449846254446313516) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332299202606) (lf 990868890009862156) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214797333) (lf 878304192119652376) (lf 2214797333) (lf 2214797333)) (node (lf 1532083) (lf 9150611964845915668504) (lf 1532083) (lf 1532083)) (node (lf 696345) (lf 8265105217603160948794) (lf 696345) (lf 696345)) (node (lf 991351) (lf 990873288056324116) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 1026913083346157608) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064422427) (lf 1035930175722176540) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579599) (lf 108861181026318) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443678910) (lf 990900780410830880) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 15571075166) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1080980471888609364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356162593) (lf 6641611585233067819048) (lf 35738356162593) (lf 35738356162593)) (node (lf 1080992019110461608) (lf 1900680) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10738565256) (lf 3457383) (lf 10738565256) (lf 10738565256)) (node (lf 130303739076749) (lf 6198817661073102192664) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 6862999539014284247086) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946225) (lf 129751768203276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 50031738724379) (lf 95666840125468) (lf 50031738724379) (lf 50031738724379)) (node (lf 134702322458773) (lf 1134993975837704220) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255135771) (lf 8855446067257749012544) (lf 8255135771) (lf 8255135771)) (node (lf 8523849851) (lf 1044956069761875988) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 1080971124496269356) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 1117009263874179100) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 16577151002) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590849) (lf 990882084149395492) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 11745419399) (lf 1035951072684589152) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118368) (lf 9371810772940340330536) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 666609719254876172) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (node (lf 25841409253391) (lf 6641602569237720039448) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 8855446057362144362542) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 108861181001742) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 131950724382748) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 954857684640038940) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 9298167936022699835476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889607277) (lf 84670985617434) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625612834976808796184) (lf 1135014320159031342) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33538661785629) (lf 1135032458745249820) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 103358119960624) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 129749620228138) (lf 3178765) (lf 3178765)))) (node (node (node (lf 221195) (lf 3408193) (lf 221195) (lf 221195)) (node (lf 128105521160329) (lf 1135032463510175844) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 7084333445201925619756) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 1044923083875680268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087250813060) (lf 3539325) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 62125695688745) (lf 9150422813661565763608) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 8265006135112823734324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 693635709696950292) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569877) (lf 1008913529518686238) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120705081) (lf 1135002771930857500) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 9372063014101892137072) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 130852219371546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 864793392365174842) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 9371720695450234617886) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008067021611234) (lf 14899634270) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326229) (lf 130855172161584) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 14765572188) (lf 1335429)) (node (lf 99517413499043) (lf 1116998270033264704) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575611) (lf 8412724190796216795166) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 10335879194) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671480967) (lf 3293533) (lf 10671480967) (lf 10671480967)) (node (lf 59926403964941) (lf 774702701744455704) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738445) (lf 9298113870836938735660) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 103363488743436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929289) (lf 1008913529116033048) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661720085) (lf 9372026936926361485336) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 9150593969139103825978) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 891816090244972564) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 1116999921246863400) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 1144016568389681180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 127552878698510) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 15570567200) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 15839592556) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 1144030866671910996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 8264925063722461151272) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 15570370688) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (node (lf 129753983254668) (lf 7822131139562495524888) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698586323) (lf 7822257252446690033710) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990184) (lf 1044956069225005068) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85232590831888008332066826) (lf 102263909990428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 810740295393411100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 9298185939426093072448) (lf 14832853147) (lf 14832853147)) (node (lf 8255135803) (lf 6936696432321592819738) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627843104910) (lf 1144021519279570988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504365) (lf 1035945568885194780) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 10738393120) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926621089889) (lf 13288898596) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9298113868637915480104) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314407980) (lf 6936669403027247153164) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91277957943850287122137102) (lf 9297942723055982067736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 8486529190285791756334) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023603) (lf 103363622961166) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069845) (lf 138547794247708) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023615) (lf 1116987273641295900) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 9298185957018279116896) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492573) (lf 127553683980314) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516209176) (lf 878307492533633076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 1135039055815114780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6778806309) (lf 2023472) (lf 6778806309) (lf 6778806309)) (node (lf 3293453) (lf 13288603690) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1269899) (lf 3195205) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 1135033559263707238) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695949) (lf 8855220876281263800364) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 90169349013516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446957) (lf 7896161310237346398232) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885333) (lf 8486511179185817124916) (lf 8120885333) (lf 8120885333)) (node (lf 7852433461) (lf 8117261028144852451348) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736280076) (lf 1116979578335592478) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526453) (lf 963869282075574300) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 1114163) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1139548161054703804) (lf 990876589007536154) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532131) (lf 1008913531397734458) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 7896017198347805163550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 1900663) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162395) (lf 15838576688) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 15973531758) (lf 1335431)) (node (lf 95119098552453) (lf 1144019867797536832) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 9298167906335885885470) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 1114154) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722761) (lf 3277151) (lf 9597722761) (lf 9597722761)) (node (lf 33538393350157) (lf 864774695634042904) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 9150593961442522431532) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 13288701964) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 1116999920173121560) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025196665124454420) (lf 810734797835190300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376104027) (lf 9150620990736868098106) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 13288767508) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 837764098019508268) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001394393243) (lf 1080969471201902620) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 12013699092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808625) (lf 8191345248612301635616) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 15838740588) (lf 10000343173)) (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 96716463925156082222497824) (lf 6862999535715749363752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449960491) (lf 5903624713299868942348) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161191059) (lf 3162479) (lf 14161191059) (lf 14161191059)) (node (lf 26941189349415) (lf 9150296712871999160344) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 9150422825756193669166) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 81373390077966) (lf 958515) (lf 958515))) (node (node (lf 120409073868947) (lf 116561319460892) (lf 120409073868947) (lf 120409073868947)) (node (lf 319511) (lf 1026913080728420380) (lf 319511) (lf 319511)) (node (lf 14698569883) (lf 9298276011418640646208) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 1044923084815204378) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022470681) (lf 954870335063883822) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860077) (lf 1026943867054456860) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101313184) (lf 11006828580) (lf 15101313184) (lf 15101313184)) (node (lf 116061638510497148122693696) (lf 15570599972) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 1333096278779019300) (lf 1144037459110920203) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 178127595274244) (lf 8855446054063609479208) (lf 178127595274244) (lf 178127595274244)) (node (lf 132507057873069) (lf 8191048000041778364428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3473785) (lf 117110136283283) (lf 117110136283283)) (node (lf 130854635823270) (lf 8412526029114077249560) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 120955809267726) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 774706006654812190) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 864786790262095900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329612) (lf 9372026976508780085344) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 68726792364093) (lf 8117414153830718210074) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329823) (lf 1026919680415924276) (lf 12953329823) (lf 12953329823)) (node (lf 95509714830349899516968988) (lf 1144052852273938460) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604257418382426148) (lf 16577429564) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260687) (lf 15838576682) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1206988891270258698) (lf 3342661) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 90068884532266470469812234) (lf 1135039056821846128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679499) (lf 7084360466799689891884) (lf 1679499) (lf 1679499)) (node (lf 9298226494919463764140) (lf 108861046734860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429659287) (lf 711652313336627224) (lf 14429659287) (lf 14429659287)) (node (lf 11216124826914795126824) (lf 8265105198911463276568) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272537) (lf 9298239976024551850036) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 6936696429023057936404) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 1144021518340046878) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 1080962874132037660) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 98415686270988) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 10737762336) (lf 2089087) (lf 2089087))) (node (node (lf 55528088969251) (lf 1135009370007896122) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135012671898681516) (lf 9297969747952281223198) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1612353545167495206) (lf 15972810803) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3326235) (lf 127558113525808) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 120958896275516) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1008911878976176192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 9150422816960100646942) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 1466496) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3342667) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 1135043458626453624) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794243) (lf 9297996777246626889772) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567834670) (lf 846753699786522636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14429642887) (lf 810731505138958360) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 9150593950447406153752) (lf 417827) (lf 417827)) (node (lf 8120967253) (lf 9298023806540972556346) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 738671705970737172) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882882575) (lf 954870334661230632) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 954865381221548060) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 16577036300) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824383) (lf 8117414157129253093408) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335443) (lf 3522857) (lf 129757136912476) (lf 1335443)) (node (lf 125906229502117) (lf 1026937272601968724) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9298275992726942973982) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803241) (lf 15570878600) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9530605704) (lf 3359079) (lf 9530605704) (lf 9530605704)) (node (lf 59927477723149) (lf 1035911484024258584) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 9298276000423524368428) (lf 13893165199) (lf 13893165199)) (node (lf 9372022478413690945710) (lf 120955675049996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 828750302635262088) (lf 92368305192988) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 1026907583170199580) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255168603) (lf 9298113881832055013440) (lf 8255168603) (lf 8255168603)) (node (lf 136905708437688) (lf 129752305074196) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122606218076303) (lf 1026915282369413164) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126003273486450842) (lf 1008922871206674460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838175) (lf 10335182874) (lf 8657838175) (lf 8657838175)) (node (lf 70927023611969) (lf 990882084149346340) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 9150422822457658785832) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 81373255860236) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 34637904994319) (lf 8486258962213521129496) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241820693) (lf 8855392014166615818286) (lf 6241820693) (lf 6241820693)) (node (lf 2056437) (lf 87970459942926) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 125357412614172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515671) (lf 810742494416699420) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 8412724220483030745172) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 10335109146) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293663) (lf 1080959577409585198) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221912093) (lf 1144037459110920220) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 974890) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 13287948330) (lf 3514795) (lf 3514795)))) (node (node (node (lf 756688309476966532) (lf 3277117) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1117018061242564708) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 9372026945722454507560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 891800696545083404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416622125) (lf 8264979098121896673304) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 8855274923874838855732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 9530507278) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 963857191004717086) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639541) (lf 1035923578652311580) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 9298276031209849946212) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 122056126218266) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454617) (lf 1135006071473012788) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021045) (lf 8264916051025648255006) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 14764703795) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 990895278289027120) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 130854501072956) (lf 1106053)) (node (lf 95119098552483) (lf 1035935129564659776) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228243487) (lf 8265105202209998159902) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 9530572814) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593105863866925062) (lf 3195229) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926403964965) (lf 1144052856904466556) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925259) (lf 9298023798844391161900) (lf 1925259) (lf 1925259)) (node (lf 110621361574202983892762670) (lf 127552744456204) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10330428900450345598996) (lf 878307490654584856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466531) (lf 9298185917435860516888) (lf 1466531) (lf 1466531)) (node (lf 8120868889) (lf 9150548933142830039098) (lf 8120868889) (lf 8120868889)) (node (lf 1040503) (lf 9932505108) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 1026927928699289640) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576050203) (lf 1080966172666970140) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579551) (lf 9529876494) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148555360443547838) (lf 1062958374448889888) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 129757271130206) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862583857) (lf 6862972514117985091624) (lf 70922862583857) (lf 70922862583857)) (node (lf 1117020816129425576) (lf 15838806124) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 6420178589958019465240) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770998018190) (lf 7822230230848925761582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084202545) (lf 130851279847436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 32437673615379) (lf 107214061027356) (lf 32437673615379) (lf 32437673615379)) (node (lf 6936804533563976614036) (lf 1144001175226662940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967087323) (lf 9150593972437638709312) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 8707854076080038838292) (lf 8389615675) (lf 8389615675))) (node (node (lf 7010483411371519295630) (lf 1116987274916986924) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026797) (lf 1135023662652096540) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321697) (lf 84670985691162) (lf 6510321697) (lf 6510321697)) (node (lf 70926889525345) (lf 1062939679261065252) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 1080987065200279648) (lf 15503581351) (lf 15503581351)) (node (lf 106115624304800) (lf 7896161319033439420456) (lf 106115624304800) (lf 106115624304800)) (node (lf 68726792478821) (lf 5903651734897633214476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049810471) (lf 8264916047727113371672) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206549) (lf 9150593962542034059310) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056439) (lf 9529851918) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 131954482479132) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466519) (lf 1008900880973791260) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 9298185950421209350228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732019293) (lf 846761396367917082) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10625756950164884652056) (lf 837768496066019380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 1117019159478976540) (lf 68723570810925) (lf 68723570810925)) (node (lf 8634112179769926238370) (lf 417840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195149) (lf 12616957994) (lf 3195149) (lf 3195149)))) (node (node (node (lf 352267) (lf 3440961) (lf 352267) (lf 352267)) (node (lf 828755251310133384) (lf 1144039659006836836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 647179) (lf 7822203208151649861676) (lf 647179) (lf 647179)) (node (lf 139104127590573) (lf 738667307521572876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 9297996766251510611992) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 8855301945472603127860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 6936669407425293664276) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 1026907585788018718) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 837768490630152220) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451359) (lf 9372081028500401651824) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 10335813658) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2885984291) (lf 878307492936286266) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472877) (lf 7895990176750040891422) (lf 139101174472877) (lf 139101174472877)) (node (lf 1062977070778040484) (lf 14899142750) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375385) (lf 14764703792) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 14899789918) (lf 1597573)) (node (lf 125905692565667) (lf 1116999922857476160) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575599) (lf 8486511167091189219358) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404901) (lf 10738532384) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11745353871) (lf 3342685) (lf 11745353871) (lf 11745353871)) (node (lf 33538393350181) (lf 783709901133414424) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480269) (lf 8265105209906579554348) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 8117414146134136815628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954912905) (lf 1026904287253135384) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593337380) (lf 9298275989428408090648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 991257) (lf 9298167921729048674362) (lf 991257) (lf 991257)) (node (lf 2089207) (lf 103364025614356) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 954868679756480540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918371161194654) (lf 693635714461679636) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841393) (lf 129753110380576) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 172037) (lf 3178801) (lf 15973810286) (lf 172037)) (node (lf 1368103) (lf 1008923973604081750) (lf 1368103) (lf 1368103)) (node (lf 70922862567457) (lf 9150368779262130241576) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570256915) (lf 3260781) (lf 5570256915) (lf 5570256915)) (node (lf 129754989961356) (lf 8264852997332330070040) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916691) (lf 8264979110216524578862) (lf 14295916691) (lf 14295916691)) (node (lf 16175186156) (lf 990868892426141708) (lf 16175186156) (lf 16175186156))) (node (node (lf 85232590957989897477251082) (lf 105562444922908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857884217955877012) (lf 864783491727163420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 9150666030031676768320) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 891800697484607514) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 837765197531136046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504349) (lf 1117010363385823260) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101313244) (lf 16577200160) (lf 15101313244) (lf 15101313244)) (node (lf 70926621089857) (lf 1071965573972082724) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 1135030259721961483) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 8265105207707556298792) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 891797398010150924) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 6862999526919656341528) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497172) (lf 8855464071760653877294) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 846754803861651470) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 138551552344092) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 1135001672419213340) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 9150621011627589025888) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492541) (lf 1071941381091885082) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805829785) (lf 954870335466537012) (lf 10805829785) (lf 10805829785)) (node (lf 95509714830349899919687724) (lf 1144046255204073500) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852630117) (lf 12616958003) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 14764703786) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1135033563021803622) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679555) (lf 9150368781461153497132) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8117306059743079727116) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 3342721) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446953) (lf 8265096191712208519192) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167513) (lf 9150593965840568942644) (lf 5839167513) (lf 5839167513)) (node (lf 16980582645) (lf 8707556838504631844884) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663781805736230924) (lf 1116999920575774750) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416622761) (lf 1008905279020367900) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1466504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1139548161054572732) (lf 1044957169676173338) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15235063971) (lf 1026922978950807610) (lf 15235063971) (lf 15235063971)) (node (lf 1135012671898730676) (lf 8264952079822667284510) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 2023656) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 15972810800) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1622144) (lf 1597575)) (node (lf 125905692598437) (lf 1144021520621748288) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 9371954882630858309662) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915945) (lf 1114160) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805698701) (lf 3318163) (lf 10805698701) (lf 10805698701)) (node (lf 59927477755949) (lf 954846689523630104) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 9298167914032467279916) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 990900779068653580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 720660063086346376) (lf 1134990678310223896) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447589) (lf 837756396002066460) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869907) (lf 9298239979323086733370) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 990900779605524500) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122608365609119) (lf 864785695783780396) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001528610971) (lf 1116998268757737500) (lf 138001528610971) (lf 138001528610971)) (node (lf 1843297) (lf 16577101844) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 1044956070567182368) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 15972958318) (lf 11074084997)) (node (lf 6912598055) (lf 1080981571400237142) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 8486313014205142695976) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8255266859) (lf 6051198665889813790732) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994347) (lf 9297870665461944008728) (lf 34637904994347) (lf 34637904994347)) (node (lf 8043744303020015894674) (lf 7822284274044454305838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 8117234003248553295886) (lf 1007715) (lf 1007715))) (node (node (lf 837756402512576650) (lf 117660831105052) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123072213014) (lf 1035920280117379100) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 9372062987713613070400) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 720660611364814874) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 1008901983371526190) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860061) (lf 1035951066443415580) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101296800) (lf 16577232932) (lf 15101296800) (lf 15101296800)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10268778631) (lf 3506491) (lf 10268778631) (lf 10268778631)) (node (lf 1333096279248805926) (lf 1144037459983581280) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 127008023044231) (lf 9150593959243499175976) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 1044919785340747788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 130853629116558) (lf 8486313005409049673752) (lf 130853629116558) (lf 130853629116558)) (node (lf 122609976631495) (lf 9372026949020989390894) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 122055320911886) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477269) (lf 783713205909569566) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 954858784151683100) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 9298276029010826690656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 1044938477978222618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813471) (lf 1026927929504596020) (lf 15100813471) (lf 15100813471)) (node (lf 106115557187765) (lf 6862945487022662680606) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132963) (lf 1622067) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293455) (lf 15972810794) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9887652997285959254020) (lf 3162443) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884532267569981440010) (lf 1135039060579942512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695939) (lf 8264952087519248678956) (lf 1695939) (lf 1695939)) (node (lf 9298240007367613317292) (lf 9395585036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333678124) (lf 9150548914451132366872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 991319) (lf 9372026952319524274228) (lf 991319) (lf 991319)) (node (lf 16980549861) (lf 891800697081954324) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022421519) (lf 774711504212951080) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 1116991671687872540) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 135799081615372) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 87969520500768) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 29140078370853) (lf 1135014320964337722) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 7822257243650597011486) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 15973376110) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375389) (lf 127558247759920) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c23e81e9091a15840ee81e300ea00442428021061a212c1d483df0b3243c436786c701c63b447fd8a5912aa247c4f385a3018e3c4a7fdcff912b215243938a529da301d403880731da23a347a98ffb1e2206140a88924a29b435c4a847298e2a1ca27a7cf4f1ca605bc7a9514ba29624d41de8928a2970efc1e9899ca2930b6c12786a0a28f01c40545141891a12142cc91410b2545163ed914391c622ca837c71520dd446603a8073223125d61c3906e91fb23f428a8974a28301d40398419020a06ba4acc9410f32256289fc627225d44f620d8450a27701c4008801900e6019c0524395860a04ac1ca5139860a0e5289bc07500e644d61a38343035d448603a8073224123be47888eea26706ec8925131836a2852897c715070a1c92896c529030a04d2895c35308a144a60598134a24f21f403d512580e201cc054487591c621d2891c067014d43f620b90fca24310642288347035d447e09a911da0ba1f3288dc4b309d521f63eb886b10f9446621182db06ae06ba88bc22100cd21c6438887311d9211646d8844a22b032c18c485991e221624dbc401080626da308c42305b5091e30e82470c211fc63f88318a22721b421e51118bbe1b8a887d0e10631433e38a8385219d189638a86250e49443635886af2075442e38a90ce951329e454487a314a5424e182840b02561c341b980f12125442620c8450a20f1c541c286f70c4e1c92882c6d90eed432621286a2942343245278a790f722842864d0c9220a1ed450351058f6e1ee452750e38dfe438a876c37d21d7106c225508fa1d6423a540d0ed0f6a1e7c54050f38e060cd2849c18b067e424c40550eba1d643ca881c16f1e3543ee0b68e5aa1af25043d58954a183435c860484b884243ea3e4c7c910950c661818318a2031c5c39b878a929b24dc3db894ca1af031403a807121ae01d4038815d0292058472d50ff86160fb41ba8703066529f653e87ad0f52284253eca7d0f6e2862412c8c7104943f60398451068a0b6a87dc07521f30c343a183a8a1ef01c415b8071004600443328231056143d6066854702563bd2879ca1d0f72297a46cc8db11b143c68788a5f0f2a2962878c7ab0f3e2a32874c07321d143be37f8776a1db293c3ce8a5e866f0c2c19b50eb8f3e1e8450350e98d360b7a873c07521ab0c3486a50e586160dd419950e38cc21dd2870c84311ad06d60da8a590f5a281a0dac7ab0f7228620d8c1b106a606d286bd0d702d6430e0aa8e4ea18301d403890c12185437e0e790dd8f9e436e47188109ddf3bbc0ac8f18a1b31c0c3bb50c380ea01c486c50c1a182430a86cd0c11de9435e03a80711cd63c0c0a88f3a9f3f3dcc75a814b1f3d435620a83a0915b231c45650d38e2a1be486983450e49232638a86fd06f61c923e5c7cb11921b0a3f8c8430fe1434e2e38610908723a442150d18e861e3a426c7cb109a0cfa411c86f11b6208a453c8f1114d433e37b87249dd3059477450cd8db60d72865c7070669432650a87bb14a5431e11585f2a18b04241ae50c39dd2059471d50c18fe638f40a78e488fe705640a58f028f8f1f1c3f950bf861a1c5c3a186e2a17b1c442e085faa1770c2c198433586160cd285cc07100460044118822f07e20ada85bc32704613e8e0388fa31f9b42d47e682a51cf542d6146828f1d2142ce5428a890f362852153c2a71f8942c63978393860a0e4a7d1c0711ce33ebc73882951f4542be3d98a84a15b0a5431d865485c31cdc3c642df85be0d4417050ab83ea094a3f4c8c10fd142a625984d6a14f14d40a0477b8326063c0a2830d07461b3c1ae432f86160cba3bcc77b0d8e1de2852c30d0e7a0e9a626c71b01fa12cc27445f5861a0e822f7c7190496173430744538d8e1b6426a41278bde1b242fa411f824e0d1c08f444f88a60d0c2274c4b989a31243cf8c4aa14734cc6ae87b71ac135ae69b8d6b0f3635b2850c0bb0281427e38285eca13b106c3c7509b916a21de4698876a1330df4139909786a2112a84ac3810e51424e46d885088cb115423250918e2a0e14394508f9512294c3d38a1498b331641a9879089b71c6c34984910972161c3a084e906a61e3a269c4d30d96136a846c6c70db2134262cc71709d21b643c54af9a11a2be457f84f1160d315e07084d698a70e1c3944c4f989e316462f84f118a5313e6278c5709ea3142627c4fb0a0e313a846caf515fa13d457b4af589f6141c57a508b8df21c8a844c1050b1e109c27486d90f1d421e018829900f6421617e90838f9e238c41c427980de09e2840c8e1105141fe1ba844ca0fb1f4c418c8c111251f163e28830a0f71904248481d913e207283cc5370dc541de3b686e29057238c41550758596023a82cd059105541ce29d8490a0ab00c482a807b80d201ea838c63d058609e2837c6f70e4d023e035808ea0db0dfc228506b91d2232a834c6ad0ca5419e31d8652a0cb0cfc42088f11099418e41488e10f994186213873720a51f6647087d8a0bf04541ae505d91c21fd282dc7f720b3238c3ed50579172227c3ea50558412206e3e888d31035414e38b85850f1d414638c824706b90e9621087430749413e256809a8447084c111802ca09b0dfc0f18124a0971c5c34f9049849e1852823c2470c1d08161b08303040a0f0418b504581fa13a2821c5c10bf10876107821d0059) (ReplayFast.packedGroup 6 0x1852306c7190c1908163798204a08f1c64823460f8e32183a309c7190c25119e22a846688c7115423145cf88b2173a0fcc30f03f1411638d904489cf1c6c27344ef8e3613ba274c71b09d113b638d84ec8dab1b548b051c99d2a23060518e20913b230444e511f80d20544059911f00fd471e1ae8119238b0c8c07151c3a36640328e0c4a5092146a629991a8a37f064c0c7835ca2d701cc8b551bd88ea12042ae48c3913e230a789c0690c760a5478951bb8efe1a2a8dcc63b1f9d46de027805106b946d6254852f0b6a16528d9c2951f9d46c63ae85509fcf00f47f3506b867e1b0c835884ea35f13142a7423584d20d72116c235002a08b28d6c44906ea0dfc07151ab83420d728d4c5310dc5469e136835ca317469c0b1918aa34f39a40ab8f388ff71f143fd4857867e21cc42b47f791c61fda86dd0db02b6059c79c50db9f2205347b2488fa1b6223a8d2c5d10c65468e01f826b04693cd679a8e651caa053c74b4f359e6a052c0b28f5c9e6b3e1c0ac8f348f9f238c3e751a188ae12428b4c07522d10e9618683a4a33f282450f879f142d224e44988c110f139768cf8eb302b639728cfc15702de3dc28b5c19122d546763a0878e98d71d7432a4c6998d231843cf8c6aa337420c17f4e4f9c9e058c0a681671cb5393e8cd816f02b6393a8cdce6b02ae3cea275c71b0d9613aa8ccc6e3200a11642485197868a0b728cac43305fd22ae46d88aa907f21ac41f519389661b8a465c8cb0d85464602080bb01d5463e70a838d1c3946367b7838d1fc12036450880ca317053472c518582f2400a8c0c14d02be3bca8bcc5af0a9d45d600f849090cf219c80047e591c61f928b3c3530891454608680d0a253035c3f3c8d30fcd446e12182dc87470c341d147f58fea2384407481790d6205a850c71b2235401632486470dc5400e03991749fa710cc0e84e538a5e394a7c7c32306b9219e433901b0eae407a7c6d01d093a405a433d0011fa6219a751c5ad0a99219e75188670146388a79bc02909213c563c4859896a70adc5a94ea3a0363c5474e4ea18e7a0e8a459c4590dc5219e7e988671f1622cc76c82c11fa122ce219846d05fe20e447188b323153a7e47087f511713a4e1bf84489ccf168c2a8420d8626083272bc37d089511be237846d22f1391684088b09c17046c1ae48b988de11ac894486790ce028471148679f1a4004749807308da461445c8e670866395c0b1815f02ce3a847518e451d3e195405d90a70a6a22cc45b8179028a238c460838b1022219c1eb83131e6e00f47054f3781c6042c2d481d29ccf3e3c7338f158066459a749d0011d263c540d38f8b029a3d8a78ace9300e63e2c0a6815f02ce3d8c78e916b20293a4e8008e931e6e05e40d391811fa611b48c5846f08d622c447087f51e2a04da79bcfd31f1610cc24d846d1e6e462c03988b3116e238c460883910ce0bfc1ec82bb0716026c00d8f630a76051a7c6c09d1c453cde236918b116e230443383d91e2b0e347e84e9380e6401479b8f831d26052c0ae81651eb23c5480181a722d53cde0398f8d034e395c79b81571ccd3e367c68e671cae057c29d90a11c893e360b1816f02ae05a47c68f3722d63bfa802c46f08da22e48028e930542454245cce9d230a11bc236807d0faa227c45c918b8caa406a8c4c8b707b2461e4608866a30b0a7c14e8ea28faf21ac3eb5183822e039240ac8c11029460604e8e12a2ff20e417f48299052238441b4e5782c6053472b517d91c6223a47ac8ab11b623d28bdc71b09d545e61c6827aa2ef14bc2cc5175813645ce02680ac9fa70a7c1428fd2a2e316d424a852f0b3215742b0878522df1c043ba516d80ea45ae05d90a6a2d302ec29d8140a2cf11b487551658e361c5c2ce51638e361c5c2c95161869a1b7c307515f84ce019a390c7210dc545761898230a2b7052c7a780b3223d1fe646087f8a2b3014c232515785b61a9a8aac1fb0569454e15090eba1d601ea8a8c65520ae01f28a7c59b112944c623b847d21e30c44187802ca1d7415c32a4197832e413a86bc60308c943463a58654907b227c41e50b3a16640ac2d09032a167169c2d69022a15f0084009849701093fee22a905106ba11942338241090a128c01684bb09d13f9e136811b00cd3d3e034802f02ba01e20cbc19703360d727a0c23d20853c4e017807f20ae194a2cdc89f1171165e2cd84810b2d3b46241848b0b292a3634c8693092129f608084e894f31c5c21090d08f1f1c5c3c74a1d87d20e8639e877486630c341f2833306620e840228215017600b24f9c30d13e528668598a7914321e5450e4a798f421eb45464a1594fa285454287b114f106d689881b5215e294a729c5b50ac1221e443847293e7107c1d0495d891a11f4038912503d215844ae89f31ca63b440ad81591d0d3b4674681571fcd394e03a80711e9d27ce4ae912503d23fe44aa914d12b2279e1c090ea92bb11f489281e9091a15840f180110042111c7fc895d1282255486b88f912a21c9c37d86fd01ca24ec498854501963c42393c7150e4d25764f391251ff211f40f4848d0ac207740f189f30b5a01d4038801100423a347a98fcb02a23c44071832707d63eb4146899d025625724f9c07500e20044010896b13e604ac7a28e531ea605ac77680e3064e0fac7a0828d1345279e8928ff9088a)) (q (ReplayFast.packedGroup 6 0x4906710923d1c423f9474a92411f620a6478b803300f61f4443b80672486401c0b584cb2386134c54f8b390a2e080c5d68b7324471bf4911524380263a5414c8131006601ec3e888770fce1f3482e8493099211749228f5b0a6a429c0a281df248549162648e95006602cc0a8922f01ae034480482030a2616d459d52438ac2064c4405241807e48fe033923d80a6400291dc49f030a024291cc0e30e12039291bc645246b190c371523381c6039438490baa4631c1c19b522f81660544468522d851a473631e81ef23990836260845b041a039a915c7d7110d41de24984910ac2191483b5229a3521b8c3228490a44301cc25686b30c82179c910522790aa226a912c6dd09d1424e32084a50d66424a909c52f0a6a40247ad849f2425488e1bd872681db009c11740e781da004c07352218bc2486290fc7670dc548760c8809aa43714f43715219892619d48d0c76d0ece46a48d086e2a42f064486b5215808a08bc01380e4a4270614046521189960342907c7cf00fd23a63ea87cd0f8a1f64474520d8012023a905c03103de01fc83188a0a4131f3403f479388421d0c3c951118bca4442903c5c70c1d48162368278a40711d42418678a40322b442751ffa0c609e28fec4b309d147ee3fc8472a3f3174433c51f78c821acc33c51f5895616628f9c523027147c628e854ea0bf047482f51ef89ca04228ecc51d23b147b63eb8078a3d70a1c7e751c98e021dda098c131239147a6004808a8caf17640f786571c8a09e28f3c7c504f1479605981550269478e07f8103005947860c981450746220436c86c723bf135c2b151dd84aa0bf2327c64f0aa5476e0f78278a3b316842a75073895241ca8ebc053005947563aa86b10ca9474e16091d10fb6023a8e8c06b0c7621528b8c4a922e1473e13c8833110d375e439900a826340346eb81308bc307dc2f051cd85a609e28e5c4a700b20aec04d51c783ea00b28d9c523026d04c680691b3026210e28dcc16b005e01fa098cfe5201a0a843ea859b026246e432a51c389961172098c131200e40343aa9010a2c301148e3512d91861a2288fc52310a1435e05d814098b3014c053413198b204c424d84a1201e4004896805321ad424e30186a291c305e40cf819320123d6c08cc52911c10446088811906b9376e2528462826304c48068dd79fca1ac480845e18bc217fc2e7413182623162473c4a700b2026a098d1c3087204c40bc8fe50f9a1f6488f4131a386375c8e18439026240247f2900d2126403c4738ddaa2b702ec0724ddba01237740478091008e40040c284a51eb6429c53e84628263470c0988dd78fb61f3c21cc03300f504c68e18fe5202216d48968567026206ec6eb8ddb22b6023c04880010096012403d87d5107a0bfc2158405087207ac19f8117101a3c5c0a8818aa2b7239c7f250d7a1ae402a896c08700ee029a098cfe5238601f43e687d9026205e488fc8e7012104c67f291c3201a01f43ea87c502623d6c29a814307163f3c869c63b216b0b0413d50938f9a1f643ea88c300d218dc1658ea1012215bc42850718e8610841d1504389464002098d1c300fa1f3482e87d9026240247a0c18511a23c56003808c8263470c2da852f02612c6601380e2826304a403e87cd2002128c2cc83a5201a01dc0348fcf056e18ec5a48b1902622142750c63705961a2a62cced50142388262bc63b10a12bd602c887291e3028476a48e9811e002413c48e785823f3a3bdc0750ef5065e039819689b71a6426d48e380da456a470c02f223d236e0de909291a712a478a48d180da44b2467c7111e81233614190b48fe705443f948cb8e12315a463c71718b122f628a8af484ef01bc13b427d80de09f2452c711208517ee38885fa8bfb1c442fe45f98e2217e213fc06f04fd09ee037827a914301bc8384397860a0e5a38fc70d0e3d1e0e38787828f031c3c3c0413b80da04ea099c06d026504e60368138826f01b409b413580da04d2048c06b01210c76181831c862f0c0c18b431b86060c6a045c06b0115024e0358092811b01ac046407980d201e203ec06900f901fe034807e91030c347504873894a435a430c87310c1209e439882690d7236c440481991b62062419c86b10651ff643587fc8fdb21ac3f647e190d61f8242ac8e310a9201645088049147231c452489f91d2232a44cc8e911cd222e47488a290b723a442d480191d220020f9c8f103e5201e478880690d3227c43447c191a61f02444c8d31115214647088508f7f23843df488591c222f2441c8e111311b0e46886c291032334361487f919e1b0a258c889096111ce441847290ab22042394853910a11ca428c87f08e50cfe42a833e909f214c19f481990a20cfa3e1c84f067d07ce40c81f2801b1f0c00647c18f8200323dfc7bf001925d638a8974848f1c641234a7d897629f2170c71705c118961c286248c331864869509d8e2e4272853c075214d422638b908898a71c54629508b8e2a422a84ac7152129050e03a8142827f01d409f414580ea05120a3c075028d11a622a846888c31154230504f80e6413a04dc07301351e2e38b878a87530c341d443a7861a0e9a3c9c7170f251e3638b878c828301d40a044bf88ae12fa042c07101091c9638a87248e471c5439147918e2e1e42061c31101850cce1858332a0931c6482446158e32) (ReplayFast.packedGroup 6 0x402c43992a8a5570b7c5af52a99daa3f9480782cb02623e14808844f08760b7c5ae52a785960242952c63b051209e2951c63b04f123060a288c102814a861358230a53b002c13c5075894241d294dc3670e3d4a5e1ab82dca52715842ae87010e721b8a945c0b324cd4a263a1842188421e3292cc41f0289494e44c8760a49f05e40e75243830616949295009906211ca789d1f124863a563f088969baf04c47c28dd91bba3a549278ed500e63884026900108aa129c789803d1bae052c0b28f5b200e02ec01690a7034e06840d2846308ca13a412584cd06ba046c0724dd79d2a40240188fe500f21f543e28dd6a2f313148bc521f849617340fc4dd79bae3f3a8f5c5d920d1375e8048e95053240049278ed51c4201340f78dd69e274a4c74a8f1702623e140ae924f1daa40042538f132015415608284ec9e273a54804803102623e147f280790fa620c43e8887705323c5c0fd8fcf0562482c789900f201a1acc3209055200e132c8e185d10cee1d2c2aa85b12021415629a9054a0d318dc8345055a0123a547f2829903f6493c76a80731bb237747e782b12416403c789900d09261acc3208679092219ec2f285df08ae487a789c1ef006201e43ea87c50532176431d90551e260bb413c51c58216019a8d3c12100cd099613291a6a013493c76a8e21009a01cc74a81311f0a37646ee8fb1007e400422a900923d602ec01681f524b2059480390a7034206941ae811b2389496674a924f1daa38847d8900123d63f9480480bb1f9e0a1c01f845500e6013401681ed00fa1f543e28dd79142375c80751eb9d2a3c5c0179259249e3b54710804d2002129c7d8803f1bb23f9474a81311f0a0574017900908aa01cc6ee85351e9e1f543e887c50fce4a5c033810b251240348f5849311c21244807928b01824a142f59236a51338847d8803f249e3b54026929700ce042c80081311f0a3a547a787d10fce1f543e2859b1fca0574017845500e60a848058873201e1ab431b86530ba24a1494452979c424a6c7d850099d2a04c47c28f5b029640243e991af806601e2804d009200e04c47c285af1eb6148c74a814b106246ba804ce9502623e147ad814b006601e43e98815253a042c94b900902fa16a40e75297a49e3b5480084a708aa37746ec8e2125264a5c8068493009a118c039852f09be124494fd23f246d4a769278ed51c4201347d8803f00ce4a6e135900aa52f3a540988f851bba37649278ed51c423ec480084a725263f947ad814b006601e43ea883d0f9a0134232803f00d20a84805887304d63f9c303900f00ce1ab431b811306ba4a5c804852925331274428529782623e149278ed51c4201340d6809b05760bfc94ac43b20214a4e74a81311f0a3d6c0a58f1701664a0e01792831e9d4a461bc83328fdb1fb444b528f8a7e10741d1528d88b62832945d24f1daa38840268073251300b47e7928783da2282942c027015e08c418980cea5071f443f3924aa5030b5c16c835ca4ff133491b527d82fa074293dc1ab24f306b41ae51f18b4a47c2615c2eb1855496674a900702623e140b280790fa620c440a87d10fce16bc78b84c7021a153c0e7851b0a4605e492c8f5aa4ef02ec0a2527589561242939c491028a1d141d1527182f2026a937c0bd24db137c25f526b843200b2934d13910c21b0a933c17d0a5204d2932c63d04f1015602a926380ae0d728d5c1a523554986291817b026a1fd40e752599d2a04c47c2900702ca496478b525f803a08c292ec84d103e097a92dc63b052a09f4831807ca4b305040579151898e454292bd0590121238622a88e0a4ab060c2d49253a486073c928c8150fb9493e098924d810e02a2925c4c922a14926089835ca48f01741ae5243893e490a922c0b301a1490e0c1808ca47f124c3b684cf0ac548f6320907380ea41ca917c563028a230620f8880824b0de40924131918204c2909c497055a010c04248e18c824702098c1311c42238474a81171e2e401c0b584d3099207945d385ad2021410e43e91c28263400471088e1022e3c5c098900b0992042c74a80331bb237748218f5b016605440688079237f1fa43e9504380a6124c29a9043214e076c0c981950aba417c626860708cd410e29a8493022e03040f2855d0ac21db426b48f1853201ea470ce2111e2388491e8e951c42402c7f28033247e09ac7d8829900f61f4c41887cd20ba09b4470803d237e401c91980af01763d6c291815911a24024821900108ca187c262854f0a22144c55451bf9c42238401e8e950262402c7f28033247e09ac7d8829900f61f343ec87d5103a09b412a8dd91bba124c8008455237e133c26690bb246e038c01080bb01723d6c9098463092214bc2745213894a128c8079009059648ea8dfc13109263ec407383132176081c3b680092426158a470ce951c42402c7f28033247e09ac7d8829900f61f4c418826504da3c5c80088e1200e05ac26591d909a6402454f84a30a2e119430f8bac91c33a5414c803300f61f443f387cd20ba37646ee88e1245e3d6c8df90a6a45f02cc91748e19d2a0a64019807b0fa21f9c3e6905d0faa1f146ec8ddd015e48bc7ad8535017e0d7492188e10285490e1c58fcf24830b040f78276a45f04c426484931d2a00cc0a8922f01a2402428985171ca616d48378bc2a47f3884920803d247d))) (q (q (ReplayFast.packedGroup 6 0x115c989539785fe420c03f53958a460e349b187fb25c104c6048813105fd4e4e0b2807ca72300fc18f826704554e3e17e836905fd4e360f788a0a71700c447847718ee21b8a9c4c5370b254e1e02c802ca70b182c1ae538382620bf29bdc04326f54e0616082fca6ff1224353537d834a02ec939537b85520212970c63d25c14de61c1826ea60f01642539306a6ef04340e7442d807e10b29bac10b03a94dce36c86c709ad4dc6244802ca6df106c2558790a6db02ec86b853d214e4dae91c84d101c9007600e85ef08c94da63449367906623129b2c7c504f94d8e1c6815b02714d8605f818f02814d7e1bb832ea6bb059c7e9535b864e08aa9acc26103ea08aa9abc0b9022603a29aac2c1011d4d4e2f585e30dc54d460ef809aa01711e4805534f86ce0c6a9a6c3050816215a091c37901c2048a85ec23d21794d2e0fa9160a6930fbc3bc4f3780ea14fc1ce8f36a68f0a1c03d53458c82124c8ae919d09214d0e2f38497055a47da239c06d0c760a4c1c6847310a61fe43e2813900164baa8d8c1670b4a14748d853418926122c32d8562a67f0a8403d532188764c8299ec10509d14cee2f38676a67305942a891eda3da225a99bd2fb00fd4cd638084d4a667447403c5331a5f601f2923c05b248d4cbe7a087cca65b028c717532b834e051a691cd230a1614146974d25862a0a5c5a34d239a461444692532982ae3d02993cb8917320eb45bb5325804e00540745323993a143c64953218b66075298fd00f06354c761d18144a63710d45cd51c188aa470298cc31515314c5e0a591aea62b0164253846297372e5c22d8b9aa62703f48bd53118402080c1ee4f379e6e0512987c00f24bd4c360e68179209d4c2e02280e92613009c11852cf854601fa7f4c585084e1e42748c49501093a1e8bd92cf09d139ee386837301e22062739c4e9117935461e383cd0776338263dcc7b190e2d1c1d68b4a990f31ec1d883b718f9320e30186a305b60164274846898f72d2463d83c319050a9e1538fe91aa10a9e64382a71d0e0a4c73d4c879ce63a42640d309191e32041d68c86a6134c2464183b918f94c261d983c518f54afe03792be854f0a541534e9b81c23a6a07dc0fb01ee00b2983c69708c93fa61508e729e8341743ec849f1e813ece2ef91a89f5f04040164e9b8e120cd2739ce731fd20a8c7d74e73853a0a647d94d519ce63a6c14b8e7891e72264479444388060bac11d844295ff4c1c6a88afd0a222bfa6a8c5170a263542983c4f909fe14045835305807a01040534b8b979a2de41dc8b8a9ce70a8414d829f1ce54a6e375929aa0b71f244764d458e321c5c3504d43808a038a57ccb2d163a0ee458f48d18166054c91d905b11a122f657c88bd1a8613f427b8d4a9a8735142848d50917b143c45e85031a854c0e8db8066a60309ac05352fd898e4bf297fc2a10d5a1952959d2b30fa53c5678a8134a5fb05ac97492fba0fa153a2b2c05308c5157e2af84790ac947a614482c105fe20e441b882b0fb247a495252f980663f3a97bc53b032a16528f2c52323c94bd626391d8a5e71ff444b52f1871a221c419827aa3c347840a052ef82360c8407152ed850e09da046c7d50fbe01ec000808ca5d718ec13e52e9805e05ac03c487f82b246ba221c36908852096412887e8cff08ac1178621119119de33b847b0cfd4b9e29d8142a5cb15f484e86d92089208e01690f104920d72221c25f1046110a39cc7390e761242971c1d7012e06da208c4110f014b86161827aa5bf014c43952dd892a157296dc72d0f011bbe377836b078a445296cc4250d360b8296bc6c70d9615f427483530f1d4b5634a8790a5532a343c652598d8a1b4c26b5235900e1fba8fac6410cf5457e39b878e9ccf1474733515d8a5e12a424844bf897e48da82bc85111621952768c4831da2164c213878ca01f2094423500da4b2435a445c25b11161772805c48b0cf1402629a855c9117222c4105007891615727f2c04101093f3e0b280789f6314d40a24f8588e620c42a64f5b832a435a78bc7150c553b5633f86790e7248d2710d1d90a3a402206ad15d01a937760bd808c841307bc1044dd9a0ae01ea6ebc52310a91cd60ce91f48b9b00bc03d41318fb220da096ce212002014c22a8dd700764aa403881311f0a37646ee812d08ea11e424a846308ca401c0b0814f1e2e3d6c86b80bb020a00b40a285cd0496107c0fc835d085b046c8af412d9f9e388480080531bae00ec95481311f0a021404e82811fca3b54160812d201a484c7d8900b10e6403c25091cd21021f1441b87df012206fc17f86af202104b67e78e211bae4aa401d8fe5013a3b5416080850502400402981311f0a18ec8058873201e128435692d3116220dc32982fd05fe174c0df842d01221f7c3ed88c30f8a474434490d30e6a08f42fd812d2272218445752d385821f64840907500124a92968c60706b94b3e2518464a59b006c03352cb8a7606da964c6410d494b1e0d39168a58b120404c90d6a55b1c1c956512da25a214a961c2bb04f549c615d9270a5830e8c3a28490a57b0a6c95e52b590a24ad295ec637257a47aa95fc63b0512194c95ec59b10a54aee42b88dea57300e42ec845ca56f148c8bc52b5911a45e2959c83122f14ac62389178a55f0d5c0db52ad844e42ea954cdd71c4202748008e2100a6) (ReplayFast.packedGroup 6 0x23943b14f35892222ce22b88b29daf1254727c0bb0a6a48bc86b4e4182924a2a537c7cb11c929ae156867c94cf05249224a638df61c8a524c53b1eb528ee29181592661289e24a900894170b04902935493ef12cc27349dda78a438494d49c3892e02124dbc0bb027d269e22a805d238d263607e812092df1e4453c841b07f125163978762922f1bcc18c48f39c9e3cd2477c70901c24a423f8c4b311951ba61e486510ec1110e374844186e21c7a1f4c48f090a01cc8a482de854f2164858427590b22102052c3e9091e11f40388011003201cc05286790cfa09d453393c712ea448a13ac2a713ba0fa44d391252792282c1e0827503760d9c37581df03ca25bc48b8945080f03c41f8c0c70fe2043a153d22314ce44941538a4903ca145c48b42a7a446144453342758a222922052c3e900e2008c008807307e2282c2038a6704ea08cc11793cb2792029213ac40714ce0fc450583e9134e01d403882a708824e8c1ba83ed13ee29ac4a293c9224243f4228896f1386106c095827514de1e547a64441880e299c1f88a0b0882270c9e490fc888301c41f489a7054e0fc4505844107c627dc13a9125128a277403a80110042078c0ee891701c625bc063812b1dd511061f88a0b1f460fa44d382e5131a0df44ee8071054e0eac2038a6700ea110420a83a908a21cac0f493bc88830fa44d3807107f60a9a203c3f114160fa44d38071004600449e083812446257439382330d8e0a9c22089c305ca0ba4203444180ea105c1d483fa87e30fa44d3802300220fc4533922304663e8c17882f5080f26349e38a6287e30fa44d3807507e21edc3dc87a114c62924537912503be212c874896f13ee270c4a2827505ce04ac7a243f187d2269c00c848500e63fe417882f505ce263453189c304860b7c16d869709fe142c1a984651476428451343e9a1ce4304505844314ce0db41f48a6b0f5a0fc49e989f70802101c43793d0880f4304505844314ce0fa453587ad0dce0db420343f18886299c8608a0b07d229ac3d686e706da439c247847d00e201cc326867507e2270c201844114de212c4fb88710ddf06ec05444418dce1cb43b0841191d6101e46c871e87e301cc16f90e90d0229bc203872d25b623cc3b043e9a182282c2218a6706da01c403983e913ee1bbc22082b5056219a41f88a6313ba1edc3758ff905de270c12182db084a1c7c53788d511de1042220d0c11416110c53386ef07d227dc200836d21ce01d403981fb043627749e2884310da26dc155866914c61edc7fc8ed71ec2110417781bb02f639024dbd0e70886299c8608a0b06da07ec377821b13ba4f14421886d07d227dc2008945136e298c3db8ff908820bbc0dd81bf1c83270c88c896e936f4304505844314ce1bbc038807326021aea377c071131a4f54531866921720ad2221d0c1141601d4038802300220084039922313ba4e94221906f12ea0d141a18385122e251407182db131a08c406389c3056a0bac3b98f111dda05647204443a182282c91189dd06c2439c03a8071004600440398a6b277e4f1c4c68231056a110c3918c530e521b1c37d891722760d141a18a2703760ea416d86ef136e270c42182eb2225110e4c680710022006403986b305be02a405389c30376019c22181e50f6629229dfd223091e11f40388023002201cc33a82b504624c049d853a5a446123c23e80710046004415b82b104624ec41c2862720de19d2860c48f08fa01c40118011277e4e9453393c10702425439386fb21820adc15886750c4e08c2860ca2714d62774246847d00ea004401083e113ee251407585630a9603348608ef503ba04ac4b753a5a77e277487393a507de0f8453589f70e5e4ef40f49124a77b251453586eb06ce123423e807500e229242b087ab0a923adc7ba876302a24ef447553bfa4460fac53393a5a792113a873c3ab274a282c22790e703d2078c4a289f71492245c1db89dd24464f329d2c3ab277e277491193a514ce4f5c4c653bf875a4efa9ebc07107560adc9ea8a630cd229ac1d987ad13ee3fe49dd82eb13854f5617b87b71ff14f4e4258a6f07d229ac03882b7056a0eac1f083e503f6282c4ee840706c21bc418b884310da4f468998440a79f107416d53cd8a2a299a9e5c37704d6019448b851714ce1bf43924781a2aa0c5a12dc23b04b51cc6378831888231cc4200807308221e044e1868105bd4f260f481e31492145448b487186da1b9c1d9872f088221c43b053c78c4e42429e2c6eb062d4f0e1ba870321754f061c0906ea77f0f144fb83e914d51a0e37b872288231a0c3d2873108214ef64228318a77701d49cf53b98e5e44e29dbc4250f211e0e3968782a76b10741d44fa380e23e8c15a89a6a767107435253b180460044911909104610fa603a83e92149273e4e789ec92bf06144af49cf939e0f144fe53afa102417413d827708e2002c09c52578ec6226446b4a898942495c8e6481b9036082a540ca8115114eb6024804b10310dee1bd8332a7570dec37e90baa7530fc42b153a780fe0f6c8c3d1870fa525364a68950a74b01c410d82b0a7470f7c87353a1946229642a58a228caf0a3c31e82d30cad4e7e20e85f4a73b46fc03f539b8ee619ea9ccc28705824d540488009025609da518d3990a8e15245185399927615144aa49678ad215b44b3531388aa)) (q (ReplayFast.packedGroup 6 0x228423785d103da42dc09653658a764f9245cc03f00e605e40d381ad26ca39641ae802d085a07b472388a10ff622e2412c2c3051218dc3568e69117e23148a1882b107e448432988a105fe0bf473a85d103da10cc12a803f025a019c11883790a4f0c9c090452585860a2403786370d5a127489686890a4a149c45f88c5228620ac41f91210ca622849c782fd0bae174c0f8882504b94df62ec829b0ca54d960d381ad018610b41ae534183da08ba94cc419089149ae0b385a52362223c7e95265807e0ad2914ceab013a38b290dc689110a22c28c3c16303a1452629a9186a27714d493b512389923ca279dc16302d23c02774c073009a00fc87847f38fe63ba40ae816b1e753ba63f98ee91de94476114926a81db004c076506386160c3c1194f0385aa3c0c0a24f879fbe0e347b64f03818248da77ec16302de3e426f3d07d00fd37360d3904f0036051a6e0c479091619ea6d7c7190e3601642344d9b8322050a6ccc4930cee4d0433e4d959b2a05bc0b58efc9b2b3e1c0b48f029b1f12cc2684d8d8066055c1c6936500fd362e38c84689ae707bc9324835892648a23dfc16523e11d7e23a93cc8d7b3ef41468fda87b714a4428433b8a3a18f494c43398a4614747b343098a5205f409b430786160c341fd42d586220c340a2420781fe03e46a14063840e018c1409149006601ec3ea87c51b164f2c6ca8dfd1ae64b7c6c642078f7e081c031828106120c14019807b0faa1f343e2905d05aa363c0968d9b1b4e055c09c84711b5d0b563df82071b32018c140803300f60c1c3ea88690f8a1efc103854322920cec19c83050c9a370413b93cb05aa20d444c86c10d7a0c141818db1025a058c1ed83d5086e1d7a3dfc2071b9e018c1408309060a0c1c019806900f61f543e687c520ba1efc0238dc320c609dc9e584710c6a0aec6e68309060a37f46d3904f02f204ea6e6c063050200cc03d87d110ee1dcc2499119098211742e886751bfa1acc6f842079b9a373c1038d8f9b62447409642079b9e379c03182ab050200cc03d87d50f8a20741828307060636c46e18db927b6059413b82071bfa37c417582ed0d662df45c783df1739018e8a480631b1d447601991229b370c24181803322d6366c2648169273a035a6e6c0a11ae9368e38284d687af02ec022832701d5082e29f921a80c7018c2e88dcf041636e42f38df080c700cc9f78063092644746cc812d053a01ec3ea87c510d2368c1eb867d0c6a36be9df8dc29b4745ac89d8d9a87af0a7418283030e960f6c1eb8157086a36ba6ccc309060a00cc6e68d991b46055c03c87d50f9a1f1482e813908e24efc6e04d99825214d46cc913b82d24fd288ed3ef0066373c09691231b61018e9f780631b9e04b46f3937d223a44ec3a58da71b364e9c90b53efa7de4fc41848305060e00cc0348dcf1bce44746d381911b860a1c9a390630faa1f3431e87c50f7e4fcc6fe53f5899244a29f9c277008e0aec82753f180c64fbe24987730cfa18d46e78dc320c70c141838033050e418c9a340639bce36c488e913b25f205946d38d9b0faa1f4c3e2881510624b1c6f585a50a3a47c42a884c10e96018c9d3c4791663122c33e4063817636c46e78305060e01dc86b81791b86073c0e8828704ee042c17580e5015a018c598537d860a0c0c019937c9b33368c90b8d98a6fb0a740b793a6a30f01cc9be916ca2470a74891918700f54fb624987730ac54fae00b802b04554fa6255809aa7cf0c7c11653e58176051a9f1c475090619f285dc70721754f8602c84a708c94f7e2de8560a7bb1c6c082835c9e2f1c6478b53db9b72370c14693caa7b3124c3b98e52a37712748dd5395864e08b2917c101245d49860a79260a23f01b488f496fa20225ba374c6ed0dd12a261698a889aa30a149ca48718f5a21c2643cd51190d492e01b924aa4170a1c9054ea18d5a3a824eec36713b94d8e2919362a763422c9d852ef807a4bba971c42325c547be02d91ee83e70c1c0f950d38512434a8e1c03723854d5e01e9356a6b300fc9ac534f8dd64d3a9ebc4ab035a109404d53d5892a3f929e9c49526f54f0e1f693c29d370de474d53d181fa42822f0c6470bc129f638d8a7c8c4b1be431253cd890619ea9e5c305060e18f413e420b8066082a9cdc49327354f2603393c5822e02a2831d06304f94d963ea863d26c94efe1828307052209f29dec0f9036d4e9629a8560a29345246e7512980660c241819129235d45266e180332292418c9a353a388760bfa9b5c41705c54d6e3658726a5db1dcc88c48f18d5a1a22105c8f105321f5440e820aa5b714742ba52b382ca4a4695992f8a517220c2bb524589824812917c0fd09c64daa891c29d224547ce08880e2a23b056443f911d23e5481601e811722b547ce184830523e5432686486a0a3d716d42ae513b80660c2418192e9099644ea8e3c04526b5410e019904325d1082e18383030062082a8a4c305060e0b04976513b82d644a689487d090271f9c4094207860e0c0c0188206a2470c14181816308660f52890c29b23d5446629a8562a1fb0e640c9813ea1cf0654870c53b0281430600388110fca034285cc4c92571421e1659086a0130e1c3934fa3a6c20d7245cc14911713e3e07e84629ec3128c2484f5b898a47627a6c0db00593d1608084688f97269c7c747638f96) (q (ReplayFast.packedGroup 6 0x7b4a0792a31ed20bbc0a5927c8ec74cfc3e988150fa21f9c3ea87c5054201340ae810d01a2002c7ed92a305760bbc98640b788b611bc019944b267e1f4c40a87d50f8a20f42cd85d1054200fc0268077016e4b7c1358de51bbe378c6f080671fa2042c85692690e9604b415f8f1d085a5064089832703da07d41ae92eb05b20e2c827841907ed0afe019933f0fa21f9c3ea87c50ba6175c150815d01a2517c00580b5057d02de019933f0fa620c440a87d50f8a166c2e985d7054212b401f804d00e637dc6f98df51be2406422a846508c6182c5378f25085a4e148168a7d0f7e3f6c01690250c7642b40f6940f04fa3da4397838d0296499c0be93e5016e1d8a537cdf11bea00cc99f87d3102a1f443f387d50f8a20f42cd85d30bae0a840ae810d01a2472ca2f800b016a496c7ed427b8c764e8c537827aa897406c57a9034a4d3058c219944b2329496e85682bfa546496c15f872f24d1529e1c5913aa87f0c9ca1f9418a94b0e349d74dcd8a7637329c2c4a7009a4ffc9c254a384ce4142a50d40f1ea1527e14a8fc8a93b3f641ed8f46a8a302e4a28549b882a0f8c44054998a6a366a08ccf25205a04647b45497a8f6026c71581790322046470a5429857650a2a4acf9920d2524e45d87d7267d52468d588e6a913166ca4453338d5a40da933c14b2666499aa47c43b03a9523622c81f70059522e2ec8fbca913176489082091fbd4e8e35893a2a83f507c7ee52678296499aa43c2871fb942169a38fdc8a5b421499f452b8a5a14ac3b1548386ea0d72537c9450e5e29ba7d4c299050e3ea2237c46f013e520aa42ce2300b221cc716548388de028470643db893a0f6aa40c0bd09a151fe2da852f11a551f61c692e0a8f712ac0ce809aa8f31a6c34f862aa25b18dc89652f3a8f24bcc8f254798a46132c0aa854ea8ef45ec2ce5475858618f40f791ce90ab215445f4c5780de315a0cbc2d9032d1c861ae82350e4218aa2a8c75d02b61542a39c8a30bb951c60c890a6a8df0c4418580e2a8db23bc19987030abd51ae53e8468a8d3105c2255467882e0b72a08c4351f354fce3ae93f28613053418487f58fea5042a32c8a1105250f2a31c4c91e3948a6193922928c3009c6a1545f8992299aa2ec2831fb947c608691f0a0af0a7c3ae9056a8b7106c3c854598e8a0e9aa2bc17d0a5215daa2ac60b08d1514e0a68309871a0c22a28c0bb036543469ea944105024342a27c1f70b9d472e219919502be472c0e6544d8c760a2432a544b85764c3219dc06f0675512616193caa88f0e340a68b84a31310d48c454458c6e1952a21c7850e91510624a8562a87f009c075543d85860a1417f543b915a2372a1cc57f0b7950de104887aa86b239c15d9194a86710cc0a694010a120732a0bc11b282d49e601f826b009a019c21681132502413c8559278a86320c495b529786a64a5aa17c59b0cb150b6458800528574204952542983da4a8aa13c0bf00595096185830f0461508e3f480d0a84300f408980b901c9507e0f788cd11415076133826106b90af615e82bf0f85506e1449067114217440f69419845e08c419382b6986b0bc41738c34a82f0c8c6a15195853e4652a0ac11301720422a09c0eb00ca4c22a08c17d2801503e8d5916c88e7148c0ad8472a5a33f9c9688464a81b01cc0d380bb028e239c4d3940b883a0b729e5c28527955026253846301fa1194303845500e6419c2e8940702420d740d688e705764a940f6802d01b608c2a03c3870d6e18ca9edc03f04ce4f6aa02c2ff239705e48e55403804e08aaa00c14d1fa54e162318465085a13949c253ff835a4ff616c88e68f9701cc8b680bb01d606840d287ca88df11bc9fe8d7a9b5f129c6d753fd88de1c6438d804d08ce3792104c29b0b3618ec1049066a7f70a7c63553f983da4fde53e802ca7eb386c8908e30a0cf0a2483342098f8a207410482ed23b54fc629193f088df11bc6c18d7700e6013401d90f1a1e24d0622a8de088df11bc9a08e22a7e70754447855490cb033c3f38864a7530b0c34550578c6e1ab482b5189853e1ac43ab91890ca93b5e8c884950a6a4f549d48ed6a7e3053c2a753ef81f202fc853534188de4d02722c29b0c7639129f2c43b0b5607429a0c09d1d3948a615491c6846b098c11a4e459c8a4df28f8c15f03a942ae30290aa88df48a423780ad1c3e4d048f853db864608aa9a0caf500b238c47178e17094e119430393db0d5a387470a828905864f2c09688b91c36010c9e982a91c5213142d78523029e153c44a859b107a1f1483482fd254a174412a934091730b0c14488b89c8b39148ed53db834e026c16e841d25cd47c68f88e2ea79b0a140a6838d25c21fec184457582fa14a42ba51fb80da14a48fd8e40a3e3387c253805908ca17dc8f8939da73a38aa9e5c433029a0e3417f93af106d4efe42d87c29b0305846c0539d9aea35e42928e1ca3e32bd47184d858176350a6c0c4cb23e1209629a814288df48a404e846f1d590f6e03683da88df2bd4253809d1d5e18dc74586ad1b02361402c84650c0e17dc23184551cfe0a2416185251d52139426f88250d1211bc73a88b99ae63914890446f813a3a2c7578e7f05860a243568e69007e09ac03388b920060b741a1841d02424d9472c846f10720bfc85bc43b1d6111be16182890c6e1ab48a1882b0ca6) (ReplayFast.packedGroup 6 0x11ba943c46d23b52d562878b54a4fb1d642aa52798176038a934c5370b39496e3b984930cf948ae36984d0a41b13842ca52098ee636628eed2230e4e1be411851cb80961f0a8c2c41b0d49458620f81b69e773cec096512982ba01fa891c7190e2a18c2889c51b21ad11be019846ea2070c2c187822aa1e741bc39386fb0ac542b6185948280af015c855508582de055c7b246ab8eae1aaa43ed1b910fa470a7c3c637245537ee42191128d0f1a1c32c4de387f243cc1f94dd9893e21426e9d42f0fa9373e02984669b6b491c27284689b631d5c32c4d8582d2404a537d1031e5923a676081511d7921861f38144802b009c00a80ea8f9705a40b78f328ea302ec8b046c3905609e2355c6ab28891a1e0198dd88ca7269c1ae446f89420b4c168c8e900f50b3e03d87d50f9a1f143ec920d25450b262628fd6857f0e340ab93af24110a9602c8462835b052c0be93e4816f0c9c6c240b1816e02c47fa40b5862608aa058c46f016e02c47d582a5006601ec3e88877057e4ae2058c0b708de06b4a4f8f0f0992387c01f804d1b9e374c01980a11fd63fcc7c084a715ea118c135815d1fee019c03c863701fa1f543e881210b361f143f3887706be0e1c925845d001602c405a85d10bae174c3198fc90d524bac95186550e5e0b44167906a835b02dc70f8dd51ba2028401f804d08de10b47f58ff3094e09ac033811325a2527c05b8ff31fd62bd47fb8637094e11943038f811baa3744237803300ee01ec3ea87cd0fa21f4c3e2887710620afc22e85d1035a3fc43df83db29423fba0d6c1ad1f925064a1488e6857f00cc03d87d50b363fcc7f58af51fee18dc22d86530d563fe205bc2bf1c5e0afc23780b7059114968568fa485935214019949327e902de15f948508de0a8415f80b700660b2471886370d5a388c7088059094e11942fb933f292e1f5415d859b107a230c17f92ff0d0e1e6c71942c9857e388c7188059094e11942fb939d0d5a0afc7118059008a11bc15080b7006601dca3d82bb267e38743ea859b107a1f1416442bf814202de23780b704f701dc05640b788de01dc05b827b0a4a3efc9c587d50f8a512c15f452580664cfc3ea8525098608247ed92df1fa1130e2618fbc8a4b00cc99f82a10faa166c83494891f8109ee13d944b08de02dc13d8fbf27161f543e28077057f507c81d427b88de02dc13d803305421764a45933f0faa1f443e287e7057e3c240ae924b00163ed457a8fc111423e9215fc46f016e09ec2ec948b009a01dc0398fa5056a0afc7e084c3a5be3ed215fc63b007a00cc99f87d50f8a20f42cd82a10d5a0b0c45092e125fe465417f82fd03da0e2c3a5812d1f6a10ac12a845507ea3d34033427b9f2e17647bd40b788de00cc01f80b71bc60a8413d82bf267e1f543e887d30b3621dc40a906908ba37fc701901d098213142868505224640a43e58f6d0296075421d903e857f0a84019949484f709ec7be8de304f63e5413580b71f321ab46da8db11b6e36cc237803f009a00cc0338f8b094e119499f85f70faa14942cd87c528123e4a06ac00b03da035213dc2bf08de00cc6f1933f0fa620c43ea87c5107a166c3e685d1054202dc01f804d00ee09ec21684c304d65064033830f03ea07dc08986c31fbe37247e886370d5a0d74253846325fe1d2c4308fd7281e1d44a4e812d035a50d2430c7bf1fb221840b2917890c3146c291940d1e8d1d46193943f099a313426786e3035a0e6c473841707ed1b0e03b941903ea0c3c0f682a111424a8c701901d05760d74253846311ce06b48188c4d0f7e29ba261d333206e3f6c16182c9a3ba506a13dc2bf08de00cc6f1933f0fa620543ea88690f8a20f42cd87cd0ba6175c2e882a1016e00fc03b84c1098a130c13d826b28320c3c0fa8a6f1fbe37246e18dc71fae18dc356943f25fe04b415b8163086646543a8822d05760b243618313064621841ea940f072e5274a1984ab230929bea0c81ed11424bac814838b287e44ec7c3812c84f70a8499990371bea37c413d8fda857f11bc05b8de314de09ac019933f0faa1f142cd82a1007e01340398067057e36746cf8f291e163c7435688a108aa129c231940927f10afe085846f08b600cc99f87d10fce174403b815d01b20c4c11682b707560afc7e884a708c603f4a038120857f00cc99f87d10fce0574925800b22521f4c40a87d50f8a166c15088a12546407470082bb057e239ca26817905de073213dc2c3215a465413d4a6fa6663c942648a6f2031378e23780331f2e378c8428dfb1bf200fc01987d10fa621dc40a845d09821324262850d0a0a406c79390270f963dac0a581d5087640f26f1c46f290e11bc05b8f97206a09ac2e8903b007e00cc03b807b0faa1f146f18f271fba4a1ca0c4de3806601ec3e887e70faa1f140ae924b001622847ee40b788de512c05b876300664cfc3e887d310ee205422e84c10992131428685051bc64b7c6f28de128c6405493c90172396073c0b1814b025a0f5c7b151cb82f205f48b68f629bc700fc6fb8df320323c9481293850f9640b47b4817d0296073a05bc0b70ec73e5496f8f8a816f512c237803308b602dc35887631bbf4b7c80f4763a67e1f4c41888150faa1f1415084ad007e01340398df71be6406422a846508c6182c3b18f25085a4e148168a7d0b521efc7ed802d204a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dec960465b8ece196c3b68f349ce3016c8b04d6f82963d043e6931699c305f40a590df262d328614791cc99330b648274c97896e12d40a24bed892e0abc7f247fba3661fec13b4be79efe0e3479f4a4586160ddc1ae4a37881642c21e6ca37076a0f3c1e68b92946f28dc5b783d319d528de1de83bb170126ae1e783bd19c111260f4844892f71bac887929a92cf259c52f8a370ae225aa4b3c967148a15ac4bd49919f9a39c2174c9ab17ce2604174899097cf0bcc17289c6935726ac4bf82ed13312f965f28c9717ce15c46504be599322f942b48bec993315ac2b68c98875f0ebc1e483c119d535aea798d6b1ade34eaa3dc05928f602b2a85c05300cd3c660b2815d1e3153ce3be950e9f8b1e84a85426385323f1202bc26300ad42ae13190aa90e310044384ea189423a8296ec5b525b94e36141938c8c13178c304547f870253ca806c0bb20194a8601f92a0a4df14dc9375415833e51fa027c04f2829549e37d8d8ea5c703e4971551d820a5472641c4a5190549ce03a9272841b00e41064ffba48e3fea8e7c06f239d4a160099284a527122c94955258e7e124297fc0bb201a02da96ec52f25b917961c592ff22e5177e2ef85e48c1307dc30485ceaa47432416d55218d4243248ce551f890619d2a5bc4c502ca52dc97c52a789424a9a02dc05b017e118c08290a6aa3b15fc8fe551b85423ea2a8cd22301c5427e84f87050dba1342a8bc69b2a2b10943c655138a3a127c03592bca9db1b14a76941caa2335bc6b58d719ade35c2a87d5111ad635bca8755118f3a1e943cb8d3c9ae31ec46b84d6f8f6e1e846b7550f8f3a1e5469c4d6f8f5a35baa86c7991a5d542e3ca879f1a6154266458ca30f3632926f1c343088a10746f154638066518c03f5383a706023a9bbc5a926ed490e0b09242aa0f1f9c9254d7fa5d205ac6bf4f138f7e0594789889700021f5c7e755059b821582a81c4a90d761a8a167c2a105820b3aa80c0b1014d53fe25984629ec314ec03a84551ec153f61578e90a9f71f6483a54f9907a0bfa9fdc6370d5a4feaa7bc6ad23294fa60d38598a75f01349f44863871a4ebc43183d4a8eb0a0ca3a54f5863205cc4028848a9e71884392534f818e4d3aa78c3810df21c9a4c6c1e706fe2632a77c317201e097298ec61b0e461ca436483450c1d48ae310908a816f134c05d941700ea1b14a76908d007e46dc05b80e102260d74a0e81f5046200b438288b2816f134c05d908d247202dc26884b526391b16362922aa9db1b8436684d0990f2a8c57383b715b531ee5eb8bd30f3e2f025c2cc7b190e2e145b783af16e12e161e083b51709539ea738b76a9d753aca768d2f0f4a35827e2c2a3051a3f12a76c7a30f7634faa75c7b70f6a1e7469954e9808a0c9c1194e559d2e390c0aa8e54a9cf0ed41e68b888b9f190c2e74295852a11ba92fc03f24be019a2c0c5810af61242a13c03f045e0ddca0e91b7284d53960ac8078a91f16c4a4748338976040406147fd8df61c9a09cc7fd106604e2a71c47b08f2106c20a8748a2eb01cc2569175209d538636686e106160c4426880eaa9bf001445054dd8e4e18aaa6dc28708dd4e1e039830f062211549c354d98c82124c8ae52a1861e0c2c2f392a09afb0a246be4dcb9b120a1c6e554d7815245ce8b9904ea9ab0aac2f391a2a9a700ec36f86cd061e0c2c15482330456511e13585ec953b0b0472241c58866511a0e0c1c1038a06f45cc41c195e6070454e4ce7878a0ecc67354d180e200ec8eb52cb86960d3c1868311027e4b2c16a54cf852211ba183c773060d533624988e0a86350c43e951d7861e0c4422a91d6a99711541878311007a475aa64cba107722e12a63c2af13854d8e29a82d49b1b00cc148807f1b1a1f34005905d26c55316072837901d54fde2498ed50eda19da2f2c5e510690a9602c84a708aa01cc152801d27ed530e3e692f8a93f059ca4f45198a321eb40ea54c181a2002c95154bfa3fa158a2e5c5cb0c1d52f638386e2a97740ac2d29032a97317a485454b78fa620c42d78554a96b05e41d681cca9674b3c83e85549f6717947d954b18516476aa57c4810ac52c6658c91c6a8db0de4a3654ad834e026aa31d4630fa150ce2499432a90705f47208529290552ae29d81a7028152a60d39364a94305b4a4fc75d0aa952763818336a92f48dc92d5129805e44a2a4ac38b2931524e0b591b91aff35fc3e9536982ae4b3e01892cea23f447c4464d738c7a4da46b954898db21dd2a43c0fd09d9206e0b48315103601faa42c7fb026535fe41892f49afb35fc6be835ca9071fdc44d8576a8c721dc22e544b9d3205347364f5d82a23d72919c0f92465441636591049ddf3bbc0ab816f1de950fe26287bea86b19143c654338ee64e923b8c57f09d11dae3b58770a85f16c4811542997322f143cd8bc6a19b1b3c866541f878a2d5aa0dc48108ea46f48b78560a8330dfc090540f864e0fcaa06c4cd017a039209bc133026e002c238827ca813060c21b85b303a1501e96581449e5f13242628f2e90c308b40768860a7f3064c1cc8824a7eb0d5c1a281209a97352c3d48d48a7cb208c126835ca73b009c0a0538582b23d023bdc77b028104e609c800b04f94c3601e942101d60c441ae51eb8a5e47aa6f3c03302de379c733c7591ccd4bfe15d8276a5a3122c2b1446f8c7a) (ReplayFast.packedGroup 6 0x4132293c5872339135668a812b1835036e0f180da890b0a24aad40dbaaba0de429380da85d300cc893845c8247115c23b856109b1037e06f8bc32a7a2f0206fc0df17b21ebc5e940df8f6a552a06dc1230e0e0ba42f8955d07be048c1bc956d05d2432c5d480db01be3a6c03286d10dba11642e385c9190a4424242841b00be55741f68b390abe488c01695492742450482289671d65121618590ad236e094a174c37902460ba4228835122c10ba61bc81232196036c06f8b3908a2106489e82e90b2e4504989805f00590ba618583792aba0f7c09190cb01b60ba406f83ed07d6488c59c8e9b08a20d546428419227a185c2af87071c76017c6398f330e9222cc016848500e24e84232895d1d66521c26a4e3b9d360c2caa4805f18e63ccc01684bf8e9222ca174c3790246432c06d80df1d360194383955d07d60fb41858451082e0ba402f835106aa12fc8b0802c9a8f14ec93b4c958d72179c35b4c85a21226da5f4d2d127352ea65f68126897f4c4c25f495d9cee257414c82871f4d25767d6828d1f951fce1468faa8da71c1c2f944d58ace42745f244bf88b211dc25f85f284831fcc64a8e5b1c92052473541258e8241e2091c241024655741f582411d360384384812506f20c2c2a28121088a417c36984d48a8b00fc7ce428f8fb21f8a120ce6d2aba0fac1bc954301be036c19381e317d201c40428477051e09045d4862f243e557a147c95d2aba0facaa180df17d20214147832701b60fb41bc8b39048215147de424180ca09041374b3983c604942df495daaba078c147812507da16fc59c454592ba08042a24be983c639b462a428f824a39b4813955d07be0fac0928d472a86036c73680b1229626dc5f48327051d2fa66428b5117d204ac7b24d47aa86557419381251cda409c2ec8fb8992b32548618e3c992b05840a78e3a9323264414d8c9498c33fd4a2e8fbe851f31847e5828f1f59318614d82891f4d315605880a898a300bc8df4ba98dfa0de43934b399a8e2ea24aecf4d1672257464f4b398a961524649454598aa31442a485451671315662a8c610a8e2d1264ac2891cdd31466288b3a92bb151c64a42e985d22572799c48f26e131ce24684870059049679981e7024a14bc2de4823aae231ca092d55d07da3ccc0f3956b0ac611dca9d8125295e0de4ab9812101be036c88491652aea0134411809aaaeb5574799812507d655bc0f380a89047105c41155739e66079c2de557188b631baab7c03b1d21546ea8d8990aa7711f42468562824b3ccc0f381249f3b09847774f3383c655741f6956b0abd39b6aae83eb03c639b4ab592089cdb55741f58f9d1f3e3ccc7364f9f8076270a799c3792aba0fb41ef83eb03c64e9c88481429cdb55741f683eb1e6654ec736830b06f24f8c9d38f9d03c63e7c79e956d882e11427cfc41927ba164c0d94f3d8152017c04d4e6d83c616fa72fcf9f1cda397c0b28f3caad70de407081209cdb39b47cf4f9d83c60492799c37903c60d442284e6d829e05647364e8d9d1a05640aa8e4c9d1b3adc0a88f329cef3a3473b82831d013dc623e848f0cf93ace7ce8eb302963dc2ab4c477091219f2598d3e32aaa2cc42cc51bf82d64ba48df80d88d7b1af47554ba9979a2ea42a28bbc848311f423b8240872b102c1ca4945877e2512052c947014a00b29bfc47f26fd559e1b8823b04b955963d5879917b5558e5a8845b1699558624b8674aabf02c4122805f015552be23a94aeaabb078c227555b8d5a0b0c63a50db88fa12342ae4d4fa1b604b26a3cd470a8e15246a74d479a8e152c6aa5559816202aa628cc510a963182aabc3bf1eb9555623a84790b31397672e812c857f0a4415f555383b2554620c81b2aa730de406d9538a29707648a55549aa922542aa7c79f17b955365e18bc50f2a2f1aa2ac05d094a5152aa5c7ab17a954f63d4953caa9324ec2838940a1f722ac2fc4f5d8f56404274cce5f1d32056c75a4eef83ea08ba72ad0fb1caa3bbc0b58f5c9cab43ec72a4f7382ae05bc7b955479e363a640b59012a5a311ec9685545a31604b2aa1c37903c60482a25cdcf08c612942f74f899f12512c72f4f899f123d7c0b18f3c9f13055c0a58f88aa83115480c553f8bce18caa9ecbd90f6a2f12307c9a70c1d12fe33d8dc1097d452e20c940693fb452c4d989fd07762552a9dc717083642b2a03d407035d43eea9d90fb1c76056c72450fb82a643eaa9dc1691ddd318e3ca8c62aa730ccc36580c2972b2e245c8879f1729501ea03813eaa6f152c2a48a24977710541d14b2f965e2eec5d88571178d2eee2b6856b17752cbe5928b230ad22cbaa9ac6c707452ebe3ae816d09962eba7a6cb4f16ae15145a6424581be3d32120c245048154ce32f8778aa631a6c16e552f8c9212420e7c897102e073a92ac69711cd43060c1925521824ddaa96d0c922bd54ae0c192a68483090401655298b9200b248bc3b7018e245aa87c73f0f154b0643b92b8a4a7090c171507b80e612b483d500788f6401a07fca79084e06c40db919d01fe05128d9c6eb2536494c46b51618b9207e2887ccf9075a34c286fc6c70dae17ca364c6dd0d9213427f2c0f91f9b16140d94f77830605ec7bb445f94fa00b422f810709d93dfe8088f79071a3f8a79fc2031f791fee0c282c10ff504e609c88969e6b14ec86b92770352)) (q (ReplayFast.packedGroup 6 0xc6c18b80c717152c365878aa516062c345a1c7ab07a2404256ecadd167b102c182871101e20cfc406818b02562c2e5ba84fd16ed2b2611e8711119e22bc9a680f101ea2b2456c4af9810619ac15b4ac9919e22a442182030de60c5c1db8c870a222aa2560c40b060a1c445608adf15f22d0c61b8ac9047e03c4832891695f3174457c8a930a2a2cea57cc3b7025618bc7af4ac1966a2b046208af918592b7e56f812c95f308fc46d4adf876e0ee45a290e316792ae655c8be317c214545564ab995be2c2c55c8c1b157a308459580c70cca438c1db8c270a922be43984ab99572332c5924af9909220140bb8077056d2ae655c8b2721c62cb457c8f5c95730edc80887ab0a2a2ae48718abe96172fec5fb8bf9163a438caab8bfc95bf233c454884315be2ac45fd851517ed2b7e3798203062e0edc5928b2b0a2a2a42563c78d0d2a1e3c97385672a2e34745638c231576145460b4ac795be316c6328515158d2b7e56f8cb31aca2c2c66a94af179132ce2058305196633645e78b1104760edc095891701e236948324cb399662a9c665c3b7025932ce6598515177d32ce46d823b0a2a332a56fccb319f62dec56f94af8476236a68ecaeb1a3a145468943eb86ea0fac22554978afa427294cc719049e0d7289ad13525315196350824f0d49390e0b081671c85466601882a300f5416632086b30d413a0e07c95529cf313342679198932310d41429464859f0a8416082cf0c760014000827920b24d52466c9912a363a0c4668e7899530ee45a34991aa362642646cc8d1951521e45888851d41517699e907aa86b29f445e53878faa4e2a5f4c77317d147e61559496a2a73ebc9684be9a7363ebc5f44d638a66158a2e6c4b908c505460a885cd1c2923a66ac8d5b0f5a34b22e6c1511ede05440b4812d270e057479c85cd1ed200bc7a893d91ed64cfc3e88877054216d406291531ca6157c23a84c105d242e42e88f631e86014c96f846304d61adc70386328b9b05447b48f510b9a1abca1a45cd82a23da47a88f671ac6057479c80c50b9a028447445cd8b4e127c2e687d50f9a3d8c461888325be3db416591f8a2a73d44017874b0ee63dac35891530c6e50d67b192df1ed94e860f2806698e71304639538782d605447b25383917e46ea9b8c63710a14d1e9d3856088c31c6c38c84609ac70a1c7a34d619ac2358c3d68d32a3bf1b64363874723bd32ae1a38343036d329e066831887430eac1d08b84991f03342a394f4991b329c64787951919329e3d0879b194d32a66558c910f5a32a299ec531091a12042ef532b86ea0df4118531f855653a24bdc36712f54b6e3b4876f11654a8638183329f3b0a0c7ce516f8e7245ba947c351068609ca93fc5892679498620591390316203442f523f883206da8fec435052e0bfa8fcc77f23761a3423885f70ae613746e751bf8a3a12747c251778996153c446889110a221dc31a91f9238545861509069116222ec3ec87d720ea000499f514b8322485c94789b6a28312e42c38540a24f1cbc1ca50c3897611a2856c4df08d141361438f7c9f973f2c5ed87a717853f2e3d087b9178d3ebe245923f24fd3eb6038803b08bd3e9e24f82cb0efe1a3202ec05d0c1611927cec2c31ae53d3615693d481f703ec0904c6b8c760a4c6354f3d850e537c9a34f338ed21b8a6ecc06b1bb13ace1c087249d37106c8ce4e8789265364a1a85809cef3cf40564e6f8de20f1418b4e6d8df6402271dc5390b250dee37e837a820f041c7d74e078df642a26e5c6f304064c7c12e4dbb89663a1a6c4d50f220219ea6bec28525c132be15787732a093216009814098e7174417446cd8d9a1b84625c55909a130ee0599260987318dc250888698630a342374b399672360a4b3c9670a3a37b236fc57923f90c3ea7995111a810b8e6e882e3061e0a0c6e2430f9b760b8c18792131b060a1c6e2430f85c60c3c03b8c30861f30e436f82e305020d341a58341061e0d3c1858c4b0c4630ec1194c4b85c60a041a6834b06820c3c1a7830b045630ee0218d7d1b111b7e1718281069a0d0413986de98730b8c140803f220609ac6f94c318542372a36fc6df0d9a0c2c2f6822c985312ac2da819d22ed237e6258c690f361eb43d98d60904f169496d46d5847a53ba220c6e72ace1e5441388df08811b4616584a127050bee3ca8799199d0b8e36882e30daa0bec61446d58c3a1b52614cdd10da237fc17182550d52364416584a127060bf400088391aee37843e794d100f6360a17dd3e11bc10b8e6bb86d105f637446f982e31b220d2c6ff8c29069a0b746e282c3187202c2171c6d105f637446f98dff18520d341a58087059612841718c391bf218dc01b8c311bc130e63688dff254236ec6e281ef114220b443b84c9018a1b34370830b1872080c26b8cae987300dc22e4c31a9a2360c1688dc498531b446ce8d771bfe00f46f094d1270e360c6c8846f1b890bee36886db069a0d2c1a0878d0d6e37fc6e88e0705ba371416182fb185236ec155844b186204b217dc6d10d520d341a582c3271a0b746148c3b210219a441b8c390f360bea618c43518612ea6833914526a92ce6a688de08da31b446f94967861a0c4428d8523265636a2368c6d11aed1b766c882c11b891b4696f8de08b93163c21381050f1e1b6427745c7881e03c442640db81b6) (q (ReplayFast.packedGroup 6 0x32448448cf9dea3afc7868f1102560b044b045818af6005c01480e30b0223fc4b281230a2a1bec4bb4581802e00a40718581129623ec499892f127a1c4411f836502462b1c38288af114a251a2c0c4770ac2005c01480e3025616044678921120a15247618f4905823d4a467c0c713ae048c28a86fb13c9160677a8eed1dd63aec2a482c1139915ee1828915149a25b44ed894314b627040788711047e102c1b280c70a0b41943984081883620341f7871705c611441be83810a0a01c415780830d6e1aec34a80810af62a342de85bf0f0a158c45987050c5d15ee2bd8e9a8103203428282af012a020404185808e3b08ec59f45818d6e1a4c34d8071083611441be8ae90b02149c5469175003e019c0554581883611441c08ae915fd141620d8451068a025405680a90a0a516c16e93ae8a0b1a6c8b94095901a0f8420d81dd08a20d1c89b8505012a501c91f80290b162a3404180a8812b141434d81dd0836114489b837d068e2ba440683ef07c20fac04a85810f1e162c2c2858f1b9a1c74041866b015a4994033471d951a1584014801701c61c7449f88fb09fa250a38ec241055e02c22c8c6f3040653ba2c0c6990d261d043c288cf036514160ee841b08a20e04574880d07de0faca2d878d1fd216042c5858f0d8e00a400b80e3024622f227dc5910a0a077420d845106fa0d1c574880d07c213ec3a0873f0e3a06dc0d980950132233e0a28f370026020c03380ac8e3b106c282859115d220341f085850f0a16044fa8515121913ee3c785850b1e1c7457384fb15c91c7628185151a19164620d850503ba11441c08ae9101a0f8457685910f1e16142c78d1509fa343a2c8c80d083614140ee845107020f8457489fb06fa44dc1a387410b021e1454681b70366020c04a8145015a004c03345818e7e1d040ee841b08a244dca2d8591119d141640683ef07c20eac20d83eb0b02141438e8ce9180e2e446908365037a03c40638731109227c63e3810e92171a6ca2d86b70cd649d416f48d58e222aca38ec505083620341f083eb070244f40f4871d11aa1b9436386fb0df2545c3c68681121627c4672850919c527c61c0913d03d220341f083ab13e22b0442088a7114a08fc65b850919692b061b28319222a031c5c349f186ca0c0c3888d091972445411f8ade92171bec600850917fd23561c087268e3b0e0420d87270d8e1bec3c686951a2614246854505901a0f8420d8ae90b022bb41c0913d03d22b9c28287270df62b8a360c3810ff9160620d8ae9101a0f842c081e90a2e1444573458188362ba4560878d0d2a545c3c7880d07de0f841d583eb08a20d7c1be890b0d82525c89285810a0627c2360c70d0e3a30f45f98b6f19d632b467280f10dce08ec2078add0f561b0438fd2bb0e3d1c7638683030e3a2e4c5c68b1f17122d6c56487ab0b8e235494d471d8dd60c0c38680c70632210438e8c4517be30bc559c23f0b8d1c7637580c706322104181870d0e3a301465d8a9b8476171a38ec6eb018e0c6442083030e1a1c74559823d0b8e145465b490b8d2a1a0456b890d15362bbc4858ad115d62b0c11d858115ce2b743d586bf253650ec2fc45818d26160404194d695d3078c8364ac1901a0f8420d83eb15820d9c1b98ad6958320341f0841b158207a48928ae9121a16fc2de8e870f0a1ada574c5030b7e16f42be878513e23a1c35b4adf8b8e2102560c72b101a0fbc1f083ab08360fac5608add0a2a2a6a56ec51515ae2bbc37587ab0a92495c38f4ac1901a0f8428b8ae6957303c4930480d883643b41f590f708960d1440686d70e821cfc55c844f03c60d1c0f489e715821adc35c86650c5d2b2611e823f16652b1e078934c95831cdc39f87410d8e1b6434c8af90f0a1244014801701c6048c7394ab98d2a4b5430a84550946233e248866b0d6d203620d83eb21da113c0f181dd20e2112c1af81e90376279c3c795170f1a159c34a880d1a3a2b1c2e890e3119e2b046ab8cfb179e2c446118d690a922ae4378812b018e53d2560cac1025a0efc1dc8b7a95832f446128cdb295e2c4a55cc3b707722f42467cadf187d203620d83eb21da43dc22781e303ba41c4a8b878d15f21e3c225835f03d2279c40688cf21c62ae457685131a292ae655c851715ad2ae628b8ae715362d0c5774ab3980e300428a8ab2919f1a0455c8ac117e6301c6018b1f1566233c10188a910864d3a560c23d0e221a045608d1b19d22bb465e88cf060603c45644ac19582339428a8ad6958308f4388868106062b0407885151a2232dc4678ac9881e4802560c23d0e221a045748ad1121a233c2078a8d115e161c42b80f515c92ae65618c430a2a311a406c41b07d643b487b844f03c6077483895170f1a2be434a86810f1e4b9c2b3844b06be0d1c0f481bb13ce1c5c1718ab915822c3c3348665159222cc546858710192b263c790710f1a2be4334866503761a0455c85670e161a0440685271689203611e8ac908160c143888add161a03c419f880d031604ac5d984fd17792d1647090a0961f106c1f589e721da113c0dd81e903c6112c1af95170f1a1e3c2b390f703ba41c497386950d022ae45608af90e2e0b8c15b82b3010245c435d93490bc22c3c546802b116617a49954b0f83f608f420583050e22159c38b8587024a2b2437285e915ba2c34078884d1082) (ReplayFast.packedGroup 6 0x4982349cb1315761356397849982564982229c409060a1c4411f884d08a50c76064841b07d620341d583e107de13ec04a80810a8e111c0f4830515d21c5c171831d0d2a1a6c34986991006135436586e50d8e1e3c2ca86d500aa1cfc47c8aab152e2a9c54684090e2208fc053866b2a06126496f8aa922f60d9c3d580ef0e3d1cfe37283650e7e1a4c34d8695060a540c326866b151a2554496892512921cbc46a88e50eca16b43b0473f86ca1a6c34a8681093214545e78b6b16561c4411f8ac7115e14244528bad0e0a2f2a02ac0550135126635988030df6157c3c0849915191b56349869b0d2a1a0458e8a9916b224c45bd823f151a1c4433595030b9e2b1c28a88af16fe22943108b788b9f0dcc1b78b7f278e2cd226ac41b07d620341d583e107de13ec04a80810a8e0c74401869b0d2a1a0406481e915d2173c84e872b0e7e135458e8a9916b22dec36a837306de2dfc89f8b348dab1c4411f8ac7115e22945bc851528fe2dfa26ac69b0d2a106c574880d075613545b38aa706ca14545e7947f227e2f2459f823b0b21135640683ef09aa1a6c34a8681012a13ec20d8ae90756455436a47ff8e220c145558a9715222aa451b8409047e0d9c9df46d5860a1b5454b823f0ffe0d9c1b18aa9227e2a4a3ffc3171082229c2fe46d586ca0c5c42088a70a2a1b5411f88d5114a2caca3f8b268dab2daca3f913f0da91cfe326866b0d662a34759893112aa25448a691b28b9f106c1f5880d07560f841f784fb012a02042a3831d10061a64349869b0d2a07a438b82e30f0a165439f84b30dc61ffc332866b0b9e008c54647ff8ffe0ad2401c07101062a323ffc5e12a051cfe04a808103d20c74064841b07d620341d583e107de13ec2a38ae90abe1cfc3c08a8d010612623dec5e105691e0647c850912751cfe2af866b0d662a347598a31229a410218ec0c908360fac40683ab07c20fbc27d80950102151c574945b0f1a1b64363873f063a23e435b866b27b212442c68aa109a213c454f46d586ca2d945998b670af7080c36a44d58de61bc43758bcd28fe2f6218ec41b0f1a1cfc363945b01920fac40683ab07c20fbc27d80950102151c2238ae9063a008400880e30a124dcc49d431d8d6e19ac248858d059b145427e8727176d06260788409060a216440388d5072606345da82cd0e26171a064c41b07d620341d583ef09f60254040844703d206ec57480c912822a8c5928bc516ee0af45b1818901960c745d3445390821e0218ec7fd0a2e2f0a0c4c365081603c418282751082210c42c880711aa28dc5df869525aa4c742b38bc3031a1c3416687c281932034040844703d2025427d841b15d20fbc1f083ab07d6032406280e7031225ac55b8bf7183a0af413a872f17e22104204885922721ff428b84d48313106c57483eb101a032407384c1018a02040f481bb09f60fbc1d5840b02560c745848cf914ae03c42298803101621740b9818903160e5424f851d0e663e12229c365108a0c6448b86eb1aaa48ac6af431d89f604ac20d8ae907d6203406480e7018a02040f483ab224e2174422845315b61bc4398831d06ce1ef45834453908a13ec397840b08360fac40680c50756020422381e903760c1407892610ace427496a945b0d8e1a6c13a8cf5196208fc73d872719ed09d61b28730819302040f484fb101a0fbc1d5841b07d603242bd87ff08a633cc6a68365018e1bc4893827506311ffe27d857b0256106c1f5880d07560f841f780950102151c0a181e903762ba4584872f224e217c40288fb0cd61ffc0a88ef902e61d5477b47ff810605d43ff88f691f7244c20d8a8d2552516c39f8567092249842c680f515f923de041866b1cc11ef637d947f227e2c0c1018ac488a713ec2bd812b08360fac40683ab07c20fbc04a80810a8e050c0f481bb01e21ef42298eed11ee23eca2d878d0ace1cac93048fb8d361a4c34c849122ea26fc77582c11d7523de041866b0931114e20d83eb101a0eac1f784fb010207a404a83e1028615ec3de80f1025606ec0638cf90e5e49842b3845321391ffe3aa8e628f7b04ac0dd85431de60544063817519f21ffc42c91268af7032420d83eb101a0eac1f784fb012a02040f4830515d225ac55b8bf7183a30341b280c70e62210445382bd17e210242698561010619ac15a86b70d761a0434a8c170e2208fc42688a501e63054a5c8c0e857b106c1f5880d07560f841f784fb012a02042a387bc81930a0420d83eb101a0eac1f083ef09f6025404085470286111c0f48ae90efa1aa421584c10abe15ec4b58ab717ee307406483650dea1cbc2a58f110e62210442187c910b223b43b282bd17e21ef6a8b873f12150af66d083050e2e0b8c35482bb081242c416191e9057a3cc475f80ef0d32498c04d457b860a04ac2bd8adb161203342a58ef48af7032477a8eed1df2365c2a58cf90f7a0d9437a88f7063220fc420830115360bfa2a3c14303d2106c5748029002e11dc07185610af6516c3c686c70e56048c2a3891512da250c52d8a25019204aca9b8ef48a8f159c23b8561002e00a407181430376160447d85470a1223fa2a3c54721ea04ac48480c91de923ee4b28911119f04ac55c458191f6142449e457b88ee158400b802901c6007c0a186810d2a1a6c827857b0b02233c28488fa919f151c467890d819a)))) (q (q (ReplayFast.packedGroup 6 0x4d7a064c403087d0256172825a809f14bc2b0400d88362ba404a808103d2032474d8587009e05d440680c91d36161c20d87410f1a1a54027869915d20fac00680c52a2e159c04081e9037613ec18283ef0756102c0928aab15322a5c5538aa1071e08fc07a8504824b0494585872f06ca09d4420818907262d8a092cbc509fa2ee2027c41b15d20fac406800d01ce03140648e9b0ace0fbc040844703d206ec04a84fb075604bc092840b025603c40c58809100205c403b804e824b3a6c2c38125183a13f4609412585c6106c74d87410f1a1a54a8b856707d6049415386930ffa2fea092c72f1d36161c1828365059a09d42048841024a305c6078711047e03cc426412584ea1f244768849100a1bc420d87410f1a3a6c2c3871709fa152428a81770eca304403b864d0df60ad409285e11d6505ce9dc8173100a217a097c2e30e2e106c4068081088e03242408e9b0b0e1d043c6869508a614ec27d812f0256013c0518e12825f0b8c38b841b101a020422380c909023a6c2c387410f1a1a54229809507de11e472981e915d22adc55f8549009e028c712404f88362ba404a80c91d36161c3a0878d0d2a00341718717101a02042239517063a07a41f59305014e038c8db804f004e0d7412982650579003620d880d0102111c0648e9b0b0e1d043c68695012a545c18e856707de11e4729853b03d206ec27d8ae907560fac13780a3001a04bc1c88411156e2afc2a483f11d1a1eac55e8f21019a1ff455a441182560fc42088afd0a922c02208c12b07e203d424c872f16123bcc0a885ad1cc50e4656c8ab101ea1352097c12f054e10440a8839102563962208cef302560e4627e8bf4854f2fdc67c812b01e21b52097c305018e0d9409782cd08120a9c6078c1d182e1c4c0798275047e4192153c409018e13f4609854904ea3c4475f884105820a9a166cbf109fa2fba097c365018e102c09580f1031648d4087400d883603243a095171d36161c04081e915d2163420d80c90e821e3434a8e9b0b0e02040f48ae9001a2efc55384fd1769003627d8409101a032474d858708361d043c686950d32159c040844703d206ec04a830515d20fbc1d583eb047e05d41668aa315562a6455086f101ea0e3c42687c31032210442d880b0e620c5c51b818d09e207bc01a8089277201b4097942300190e3e20d8ae907d62a641b385fd08210b3658580f106ca23543f7810f01960b345d88ba70a061ff45e142cd89fa14541668ba50df62eda137c2e30e2e106c4068081088e03242408e9b0b0e1d043c6869508a61a0404a9517063a159c1f784791ca614ec24581e9037613ec57483ab07d61aa421580a7055e0aa4a818f630a8e09bc0ba8391071e1a642c685cf16f62f445df8aa706ca1bc40c4851510822f3c18b86210c4e2f241018b3e8b9f0c1411f85cf15322a8407a85fd10ae17e22fec36706c62aa43138a928b9f08fc2fe85cf167917f611f8365158e17e645785fc8b1b2d8c54b839389fa2d82137c699060a1634205839316b22a5c5b68b6706ca03c451b885d103208dc1378ac88727163434c839315562a645538aa1146e08fc07a885d0ffe22ac31088a515490e4e2fc8b7b0b9e0e4a34cc7110e262ed22fcc36501e2102c182839317a22efc28a8a37179e2174313871d10310e4e078840b060a08fc56387c3115e216c2fc86bf072516361828b2315222ca458e8b1b165a1c4c0798365047e10249df90b08a8f04ac2a38f0b02aa3f5a2a3c54702aa3c722a3cfef1dba47a48134453a48e11a2208d09515510af684a8afe82eb2c9459184fd1521032606490e905790326406808108360fac1d583e107de13ec04a854702ea111c064831d014d101e010801101c50c7620d871705c6015434c936e82eb0abc40186b681930c74064841b07d620341d583e107de13ec04a80810a8e050c0f48ae9014605d435c86bb0d2a19ac2b08a8d00420044071909511fa04ac1f88549082229d44e5823f080d10462d18f6e880f04ac1f88549150a236c48f43f19dea054472d41758102028c38b841b101a111c18e80c907d60eac1f083ef09f602542a381e903762ba41f8858d080e1c9c1d581bb02861044229812b02ea1524893873f10bd05d658b8d6706ca1bcc0ba440785c619943119265260505d60ba8407162d05d60958549224e53d442f8151100a05d2229c3ab0376050c2088c27157a1cbc2a486f106ca031c18c87c911da1d94326845288230d9c37585150f022afc2a487ab082225123c0c3670a2a1bac38b82e30256323c3c09127072a2bec395878f0f1a1a6435987bd232616523c0c6eb06ce217442f884511b2201418c929b02a216b40ba458d88360fac1d583ef0376111c1f8858c8e7f201438fc17302a205d2349c5151561163622383ef08360fac39384530cba19ac359856128b61e3484688bd0b1a12444f18515120d114e38b82e3236e1adc34c92df0f7a114c1ae90ab0569114e22986d90f0a42cc273855f009e4dca229c7170f1e483437143f18e2e1b2c37286c70f1e1e342b386810d2a1a6435992df0b2a49948bd80ef07e2114c349851509ab2ac426a8ae08d27340426a8bfa88a70b8c9e3930287e3114c1b283f088a71a4c38f840908a608fc1b383630e7e04ac24c818b0d7e43ec405473f957a4f1c556471f955e135456a46d58e5e) (ReplayFast.packedGroup 6 0x1c4c07a884110861d0c53c884d100e21b4a8b8567031a10f416282a6884306fc06283cb002e00a40758a2f0656152c4fd8401025605ca1c1c01700520e0c736922301d50e0e00b80292a310cfe40583830e221b4447d890b127610ac3ff80c507961eb422c84570a86133c85f89fb060a100420180e1123a0dac0e48173025625dc483951d0d36290415380f3047e27c419f4403818a0f2c00b802913ca038c1b0873110822164893897703b7109c0ed8fe487071c44368890b11f610ac3ff87ad08ae1344846870925ae545c4f28a41054e0c0c1b08731080608fc420884d01ea25dc2139052821f1b443d6848708ee11542108627021e158c5548a2e821f1b443d684d3021e15ec4f2410f8da223ec485893b08561ffc1e587ad08b2115c22a830306c21cc4420810f11f24f4452084d70e261b1c382951714d20a9c201890d101a091c1c1880b13b608fc426410f87960d8439888490f8e1b443d688fb1216115c0e484d725ae2904079810e8c4f10844729223154a134c1e586d10f622ab430d86270c4222bc3aa87530a96275c515898714520d8439885c1040651cc4234aad88aa28b4554c54b1e3d2a6e0f285be9497116c5254a6594ca116c51648e591ca108455283cb0da2005c7968f1b1c961d54a63903491cb108455284d308aa2394a9b854b02b228d449d8ef091cb2a94457c4551e3d108621092230da21eb42bd88af099228ba457c4570e1213622bdc48708ee115c54d442187961b443d6842b090e11dc22c845708aa15ec2a185610ac62a943ff890b13ca24ec18183610de2031c47c93d11482135c38986c70e0a545c53482a70806243440682470706202c11f89db109a215c42088e5115e229c2ec8765114a1cbc340842113f5276e07780f50242076c4bb490d88061c4c1b08303040608ec17588a71082210c426886d01de03d421e89770376109c7e6457b87961b443d88aad09a615ec55440cd93b60334512457b921a402462986e50df24f1c30d84c91452275c4c38a2b06c215ea556c7ad13ca0334555c4d3145d243648689d7018e2442554ca2d019a2782553c0eb1cda038a552c48708ee115c2b186fb09ad2a865508a7f0f76296a550c7b10f662942548ca91233d0cae22c8457074a0cac85f493b890e00a40a2893b0281242e48587ad0f422a3a54dc6d50ac51dd68738a7887cf1c0c39e83e70ee92a4e22c86f90c4217b242dc02b002e216c11947ef95261fbc5284a938f761ee453d4a91952229843d08a5495231ee43d38a8a950b292c3dc8a6894eb13cc51e4a578a16285a46ac45708aa235251bc437025928c637d84d093c7116437c85f2939b1b442438477002e115c01489570ac61eb44a9892f9cda488c37d892e939713dc51f49bf94f62a0c3ca8a7e93771e7c53d4993890e1bec091498b83d215824b5c6d1002e00a407180eb03ce39b4404496187da41fa4a8c4172309252e4d2898b1382276c04a8a5a929304ac0de8f38928b078c033493f88ee005c042493b8b0a29e2306c45908aa1832499c99714da3cfc4f4492f81c6135a496c417232e55b2492c925125a29843ca8a5a925b1e7c3d58a8e924b2a1c545879914a9233e4b6894313ea233c48a491f88b2115434b904891f723ec54387b914b5245e3808c4a92172a2c3cd8a86920f1b4447d87ad0f363fa454548ff8da2286c50b87950f56287c7f48a0891b723fc46d899691ff264c1be8a1291fb13d450148fb8f5a1ecc52a48f9923a1eb448748f783d2114246ec4252235236e3d489948c1b1a5430648d9868a425a46ac57d09cd22ae38b87371165229e1b08e6e9147122423f82cd06fa55b4353489987f643b2153c2a71375203640689968cff116401580170cfe1be42f8485b8c4a08aa405c80b14ed20364c287ad1329202e53987ad141d20064008a8314f61e8450947ff8ffe29fc53d87ad142520264048a5514b61ea45284809901229fc3da8a8690131ebc3d58a7a900320043d287b71515200e40187a50f622a3a401ca830f3629fa400ca1f0f3a285a3ffc7ff14361ea450b47ff8f6e1ec454347ef8f6e29523e1c2851d091ef61c681368f030df4ab647718f0a4d4a39fc46f1fa91c7638483368de727541dc89ee8dd74a3450146e9891211fc1acc71906aa0d6438b91568dab1c2426b46d188aa407a35fc2871fc11a6649c89ef077e286a349c4ab00e614e4a974225822647ba10ac215044a00b22fec347225517e672c8e4702aa3a9a2eed4c9075a0f145c945cf968e507c5a5458d80ea14d4a6645878d9652222a3c19525cd14b69288fd28a2b039ca4080e28a0b011419382ab163113f6312867e86230c440609352856b0ad478544fb89d23d848bd44f1a9ce2d3a15ac2871e1d096e15a825b02c6059c0af8e4889ab3aac81290431e49114e29b9352888714e49a9441189923c821c9d011053a3fe21c8c28710f90e3e23184b911c10cf622c9528863b127c28e91d286371ab415086d10596000429642cd86fa44f215ec2010ca21bb422188dd11ae228c44c85dd0d7e1ba215acd9504b638f40b68e6a854f27343d689c884df4f6c013941684b7096c78c8e431d2d096e6ca8e64831714ec25593e8831312d4268417786ca1bcc101831b1b96212419e89f0812b1bc40ff8317201e02520bac1050ee105c69138576825f025c16d41258436)) (q (ReplayFast.packedGroup 6 0x24e4243847702f2043c0de890f0796158c2dd41d988ae116407880a5143e05dc85f9223142e1b443d58a09127211542be85c9208a258c08781bd121d05de05287090e0e1baa079c0a50da2121c23b81bb01e607641018a090f5e284c1238561244605da123c1c9141a39b422d8a0282ef275436887af1426243c0bb8509140505de0e48a0d08ae1bec26c913f018a05dc4c2420383b20294079817301e2287c46a8a0503ca280c27b890e83b307a407980f103b20d2c20d84150842111450086fd13d60ee409641d981e60e0422580170052080c0ec83eb154e03cc4c981c901e2003410041d981e203cc0e4956903b2488c1fd41d9927e00a40f3885b119a26d43ba81d8840703cc123893f0da209d424484770cf6080c4664275934a1ebc4d6424781e60e0422583eb12d6264c24384770ac20f8436880f1048e0eac0dd81dd15d21c9c363909d0ace09d44fa872f119d09d60148487028a1ebc2c089e113f228b487a8972848f2a0c3d78a608407488c42d40f38da203cc3d580f1014a080c50f8a09048e29e42be8a050a06079448742478da203cc3d580a5040628240ef820301e606ec087c029090e051c052896313de1cbc49c8699072a04ac42e885f108a201438f85430a96280c087890f079627542698367018a1cc2087c40b060a03c40528a1f0da21ffc0878e7a84071b4407987ab0376121c014820303d22494404841b001a077457489a512da050448a83d303b227d4182872f0816449c467885d0ace39eca2d92d50d36293411f89c0840707a44a141e7882a0dd41ef844a81e703c40528a171516106c079837507d6112c4d8893f12a600a424383df028a27ec23b81e903ba29542b089770a922574095832707e103ce4f280f307a2254a079c9e501e6079c48e81ff84ea031c4a941e7814a078c50b41d9883643e2079c0a5142e03c4545841b090e00a4420885901e624740ec89770282254c89390f913f503ce08580a5142e07a452a848708ee005c014856101c6142455540f1814a1b443be8203124a0cfc4df83690f2a285c07881e90da21e5439680f3082a279437884770056005c014844f08a20eac1f0837d06fe26c40428953132a08ac48e80e303ce07fc06387c91e0e3bec71f88ed02ca0a843b240f38da21e544f2872d0e1e121c22c801f08fe00a422a89fb081a254c0a280f3132a0df412388a32ada114453989c908321a144bb809b02563d2c7ab82c11d8903ce2fe83b90de20c0c22a8363087a272411d80f308a210644bb83950256217479c8845103206f465380f5123a28bc9e88a4081e70c0c1a1837f123a031c39888410b8e03cc426443d86c60ee41818417123e55b4539837f047a2474063873110822164426839501e703cc4bb8a410afe06ca0f3c35f06fa0c5c0ff899481e3080c05286d106d21e5450b877d124a0dd40f3844d0da21e544fd895308a217f420c80db12ee247407881bd087911361ba841507be11320f3c6d10f2a121c01481bb03c2079c4bb8141123a254c078843d13f610541ef85f4887b1cb422b8455077e12642b3857109ce2902210c489090e0d5420a84be8797115c4654369879628cc1018369150d100e1a8834511ed0f2e101850b150d0cfe3ce8797150d080e3688403040605cc19f842129e20f2a210c6d1040605cc3cb840329e2299219fca330f2e28b2101c1c9040629b4201838108b61ff451942038392080c0b98a29067e4c4c53a433f839205cc19f42038da21e64201838108b6080c3fe8a248407100c1c0877d0056005c22a81732446275c21081e718a655b49e391dd0c364dfc4de898714561a141018fb6884305cc1c089d70056005c00f8455278e47744c3806704063862201c0a50da2286c3cb81731426280c0e4928c814b1b44052877d0f36242c40181730392100651983cb88b629b21b4c4550a2e0f2c49042378afa0da2052c237014a2a1c28b84ff12424c4c52143cba7a20da627f8a428657145c4904237814a2a3c368845908ae115411b86250df218640e48997217e29dc5508a7f06d20bdc11e89ff0e22235480483050802290c49080f324b908de0528a6d02e6116c5194173802e115c014892e81c3186c30640a58da21ecc0708943014a03840b98403046e0cac10088d52a2e1b1c80483cb1222140451043cb88b6246427b8a3c865708dc36887b114c908de36887b10df240240e48803145a246c46a89ca840329c422d8a348393072419540a581c205cc11b93c701c205cc2018237014a0a0419583c90796186c10089c5131e0da404a922313bd0806376865108b60802201c4570df627342684201937a261c51582e706d208ec10085c111150f2e0708173002e007c22a8c530707019c713433f9452143448c432b8c4a188433f42378da21ec44a740a581c205cc015801708ae007c01489cd12560724052845b146224f20e4c665152506364b8845b12c905ce36887ad12a5043e08786950d36202c11f82a6821f08dc368845908aa1854405823f047a0a9c46e880c81c31b443d6842b002e00a41e5810f018a0e0c3ff88fb121624ec07080e3123a48e4072832b039227ec200817312ee109c2c292d5067d05ce22b812b02e6150c26840e18da20e0c47d890b127610ac3ff80c507961eb422a81db12ee06fc210840501c24f444f2840314820c0c1b0873113f6) (q (ReplayFast.packedGroup 6 0xdd499586331265033609182370da20334064818d14ca1edc27b4123819a10ac0c684990da103360668122846f1b34210412381920634244847714f613dc50b842108360d046e886d10d62112c1f786791bf10336064818d2682108453286eb0da21ed407781e90e2e116422b85bf0ed6113a064c0c9268215aa064c18d08b2115c11f8313019a048c11b80c9062e28bc38290bf07ed0c5e06482370756063411f80cd02461ffc22b897b001a03146d18a328193063411f80cd0246295c0c680c90a1629ea064c23f031a033409182370ffe0c5c28583610756143448e80c910de211419f89528193032421f89c9080a25dc2c292e2862f0bbc17b82f50a1626c44e489950486087c18b806526f10c5e286891c81930bbc0644237831a08fc0668123046e286c09683ad20e227fa11bc12306260dc40964123883607a40068a8702463a4c1954123801a07a420d8313091211dc091867b062e08dc84e431788b21b1c86f85ed27d609a42284123801a07a420d83e115d217f44ab893b13fe24844a48fcd12f103361e5818d101208fc18b8a55019a04b41e88942819b4a6c46b884306ce1bc418983ab0632031409180cc862f1444243847708aa15844a985492029048e2438122847f00344f480a5083606341ba86d111ee20220c6c2e3031a106c574800d047e15ac18b423f831a003420d8ae9047e0c5e4908517150d08fe0c6841b15d20b8c21084f70a16145c488418d85c611542bd80a525b222ac210856b20c21b94381818d09ee1bac1b684050786142c4eb8a29137a24f40df8205134219a435b86810d2a28ac11f88a51152210c18b85d9203508161738dfb04090f0e38184f508b60f0c4eb44f589ea0f0e1e1858082471c1409145c1a572426c9be4581927a116c4a3457f80ce388a2bdc2e30afe15ec368457f9412144450b457b91f622ac21086ff150a116c51287b9145d15ae37f88aa8a9711dc00b81e9089e02b4284c3ef010913de517845b14d113d637f870313bd13ce39b86f70eed13667a8838d1f9112fe22c86610be512663f78a09142e1ed4509444d889a1e8c3ce8a54889b26ec528443d88ae245a210c701115503360668942881f1e743da8a60881b3fcc99990348817089c22c86d286e341c41b886f28813102416582c31d95102676782d31f910fc61a3835704e50f2e543851114b50296052800d143503c600680f1151d0e062b58a4686e70d8c6e54371878a0ecc4e841d9806a07621b7c48b1da107261a781c886d31094a984225817208921b2c28528f90d7e1579208867f1bd46534305892e29aa181c05328950b361e489aa836710ac0d941778f4a05da04ac10d01290a9e1df912681ef03dca9c425f8082456a02bc2d700ad091e37b8eb2847712e493f405d894a0172006c74b0019080e185942683ff14c49ef41db80de51d20ecc2a3103507261a38db4837b11ec94941b3a9e654420bbc6a91ae104ae0ae928281e705848a840e182ae363204ac03728bd02062458f02801b020407080f30da204ac0068809124a0b3489e8375089e0eac1af8345083654c40bb89951362272404a89e482ef1eac4a5408181c21b44095800d124a20240798080801b04ac07080f301e21b4422c8017003e11540068177083606cc228837d06fe019c0de89c9209618c471341bd8256038436880f102ee106c079845106ea27941bf891d014a0df446d835f089e0eac53d82ed0476097c410884303fd06ce07086d101e204ac00681770f5206cc97284ff147d06ce36887a90a2e246a0bbca8b0f522a0a006c12b01c203cc078848708ae11fc22a800d06fa0b342fe845115161064a3b84ef0365003609580e101e600340bb8995227a0dfc28b890082ef05dc1bf913c82ef06f448e836f227a113c0bb8375075627244f28095010226c20dec371037a44f4227851707560dd448480950102240a0dec1770a2e24120bbd13d068a106ca98400d81e200340958a8b05c60384079817706fe114421087050a1628d2006c12b01e20034545820108aa145c49193d1036713fc52341778a2e248a006c017003e0384079913d06fe019c00695692ab104ae0b980e101e204aca788200825703cc07080f5870244f2077ca4b1449038607880a50da2116422b8a1f01de275407a812b14121ebc50981c901c2091c5068a0f121e0d9422d8a030df642fc89f89ef130a0ee411e8590825703d405280f1143e2354502817309e6280a07ac0a508ae115407a812b09ce2812095c0a509fe285a087c1851e7103d605286d1142e1eac50480ef13aa0d9c18180f1143e15f42c28a0512c603d44f783b9021d03d607a80a5142e1c3436887ff01e2287c22c84570e8642fc94495170d021a54153880b081e08fc42788ad114a13d450687051405043e05280f1143e1b4450b87ab1412161401484870716051c052896301de115449c83f702563d62077c0f1014a287c368845908ae488c50b87ab141224e40bb90bf03b22814077858512c6043c0de890f079623f2077c0a508ae11640788a1f02ee42fc4f7830501e6488c50b86e70da21eac50486990e2e0c2c459872b12761c343ff820312c623fc21381db03621a6c34a81b3121e0a9c40580ef06e6102411f88570b7623b42a1876504eb1934058420388ae116407880a5143e05dc85f80f32446285c36887ab1412) (ReplayFast.packedGroup 6 0x9e227cc315098e043406944f788664a5227ac4a91a8a41e41fb44ef80da375a26dc7730ce9085635280972aa900360068214897f003434944bb801a45ba24cc00d23c5124600693e4820f003408340fb801a03ea244c00d1f59121e0068f34848b0034122447f801a41ea22fc00d08bd11de006923c840700341014459801a536222bc00d0bbd1156006911c889b00347744449801a20d221fc00d268910f60068738884300348ae440f801a49ca205c00d20ed10160069072880700345464401801a136a111c00d04450fde0068490843b003410e402d801a00b21f7c58b01910fb6155933a87a3402c46043cb86ca35f4a538f3885170a2c8e64341801a1acc249907b267a0d021e1c00d229202648b643a18b7e16521b8c2c102770e34294818524761f6c3fb882b06e204ea1c2c17922250e0e265854e870318f416182851aa2148c00591ce86e3002c13b436d8e8e0e9a1b3c4bd26a50d863f380d2867f0034320849720f61acc256807129b20cfc99e85ff2ac20d26a96905880ab49ec02a434585123e5a1a0c2b120150cfe0068641095a01cc249945d24310cc60bc81a723ca3ce2195c6cb0a81036e08980da863308bc11681f70e121b8a0e3c63d058621548dd41c38e1243920e0d04d087106fe0e081c7038606fc5514317897212ec470860e82074f54038853501f3003405d804124ee050480681b7195603e408192390662038a136c4c509923c42128cf631fd63a747e893991db1036606c8d2f09f234aa06cc51109fe34a2069c0d90006034a127c00d0a6a02ec460900d22da125402092730ac24b142c181df195648cc0db424389264bb4727423f936e435c29f8bba84030ddc11090ba831b400c054417391b24daa091c61b0d4d03d630f912e81e30034125825100590336006842527c90326006919d2a4a1e3a028c05104a50296127940a80570f14015401784861a8a006c017001900a61a39166804b0d241aa844a803f0fbc227401788aa388c0648017003e0094033838520dd00964ba80c8801b02942438029004a07740a081e903c6032400680f112f2488c52d8957090e11dc2b080c908b2005c22b802901c627a44c980cd146642fc87a89fe819b032437b86f9080100ae37888a720b61d82012c6d1004a00ac1718dd1024637e46d986b10876284a015c025019203d437b8017003e22ac01580cd02e644fcaac897500cd033606689e282e71b44064820102e60632100d3c1019100ae22780f501921bdc45580250da2005c00f802b201205cc0c695590c4a019a0c6c6eb14ca1e94100402b81ea009406486f7031a00ac00b913f152608c409682b30741009606480f50dee063438a845908ae09b437192db047e009439e866905ab2e14096426d8da2121c00b8dd1024636cc16a8da9087624e40a6814b025a531c6c140258da2032407a86f70e2a1224243847708b2115c012847f00521b8c45592db23421cf40a2823f1a9e253c49c87a512b508fe38a92db089d03d606480f101ea02920c6d223019103be1a283510891033623b937b18a9032606680c908b2007c23f86d101e21bfc0778801047e07a4091818d0f020df447b844f06aa106496d809b0156511c2f9418d81921b440778801047e07a409180cd01e21bfc22c8017003e11540c685f10bda19bc9f5896106a6036c1c1418d8da208fc40081e901e2448c22786ff08b200ac00b83ef07da4b6c863412386820d2c22840ef819a032407886ff0da211dc22c8661097e17b431180ef0ef2048c548937b002e007c62a93a12a0103be06680c901e21bfc22c86610bda188c25f86d101de063418c844f062e09b218cc017003e11540f2857e862f033406480f10dfe116433085ed097e03bc0148623031a438c39e8fb10ab211dc00b8c55010a102c0758455062e04b40af8f1c862f3ce477f81531f0509b64ad89530f4224e20c6c0f105c6116400b8457003e1dac9e98d7b00ce079462a40ef819a032407886ff0cc212fc1718c9501621ba407741238ef24d241f693ea81df03243688a9101e2121c22c845708fe06343b58593089e077409180ee819b11540668e22831b1b440c6823f889a2a2c2078a82831b121c22c845708fe1154171876b089e07742cc84ef068e0d4c22540cdaa8203340c687010192115c11f87190c5e0194136843d063108fe064823f062e0c6654886d0862f08fc0c680cd0e02116422b93410dc61cf4064848708ee005c23f802908aa0c5c9e881e306fe164c0a28e832ada39dc284844e862f03340c6870108ae09b626b818d2a82005c00f806704d64f0c01480e2847f033421e818c846f0d8c2c84123824629841c0897c8247048c4b6856912d1048e2b685711471033606480cd01e103be22a9016819b1b4409180cd05c6032410084f708b211543d0879f0dd603bc201854b03d21ae435b8615089e18bc13692db06aa23da091c0c9040213dc24384770056005c0148123031a1b443d0879f141a03bc0f4844f07da0f8c1f781450b0203ac4d48233010a09043b988cc831b03240784123819203c422d80cd0192080427b84770056005c09186eb0da21e7c07781e9089e0fb41f78085134208cc62a86b30d79048e3d086d0819b13dc064820114ca1e7436840c9819203340c688090da1032606680c9031a029420d88f7014a0034015801706fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236401808d0b1a1dd4038803b29fa116409683711d923eec3e38faa86e31dd404688030b1a4b7c7b4807108b200eca7e812d1dc240b47f9829706e23f6a046c80325be409440186410a3201c424b91c10a3600ec43192df011a3b847f9876110da3da40bd85af22f24bcc44b8f25102e2fb49ae812c8ec34b7c7f98497070611dc096902d02ce1d82436d4c71a9d1d860c185a51fa620448be8f5a8a33200c96f90250a32218c40192df011a3ef47558f691cbe00e4a188fce8a33200c96f902510c6200c96f84a500a619347de8df11bea3aac01c81651f9e1f443e988771112205441884c50b5e45e422e85550a42147c2ed85d510d645646ed88eb09ba146442a8f248a3316bc0b2886d021a14643b0486d862a131c0868c5090c7200c046885fa5be3e523fbc811101e1fdc3ec8f1490b700f43764857aaaa41c49734855807a487c3764803811a406476c80a900e2200c22c8fd11db2405c24f8f8b03063fac01d94fd025a3ed414b82c1027602447b187dd0206205478e815f26ed200e7f5849700e23e2c6f28de10c82405442a84a9080a0fdc7b185370b5e13140a7880327e23f4414082af111a0b04a52812c90ab3fac42a83830259215680a8f8b202e16940c1816726ba20448be90151eb6405a30fc61f05f1213e18a815f16e11dd604680a88b1716bc0868c3a870700eca634321889e16f42c5408d81460232151d1c311260e0a128cff91fde379c7f84185a04a40e46f3902c811b0944190858d05464f6431187751d923eac7a18fbb0dea061424f8439011a1f343e287d91e824e647d24775a7b2163496f8ff31dc23da48168299093e06149c5808d0f9a1f143ec8f4127323f6a311d2df1d550a8e12883210b1a4b7c7558fbd025a0a8c7708f6902ae4da43e68f41205a1164a0a85f50562188c7ed41199dc240b47b4818502310c8612892df1dc21dd412892df1d563ef496f83211fe6409481c8299098a16b49c587d50f8a213c51d8f68909f151c42a8fda86434b7c7f98df3204a40b414c84c50a3a16846bf93311e4a05641908f688eeb04b412892df1d563ef4812903902de13142d6875929651cc628e92fc8acf3d547ff8159265e21fa190c03d022e4db493c9205017648e40c9818f06421b146c784eda8aa0d72128c641109e40643598feb1db23a7439884390faa1f343e287d909da4f643a990171ec6127c1288f4089db3a7432086b31fd61cc42b384ed202d159e7f582b10ee913b609684390f9a13b49948f6289db159c21c87d10fce14d49b084ed10ae00f408b90d724f24eac0ef8afe90af04b47da8f1d0ffe0c540b484c916ea1404069484f9f6a3a747f5829908721f4c41887d50f8a405476c84c5203e16b4427885714763d8a42bc5471fa221561c59240909f405480b85b71eb635fc0ac8f1d1ec600f408b920524f227dc9118afe841b039410682550a1121361a384e886230c4430c4849871642d2423c2c11cfd21167458fc91ea2210e01982be908312641ae48359fae524c7ec461989261862410c2ab27cd206e339843d21b120662918159266d2036249853508fd202e01f8117240a4db40c980b69013488ca9f4807806200bc784480582b639622f6d1c90bd9200e285911123ed20063da8b9e8fff124c19b87090eda158a3f7c179071620923e3c4bf0f8e3d0a3e4c2af27351f1e1b88fa4821f060c08747a582a2055c779473185020a743984797892619d4639855a8eeb50543208493080a4f642fa812d084216d44ce918d086a267c0ee844b236a436c1a390a08ecb48841a0475389261dcc3428c730ce91ce61488fc88e634e6c096472f9b3e3674371472b8bce1c7e1558615004e53a238cc191136d1c4e5248f508e1f067c46944f58a1613d22d8c43b0b620742386d2b104f11c1e72c81851d511bf683892c88c1b18349aa46f9850e3f6a37ac299050e3e92379cc8d05e234f4a868d3e8de305e44db46ed80ea02ec016469baa461a8a195c43d06561dda25ec12d09ee50447c040c3897a030a25fc285052e3e92064c4ad00e61a6c06484270319114e23f84bf08a51bae1418e7e8dd33b3c765828502591b9e2db81ea8dcb0aac8fb4615864e350a078c0f10c291b4e3e7882b1e79005600a91c68da329bc0b58d848d9b1ae490146bda63e0c9c08b94608d333f2c5cc4693a44625d492f40d58ba20352342c49325d919fe3b982ab064e19461fd83fd082a0ea2324c2ab24b518be26691828aa3148c2a8462780264c222efc6450bbd189631e93a88c470e344ce4621a0be431230fc25505ee4dd403346198a6a4782307d4c703be3212306c7df058253e22ffc7890d4915fe2da857e8be30c9c03280e68bdb4364073450b8952142a2efc53907ed172625594ac8b8f0b94660459185564e522c5c4f7173116060218071017649dca0b900d071646dc97581ed0059142e29c864907ed136e9bd83d708f24bfa06ac7e51056142c002c00501a90d6e0fa940a835f0d6c1aa81af22c90d0625684930c821acc23f8d4506823ecc26d41378fee20ac09b457f895214bc8b1849500e210843248e79200d0cfe32086b3067e12b46a2457b85023a422b6c43323e115ae161886289ef13dc51b8ff88ad314bc25583f68a97197c8a94549815e03ca11bc23701ad143605d900d081d142e16192a48a13004c96644ff88e2) (ReplayFast.packedGroup 6 0x1446a18027046619ac8e0836d0cd2039c02984a50c9a45646ed86952a4e1e6c0f488a920721266aa68359aaca553c5ec43418a72510a16bd1ef0b6d094e25286950681066e0cd849903361904046804506b2072c02882e304a608cc118866b07e2426405382e3094a016423f88e70d2e0b5c234811101ce1b7c0f54253808a009c0fa91f28337072c129819b014d094e04682070c8201141ac81cb00a20b8c12985f50ea208cc118866921324f1c04682e3040e094c326879b8376182c438812c8ea3009c9a54253808a01d405d89a70ea1072e129808d00a20b8c05681cb0c12235c464832d094a014c38d841f10ae23cc213869927fe02a234cc5bf089e42cc096869906422f9c5c443af9ac23f146af879b1a5d094e25280ad00a61c6c02881cb011a0c8c1718253094a02a40c68073250202e41d7471b8e36362a129c08d06460b8c054825304c210fa129c0970646014c17188a5004e02e4a28835d101a094a452c07306460b8c02288a4839723540e588d7a7fa02a21e0c3c12021072e46a80ad00a2236c046804511ae23cc20f844f0c9a02a403293ff262a350c07385bb2a4e009c1198669025a177443888ab16e2072c54c48db80a6023402284a5045a08c4335802311c208ec23148d7834a02a246ac641011a0d6446a80ac86b312946d7835890af02ec1058144880b215c20248cd817622b20c2c1850259232e08b950a915722ac8878d16915722ac1e283b91a0522ae67283b319d90e7e1cf869a914b269c21f4845a8ca0b6c3524185830a3aaa351cce719fa0eb468f4417a08a376a028c4a50c8235140468609114a0c2c19680510d4602ec05e80dd0dc61e1c35282bb082e2114454ce991ee63d7c0ac9012908b04b44228b9b086a40e2351c08d114a129432086a300a601443ce93fd008a20149e445679ffa3a3c2b38ed2900b084410d802d08fa19e2351c0510c8212943ce8499a7fa029a028c8a50616023402284a50c82351419186a30932014408b93028c172014096449986460c2c923832d008a0844a0e821b0226508433c847d01721264455405181520234452830b0d460c8c25286411a8a22a401380b906ba4a04a0e860b00a122a6039808d114a0c8c18584a50c8235141d743e987d21a92351c8a50616023419180a7094a19046a2808d04e602e41ae92810c161a8a139c073075d005e1f8801704e522960468045114a38b446688a50c8212943ce8e2d00a6232a452c08d094a19046a288d5015a235c0dd812d008a182432694e1114a49e42038d4301ce201400d8027017a22a42fa82331cae21c43398701087a1b8a46bc4a50c8235140468045284a08c4452946091ab23541308267261a53b4084c053008a042246ac045284a08c401381f501c6505c92448cd822e350c01388cc919f51a420d92c8919b045c073840724f2014c0dd84a50c8243243268ddb2a4e4234445845f0d361e24352841702ee40440b7887091973264054479d884e108c3524017a0a2005a0b7c16f0f3a3ada0b7c16f02ae3dd2438c5dd16fe2dc45c0887116dd042605c922f0226081c08448b39d6240ac8218f2a915f22bc753816d1c8d22be0b781691e41201684288051d4d0c0e07e8302915b082c0a048ab9b1e0422454d52708c50f361e68b5719522d22453c10708c5229602e811091471394231489389c6118a445c7011b1d1f2ea7590a31ab21e84696479d82b6398a2f2cbc1079f2f0c3ce8bc6875f01144d3835d248e48bc231430f8f9639340b68eb6859b0ebc64082cd19e20ed46834177a9e60c3c6b581770f5234fa1e0c5e5079e33e41e08d30879f0f3c1e48cec8bcb31fc64f83c519110f461e886768a334c949ab8e0a875f10ac1d78c8081d702ec02292ff01d510fe9ee92471bb5093612d80de811b02342f280710c82129412685190d66180c82c90c9087d222640183a910c7200c1a1841521960ff2401c3fb07f20dd4865424d8bca1464038849711c2218c40180590499218e038849711c214ec431486f8e8e0e8a436c76f0dc50936038849711c2129432090930d660932431c071092e238425286410d66180ca90469ba0e24ecc1d1424d8c06200c126869a901b4ffc6d784a50c161a5c02a4803894a180c82c84690e8245023e3c04113851dd634d835709d25152386c38b0a8d17962f2808d811a388a2f2c08d0bca029a311c20b11c1179657a85188b1f016490e80ac8a3302347164093800e024a1a0c58f08d10236046809d09860234039851908b20d0496f902d0c461c343ba938b0fa620540468519101a0d0496f8f69035a40e228cc4c306824b7c81286230e1a0d0428c837127161f4c41892df02ca4adc7b445198c461c341a0808d0eea1464261804d10b607b40dd92df05324e2c3ea87d30f8a20c4812943f205a069ca5485e51fb51466311870d0eea0d0404684c325be40949c587d310621f543e2829903764b7c0b287c7205a069c28c8fda8f8f4e2c3e988311b023c923bac3710681188e31183408ec3487c8ac470d86824b7c04680a11f290dc696f8ff2868302346f08371068240621b8cfb5011a3a74018901501423e2c7e781650fa620c41b892b71ec50dc674e8feb00620a6480a80a11f163f3c3e988310faa1f140b28371202e069c7e88519a2e607bc15d870c86e300c480a80a11f163f3c3e98831287d)) (q (ReplayFast.packedGroup 6 0x61206fca9b18a6093481c40bf808a005c05681e518a638d406f82512a8d005e05f8045094a02341cf80170cd2199c8838101007e099c950915904661a540138023087a472409e844f293607a40ee813f1caa1fec1c98b95025a0ed4a738b7f0f3e2e0a09ec641017e005c3338669011a0e7c080803f008a099c9508233004647040298ddb094a4564171813d065620342c4857903d602a209ec017017e199c252808d073e0404133805322b21a5c38d826105c611dca4880a9027a1b9a080c667094a02b4053909900e61d4423f81eb033a06441954017873e02fc02284a5011a005c13381010152066c467844a833701140cd82d7915e04b2128c6d11c9605b475a419b811a00fc0228267254212948ac80530c82066c33c900b20c611f41ac90a505a9066e0468ddb219e01140cd90a5106608744a68f7f1269066e046820f0ce6376c03a847708bd04060298ddb094a45640468267254209843208073089a0284350905127ba096c44084e502020b5c859821d09e204b200bc0bf073e0114252808d0c8202b4053928f07e2426402c888104a2066c6f9801706ee0b52128d28f110242646cd81910a761b9a0e1c2511d1506865ce8b8f075a2df20cdc0730ce6066c10e412f894a01d4097881b01da0f42097c075094a190411686270ce623044d3843d0d3604fc3ce83ef025e1a92092d0b30781032603a82e30c121904116870b0cd6082c8e040bf9c5a014c046803f008a02fc064806700a600fc09282111ee2376c065c8330059032602280bf06f6032422781e903ba070c1ba90e503ce112c36592e706a639ca064c045017e0dec0d084a51c5a0e7c092837706664564384869501923234065812d07a60f1c69a845b1a4d032e065812d07922f643d08bdc81972e8c5d08795173d03268088393061e558a05fc1a10d5238b4029808d008a032405f8e55019610ac0f4839f21da43546ed8833065a0e9c10e83cd02590e9e4ac8954865b09541c986fc8197011405f8e551c5a032404681a105c61294029871b019645646ed86970d2a20cc19681eb09a60b5ca0e8429074e1b1c07a85cf143208740968c8d263622a22e7d01107261dec10e85ce8ef7255449883c5126d02fe71680c9011a068417184a500a61c6c065826704c245646ed86970d2a04f405f8e57082a04fc9738a7c8dfb3fe418088390f9e177621c8eb0827b064c21f40bf807e02fc9d3939d046502fe03a82e3094a014c38d866b043a238409e80bf08525072064ce2d03420114252844f04b603248ac8697031a0cb64f9832c819715c404640c981520b8c25280530e360234064826704c246ac92a91588193096c227808d045a19ac23b85bf09a60324859942906422ddc5518ba701963c120d0c08d0cee38b4029803f119a38b40d080a1011a19dc01f80530c8219d4898847908fa01141ac85dd073f02342b88e2c86b31294029871b007e19049b083590c4e50743ce839f02850d662528141028a269c30886fc834319dc7168053011a00fc022825b0152233432086a1089e023401f80530cea44c423c84a50e3618240d083588d4312943ce93fc8bbb08744198dda8ae3014c287c03f00cd0eee1d98b9d16820bac5b443b387660bbc1768b3687672ccc17b8b5c86b30894196c0510259089683893b30be906860d090710d361a9435086c7012e22b431380bf294506860a181450342507431341cb86b250a20cdc0c308fd065e98388e6822323a40888d5f0f6e34c2088c7b10f5e1ea469740518bba2dbc5c083b316e10116252805105c6072c022805d08c2044408b80a703ae4ff2022c0510336065c33384a521b210f400c808d008a376c010888b01c9077e5118a530a1e244a0cbc051033623240468323065a072c1718609094a19040cb80530e36077c46a8545274e1dec11288d703d6234c2254225811a0c8c17184a500a61c6c2a293a70ef63dc4320867d065a011430481fb044a07ac86a844b28d2106ca7186e3017a039401684b3042242cc2208e5d17ca15c41dd812c85f7334417d8cd291b731a46318c5e844b023419182e3094a014c38d877b01420cb4022860903f619040ee8611044a27cc3a486e3017a00b410890b3025a0ebc0b784408ef702ec3bd422580a6089246bc9f3033e06641a0835d0dc6137ca2a48d5832e014c04680450336233610d80668ae3346460085711a19110659d8bc517862f1c2208b6290af037473947c3a16627cc0ee812d044a0ebc0b78bc517120ecc5cc4225894a1a54844846883bf023402882e3032e1294029871b0396066c4648323065a18240f481df119a1f0c2a285b7044a09cc1ae84d10dc61e1c0968857191a22a4142829d263639440ad8e8091533f241488e8e914b1ce4745485782de0e4c3fdca9516aa2d323e1c4a500a61c6c046832d05c60114304866b0b6e09cc26886e30f370394010850a84e7129426f853708d21a542ce4197814e36bc02c8073011a066c19181cb00a20b8c02284a50f3603744d3819704e51e6e028819b0f3602346d7804501ca485405c928f00ba29123cdcdaf00b201cc046832305c6129400680b9017a4a04231947b09d11d4602c84a5260e4d4236fd0b311550e4e7fc901107261f0a1e0c3af078114e68198f6f1dce3f843fd902a805727640158a588337023402281cb0336045c93c8641080e) (q (ReplayFast.packedGroup 6 0x1234508870f0752503c45940118556190488183792382008c8e384d3038a198400881b4838b28440dac2bd2a9100ae0468017021217ac71682290e4a00ac2db808d094a028422281b50cc20aac1818221038a04bc4258898838b023415590b3042608842528445014206d40f1866101460fec30485eb007e068420081c514b2294c52f89410f2a0af2181c445011a0aac01f910306b106d61558641036a19ea015c5b7011a38b425280a1002e0aac0848641005619ec181876906961e3c422402b811a005c15581091c5a42cc2f582290e4a07ec3268661071e088410983f514f20ebc2008a0714b2297c396802a880323843a380da871f198404680170556042471690b30bd608a43928609007e06840298389071e0d4c1fe83a7864e030a1c7c03f00a618242f581a104560c9c2698455018629f408a88bc8713268c503898900220e9a115c2ab04560fd401183a90e8e23821acc4a500a61c6c02e905f00cd0c0e04680170556042471690b30bd61294114872500a61c6c320867b0ed24d4c181821301b6293c4d18a0714220bd47fc4303802e04240468e2d0bd61294114872500a617441818a11071d0c0e05183d28453422c0894109811a38b400b866d021216fc15581e90606014c01f93a08227099c18f8447023a0e22084ce2d0212023400b811304520d621f8c8a306b90d66046803f00a644c4252871b0cc6125c23c84a5011a190405482150f0a4d4c26f945524f61652114c08d002e38b401f80530cda0aac133831f07e20ff2089c03f00a644c423c847d094a1c6c387835921161e149a984df28aa165482f8229033250741ae8447071104262008641094a198c089895108a202347168641094a198c0898951007e014c898847d03c60422214c50509a91006089808d1c5a014c01f826707e30dfc03341979ab2065c6ad43d19a963532089c5b7011a005c33682ab02260c0e11083fc82270fc404683d1002e38b4331866d007e014c898847d094a1c6c1558641073e0c0c193811326b20fd41ae8a7927650c0e01f8121060603ea1f8c08d0bd60f4471687250cc619b48598111092e11f42e88053094a0f4c11183ef94fa118a1e9c50f022e22ca1e8c66d011a005c155831f07f90f366968c9b05e231721e4cd2f13ba33b21e3c6411a8a19dc1e0c76f1e650ee637184df08c50e9e1788ff884a71e743c4859c8033129426f85370b2a47042c9801904a50df66d7845286f314dc221436b86fa20821b3c8c9212208b2114c31f043208a442043598cc611e4252864128ca555435287350c210cb618b8462865752ec7cd43239066118a187c5ab0b463e420dad15f10890046008802309fa06d2185c30b061e2f4c3dc8b9c861f1eec400430b97862f043db8b98840b32745838ccf1aa634bc67b836b04090bce3e58ff9057a2cec5e082f3169d0b5687e8fa2857b3a34128ce6302a23be2126cbbd16762e645a78bc3057a2f1210bc41f27f9075e64683af11be075c37982f11f8a1eac6a041eb8d7e3ac20ebcfef0b463fc200bc08d2426005a06dc4a500a61c6c01f91d7005a0d9c47040c388aa030c470401781b6005c0e5c5d109a9042625280530e3600fc0338ddb0426041ca0e40db821238b4029808d007e005c0e580db222d072e0848e2d011a00fc00b85eb0396113a0e2c03f0a2904260848e2d011a005c4648053007e0864376830b064607143308663011a1294029871b007e17ac304864103ae045c0f588d704e64d4c268879a83d716dc3e181ea83af198c25280530e36023447980a900e611fc229812f06da1a620e2c017011a38b402981090c82129401f82190dda08940e2866d21de10f4846807300424f1407241c58646089c18584a50e3619048fa8dc108fa115405e80b926a60d043a48a7d0f0e13b20c2c6df02590426716808d002e17ac0848185011a00fc0e54185811a18242f584a500a61c6c33182e3030a1994054847f06da0b52084c0171c5a02342f581c526b209bc084830d05a904260468109094a014c38d803f0c820d7435080a90397045c28a41c5894a014c38d808d007e17ac10b86710a2a045c0549159262a01cc226845308bd068625280530e3601d48eb81848337004ca0141978f2a35720c2c0750c4504f634a9158825f014c2528695080211a2080c30f202103f60a0814303ce189a06fc0292831006e00d80c994fa376a05fcd0519de0ee469c404580ba10fa00bc045011a005c05f80df00ca0324334822d06f24a82064c017008a02fc06f80531bb6314c54d84a522b21a5434b805d011a019438d82e303f604040f181d7023a417c2698429019239541b6844111a642ca064c0fd0c82032419986cb208a555427d4101802e011405f80df00a6376c6298a9b094a456434a869700ba0234032871b04b602a40c6810113e6113c0e58ff920223de47f181c51f410406171949103160de41c38c4d0191037e05680a703ae065a05fc045002e12940468641017e38b401f8065025e39541128a9b01be078c08e92a1025a40e481285ad264d037e00b8e2d00ca011404680bf007e50940978e5500a6376c4ba8a9b01fa1904252822500ba351422780a900e61a841ae8379045a19cc8e08527025a40e4a7581a0817f12943208d45008a005c04686750cee11f423c8281017e00fc8eb805d1536037c0eb905f11a6) (ReplayFast.packedGroup 6 0x6407d85bf00560dac228841b083225440618b3104e621b2015c08d0b7e00fc1559063094a014c38d860900561e2406181130dc6137c9c4411385560ca43b783f5083e2cc2015c08d0226099c0154113811a00fc15590630a8a208490984a500a61c6c05493ff07e103ee0468017002203ec909836b0032041c2dd8e2d094a55b408c81130832063208cc36b055607ec320822d0b2203b446490ff07be0c149d38145227a090422040fb802e004400c8e2d01f6023402982ab1bb604bc25c8119031e199c470847f228d063e32086790d42125c054412f811a00fc1559063094a014c38d86090782046604682ab0c820c14054821707f103ee00b8011003238b407d8113811a00fc1559063094a014c38d941d04ce18248ac8ddb008a138c1e38697031a125c9bd40fb811a005c1558e2d0022151425280530e3600fc831882106ba3e3c1cf4019811a38b401f80170556004483184a500a61c6c30486bd0032134c1b3811301f600ac2528789033e030c37184df24d1030e320876907360d02015c03f0556418c2a284a500a61c6c1f84019811a005c71680110d7a00fc15590630a8a1294029871b0c120064061844520be507484a85b72166134c08c82330056009c0c79361115a1dbc9d3411980a600fc10881df114d00ae061808d1c5a00fc25280530e360284008801705561af42a29063088a42cc2db90950146417c0158bc30a2e2a8a015c4d30056159c37c85f8818716dc06140fb86521dbc38540c3811a182400b8e2d094a014c38d8011003203ec35e90b3018503ee01f82ab20c601d407d83290422082c10181098732064c0a140fb807e0aac831823307fa0fcc013876f073222b40c7941c818700640468e2d007e129402980a301f60af4061821112820c8c01640c3811a38b401f8011002e0aac07d8ff9018600640519063094a014c38d860900ca376c084876f0ed21b8c25981eb00550426716808d007e004400b82ab046607b405180fb057a3fe405083f5071607ac29c40fb8186006404680111c5a03ec1088053007e129432091591bb620cc01688050d2a423a07dc0191c5a0194716808d002e0aac0088545007e1294029871b0142006406180fb0466008c13381bb20c60eac30491591bb604243b787690dc6138c25983171ff6199c1ff82051a46145c3db8b04821319dc34a83ae81f7129416d84250f961a5c8ac40c3a12200660468e2d007e005c155801120c60064222835880574c8c5674019811a38b40088017007e0aac1178023045a0ca425280530e36418c3048641003219f447087690b9a1b8a00cc08d0022005c15580ed104238b401f90630a8a1294029871b08f20b540468e2d0022005c2c890b30b6e0aac11688c90142028c00c802b0cce0bcc2128567079a0ecc2fc8fdb050e0462015c08d1c5a004400b8591055608b42528677027a42cc2db88c90146075c15e824c803338b4046803f002e0aac008906306b1004671681090022006404684a500a61c6c320802b06fa0de48a391c0803300440468e2d094a190400c80c304ce084c3c084510836106435393fd0152014c24484628187023400b8011003238b401f80c306a60d0c20c93fd01f6014c8d3410786560c3ca178f9281b7307c60e87951835030e0468017055638b401f9103021217ac00c8eb3002216ec25280530e3617f4228939106fe008c47080c326a612e425a88bc81871b648468e728033023400b82ab0212004471680190442084c0618107224a036a083c76907360fd2061c08d0426129432080c30ed219848af83e901b5030e04682ab042608841fa9125080100aea68844d0151006604680170556042400885bb0c1238b401f84a500a61c6c1d586412206422c859802b00321da433093532192030c508832c81871294029871b007e440c9a9908b1ff20f340618a0705ea268a061c03f0c1207ec47080db062e12d410c8c4f05ee0f2200cc08d002e0aac7168109002218242f5803f0342422c0158353003242cc2dd805323ea0e2406183a707e9030e252808d002e0aac08488e11c5a47d40978353211600fc881801100a61c6c3048641042e10741cd86a726a60c5c25a80c301f72fb405440c38b76048445e402b811a18242f5803f034200641559103094a014c38d864100561da4330915f26a65194449835c8057023430485eb007e068400c82ab216616ec02991f504560e2419382190186041c26980fb11790066029803f055612941a19391063e008c11588e10ed217342a04011811a38b42f58109002e08a4392802b0022111400c8df3094a014c38d864103c60de4a0e91c1033200848f74019888a0aac25280530e3600fc320910303c60de428291c109a623dc0ee802124da1dc42cc4011811a0aac05186090bd600fc0d085d1094a014c38d8011003206d418686e10db6374459c8de91b8a503c1c8872e836b098425280530e3602843208379238200840da87690cc24d4c26f82530c42161442241b584420aac1fe40198556190488183792382008401191c709a649b49a987690f0a28647fc82bd124e24a417889368023023415580a30c1217ac01f81a1094a014c38d86410022088413081b505c6198400c837907ea4d4c38790bf1c76139486641b5811a00fc25280530e3618242f581a10556028c00882130ba2190433d876901b6)))) (q (q (ReplayFast.packedGroup 6 0x35140e480fb0b7e4d0c07b80ad04d654fc13584ad042a06ac6a280570bc2488c09d83870c5a412c02a413b84d6497a092c64100561acc00c80f7035600346f084ad1a8a072404680570bc2179c0da82ab078e049409d8479027906ae25682d90bfd04f60d584e1074104ee2f3835d046a2082092c08d005606d423c85e70bc200346f086b30556006425683c707da03dc3208d4500ae067408c953f0c5209a409287890d3e0152092c4ad2592167416c84e1253103ee00c80a1027503de006802b011a179c07d80190d6603dc71140fb824a00ac00c800d1bc21acc32084ad1a8a0724046805700e64d0c2f3813b007e09ac05081071f1616ec07d92c905b204f401084f7191219cc40d843d0462472428c825b064104f613586b32686179c0da82ab0b2204f423c886105e50496046801900561acc1f6864126760a04256800d1bc235140e4934302490066015808d26864c0401586b3011a0064a9f4125a002049480f41d79b5e52420e4c33f0ec907160ce833083730c1c5f441b58bce1b920d0c06b26e1067e171865a833300aca81418f8d5e26420c6c6af1f4d054e0358c38825f01d42434019825e4f0400c4125824a405200cc12f011a00ac2f386b30c820fb433a84750032279c09d826b0c6504be046802b027604bc2f386b304d618cc046802b0bce1904359849302a619d20c2d017093e3b62097c08d0056179c359813b04d618cc015808d0bce1acc09d826b1e2e00fc9a1800d1bc2190409e812f09e641c433a8479244608c40fa925f0152079482f870f030904be046802b0276179c097815384d61a4a097c08d001a00ac2f386b30c8219d423a9465259221149e7812f011a00ac09e9223216616dc455812c827b179c35982ab02320fb209dc00d1c4504be1a18353095211e412984eb0e4d049680b8de71d390466911906f04d208b207bc4ad0c82254405080f6822730d42e38c4881f7457c213842522e503de227836b08a1032607e8825082a395a00bc0bf0c4e005a061cd39173a0efc68240bf8c4e350a010c0210259014621a80be8043008474482911f8d00ae006901880430a1414e8e7c802f04fc72a40118b6e0492006c08d0c82129400690930d66180c8648011002e0d3457a82da802f129430190590e6e1acc32090c91a8a179c3048017039208d431592230dee4c3c85686e2802f1acc25286410c060d22008c00d25be35dc00686b30c8202342f384a50c0641648648d4526864b7c304801103921e1411a862b24464c3c23484df0e42015c0534011801a1acc320808d0bce19d423e933b094a180c82c84a50c0643243c786d90d8e1dd425286032192016402b8469190629f41a3821d29b90036008858d1c5a003422c8073002e1dcc0108dd1167236a436e8dc5108604b2010c4a5001a38b4029871b0022005c3b3876d011a18241dc40178022003422c807300e202a400884931ca600360468e2d007e00442c6800d069e0d2c1a68dd1089a475c6f68da91b221b740dc82db12bd00362528e2d00a61c6c04680110c12003400b876d0ece1dcc8d486e3089e014c24981e929fe157200bc00d002e129471680530e36023400884930c121904227864927a617ac8d4847f0151005e008800d0926262c3208011011a14cc2528e2d00a61c6c2989353001a16343248e9b0c1246a405080a303d207742af8a63099e04b481c84990226036c3d287071c6d0036006807300e202a42528e2d00a61c6c00880170eda023430487670dc60034011802101f600fc01586610cd208cc11783770c5e4a82015ce2d0022005c04680fb001a163485284930c824ec4096802b0cf201440f2857104363fcc81c894d086a274c1db89ec80a3284481c402b80220234716803f276204b42c690a500a61744337802b03ca445c5c2402b80e228447fc83930056267c4d7899d1346141c1d89462802f003407d808d0022124c32080170cfa19d414080c3043601448088ff900e200847168053011a00442c680650056101c2e7815704a1014604693b100a238b2061c00d00e601c40548011011a38b401f80532742030a015c07100e63a1471c8e631d7200ac09d40c3892612342b04051894a04f450c402b80e201cc74282c11c71005e04685eb001a03ec008858d094a19043918017044e19941128a1520223dfc4e74017811a17ac3918e2d0022163424991f500e2129400b822122b21a5450c8393202226cc4cf83c51335005e00b89fd0259005e1d293bb1432030c7fc400d81f6129471680530e360234008858d0926182432091a1238214cc29891a926a60c141b6800d0b7a00ac0968f8900a100360468e2d094a014c38d80110926190430491a1238214cc29893530cfa46a407d858d001a032410e400d8376124c29980530e3614c49a9867d06da0c143268017025a046400680f70a1104663858557099e21c44558113822609440ab81531c99044e3d285a71d51005e29980530e3614c49a980170e5103ee2528e2d00a61c6c04680110926182432082ab0c921dcc9cd85eb23525334252922b00a60fe41fe856314f20c9c11090a9143211a47fc86970187030c07d897f05ce260207dc2f105d62662061c99f13060b944dc402b8e12157a00cc9511089005e3658347064a13a498784628023023430484a50c82005c1558e2d007e014c38d801120c6) (ReplayFast.packedGroup 6 0x12743bf806305324e2c84387d50f9a096412b883d11861f6417f818d0d164a9c21787110b8a17ec0c39200802304946c880111d9104960928e7529b63e92092c0111b06536c6e241019ba200447d58e8b1d9e03dc6188fc881ef00346ff8ff71dca3abc0088033093e3f0414c938b0f9a1f6407b8101025a3f7c08cd38b0f9a1f643ea87c5053207bc16082bf04ee02443f78f6c8203127c019800d1fbe0b04168923b0c6a1d4c7b640f7801a4e2c3e687d90faa1f1414c90290056147497e8f2901ee3f7a07dd3851ed903de24f81ef058209dc91d809107161bc47b640f5892e1dcc1578bed0f92370433b86450ac2183c44440c3892e0abc0618d891aba32940f482e71a75030e24b82af17da36246ae8ca519be07a46f18d3b24a60bc4633408da33610e2030cd5d28b634b202ac51d22ed009631e82d3245a008e9b3868a804316dc6ae401981f63fca008d2130021005e0518e2c8023003400880b91ff100460538023002e008400c80a7007e045ca0680110eda1dcc3b38493001a440402a81e911b2009491b93530dc63b5405f944f07d60d4ca9f8a81022e00fc309805310ae523202ac01700420064053803f022e0044006910100aa156428480e48033029c01f8117281a00443b687670e2a48dc9a986e3289e03d491180188043029c010802384d6008a010c017004254fc011c00d00450156a7587cb00aa1ee43d38d6c80ab1f2ca758d3b0f3e34da011cfdb206e3b8475594db1fe500860088773014e0dec00c826b219d006638a80a7007e004400680190bce0464118865f004607dc061921880331db43914017814e0044006801903c6005c02a80210bda526c88080608043078c193850500421114a7680e680ab091c3958100802f00640f181dd03d20044a4d8055220a4f0400b8e5706a64cd47394017a1fe4f0400691012166023400b85e4811b003488090ef00c31cec04640558032004487f81e303d20034053803f22020aac22394d52216015403080f70d9a08cc00e901881ef134c5409435044501560088019055643fc05394d5039608b200cc0a7007e0034008910101ee045c02a801902031bdc3bb906f0e46488c13485e7211a4c2a02ac2ab0ed2015438f40f7801a004488080f7003103ee357903681ef029c01f8011001a1bdc07b85e704d6046415595330ce60dec3bb82310e76008c1fb80c3818612ba07bc6830021030e4ba950a81733f84758903f29b63b9a046c1e903ba050c3058c7b079e1ed43d18bda80ab0c9ca078d4301ce49e41d484b706aa4d4a015d0290b4640c200cd0b30b6e1f2a008c01126760ab4140800d0032023407d4019801a00442f38055092619d4a87848b26760ab4140802b07da029c1358019025a02e4080898b086a05dc24986751a7234ec3cc8d2d03ca488c06180bf0c4e1864a2c40b99d123b347f6846f1f8d0156008933b001a0ab414083ed01ee015405c41018d5e407205cc0fb01720b7c0f4901d0d5e10248598ccc81ef004499d82ad05020fb4006808d01ee03ee7528edb0e7e408207bc12d05be02e421a901d0d5e102466140b9838604b2046c01100ab4cec15685e70056029c00cc0530aca00fc13580672a7e04749ad90448023484c008849300320154012898b0926122c299853126a619d202ac055203e006402a90110022003471680b90502023205cc05309261d7c33b867b091e02e416683ef08a90156008800d00aa05dc50a87170f161b6436386d7089212bc249800d02ee543c33a879106a2481c0538053118e119a061c6a30185015680c800d00aa029a05cc6450746107ca2c835522da0c42008c0112031023681f8ee71fc211bc7584011a426006400880a7017200ac00682df00a64254a2d808d1cae0d4c8ac8463244a411a046c1e9025a07ec8598441011a0404405816e811b07a40ee808d05f6236c0cb823f05da134c13683d08173004405c80a7007e014c10f89448173029c006801900221d7c33b88d9240e4562046c60b0931004600c8011014e02e40468261041e00ac006803f00a6456423185cb0cea11f422f408d807e42cc0068055011902e60068011014e015401f8019043e42cc046c5b702223fe402982df00ce045c08083b31781015e43785f500ea0fda02ad08b00564244464803f00a608c42f787230e5211a4365884c805711d4a8f4011803200343af86770bc617ac05380530056411c897820108d2231c008402b8e4642cc2db81111ff20f3416f811319120bbc63840218172185200cd01924260aac3af8461055619dc2f58dc10032124c9cd92d1091e48dc3228561096e0084223844503c2050492383a908aa0fea010c3fd18b2115200cc2ab0cee17ac2f185d10ebe003400c848f246e00ac2238445248e00840f184288057003400c950f055619dc2f59237091e178c2e8875f0e4605dc053805307a6008682390c30445006615586770bc617443af800d0cf611f400c8447088a491c05381e30852411c1118f4528390066155867b08fa19dc2f585e30ba21d7c0068723216616dc0888e2d00a60f4c823946b0445003607b802b003200346f086b30c8212b46a281c9011a01cc2f09343024a008407d8f8b089e13dc2df80550276015c80f413b834e101202bc64111e62d2c18586730dee13d202ac64100561acc04685e70cea00640068de1095a)) (q (ReplayFast.packedGroup 6 0xb2c83a916102a63a84953874f0eb64e3c024804b0ba6147c209906a834b38ac0cbd2df202d06360968fd908660a7c31d82c123d20bfc9e5817910723d9c4158849104905ce953813f8fc2054a09dc0330542374c99f4107854218eca2682c1285a43aa080c1170c2903d60f48176804300340088021020240c47c98ff10d5e10ec07a8173025a113c0839213173a093c0af8f22820f00348188f67025a3f64161838d027503d67c981070b76408c07a8bed1e4605845e0413b9a0a4e7c66141018042004400690311f263aa47f886af08763f64030c2c3050e1b4c8bf405585221ef2028c0b302550086008800d02020084249805502e604b422784f700c214d49098081049e1ffc09d877f00a23eac4278f0e82773f044278f28810314d42498f9f215e02ac85381a50132103a030c4f7025a124c2d5800d00c20a04040877f093a01447a884d91f9205340be9457026e226a040cff71eda0c247ef4061892616ac0068d8927aa01843bf849d1a761abc7a894831e1d01862d58ff71eda3ca43fa8e4080ab008424981010b56004400681ad0efe0154063812d089e13dc030805101023a2a028c6af1a761e443c9950f00a1020614084f7089e14d42de800d037d0186249800d1b12324469d86af114901560088101004206b43bf85ab001a020402a844f09ee04ec7458e590d5e05f4030818d1a7504ee0088101004206b404080552a8a13dc140849d0efe16ac006803300fe1f3444194571ea21abc09d8f4680ab12743bf8493055601547458e7f1cea1abc0c84055893a1dfc02a863d1f9204fc7a34081835a1dfc249800d1b12020422784f72a8a2e8a040c49d0efe124c2d5939b0c6a020402ac49d0efe16ac03480551ea2065c7a341ad801a06b475741bf9a66543c8808796835b00347fb81711eda10ec7018dff0b5606b414084390fa62054063812d02c6461c0ea817922da043479441ad887606b4096844f02c60a745a541ad89261dcc342939b0cee07fc382923682e306b486e9316827f16ac0d6852902fa4a2c40740819b0e39640dc94831c8d0156294817d02e1008608085ab002200342dd8021025a10dc07a844f140e02040b3875900aa399c6988497112e440440b8d3329d61dfc37b8777087a502477284a72039020681486af1fdd015621b85ab0a3a1d6469891011a661dfc0e38eae804300442dd81010b560034040877f093a008424b8bed055e36246ae8a5d0d5e3fbc02a8f0e8043040400885bb001a02043bf85ab0042018421d8fef1d16072c7e440218b76020424e877f0b561abc7f78e8b00660594010828100fe3f2419d87cc80433a2c28e8165001a008444d85730aee13740bc896f165d02062d5800d20523fdc28e843b01023abc0b281c725fa4be43a58f290fa620540d685b1291e3db40bc810b0176435c0df813f07c23702040c51d001a380c24b8bed055e3ca40b08d81054622342e8905d0cee19e4720876f1eda0204a4d8b9883970ceca6141c780664ce2080c011001a3e643bf849d038e3e043578101097a04ec7be4101892600347cc81731efa39a41618287004604040e4c2ab1ef5071e0068f991f2214747c0813d1ef9070ea87878b0e820fda0dac2c1198505ce2de817283570abc7cf80aa831b3fa46054187829a2c820b9c493195d03d622784f71a5901560b08054818f16f4a1940218f9e46ba008c021002202847154021830e008407a81730d5e1dfc008800d013e51c48b5949901824a245eb818d025a10d409d8d3b03ce10542258cff06fe06ac58a80c71c8d06ae09681691e1506369b187730d0a496426b87050df64fdc1f08176830f03d40b98011030e027c72c8e7f00da14a40c64187804203d40b986af093a1dfc0068033035604b421a813b001a124c096829d020201a47a3852902ae01fc3e688510c6a061c3c8879328b60146880834300a24ab433a4187825a3d1c0ab8bd682770b0c09d93b71a7623640c341ab804203d40b98493032e00440508e1c832f01a4357849d0efe00341618287031a008c080852905563d0a0c8c2c300450086010817301ea004404f8ea70a3a39fc09ec06f0319008607a81730d5e1dfc008800d004204b421a829d1bce04f40c887910f26516c3c5910106861c64363833300a106460068d3b11b23f5c0c3c2c328ce337a010c6af0efe003409e8191030e3f5c2d180210f261e2c3a08142830f01a4357849d0efe00341618287031a008c28d851d1f72050c1559289194904f609e8069030e06347e8413d8d5e1dfc0068059094e065c90e82bb276e04f47eb85a3004104f6357863d0279065e03486af0efe061c0c68fd7001a168c25380591e8e05645e08bd7276e4d420c6c6af093a071a0c3c3390a523d920b9c0110142387a09ec6d3270504066c48ca481eb004400680a11c61004600880f51d5203de0518e2a81eb004400690311fe23b7c061d4db1fb10046006801101ee1dfc08086af0186484c07a812d086a0b7c204813a81871abc3bf8409001a030c096843502764edc0b98d3a8277337ca2d8cc28187003490980c30146168c71441018022028c70f40f7802200340518e30802303dc3bf849d02021abc008813b027905be8cc908323f904f620480231d9504ee07b810100221abc24e877f0596049473f80238c7a008c9c6408d853a0232092c2cb0d5e) (q (ReplayFast.packedGroup 6 0x1ac47558e9d25be3abca22877f290d0226126812d0eae0a7c21a86b1020e094c06280c90f4a01f43ea87cd0fa2166c41e886920ba196432a82ff06020f641ee85c308e218e49888363058e0b14035803303ce097440f885903e60e5c059813501121f02064c12d049a1ac43ab8107053e094c062824d025a1d5c14f84350d62023409d82cb0ba203242c380cb043205a45a940cb8a6a4d84096917b019606542da92f7104a165c3a1941a819710d43588f1d02d2032c0f48b9c819314d46518d390572077406440c5849a031401e811702ee079e3ab829f086a1ac4046813b08720b143ea883d10d20c041b983dd02ae3d1a0bbca49227649e453c922307ce079c0bb42538ef2094c65182b917aa202c305425b816238da065c1690195095e0838f0a84a71de416b8bd484a3315c458944c81971ac45e080cb17aa1ecc3cc8b9d17ae077453c882481971ac4065812d27f2457c5eb87a7173a07741f1882481971ac421a8b9d03ba526c412401d88c60074065424d814609320fcc03903f109367fc822b9d6208ac00680a11dce093481f42039dba080c814424da9b63f82123c43104b20be2120c00d203908ae1158ff8847f05ac0ac87131e1d08f616f840916bd08ce1b88fea845708ac758422f8c16292416b422b814240f47048e051dce0a842ee87d50f9a40e441e88c30fb201246ef903e845300f446542279eda29247944225807e0872111d4db1fa1088601f821d05be07946624203a9b63f5a100c7e1081202420e3c0b11d9e3a2c7f58ff325be3fdc0d6c2951f91068641e88c30fb201220c3d4170ca503a62d48202818740f40d080b101d2030c7cd8ee7030608040d693d3025a113c25e818727a612f4227812d1dce3e6c0818f2b1fc2057c1608b5d038e2c820d6c0c3016206b2100c0c301620684773849f1f36060c7e180390bb208047f041878362061c7b7420185820824100421f9dca072e0e58ed88407127c294814d04050876135950a84333c9496f8f2884071fdca0041f98bb250dc95c41eb8c6e17020f0d0d7201a50840db41a1834238ca0dfcba911620024a1541a18162030c05181ac832f028c74e40f7859e3f42074c0e9204e02c407480c31dc6127c0cb8f970b4a060c07b81a1042a02443ee8815113a4d74413812d09ba02ac9bd84750aca406a07bc0c301d2065caac80b11dc6127c28e901b1f7e3f740ed80f7207506867cb80b11dc63ab42628f12832f03a499680e91d5a02c47718e2f01f73f74a6d903b203603de96f903481d303dc0748e2881ef02c40748e0f018603a470e849f0a3a18ec14482c1239e002418e40e9816203a406181bf01f63b7424f80a31f22060c0cb81a101ee04b41548fd705120b045f58c75038f184421192ae81ef065c7c8829f01ed06860588edd01463e4481292df2052071c8a2952a832f1ab481292df205103ee0df80b101d2030c05180fb032e04b40d081eb0d5a07820f5cec70b4a0aa476582890b72326a0d0c197025a0aa428e81eb25be127c16f81f9030604fc0d08fde83f33df42428f9883d7127c28e8f95030606847ed4197832e3b1c8d888950b364fec0f0cee503974b7c77041978a3a01ac24f820f20ae217c7cc40fb832e3b8496f8ee50d5a127407d419781461474035849f03964b7c0cb8f7b1f8204fe09f952a832f4af40cb8fde8397147424f8fbd032e3f6a0dfd015016203a4061851d030a3b640518f8b03063f440d0d1d105821f6c04841978bb200e410140fb8a3a3b242ec81f881d303a474e80e9202a030c150843901d202c403487d701f618ec7e840fb8a3a061444340e9aa02030c0df80b101d24b7c07d8e751c6e3a9ca898eae81f702c40c684390faa1f343e887d30b3621dc41881c70a3a03ec0cb849f034213140f541c79f72448481440fb8a3a065c24f81a1270a37647e08f6d04364ae49228f2881d33aac0619501037e02c462a90252916063421c87d50b3641a417484c10f9a014c28e81c7007a045c902806701d203ec0cb40e980ba376c138834706ee03a405e84e8838f0634a45887d03c106fea8080c3007e087496f826b2a1602c462a811703ca134c0e38ea71d5e06fc2d086ad1a91071e15084390faa1f3446187d90396071c24e82190341087606180b11d563b8424f82cf1fb5086e0b590430996193a10ccea10ade4a9a10bcb050a2e356210ac2c11fb9084e2b6802f241e2042108c2872701083e0c1926a81ef3b7407b8fd6840b057c98c420380de18ec104885284031f7c04841ff850255ba0fcd2bf1d95078675e81e11e1507ae7cc87bf2051078624f82ce83bf20d4785419780d23b2477281972715072e81494931e51071e75e94931db906fe75384c71c8d06b67588ee7093e0b3c7f041a586ae07e20cbc49d1f0d063614d82a11ce9054e0bd940081ef10cc31d82c10c1a465400486c31071030e816815301ee030a024c2a10d5a18dc16584a122c20c6c83a8ea1254e4e3c344823d217a0124209920082a738ac0a980c31fe202c476f8f93205e065c81886ad035a3eec9e9818c81873fc40588edf1d52030c0d2903082a7408c0a980f7016206948188ff1205e1ab47f88edf20620b2c7c990230b7216bc16f8ccc835b22e47ec415381623b7c8178ff11bd637bc754803305424cfc3ea87cd0fae166c41e88c30fb2069481886ad288a) (ReplayFast.packedGroup 6 0x4400c80a302221aa47da818d001a4f6480e80b91f1a102406494db00461dfc76f40c981923b2a0c6cfd12036062601985d904124e1a088c0a300221aa40968111203a3ed4204816f01710446354800d203e1bd4019807b0faa166c41e8111031a1d5c0c48524831b085477141898bb236c20bbc6b700210466150811900f504ee08b803d00a608a430e91591b9e128c9178a7d1b760392062d2390312039200cc0a301420062015c77f03210066008822b026a00ac7538e3700d6006413580c5001a211c2f38eaf05be39fc31e84c51d4e16b409d82ab0d7a134c6378c33198a0bc40f48cbe82773a9c2d6800d1d5e04b409d8759237e3aa2062c02b002204d435b92df1d3900660158e750dd600ac71b822b0032003475782cb094239d400886a91cfe35cc01185f70efe3a7475484a322b1006673a80110d520064756402b818a003410180c5005600441158135024a003416f85e704d61aa40bb8281050e0a7411682c9025a0c4c91186bd09a60ad4664851718a105de21c908302ed04960068409024a3b920bbc2ff086a04b415586bd09a602246374125801a102407ac2c11fbd00ae062800d04061bd4062800d08721f543e280f508721f543e288c3107a03140068011045604d4354812502ee08a4269808905d200ac25191590bee186c16f8049031a1284165868d05fe1e84664418d9f823ca47ef85ad03fa4bf416084fe8057003401594db03bd05de00686a904aa0122092c00d1f6a40746188fd081eb3b2407a8ee4819304947ec402b9e5240c40158730818b004409a86b725be405400881350d6e4b7c80d80110d5208ac09a86b701924b7c76c82a100661d54875807b0fa620c4238821b0d0e174431d8257101603140f3812c8193004409a86b725be4054008822b026a1adc96f901b0eaa004406480330d5243ac343863b0bb23e9209ac6bb001a1ae208cc7d503421f32083c1070d720042083c011001a1aea064c18d1f51012621c87d5107a0bf410884091fbd006654e8e7e80230324024800d049a0044050801901464f640968ff71d9e3a2c065d4cf1f91006605181070092093405080c9001a3fdc7f78e8b0b5a1314065801902323eac01f8409043a09ac1108e6d2a7d04660648e8b0066012412680111fde08fc0508ecf001a04d47fb40cb8092093400880c91fde08fc08384c50b5a128c02985651756549c44580ca81fb10d4030408d886a0232064c10700a60124126801109461c6c050800d01fa1abc06480a309264f642da852f05be10244e385df07ee190c1b784df023200fc8eb840a823304b415884bf18e903260518049049a004405080fd019207740bb8edd020e13142d68409007e1abc251800d0232071c77041dd9d4e041c024824d002213142d680a101fa0324204803f0946003409d8eab038f08742b282210fe2535209dcea70b5a1abc096813b086a225441e943d1cfd05de02480a10812093435794db02323f6ca6a826b10110466096822f086a03ee14e919b00f9032607e80a101923b2407d8e368193041c126804901fa032473a86af0022128c8ac85f709423e7473f40c981fa041c12680490022128c2b294db1fae03f40838049049a014c05082cb0d5e00342d684c505be331c666888b2a4e032207ec049049a0044050800d1dca04640518eaf006605dc9ec852f025a0b7c7ef84350582023415f80191eda089c2f3826b032a03f40b483ba82ef012400680a31d5e028401f8107205240dc10e826b022e078c16f83bb02d63ca208cc049001a041c12680111f82028c01c800d01423b942518eaf05324e2c2b287d509ba1f140bb93d9025a3f7c08c82c1250d05de0068eaf27161f4c41887cd0fb21f543e287d7053237f470090290b5a131417485d50bb63f7c0f782c1141609dc8ed80070e6611b423884b110d602442a7854d10ba0a9a09dc12d045e49f209ac0790faa1f149168fc8820f041c7f5411d853a00bc0b49396822310d48fe82ff053a39d2083c0a11db2028c74e80490446090207dd38b0faa1f1407ad38d1d95032e064821703c60442064c5b701ea128c2be84628093028c02481c71fe9022e96f8fea8093028c0244089898a1042024c0491d5a02c407d8ee28093012412d80890542093435880b11d7a1324765863b0b823b84764826b007e3b6496f950b1dca0b7c08e82c3198e1ff48d282e88113012412d8117007a0a8405880891db2087477040898162045c0838ec88093093435880870092022472384c91cfe0b047228e751d5600fc74e821d25be047416f81e5199a331c28887fd19b90226024824d0d6200f408b8e7f0582391473a8e9d043a3aaa024c089049a03243a682a107561ac421c87d50f9a166c41e87c50fb20124160863b1c8a419c10890d304f20bfc9c785d10196095411c825d001207b43d6803f0462207c045922310b20e545e9404980923f42065c7cd0fb21f54461883d0269012615084390f9a1f643ea88c3107a371c6e18fdb0092032a09acdb91b7a130c0248fc0817f0c9c05f410788721f4443b87d5103a00f495c84c10419040696f90148193093435882a1006643ac31b81071fb60324065d2df1fbd03260838fd0818b0404193862704d63f6a044c24d0d6204b414f875701123aac0628ea91d3a014c96f84a308ca3abc2fb84a1059618dc90d9444818b))))) (q (q (q (ReplayFast.packedGroup 6 0x5cca2293a30a5507ae0f58fa525a620dc9d18fc283d71ab40f88e4509923c2a0efc63709423eac7e4857b03de328432b91cf105a1d2c28d887725721304a20419b83063d9a076c0ed1dc2484c9e9812d1fe60b2c3409035081a465441b92d31fb503b67708e2d033600eca7e849500e206ec340812d1f7a3fcc6fb8df3059640640768f2502de06240ee8f6905be06c47bb814d163503b6096810d099203b47ed419b8d021ad40938fbd081a3fcc81a901903d60b2ca4580f700a6132466b817902f63c940838f688223043408841778c7a04de0a68136824b043426480ec821f1bbc011400982f602541478090800b132401b810d02be043c149845d0ba200143ed808f0012001c0bb92a2800b1f94415800504f103b60af831501da0a2a049c0930265043e0af84c910f621e43e287e92496034c0058279076a09fa011c0231f2203560088e288047077c0118e691f16385c7638f810596128406a93d50502066c7c981031e72043c91d87db105607cc0928f7a83e72a247be419ba7aa0a040298fe71f0236cc6db849500e21a0429784a303ba15948ac863502de137c2fb86011f2e06f4356857d0d123e6c35b90f3117e23148a1883f288a066c17f40d580763b1c7c082cb092a3c0406a8f9303e64f4c10e812d11a23ce49f78121068632ac41283a30e7a477a0f9c4c9007607ca06acf01099200ec7638f81059636cc6db849500e21a0425181dd0aca456431a84df0bee07cc13593d3043a3df416f812d02160a1406a8f970bbe0ab422b83191045035616584a10d5a1a240d080d5117d07ce7bd81f11f2e53f47be812d03de063c7cd41f18d5a07aa092d3d3025a0f2c7be402383ce028c0f88e0f0146388c250921301461a046bb8e1f1c3604941658e33004638aa0f8c0a31c5e383c0518e1f03e2386c02193d31d2204b470e828125a622c43558e3283e3028c70f86ad059618dc2e09121098222c496e88851c5646ec71941e998e2144c2888acb1cda31da0f3c0111c19079635782fe83c71f64204808e80471abc3bf80231c39077e7ca80171d550776251852f07ed07660088f80832310ec030416981160122089c1130321033e0b480ce830f014c251871b00e200fc8b480bb0a7640340d18186802b0aa4013909f0029033e18a803301a6033c22d800b03b1051618a816d01ae2dcc057832f066e05141a19534838f12549d241c3855200520dfc011015106ce26394a0822f17240d381171049068616081bf20cd066e3a581b2832306446384197808e11920c8cc2b191106361448c6e8313484c127411d886a0472092c49300e2128c29783f70c86177c2da836f22c604920c2d405039904de1c6817b026e1f6c6ee8009000e521413e4177aa0e20b20b7c54b27a9056624a8e5325ba01c425484ba80df01bc29492f0819b1c5c066413b851a07bc8ff8438824b137c0de411787164b0a08ac17b1511044618a8acc80b7016ca5f4107808226dc3768249281503f60d3854921c1015e1d1874500ad03b61b0882c818314ec28640b7a1c24b9c060819b01da0e74a5e4065864e0aac1eb8065016e1b2410583990ede0fea07bd121228a4a9a00ac3270be20052032c32701d5009e154803b064e53a4116802700ca038a065c32704de435c8069359040e0d72064d2ff09a502e635693fb059622ec41f9194811701340d394a910b60d6c9d740498946456402988548033059c2d28018804b105420c93648033060c296952a8023028405180190022041c0458ff9001a02e43548ecf1d163fdc25080c927b23fc43bf8feb1f9201240128faa81930064083808b1fde1314008800d1fee3a2c7f5813b05be102478784d302d62d7a05fc52302b24bec43f40b980323a2c0458ecf025a00340658ff6811b09ac076408b80320044083808b0d6d012601f801125be087405c80c88033012401f8019002203dc07e808d25be087405cc11503ca02e430b80bf02ed0236051808d1d3903f600880190146023407b804901923a7207bc08d01463aaa046c0a101190326135803f043a079408a80b90c2e08a4051946d045a0adc24986691ca6157c0648560817f124c08840b980a645646e78dbb2379023602480190146004435480bf05be02347658ee5050e102409a81770926179c05c80fd025a0aac3b993d913324f8c76f81c30efe31e2046c0bf009200fc00c80a300221aa407b8107043a07940bb8493024a179c05c808d025a04461558773268d03de05f8223203902fe00880bf25be04d205fced9001a00cc02480110d52406c99f87d50b36406413580f7022202fc8338fd0817f0eac019933f0faa1f443f387c5107a0a842e880bf1fa20b0410892a31e3a002c0f88151099208da05fc117017d0446019933f0faa1f147e882cf21a61c340c240f7a036219c07b40498222028c00880a100921aa473f8e751c6e2a74756800d1d5e12847ce85f722b2128c0c640c9890231342b2404981421bd4088801901460044354818902ee02e4064819100221aa40248063a71a1f149c3404983de018c0198ee51c02012403d82c104b21f543e6816f107a1f143ec812d05fe476c13b8a0b27b210bc31f93ad2062217491d913881933e947ef8409019205bc9ec812c83233b24a6d8fc08313003496f8fdb0986062481a418d9cfe39d47548eaf00563ac2088c1970142) (ReplayFast.packedGroup 6 0xa1495a8b5d0a42147c89a8b1b030205fc025921302ed012e31e803903de4e340f987c5210211743ef88370bb6175483a8157113e472a00cc4a11f9200647a84049800a08b40478681010e06243e3921305020b7c055840900863f5c7dc8a89202a060c02440438b5e06245f68497025a059c5b185b922d2160c11140198c7a06ca002c08f09421a0404380050596012c02180770032150c04993d3025a04bc16f84331e4e00240f58f6a825f4f4c09684a1010e4f541408fdd0c7a04dc7b580f7825e040a00cc04b204e012c00c8f2f09a600141658681010e0b7c5af81611e4d006602590270086012c00285af098a086c07b81311ed6006409fc4db025900661658681010e00640b3902f0a760b7c0648b5e826300142d784c50436012c7b584a11f7e3f7463080ed81da2a2207bc04b1c5d03b61c281da80df3d3c09587cd000e53ea025c005010e010c03b806f0a86024c9e9812d0d5a18dc16584a108660a7c8ca8131107220dc0c1818122861f6444286550d5641a483a820d1d42174c025878311ea17ea05cc087015501be021800500de03b426982cb0d02021c04481f11f7202e409682a905be06347eb40ed80de010c002808f010e02ac0768fb901ee05ec0c1901500923d92076c6ad094202e409680270ba206847eb40b98d5a0b2c8ca883725a63f5a037c043000a18dc04784a10b5e13140d9806f03e203b42698005098a07c405c804305961a04043812d027e0aa416f8c6f16be0a240b08f0a827f13141658681010e3c240b092aa81db02e4043812d015603b40e1937b0552534c01386c508f21744065821881db3eec1058f431a8e05e41c592a71f4a1f6c41590d280df147409f4043811e3152002cff502da01bc0d4854300ee021c04993d3025a010c07686370942387c787826b081200147e441a980de09b42698681010e3fbc7878161047901be31b816d00ee1284043806f0352150c04993d527a60a04096812f1f9204dc7a8412f892a4f4c2979169017604bc4608583038d06a60b6806f0c6e44cc6e884a11c3e37547f785af098a06cc7a891690a7606a40d180eb1f564ae443d87c519423f22075c0bb0192505c075825f06ba46dc0fa824480df18dc03b808f0942021c0378637094201ac0438ff11fde060c28e8201110d01be2a1849501264f54081937b050204b47f88f51081201bc7e4422d811e4932000c4c702c204349218001045108ae2b68813040908a608690c0844f0d0c090422397da0302110cfaf07ed03ee0b28433053a03ec9c987d50fa620f440a861e843b3d34049421b82f64fc474a92a68433128431b86ad034206cc7a3419b82f6066a10bc5b30b5e40aa024c0492045085692d8faf241108467eb8f470b5e539483e93f084173d0c8b48fba83e721ec43c87c5106209e413f83bd0aa906ce88f93f0835b06cc8a78c6a811f07cc0474197a3da476208ccfbb271a3f62047c0110232383490981ad011e0044715851d1c3e12840cb8e1a835b021c0dd81f30045046608c80111c5e021c0dd80770046023c71585a1098a01ac31b91bf0eaa38ca08cc011023238320b6c1ad1d15023e04780870376082c03b802300221284103816d025a0abc90990af1c36439c70a8523032f076c70e416d810e06ec10580770046081c00884a102da29240cb8e1482db021c0dd820b00ee008c10382cb098a150c008868109a638440b692aa832f0e0470e408f810e06ec10580770046131400884a100d6081c1658e2f0c6e1ab40f88e1b042204b49bd8475042a292470a852309de44b43ed8e230bee065c04742158022021c0dd820b00ee008c26281f11c36084409682a90596150c34084d31c3a0b7c0c64211810e06ec105807700460044250806b27f6415c45888b70a36148c44288311c2a3a840ca90d70efa384410884a31c4508463ae84c702da06cc2a9859f0a36148c2cc81951c29083631b88f0841707cc0f3411980660462103c0111c3d06b60d68ff4830f53440c3420582da13e20abc297048d01560ab805483fb314c0fe418997da062207cc07501f1067e333819e84074bd419d888c83ff31ac0b68293116222d484087e72981046670f8d791aea046471741f3802207ca0fec8c914c6039a0f9ce1f29b638720c7d4db1ef904960dd812d031e05cc0af8315086604945b84173825a063c10240938046043c0498172831f125419b87030e1244620b9c1bb015504560868e10812703b401d849500e21a0416f840902e6024c08a8e910502063c09694fd1f7e3f7454481790306406c412902f09460e740ee91590c02192a0c7c3ab0866093c0f58f091e1607bc0c78f2a83d706ec086815f152e2d74092d3ef283104562048093024a04b4a7e8fbf1fba318408a8f6a824b102434082df092a01c41d584bf086605dc09293d50566077c6d48f471b5a2a240b781831ec607747b341df875606ec0bd814d163644d45ae41258756102434082df037646045ae9135163605ec7a381251de505de2508fa502ee3d0a049c4a11f563fd47e494fd0c7a04b4a58882f0f8a1fe43ef8093049e049478740939ea213640bd814d012505ce204803b094219340ef86ad03fe07ac9ea82b3075605cc8b6817901ee04c421d8fc282e71ab40b98e4501ee05ec7a341738d5a12846de8db91f4a3d0c96981a102f622c441b85d30bae)) (q (ReplayFast.packedGroup 6 0x60008049000a40ec02980852052008c2d7812d041e020c8188f290122011402080bb004a46b2048d03b025a1d74a5b8eae810b014c042844e80bf0014794808705be017a042c005000240ec024924d27a63f0414d903f1fbe18ec16091db10524e8a022c0451ed9020e0b385af021a131c09b405f81ea07aa029c0010092001404386b7207e10ec88682df036a3f7a011c001000a40a40118f6d0b163ca4029814f0a4605ec81d85af017213148bc90371122020c43b92b91f81014e00280010b5e007c7574023800a000481d9029009249347ef80232062014c718901d030e3f0426281f880a70014000804920523f7c160808705be3ca40b084c709a62d7a018c17b01d1008e1608183093e147404891d10fb5007e26280be802b00c403f4001810e0004055400983f23872000c01f0002012404380090152005496f901b00a604b401185af008a3d8a029d2df004616bc02f817b00a6020e0a781c304d6130491493f10216073a02fd2df1ec5014e0a784c5256e22449608fb4802b0124004801f000240d400a80530259005681a8049010e02a4812805f1ed2053c00a81271f7a522c14d8b5080bf0aa47b4814f1f7a3f6ca4592b70072082444a4053a04a16bc7b480458aa2223c0a94009800200f400f8049010e01d405d805f095214ec9269169259640340d18009008a085c2df916301d609940298083010a046ca6292ef2472038c36490a1089e17cc911859328f2044a042d1090922044a029d169034614ec80684a922c6099493b80bb00ea00f4049808525de0f941ae91910c0a42843fe86310806164a022d2cb2032002605d805325be061c42d804508f614ec90f819904920022022c4a900a61c6c29d900d22d202ec04992ef0089017e00f80010092021c2dc924d00be017480f843b2032030c23c90d703c24034655905522121ff49de8d291a5e140c57940c3810e017402f85b9017600f404280f90902122c29e853f018a139c08d80c9136e030c6048183202d032688480ff25c6036409186a481870f845dd405f80a6216c02f90d703c2403436480c9034a06da02fc053017600f429e84170189007e04380ab000200f40248087249a01c424a80c3003e12a4297850b084218d406d81af203e16cc7b1817b00be5034a37849500e239e480294410e06039a02fc43b092a01c401e810b00be074c87888111cf2450c80d86b121a1036e04393631bca043a00fc49500024f5402480870206066c0d885bd203e10ec2d98c09003e157c2b08e9b0d82036a061d24d092a00049ea8071007a534425280530e36030c297850b084239e4323926f28821b8c37f876b0e060acca0980e68187021c000924d29a21294029871b021e4b7c9ea8049033606c42de813503fa030c21d85b31812306c60c801f0f523072087c49500e244ec0818ed7012614ec1ce8e7880bb16a42d79022801318449e78146800300240008e10801304bc000c0b9249a0124004800125be406c96f84d3099200dc08690150b5e058409b812d1fa20a241608131021e42e426140018012012426984c9021a021c00084a920320174812805308c616bc0b08c3b09be3da45d38fdb02ea0b0497393cf16bd04de21993f282630aa45a6410f90f621e43e287e92546002c0794001a04a0004816400982624b7c80d813125be493401d8049021e3f4416081371ec605ec0a4809500123a7c3f14137892a3f441448071084218d401d84c9026e407c2cf86b12746170441d84c3102a4f4c2b6812c821f132401b924d0b7a04dc7b1810f202d04de74881c7144e1c0450e8c9709ad04c69268049206a04340988071092a108432384a900ee406459c8df71fb6014c8ac82c108c61a4434e84df037a40e421d86b1198626345694131899200dc0439019205a1294029822908c6052453e8f691f6239c4853412f9e4a4b7c78e410f829208a2080c0051c6103b62d485b3206503060028ff6812712a4060408f88d6238c79440519e1e01447a8406f9e5201447b64049800a012470f406ba96a051a024c2331fed008e080902480333c240f78f0a800f052c7a14005811e001404380070046063c7c040078d02021c16f822d0032001c2a18005011e12847c0840909a6484c024404b86265352024cf01006e131c7be8f7b05064e340ed8c6f105a146c29182af0fce3ce40a2812c80331a0404382df045a001c2a18005011e3c047c084091f2e3df426386ad051200642698c6f006e0aa409681ff0a2606b200ccf811efa3e5c45c8f7a800f08b40038005011e128470b8f7d00322fb4096828507023ce490980ed1ef500667be8db71b6612840358f97068a1ab454e8f7b00323ce42918473257e04b42e880268033150c09f93fb20ae22c428d90810b01001e002808f1f0100160378077000e0b2c0248019000a1a04043804b05be134c79080891c520e0c096815f16bd01be0038049010e043c03794db00323c2a003c049000e3fbc025c049010e043c00292130125001e00c84a1010e3c3c7a7812b0f9a001c0f140498d02021c16f80190a86134c26285af011e10242df8cc4803300143408087045a2fb4024801905be012c7f782cb010e04b47b2843303bd012e03b808704390066340808705be13142d78543009200141168bed011e12840358d4f025a102400c8433043636ac6d38f470c7a) (q (ReplayFast.packedGroup 6 0x39d41558009028101f6723804f1cb200dc41687e701e602bc0a040799c8e39fc1018ea880eb022426985af023e04542df8af6809f058404a87ed256d011e13d804d009205942d7801f00064acc238851d0a46013c0238f291fbe3db4974812b050e17243ea800b0576479a023c01f009201d40b291af0faa3c947ed87c502560a1c02340758006007c02485af02ca4acc28e827b009e12ac4b3851b00be01cc03a82ab007e002413585e71dde208493d85bf275e166494b80cc80eb000c00f80490b5e0594959851d04f6013c291847108d6201c03c87d51186015c02e80659fa2482c7da405d809a172415d93e10bee1a3c3be85bf0315015e03e8f46809f134c2dc90311fb20a1c90580891f760aac6494049809e007c7808f99209a05ac8dc94930f9a3e4c70b8f951f16417425581c50aca4f849d784e50c0e3df416e920b06863dec0908224803f000c02b805d17da007c7578049064e535475540499cfe131402685af1cea4e34417883127e23a7472c885527c1007e2d78165009200cc262801f032e3db496390308093017c01e8073009a43c4024832700ca535403a404982ca16bc37a93930faa1f4c3e288310066131400f8f5b02324b1c024807da4163d0a03ac5af003e3da202fcdaf1bc901760018bed0159015e0018f991c2e2fb47348db31b6e413401984c500ae206479c92c71f26127428e8f7d00ca076c7bd40578b5a3e6a029d20b1ef5000e058800300a63a2c04e8e1f00a7000c029805700ba0274096843302ce391c263810d09a62a7c06f8b9680bb388c02c805300ae047c2d78115025a059c21981d5102245f40448f5b256e134c7158e1515ee2bc42e480ef28cd015e02b809d00ae04b402984330b5e000c7578e7f05860a147558e9d094e39fc6c38eaf007a01cc02690f1025a059c2b293e11fce181c02e809728ce502c02f822502160754407833b294a3aa49738e5880bf0ac45a5405d91ce075c93d81050b7255445cc40579c62014c001812d1c1a388c02b82851c39015e02c8e1d0c7a0b0c02b8043012e041a02bce1d02ce38548c7852302724ada029c003009f39a404e8e168007013c0018f811e1e00bc2d78f4f1afe4bf43e88ff10a461f9c07e8f50800704b414e804f1dfa01f43e9881500063e2c2d7856d1e39000e0968efd053a01f43e98831102a013c26980030b5e10cc2b6935d02f2022494892b711ce2e9c5cb851b1de603bca0581428007013c0968efd053a01f43e988310f9a41747808f5b1f2a3e4c9f081c50c0e239ca0592e70005013e0968efd009e387c7c08feb1f920a4403e87cd0b5e3fdc19d801f1fe205a47a840039f323ce40018f7c809f04b40278f8b203a388c7e885af009a00f416180fa809f3bf414e803300fe1f4c4188f5b00ee01cc02c93e1015a532c01e804f10b6487c125842d0116075c7c9805d057603ea027c29d1dfa00cc03f87d310621314024804f1eda4adc7cc404f8586038479c85af01f501261088f7c803703540588017002238c400d8049040e013c155801109a63844263816b1c3a0a1c5a6404f802238cc2d6801f1c2a4b1c90b8e1d0082146c09e4049840e004470d80631c39011e00588a08037027c00d81e680631f94415929d01a1006e0088e29002238c409680110036387c708829d292638ac0968011013e388c71693e128f6181c70e940b01c2151c70a401b8022388c0088e1f013e04b42538e1d000638548a5858e80070b0c6a88003057d005e008809f1c1900262f3808c800b4be40e040018002040400680051c5e00060088000800b00040248011002e386c6bb801b000a00c42bf8e29098a0022018c0111c221324004401780020124008801b000a011c71484c5002e04b414f875d0062292470a852302b6154c4468e1d05825292018c011008e38a409684d31c221de45d740178002012400880050036011c71484c5002e292470a85231c3a18ec1448e3323aa453c018401780024dec23c82a9002238a42628d771af6134c70880170bc2013c70a8155169a0a2470e404f832a4d840848235016d011e9e9815880370004002801b014638ac714849f1c5614741038e330d621d541288e1c8037001400080a3002e388c00080a31c56127c00d804f1c2a14a41038873008e474c70e404f894a028c24a8fb1214e081c0c98e1d1c66015c35893d3153a386a00bc005002e0002020c0111c5500c63aa8ea2800b00040438011014d000600280011f3200043b18e16804b01d429a83f6800300c4000805f17da01040298005010e03047b6812d1fbe0b7c2198024806300c40208053000200147b68eaf02f6052c8d787d50f9a1f4c3e2905d102a20c495b902909263f7c02a812d0ee6013c2cf903f03a210ec7fb40318002014c02f8041000a020c5f680051eda40c409680311fed020e7578f6d1ade40c202fc04100a6000402f80051e523db40bd8095029202cc71887e300764174a638133025a0e347ef405f8082014c002806f1d5d014e926804100020014043805303123f7c8148ff705be0b04021405380820404000924d00820e0c02980051e5240a47fb812d011204340b085af0ada20443f28875040a034c8e18fc10626174481b82ad2345014e000924d07060104060812d0866017a022c53500ea0fdc7d782428083003400040258582077a011c5af003d) (ReplayFast.packedGroup 6 0x764036812d0522058c03f87d50f9a1f443e987c507b61f9c40a8f5104863c3c2d4924b021a132400580d304fa0eb48f8405380da00d400380b100b63a2c01981d9002201342558ff9007604b425e829102c601fc3ea87cd0fa61f1482e881500a63d441218f0f0b6647c2029c2bf24e2015201dc06d0a5e00d49f680b0800f01b401a80110076001c0318f990162014c0968685004e01ba029c06d00a614bc01a80630162124c03984ab07ee18d401d80111f320a1c21c87cd20ba1f543e28033009a01e47b682430b923ca415d8279001604aa029c03b006a00440318f99016240fc0369031011205c42d5812d1eda058c121805280c700d4003803b050e00440318f9b08721f543e288a100164b8403680b1011604b48c6824302563caa045c035050e00447cd84390fa21f9c0588685004e3dbc04a8f2a80c700ec35781910d5e0b0c003803f00760a1c036805b006a0044058803303821b4c03087d50fa220e425e87c50fce0bf434282ab004e228412a80471e02002c0f684c9016a035a003c03b0022001c7cc80631ef5001e01d828700da00d40268073000e12ac297808b1f8240fc05884390876124c3ea87d307ee1f1440a863523b60aec04d85c902f23db42d9814b03a1022e31e82c3011604ec7e1408b8d5e0642044c035206240fc05881710d0a3db2043c06124161abc7e1400780760a1c02d80110b7a001c25e844f056203b46444007810a00ec0368685000d014e0088053050e10cc1098f29058600fc1438035009a1b4c03088111072187a029c287100e014c03f87d3102a15b4784807da4163ca2003c0071f82006c8184007850e10e43ea87c500fa4e340034085816200d203ed1af0faa1f143e6863d00ae0f6c08c405380a63e6201dc05b1d5600d402d807d1cea3abc16180b1002239a4036803b010e021412186851c8e113c08684c915e232fc9fa9297044e0b72043c0350162179c1408285241204b2042c05b1cb200447348eb10d5e00ec16180851c8e0254a7c87ea810b016c72c8eb10d5e00d40088e690162009ca24812c80fb016c75782c3002239a4141938d210220dc03e402b893a00ac7584083893a00ae357802a80fb00ec0f28eb080f300d40088f9900aa0afca29817905764ebc818406d8002000a02dc09d0069011e0238e6902a23c02023c0471cb20524723404782a2052c779403ba16e3a2a01ac011015200047708001006a00ec0238ee4806b0004008805b1dba01b401a8ec100fa3b8c76484951d8e3b3c03c81031dae024c26081f11dc901e600080791d9101f60008ec91d8e3b3c0d5818900f33af40868124806b000401a812d0076087a023c001008d00ee000805b1dba01b401d94fd1dc63b3c76588b91d9100d6000806d00b63b740088ec71d9600040a68ecf1d920a5c21983ab02520e3403c8ebd021a00d418a80b310ca0f5203cc00127aa0acc0068ee505be10245ae90d516b501b6000805b1dba00447638ecf27a604b403692131dc63b2c31d80f71d8205341c691891dcd01b60008ecf00223b1c02d8edd27a604b42198ebd021a057c264803700da3b942048ecb0dd20b7c31e8031107201e477182ad089e31b203cc00100223b1ca7b8ece80db00040e5405b80023b840008543008e000a027c163259d011e96f8ed8808b013c8144039807201b4a19859f0ee6124c00887d3102a1f543e2800d00b6011c02281d9271a3df2022c045021a04ac0578075a49e429a02dc535203a129c02d8564808b00040068003092605749b180471dca3ca4701804480db01ec9c5828d1f91011e9b18493008e18f409d82c308123c3c6ea8044808f00049b184931d9637247858045a58a011200dc00d0036052c7b68f5127161f543e280468037003400d8f6d00ae3d4200dc001007200340be801b24ce126c24e8f8d011e02bc7728059007a01cc3b0802c80d3000402e80b11c1d0176000800d0005013e00086810005012613493e6808f4e347a34043853a1ce2013c4930cfe1dcc6b14023805e05ac908401f802238c200dc5a9235e33843e688830a0215d2004c493095606742978c291ca64594170834b092601cc255852f044247aa001c00900063b3c76e8ee5098a006c75e84d3003e3b1c2d781610156008c77181f1004e3b24096813105123b2a011cebd1d9e3b941c1812d00463b24156840905be1ba463740238b5e08aa00dc0031dba13140048ecf1b22364c772801f1d8e16bc00d8ec100463b8c0f88ec9004e04b49bd82a92ab211e40654027a93e453c9fd402388120b7c021401b80063b640018edd1dca002400f8ec70b5e13149f888950b36053c2918e0f00da3b3c00d8ee3224218dc9fd8ec9256a04b477080270936070c2b285e91b1d006e76e8ec70b5e13149f888950f8a3b3c7728bed0035007e0088e0e803704b41b28eca8013000c0df8e0e8007006c0018009013a38a2004cf911d4e3fbc814902b0d5e10ec0308fd68007006c058800900063c3c00f809d1d163e040b08ff7009e3d447e4863d04063fc495991af08d63fac3ea88c300b9007e0048f810006047c787810d02c2131c2698a9e800700247fb80031f022fb4745816500d213140118f51258e3fc424e8e210c7a3f22004c0470092007c0018075013a3abc04e8e47009e39640b08e7f00f2069c29d8eab1c8e013c72c807d271a)))) (q (q (ReplayFast.packedGroup 6 0x640368007006a0074019801b000601347878f29056a3c2c03d863d05861f5409d8f251e3a1f147849315022e015200cc1bb003a01dc00d8047000e00d4039804d016200948d7806f0faa1f140118f1d056a3c2c98a88a1106607b400c803f0059009600e801b00a1008e8d787d10fce001c00184c1001604b4086809501a6015c0258f68803b001c01a809d1d3a001c01a80b1004601b400d804d0006002c09684a722b24c5485484b31cfe1c2400e8535286605d404d80a5028500760038035094e02c47578e8b1c8e01cc026800b025a396404a87eb0f8a4e3473a803f29aa007200dc007006a002c096801b000a00d40268073007a43c4001806d013a133c2668d871d163abc0588493246e019475480251cea00ac73f4025899a133c03990f1055647e464a81b88037001c005812d0376006c140803d006a013400180b1001a01b43b98025064e09bc1fd83fd082a1142012c281004a375414c8dbe804b00340368493099a133c03990f1246e01942de8493099e01cc87882150ee650cc2b0853323520cf406e86508037001c01a804d00e600f487880030982002c096802300da133c26680b105d2124c2e8805f1f5e47e4032806b1f6a405c01c801a80470094003c001016201a4005812d0ee6124c0119119000e4f4c5f682af06be158c40188630a660ea2011c1bb001604b40348e1d0982387c0068e31092600046bd8d77004e38ac0328faf022a384401b80231c364e3441687e714ce3854a5580ad002653f2011c02300d1009e03480270046386a013ce1d1c3e003471880831c65005600084ab1c560034718806927a6018c70d400b8016387c0058001016200347188e1d002a1abc7194015801600040dd80b1001a38c41618433002a386c03483ab004e0ab404093cb1c29009e00080b1001a38c40308e0c8017005401a80290162013c013843300b600fc01a8003098201cc02683ab001a01e4021800b1c8e3abc0af80371cfe18f41618eab0bce09ac033810b11de00c41188627107207dc17f86a92a7e18b4703931501e1002e027800b004e058c8d787d3102a1f443f3804300061304a3185d1006601e4219803f006a01347ed826b00ce3c2c0858a67039a4a147a38179214d002e0138163008601e421991af0fa620543ea87c5107a0034001803500162284794901d206e043425381850aca09ac3548e072a7d002e01f803500e60134001800b03da04ac0168f25096e01f2021c05b008501f601f85e704d61b541184079800600d4226805f1f5e00d40068003099a133c2498027007e0eac032806b202e3f4480e93cd07863d8a013c03f006a11340018dd5010a003401384cf099a3ebc0358fea804f0214249805b006a3a2c0b1800309823c3c03c852f00ca010c7e4863522521f543e887d3021a04ac3e287e7102a034c057800b016609f40138f5080f300d40018feb1fe64c5402acc4d0449013e01a809d1f563e942198e7502c639d401a8fab016200340438fc08087010c74582851cfd005600a804580d200a60368025800a00d200ac015006a027401a8073009a000c0dd8045007a133c26690f10162124c027843300aa361c91b8029231600942538e9c805300d40dd80030162124c26684cf009a01cc01e90f11b0e48dc0328ea90b520eac74e84a707ee00942ab8e59173205f4014955116490196039856880ab000c02284cf099a00d40268073007a43c4058800d009e07ec0b1805500d6019480e406b8926013403990f1094e36bc8ac81dd08921804152404f806a02c40398dd51fe63fac25391590c021122022c3ab03f6000c38e8045056201e40b1807f00d600340278f0f00fa3c2a027c04f0fa21f9c08680ce80d70eac0dd8f2700d63fd203fc275006901e602283ab0376391c745806b862a044421980df18f9005600a80b10001005670f8015001a38c470e82c30c7a01ac0c4813b1c1901ae0fd83ab0376045408f8e1102e602b200ac00d1c62124c00080731af635dc70a814d1c3e0a5c2198e1d279a4e342b58e2b0f8a0c54255852f0faa38441fb816f002a3832031ce330106387202ac00d246e380c6e48dd52416361a022c3ab04c60a5c745403b806a0002013c38b00d5008e9e980ac800f06ec0564003806a000c002c00d016100060008e0e8007001c02d8e7f0006009c003805b006a0044002812d1e760a74058802303f63c2c1588b4d007607ec69287ff293a48c49d3403b89960112011c027000a04b4001803500223cec003804d1efa3c2c7d28fdb086600fc13584c9172e037c0334005800e00447be80350022015400180450076009c003804d000a1f443e987e710623d1c7858d811fb2069c2e4853b2956050c00980af0732008c88d91c480ab00d4058803b000e1a147a3403b8006001c01d8055262e1f3482e8f0b1c823f62029c52f27d9000e0008053000501560088f7c80a700d40588055017a02bc029804d00e600f4878800700b6004424980731efa372473f8f470066499c7ec84ab0a5e4a7c1fb405580a600f4013800700b60044072810b1efa39fc7a3931702961f4c40a93211fc1014e00080350006090c05840279f92001e02d803500da001c0ec8e8b1fee02c4019863d00a63fc424e80550d0a3d440a583db23f61f34787807f004e1fca02ac035000e014c7f88ff70c7a016c74580330162) (ReplayFast.packedGroup 4 0x769f0803a802f4c5401d401580e600ea002c005000f02c401d4005800e0012004cc8b125a31d2003c01b1c3a0034718800100821dfc24e8009025a001c706806900760a4470f86af0c4a22fc415836525c2525470a40098002006c0108e1f0012386c1558001001a01a44b7801b09261dcc0038e0d026a325402493a721e63874143898b1919002600680191c62385c000804100c6387a003c03b013e00160038e16800300140088000800b005c00e8717004600142558073001201649eb878d0db21b1c36b806d089202c2004cfeb000a007494480a1003e01a4a4c80b11c2a4f640048e1d025a0054708401d800a0072011c00506961b6c3c6801d985201b200dce33003200447cd4015805e0b0c15f400b801e00ec04f809d0016385a007c00f00b9004e25585de801f003c36b86c70db61b64367803b00e21124096809d002a387a007c03b092e01c402e812d055e2fb474893d30ee6004c007801b003a014ca5580228037120424193e30036222200ec05d025a0abc748800f0076027c9e98bed018e04b43b9801d1b32008e01183fb07f21c241ba833480474ed41d4841f0135007609687731111006e1fb8099028100660038035000a00740038035001604b40368019016250cc2cf801b02ba04348d7812b0fa602bc40a80748037)) (q (ReplayFast.packedGroup 3 0x400180191f31000e00c800500060eac0078001002a0a1c35782c3005a000400680030ee6124c1558021001231d4009842b2a2a5422000c001005100b67bd800d1f32000c7be863d000a0b0c1d5800f027639a2001c12d001600340148001000a006400d801500063e647be86af05860472014c0210035005600c8e688007000c7804005800a00640ec40038006004400c8f8a8007001c0058011015a001c0148002802300440024003801a01b40168003007a133c2668faf002900b602f803a802b01ac01d4013802a004c01d402b802a067a014c0152995009e473803a804b00541fb4023812e00ea00fc4a70075) (q (ReplayFast.packedGroup 2 0x3e5400f80190016000c002904d000200347cc86a9002e006c00e861b0c0e07043ea883d0f8a002401382bb05fe10ac25e87731efa0da431e91db03923232004cdb70016000c002904d000200347cc8493004650e411d802500563df432e855b058607a2001c0110029000600d8001000600647be4003801a) (ReplayFast.packedGroup 0 0x45000e004400c8f8b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R (R Z7697 u35 35) u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z896,Z4512,Z896,Z896⟩,⟨(R u27 Z1554 27),Z5251,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R (R Z6623 u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z285 72),Z3663,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1095,Z4718,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,(R Z6965 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1227 u8 8),Z5034,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5650,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2978 121),(R (R Z7194 u40 40) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z732,Z4258,Z732,Z732⟩,⟨(R u91 Z1427 91),(R Z5125 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,(R (R Z6069 u40 40) u104 104),Z2416,Z2416⟩,⟨Z3233,(R (R (R Z7426 u40 40) u88 88) u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,(R (R Z7796 u35 35) u128 128),(R u65 Z28 65)⟩,⟨Z924,Z4592,Z924,Z924⟩,⟨(R u91 Z1592 91),Z5300,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2684,(R (R (R Z6831 u4 4) u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u72 Z384 72),Z3763,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1111,(R Z4913 u78 78),Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z5493,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R Z7004 u35 35),Z2853,Z2853⟩⟩,⟨⟨(R Z614 u108 108),Z4116,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1345,(R Z5062 u78 78),Z1345,Z1345⟩,⟨(R u37 Z2284 37),Z5705,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3093,(R (R Z7266 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z761,Z4336,Z761,Z761⟩,⟨(R Z1494 u85 85),(R Z5146 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2436 44),Z6211,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3271,(R (R Z7485 u52 52) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R (R Z7839 u52 52) u128 128),(R u65 Z66 65)⟩,⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1629,Z5349,Z1629,Z1629⟩,⟨(R u101 Z2729 101),(R Z6905 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1151,Z4939,Z1151,Z1151⟩,⟨Z2117,Z5535,Z2117,Z2117⟩,⟨(R u57 Z2925 57),(R (R Z7060 u40 40) u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4162 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1378 91),(R Z5084 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z5752,Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R Z7308 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z781,Z4396,Z781,Z781⟩,⟨Z1511,(R Z5174 u78 78),Z1511,Z1511⟩,⟨(R u57 Z2490 57),(R (R Z6401 u85 85) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3321,(R (R Z7544 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3596,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1018,Z4672,Z1018,Z1018⟩,⟨(R Z1812 u100 100),Z5401,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,Z6929,Z2790,Z2790⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨(R (R Z1198 u85 85) u88 88),Z4989,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2209,Z5587,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z684,Z4200,Z684,Z684⟩,⟨(R u27 Z1395 27),(R Z5107 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u78 78),Z5851,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3180,(R Z7352 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z813,Z4456,Z813,Z813⟩,⟨Z1528,Z5201,Z1528,Z1528⟩,⟨Z2571,(R (R (R Z6570 u35 35) u40 40) u104 104),Z2571,Z2571⟩,⟨Z3390,(R (R (R (R Z7611 u40 40) u85 85) u104 104) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3462,(R (R Z7707 u40 40) u104 104),(R u1 Z10 1)⟩,⟨Z906,Z4528,Z906,Z906⟩,⟨(R u27 Z1564 27),Z5261,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,(R (R (R Z6627 u40 40) u104 104) u128 128),Z2632,Z2632⟩⟩,⟨⟨Z317,Z3706,Z317,Z317⟩,⟨Z1099,Z4726,Z1099,Z1099⟩,⟨(R u101 Z1899 101),Z5457,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2829,(R (R Z6973 u35 35) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5040,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2236 44),Z5674,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),(R (R Z7207 u40 40) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z745,Z4286,Z745,Z745⟩,⟨Z1446,(R Z5131 u78 78),Z1446,Z1446⟩,⟨Z2421,Z6090,Z2421,Z2421⟩,⟨Z3257,(R Z7440 u52 52),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R (R Z7806 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z929,Z4600,Z929,Z929⟩,⟨Z1603,Z5313,Z1603,Z1603⟩,⟨(R Z2694 u100 100),(R (R (R Z6857 u4 4) u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3786,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1138,(R Z4918 u78 78),Z1138,Z1138⟩,⟨(R u101 Z1998 101),Z5507,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2859,(R (R Z7011 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z618,(R Z4130 u78 78),Z618,Z618⟩,⟨Z1351,(R Z5068 u78 78),Z1351,Z1351⟩,⟨(R u37 Z2291 37),Z5725,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7270 u40 40) u104 104),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z766,Z4348,Z766,Z766⟩,⟨(R Z1499 u85 85),(R Z5159 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2442 44),(R (R Z6262 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3275,(R Z7498 u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4650,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1653 u88 88),Z5366,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u101 Z2740 101),Z6911,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨Z1157,Z4949,Z1157,Z1157⟩,⟨(R u44 (R u34 Z2132 34) 44),Z5556,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2932 121),(R (R Z7087 u40 40) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z672,(R Z4170 u78 78),Z672,Z672⟩,⟨(R u91 Z1382 91),(R Z5090 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,Z5798,Z2345,Z2345⟩,⟨Z3155,(R Z7326 u85 85),Z3155,Z3155⟩⟩,⟨⟨Z789,Z4412,Z789,Z789⟩,⟨Z1515,(R Z5178 u78 78),Z1515,Z1515⟩,⟨(R u121 Z2523 121),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3339,(R (R (R (R Z7570 u40 40) u85 85) u88 88) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1030,Z4684,Z1030,Z1030⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨Z2794,(R (R Z6938 u40 40) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1205,Z4996,Z1205,Z1205⟩,⟨(R Z2219 u108 108),Z5595,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z688,Z4224,Z688,Z688⟩,⟨(R u27 Z1399 27),(R Z5111 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z5866,Z2388,Z2388⟩,⟨Z3193,(R (R (R Z7373 u40 40) u52 52) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u72 Z823 72),Z4464,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1535,Z5216,Z1535,Z1535⟩,⟨Z2582,(R (R Z6606 u40 40) u104 104),Z2582,Z2582⟩,⟨Z3417,(R Z7640 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R (R (R Z7711 u40 40) u104 104) u128 128),(R u65 Z20 65)⟩,⟨Z911,Z4538,Z911,Z911⟩,⟨(R u27 Z1571 27),Z5289,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R (R Z6756 u4 4) u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R Z324 u8 8),Z3745,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1103,(R Z4904 u78 78),Z1103,Z1103⟩,⟨(R u101 Z1904 101),Z5463,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2833,(R Z6979 u88 88),Z2833,Z2833⟩⟩,⟨⟨Z592,Z4088,Z592,Z592⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5048,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5687,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7232 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z4298,Z752,Z752⟩,⟨Z1467,(R Z5135 u78 78),Z1467,Z1467⟩,⟨Z2428,(R (R Z6138 u40 40) u104 104),Z2428,Z2428⟩,⟨(R Z3262 u128 128),(R (R Z7462 u40 40) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R (R Z7810 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z933,Z4614,Z933,Z933⟩,⟨Z1617,Z5329,Z1617,Z1617⟩,⟨(R Z2698 u100 100),(R (R (R Z6861 u4 4) u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4924,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2086 u33 33),Z5514,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2874,(R (R (R Z7015 u40 40) u104 104) u128 128),Z2874,Z2874⟩⟩,⟨⟨Z634,(R Z4138 u78 78),Z634,Z634⟩,⟨Z1355,(R Z5073 u78 78),Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z5736,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z7281,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4360,Z772,Z772⟩,⟨Z1503,(R Z5165 u78 78),Z1503,Z1503⟩,⟨Z2451,(R (R Z6317 u40 40) u104 104),Z2451,Z2451⟩,⟨Z3279,(R (R Z7514 u40 40) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z4660,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5383,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2771,(R Z6919 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z481,Z3841,Z481,Z481⟩,⟨Z1163,Z4967,Z1163,Z1163⟩,⟨(R (R Z2164 u98 98) u108 108),Z5570,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R Z7112 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z676,(R Z4178 u78 78),Z676,Z676⟩,⟨(R u91 Z1387 91),(R Z5096 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z5820,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3167,(R (R (R Z7335 u40 40) u88 88) u104 104),Z3167,Z3167⟩⟩,⟨⟨(R Z801 u8 8),Z4424,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,(R Z5185 u78 78),Z1519,Z1519⟩,⟨Z2541,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2541,Z2541⟩,⟨Z3375,(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3619,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1037 u88 88),Z4692,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),Z5424,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,(R Z6947 u88 88),Z2798,Z2798⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,Z5003,Z1212,Z1212⟩,⟨(R u44 Z2224 44),Z5606,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R Z7179 u35 35),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z692,Z4232,Z692,Z692⟩,⟨(R u27 Z1403 27),(R Z5116 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z5872,Z2401,Z2401⟩,⟨Z3203,Z7383,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z842 1),Z4484,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1544,Z5228,Z1544,Z1544⟩,⟨(R Z2591 u98 98),(R (R (R Z6613 u40 40) u52 52) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3433,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3477,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R u65 Z24 65)⟩,⟨Z918,Z4546,Z918,Z918⟩,⟨(R u91 Z1585 91),Z5294,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2675,(R (R Z6797 u4 4) u35 35),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z335 72),Z3750,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1107,(R Z4908 u78 78),Z1107,Z1107⟩,⟨(R (R Z1957 u98 98) u104 104),Z5487,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2840,(R Z6988 u52 52),Z2840,Z2840⟩⟩,⟨⟨Z603,Z4100,Z603,Z603⟩,⟨Z1330,(R Z5058 u78 78),Z1330,Z1330⟩,⟨(R u44 Z2246 44),Z5692,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7242,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4314,Z757,Z757⟩,⟨Z1476,(R Z5141 u78 78),Z1476,Z1476⟩,⟨Z2432,(R Z6185 u88 88),Z2432,Z2432⟩,⟨Z3267,(R (R Z7466 u40 40) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3546,(R (R (R (R Z7814 u40 40) u52 52) u104 104) u128 128),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z938 27),Z4624,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1624,Z5338,Z1624,Z1624⟩,⟨(R u37 Z2708 37),(R Z6900 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1147 u88 88),Z4931,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2102 121),Z5526,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z7030 u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z643,(R Z4148 u78 78),Z643,Z643⟩,⟨(R u27 Z1367 27),(R Z5079 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2316 101),Z5748,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),(R (R Z7299 u40 40) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z776,Z4378,Z776,Z776⟩,⟨Z1507,(R Z5170 u78 78),Z1507,Z1507⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6369 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3283,(R (R Z7540 u40 40) u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z4666,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5394,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2779 u38 38),(R (R Z6924 u40 40) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨Z1194,Z4983,Z1194,Z1194⟩,⟨(R Z2168 u98 98),Z5578,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2940 121),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,(R Z4186 u78 78),Z680,Z680⟩,⟨(R u91 Z1391 91),(R Z5102 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z5847,Z2367,Z2367⟩,⟨Z3174,(R Z7344 u35 35),Z3174,Z3174⟩⟩,⟨⟨Z809,Z4442,Z809,Z809⟩,⟨Z1524,(R Z5190 u78 78),Z1524,Z1524⟩,⟨(R u34 Z2560 34),(R (R Z6502 u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3382,(R (R (R Z7607 u40 40) u85 85) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3637,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1065,Z4710,Z1065,Z1065⟩,⟨(R u101 Z1891 101),Z5430,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z6956,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z544 91),(R Z4050 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),Z5026,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5636,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2974 121),(R Z7187 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u91 Z1423 91),(R Z5121 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,(R (R (R Z5999 u4 4) u40 40) u104 104),Z2409,Z2409⟩,⟨(R Z3208 u128 128),(R (R Z7394 u52 52) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z878 u85 85),Z4500,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1550 u78 78),Z5241,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2616 u52 52),(R (R Z6618 u40 40) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3446,(R (R (R (R Z7666 u40 40) u88 88) u104 104) u128 128),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R Z7699 u35 35),(R u1 Z5 1)⟩,⟨Z898,Z4520,Z898,Z898⟩,⟨(R u27 Z1558 27),Z5252,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,(R (R Z6624 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z289 72),Z3666,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1096,Z4720,Z1096,Z1096⟩,⟨(R u101 Z1896 101),Z5443,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,(R Z6968 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z4064,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5036,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),Z5656,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),Z7196,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z733,Z4270,Z733,Z733⟩,⟨(R u91 Z1428 91),(R Z5126 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2417,(R (R Z6070 u40 40) u104 104),Z2417,Z2417⟩,⟨Z3234,(R Z7435 u35 35),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R (R Z7803 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z925,Z4594,Z925,Z925⟩,⟨(R u91 Z1596 91),Z5304,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2686,(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u72 Z390 72),Z3776,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1112,(R Z4914 u78 78),Z1112,Z1112⟩,⟨(R u101 Z1995 101),Z5504,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z7006 u35 35),Z2855,Z2855⟩⟩,⟨⟨(R Z615 u108 108),Z4120,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1347,(R Z5065 u78 78),Z1347,Z1347⟩,⟨(R u37 Z2285 37),Z5718,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7267 u40 40) u104 104),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z763,Z4342,Z763,Z763⟩,⟨(R Z1495 u85 85),(R Z5147 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,(R Z6245 u88 88),Z2438,Z2438⟩,⟨Z3272,(R (R Z7489 u85 85) u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,Z5356,Z1631,Z1631⟩,⟨(R u101 Z2732 101),Z6906,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,⟨Z1152,Z4940,Z1152,Z1152⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5538,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2929 57),Z7062,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4164 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1379 91),(R Z5085 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z5789,Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R Z7312 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4398,Z783,Z783⟩,⟨Z1512,(R Z5175 u78 78),Z1512,Z1512⟩,⟨(R u57 Z2493 57),(R (R (R Z6417 u40 40) u85 85) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3323,(R (R (R Z7545 u40 40) u104 104) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3598,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1019,Z4678,Z1019,Z1019⟩,⟨(R Z1813 u100 100),Z5402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2791,(R Z6931 u128 128),Z2791,Z2791⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1199 u88 88),Z4993,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z5589,Z2211,Z2211⟩,⟨(R u121 Z2945 121),(R (R Z7149 u40 40) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z685,Z4212,Z685,Z685⟩,⟨(R u27 Z1396 27),(R Z5108 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u78 78),Z5852,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3181,(R (R (R Z7362 u35 35) u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u72 Z820 72),Z4458,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1530,Z5205,Z1530,Z1530⟩,⟨Z2574,(R (R (R Z6571 u35 35) u40 40) u104 104),Z2574,Z2574⟩,⟨Z3412,(R (R (R Z7629 u52 52) u85 85) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R (R (R Z7708 u40 40) u52 52) u104 104),(R u1 Z15 1)⟩,⟨Z908,Z4530,Z908,Z908⟩,⟨(R u27 Z1565 27),Z5264,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R (R Z6722 u4 4) u35 35),Z2639,Z2639⟩⟩,⟨⟨(R Z321 u8 8),Z3727,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨(R u101 Z1901 101),Z5460,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2830,Z2830⟩⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5042,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5675,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2998,(R (R (R Z7219 u40 40) u85 85) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z747,Z4288,Z747,Z747⟩,⟨Z1447,(R Z5132 u78 78),Z1447,Z1447⟩,⟨Z2424,(R Z6117 u85 85),Z2424,Z2424⟩,⟨(R Z3258 u128 128),(R (R (R Z7453 u35 35) u40 40) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R (R (R Z7807 u40 40) u104 104) u128 128),(R u65 Z33 65)⟩,⟨Z930,Z4604,Z930,Z930⟩,⟨Z1606,Z5320,Z1606,Z1606⟩,⟨Z2695,(R (R (R Z6858 u4 4) u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3787,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1139,(R Z4919 u78 78),Z1139,Z1139⟩,⟨(R u101 Z1999 101),Z5508,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2861,(R (R (R Z7012 u40 40) u52 52) u104 104),Z2861,Z2861⟩⟩,⟨⟨Z621,(R Z4132 u78 78),Z621,Z621⟩,⟨Z1352,(R Z5070 u78 78),Z1352,Z1352⟩,⟨(R u37 Z2294 37),Z5729,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3105,(R (R (R Z7271 u40 40) u104 104) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z768,Z4354,Z768,Z768⟩,⟨Z1500,(R Z5161 u78 78),Z1500,Z1500⟩,⟨Z2445,(R (R Z6263 u40 40) u104 104),Z2445,Z2445⟩,⟨Z3276,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5370,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2748 u85 85),(R Z6913 u52 52),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z475,Z3835,Z475,Z475⟩,⟨Z1158,Z4952,Z1158,Z1158⟩,⟨(R u34 Z2135 34),Z5567,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2933 121),(R (R (R Z7099 u40 40) u85 85) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,(R Z4172 u78 78),Z673,Z673⟩,⟨(R u91 Z1383 91),(R Z5091 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,Z5799,Z2348,Z2348⟩,⟨Z3158,(R Z7330 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z796,Z4414,Z796,Z796⟩,⟨Z1516,(R Z5180 u78 78),Z1516,Z1516⟩,⟨(R u121 Z2525 121),(R Z6438 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3341,(R (R Z7572 u85 85) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3613,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1031,Z4686,Z1031,Z1031⟩,⟨(R u37 Z1879 37),Z5417,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2795,Z6940,Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1206,Z4997,Z1206,Z1206⟩,⟨(R Z2220 u108 108),Z5596,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7175 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z689,Z4226,Z689,Z689⟩,⟨(R u27 Z1400 27),(R Z5112 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,Z5869,Z2389,Z2389⟩,⟨Z3194,(R (R Z7374 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z826 u78 78),Z4468,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1537,Z5218,Z1537,Z1537⟩,⟨Z2585,(R (R Z6609 u40 40) u104 104),Z2585,Z2585⟩,⟨Z3418,(R (R (R (R Z7652 u35 35) u40 40) u88 88) u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R Z7719 u52 52),(R u65 Z21 65)⟩,⟨Z913,Z4540,Z913,Z913⟩,⟨(R u27 Z1572 27),Z5290,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z6770 u4 4) u35 35),Z2645,Z2645⟩⟩,⟨⟨Z326,Z3746,Z326,Z326⟩,⟨Z1104,(R Z4905 u78 78),Z1104,Z1104⟩,⟨(R u101 Z1939 101),Z5474,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,(R Z6983 u35 35),Z2834,Z2834⟩⟩,⟨⟨Z593,Z4094,Z593,Z593⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5688,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7233 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4300,Z753,Z753⟩,⟨Z1469,(R Z5136 u78 78),Z1469,Z1469⟩,⟨Z2429,(R (R Z6140 u40 40) u104 104),Z2429,Z2429⟩,⟨Z3263,(R (R Z7463 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3525,(R (R (R Z7811 u40 40) u104 104) u128 128),(R u34 (R u1 Z42 1) 34)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨Z1620,Z5331,Z1620,Z1620⟩,⟨(R Z2699 u100 100),(R (R (R (R Z6862 u4 4) u40 40) u104 104) u128 128),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4925,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5516,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2886,Z7022,Z2886,Z2886⟩⟩,⟨⟨Z639,(R Z4140 u78 78),Z639,Z639⟩,⟨Z1356,(R Z5074 u78 78),Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z5737,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3123 57),(R Z7282 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z773,Z4362,Z773,Z773⟩,⟨Z1504,(R Z5166 u78 78),Z1504,Z1504⟩,⟨(R u44 Z2454 44),(R (R Z6318 u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3280,Z7519,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,Z4662,Z985,Z985⟩,⟨(R (R Z1658 u88 88) u128 128),Z5387,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2776 u38 38),(R Z6920 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z482,Z3854,Z482,Z482⟩,⟨Z1164,Z4975,Z1164,Z1164⟩,⟨(R (R Z2165 u98 98) u108 108),Z5571,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7114 u52 52) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z677,(R Z4180 u78 78),Z677,Z677⟩,⟨(R u91 Z1388 91),(R Z5098 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z5840,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3170,(R Z7337 u88 88),Z3170,Z3170⟩⟩,⟨⟨(R Z802 u8 8),Z4426,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1520,(R Z5187 u78 78),Z1520,Z1520⟩,⟨(R u34 Z2547 34),(R (R (R Z6463 u40 40) u88 88) u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3376,(R (R Z7602 u35 35) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3620,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1040 u88 88),Z4700,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5425,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2799,Z6948,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z522 27),Z3882,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1214,Z5005,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5618,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2955 57),(R (R Z7180 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z694,Z4240,Z694,Z694⟩,⟨(R u27 Z1404 27),(R Z5118 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R Z5957 u4 4),Z2403,Z2403⟩,⟨Z3204,(R Z7384 u52 52),Z3204,Z3204⟩⟩,⟨⟨Z852,Z4486,Z852,Z852⟩,⟨(R Z1547 u78 78),Z5235,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2592 u98 98),(R (R (R Z6614 u40 40) u52 52) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3437,(R (R (R (R Z7663 u40 40) u52 52) u88 88) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R (R (R Z7773 u35 35) u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z920,Z4548,Z920,Z920⟩,⟨(R u91 Z1586 91),Z5295,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2678,(R (R (R Z6798 u4 4) u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z352,Z3752,Z352,Z352⟩,⟨Z1108,(R Z4909 u78 78),Z1108,Z1108⟩,⟨Z1958,Z5490,Z1958,Z1958⟩,⟨Z2841,Z6989,Z2841,Z2841⟩⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,⟨Z1331,(R Z5059 u78 78),Z1331,Z1331⟩,⟨Z2276,Z5695,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7244 u52 52),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4318,Z758,Z758⟩,⟨Z1477,(R Z5142 u78 78),Z1477,Z1477⟩,⟨Z2433,(R (R Z6201 u40 40) u104 104),Z2433,Z2433⟩,⟨Z3268,(R (R (R Z7467 u40 40) u104 104) u128 128),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R (R Z7815 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z4626,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,Z5339,Z1626,Z1626⟩,⟨(R u37 Z2710 37),Z6901,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5527,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z7037,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z644,(R Z4154 u78 78),Z644,Z644⟩,⟨(R u27 Z1368 27),(R Z5081 u78 78),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2317 101),Z5749,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z7301,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z777,Z4380,Z777,Z777⟩,⟨Z1508,(R Z5171 u78 78),Z1508,Z1508⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6370 u40 40) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3284,(R (R Z7541 u40 40) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u52 52),Z4668,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5398,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2781,Z6926,Z2781,Z2781⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨(R (R Z1195 u85 85) u88 88),Z4984,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5579,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z7144 u35 35) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,(R Z4188 u78 78),Z681,Z681⟩,⟨(R u91 Z1392 91),(R Z5103 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z5848,Z2376,Z2376⟩,⟨Z3175,(R (R Z7345 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z810,Z4444,Z810,Z810⟩,⟨Z1525,(R Z5191 u78 78),Z1525,Z1525⟩,⟨(R u34 Z2561 34),(R (R Z6503 u40 40) u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3384,(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3639,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1066,Z4712,Z1066,Z1066⟩,⟨(R u101 Z1892 101),Z5431,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,(R (R Z6959 u85 85) u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z546 91),(R Z4052 u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1223,Z5027,Z1223,Z1223⟩,⟨(R u44 Z2229 44),Z5644,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z7188,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z726,Z4250,Z726,Z726⟩,⟨(R u91 Z1424 91),(R Z5122 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,(R (R (R Z6000 u4 4) u40 40) u104 104),Z2411,Z2411⟩,⟨(R Z3210 u128 128),(R (R Z7403 u40 40) u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨(R Z1551 u78 78),Z5244,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z6620 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3447,(R Z7673 u88 88),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7702 u35 35),(R u1 Z6 1)⟩,⟨Z901,Z4524,Z901,Z901⟩,⟨(R u27 Z1559 27),Z5253,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R (R (R Z6625 u40 40) u104 104) u128 128),Z2627,Z2627⟩⟩,⟨⟨(R Z298 u78 78),Z3668,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1097,Z4722,Z1097,Z1097⟩,⟨(R u101 Z1897 101),Z5448,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R (R Z6970 u85 85) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z4068,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5038,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5659,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2980 121),(R Z7201 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨(R u91 Z1429 91),(R Z5127 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R (R Z6071 u40 40) u104 104),Z2418,Z2418⟩,⟨Z3251,(R (R Z7436 u40 40) u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R (R (R Z7804 u40 40) u52 52) u104 104),(R u65 Z30 65)⟩,⟨Z926,Z4596,Z926,Z926⟩,⟨(R u91 Z1597 91),Z5305,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,(R (R Z6850 u4 4) u35 35),Z2688,Z2688⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3780,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1114,(R Z4915 u78 78),Z1114,Z1114⟩,⟨(R u101 Z1996 101),Z5505,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R (R Z7008 u35 35) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z616 u108 108),(R Z4122 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1348,(R Z5066 u78 78),Z1348,Z1348⟩,⟨(R u37 Z2287 37),Z5722,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3100 u128 128),(R (R (R Z7268 u40 40) u52 52) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z764,Z4344,Z764,Z764⟩,⟨Z1496,(R Z5157 u78 78),Z1496,Z1496⟩,⟨Z2439,Z6251,Z2439,Z2439⟩,⟨Z3273,(R (R (R Z7493 u40 40) u85 85) u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),Z4646,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,Z5358,Z1635,Z1635⟩,⟨(R u101 Z2734 101),(R Z6908 u35 35),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨Z1154,Z4945,Z1154,Z1154⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5552,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2930 121),Z7066,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4166 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1380 91),(R Z5086 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z5793,Z2341,Z2341⟩,⟨(R u121 Z3149 121),(R (R Z7320 u85 85) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,Z4400,Z784,Z784⟩,⟨Z1513,(R Z5176 u78 78),Z1513,Z1513⟩,⟨(R u57 Z2499 57),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3326,(R (R Z7567 u85 85) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3601,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1025,Z4680,Z1025,Z1025⟩,⟨(R Z1814 u100 100),Z5409,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,Z6935,Z2792,Z2792⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1202,Z4994,Z1202,Z1202⟩,⟨Z2214,Z5591,Z2214,Z2214⟩,⟨Z2946,(R (R Z7150 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z686,Z4220,Z686,Z686⟩,⟨(R u27 Z1397 27),(R Z5109 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u78 78),Z5854,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3183,(R (R Z7371 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u72 Z821 72),Z4460,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1531,Z5214,Z1531,Z1531⟩,⟨Z2578,(R (R (R Z6572 u35 35) u40 40) u104 104),Z2578,Z2578⟩,⟨Z3413,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3465,(R (R Z7709 u40 40) u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z909,Z4532,Z909,Z909⟩,⟨(R u27 Z1566 27),Z5278,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R (R (R Z6723 u4 4) u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R Z322 u8 8),Z3742,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1101,Z4730,Z1101,Z1101⟩,⟨(R u101 Z1902 101),Z5461,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2831,(R Z6976 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u44 Z578 44),Z4076,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5044,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5680,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7221 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,Z4290,Z749,Z749⟩,⟨Z1455,(R Z5133 u78 78),Z1455,Z1455⟩,⟨Z2425,(R Z6133 u35 35),Z2425,Z2425⟩,⟨(R Z3259 u128 128),(R Z7455 u35 35),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R (R (R Z7808 u40 40) u52 52) u104 104),(R u65 Z34 65)⟩,⟨Z931,Z4608,Z931,Z931⟩,⟨Z1614,Z5327,Z1614,Z1614⟩,⟨(R Z2696 u100 100),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3789,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1140,Z4921,Z1140,Z1140⟩,⟨(R u101 Z2000 101),Z5509,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2863,(R (R Z7013 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨Z628,(R Z4134 u78 78),Z628,Z628⟩,⟨Z1353,(R Z5071 u78 78),Z1353,Z1353⟩,⟨(R u37 Z2296 37),Z5734,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3106 57),(R Z7279 u52 52),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4356,Z770,Z770⟩,⟨Z1501,(R Z5162 u78 78),Z1501,Z1501⟩,⟨(R u44 Z2447 44),(R (R Z6264 u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3277,(R Z7506 u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),Z4656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1655 u128 128),Z5372,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2753,(R Z6916 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,⟨Z1160,Z4953,Z1160,Z1160⟩,⟨Z2150,Z5568,Z2150,Z2150⟩,⟨(R u121 Z2934 121),(R (R Z7109 u35 35) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,(R Z4174 u78 78),Z674,Z674⟩,⟨(R u91 Z1384 91),(R Z5093 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z5800,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3160,(R (R Z7331 u85 85) u128 128),Z3160,Z3160⟩⟩,⟨⟨(R Z798 u8 8),Z4416,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1517,(R Z5181 u78 78),Z1517,Z1517⟩,⟨(R u121 Z2529 121),(R Z6449 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3372,(R (R Z7575 u85 85) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3615,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1035,Z4688,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z5420,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,(R Z6942 u52 52),Z2796,Z2796⟩⟩,⟨⟨(R Z511 u78 78),Z3879,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1208,Z4999,Z1208,Z1208⟩,⟨(R Z2221 u108 108),Z5601,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7176 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z690,Z4228,Z690,Z690⟩,⟨(R u27 Z1401 27),(R Z5113 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z5870,Z2392,Z2392⟩,⟨Z3201,(R (R Z7375 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z830,Z4470,Z830,Z830⟩,⟨Z1539,Z5221,Z1539,Z1539⟩,⟨(R Z2588 u98 98),(R (R Z6610 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3420,(R (R Z7658 u35 35) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R (R (R Z7770 u35 35) u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z914,Z4542,Z914,Z914⟩,⟨(R u91 Z1580 91),Z5292,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R (R (R Z6771 u4 4) u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z331 72),Z3747,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1105,(R Z4906 u78 78),Z1105,Z1105⟩,⟨(R u101 Z1940 101),Z5479,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2837,(R (R Z6984 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨Z596,Z4096,Z596,Z596⟩,⟨Z1324,Z5053,Z1324,Z1324⟩,⟨(R u44 Z2242 44),Z5690,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7239 u35 35),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,Z4304,Z754,Z754⟩,⟨Z1470,(R Z5137 u78 78),Z1470,Z1470⟩,⟨Z2430,(R Z6153 u52 52),Z2430,Z2430⟩,⟨Z3265,(R (R (R Z7464 u40 40) u52 52) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R (R Z7812 u40 40) u52 52) u104 104),(R u1 Z43 1)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨Z1621,Z5333,Z1621,Z1621⟩,⟨Z2700,(R (R (R Z6880 u4 4) u52 52) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4928,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5523,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7023 u52 52),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z640,(R Z4142 u78 78),Z640,Z640⟩,⟨Z1357,(R Z5075 u78 78),Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z5741,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3124 57),Z7296,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z774,Z4368,Z774,Z774⟩,⟨Z1505,(R Z5167 u78 78),Z1505,Z1505⟩,⟨Z2465,(R (R Z6319 u40 40) u104 104),Z2465,Z2465⟩,⟨Z3281,(R (R (R Z7531 u35 35) u40 40) u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z4664,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5388,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2777 u38 38),Z6921,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨Z1173,Z4977,Z1173,Z1173⟩,⟨(R Z2166 u108 108),Z5572,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7120 u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z678,(R Z4182 u78 78),Z678,Z678⟩,⟨(R u91 Z1389 91),(R Z5099 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),Z5841,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3172,(R (R Z7339 u52 52) u88 88),Z3172,Z3172⟩⟩,⟨⟨(R Z803 u8 8),Z4428,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,(R Z5188 u78 78),Z1521,Z1521⟩,⟨(R u34 Z2551 34),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3378,(R (R (R Z7604 u35 35) u85 85) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3633,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1044,Z4702,Z1044,Z1044⟩,⟨(R u101 Z1889 101),Z5427,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,(R (R Z6951 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1216,Z5021,Z1216,Z1216⟩,⟨(R u44 Z2226 44),Z5633,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2956 57),Z7182,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z695,Z4242,Z695,Z695⟩,⟨(R u91 Z1421 91),(R Z5119 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R (R (R Z5997 u4 4) u40 40) u104 104),Z2404,Z2404⟩,⟨(R Z3206 u128 128),(R Z7387 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z859 65),Z4488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z5239,Z1548,Z1548⟩,⟨(R Z2593 u98 98),(R (R (R Z6615 u40 40) u52 52) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3441,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R (R (R Z7774 u35 35) u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z921,Z4550,Z921,Z921⟩,⟨(R u91 Z1590 91),Z5296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z380 72),Z3754,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1109,(R Z4910 u78 78),Z1109,Z1109⟩,⟨(R u37 Z1972 37),Z5491,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2845,(R (R (R Z7001 u35 35) u40 40) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z608,Z4112,Z608,Z608⟩,⟨Z1332,(R Z5060 u78 78),Z1332,Z1332⟩,⟨(R u37 Z2278 37),Z5699,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,(R (R (R Z7257 u35 35) u40 40) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z759,Z4322,Z759,Z759⟩,⟨Z1483,(R Z5144 u78 78),Z1483,Z1483⟩,⟨Z2434,(R (R Z6202 u40 40) u104 104),Z2434,Z2434⟩,⟨Z3269,Z7474,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R (R (R Z7816 u40 40) u104 104) u128 128),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1627,Z5340,Z1627,Z1627⟩,⟨(R u37 Z2716 37),Z6902,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3818,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1149,Z4934,Z1149,Z1149⟩,⟨(R u121 Z2109 121),Z5529,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2918 57),(R (R Z7045 u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z663,(R Z4156 u78 78),Z663,Z663⟩,⟨(R u27 Z1374 27),(R Z5082 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2320 101),Z5750,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z7303 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z778,Z4388,Z778,Z778⟩,⟨Z1509,(R Z5172 u78 78),Z1509,Z1509⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R Z6371 u40 40) u104 104),(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,⟨Z3288,(R (R (R Z7542 u40 40) u52 52) u104 104),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4669,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5399,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2783,Z6927,Z2783,Z2783⟩⟩,⟨⟨Z495,Z3862,Z495,Z495⟩,⟨(R (R Z1196 u85 85) u88 88),Z4985,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2170,Z5581,Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R Z7146 u40 40) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z682,Z4194,Z682,Z682⟩,⟨(R u91 Z1393 91),(R Z5104 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u78 78),Z5849,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3178,Z7347,Z3178,Z3178⟩⟩,⟨⟨(R u72 Z811 72),Z4446,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1526,(R Z5192 u78 78),Z1526,Z1526⟩,⟨(R Z2563 u52 52),(R (R Z6504 u40 40) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3386,(R (R (R Z7609 u40 40) u85 85) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3641,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1067,Z4714,Z1067,Z1067⟩,⟨(R u101 Z1893 101),Z5432,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2804,(R (R Z6962 u35 35) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z548 91),Z4054,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1224 u8 8),Z5029,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2230 44),Z5648,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),Z7191,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z728,Z4252,Z728,Z728⟩,⟨(R u91 Z1425 91),(R Z5123 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,(R Z6050 u85 85),Z2414,Z2414⟩,⟨Z3211,(R (R (R Z7415 u40 40) u85 85) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨(R Z1552 u78 78),Z5245,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z6621 u40 40) u104 104),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,⟨Z3449,(R (R Z7674 u52 52) u88 88),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R Z7706 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z904,Z4526,Z904,Z904⟩,⟨(R u27 Z1560 27),Z5255,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R (R (R Z6626 u40 40) u104 104) u128 128),Z2630,Z2630⟩⟩,⟨⟨Z300,Z3670,Z300,Z300⟩,⟨Z1098,Z4724,Z1098,Z1098⟩,⟨(R u101 Z1898 101),Z5452,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2828,(R Z6971 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u91 Z558 91),Z4070,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5039,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2235 44),Z5661,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),(R Z7203 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z742,Z4280,Z742,Z742⟩,⟨(R u91 Z1430 91),(R Z5129 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,(R (R Z6072 u40 40) u104 104),Z2420,Z2420⟩,⟨Z3252,Z7438,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,(R (R Z7805 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z927,Z4598,Z927,Z927⟩,⟨(R u91 Z1598 91),Z5310,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2691,(R (R (R Z6852 u4 4) u35 35) u52 52),Z2691,Z2691⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3784,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1115,(R Z4916 u78 78),Z1115,Z1115⟩,⟨(R u101 Z1997 101),Z5506,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2858,(R (R Z7010 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z617 u108 108),(R Z4126 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1350,(R Z5067 u78 78),Z1350,Z1350⟩,⟨(R u37 Z2290 37),Z5723,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7269 u40 40) u104 104),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z765,Z4346,Z765,Z765⟩,⟨(R Z1498 u85 85),(R Z5158 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2441 44),(R (R Z6261 u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3274,(R Z7495 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z5360,Z1644,Z1644⟩,⟨(R u101 Z2738 101),(R (R Z6909 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,⟨Z1156,Z4947,Z1156,Z1156⟩,⟨(R u44 Z2130 44),Z5555,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2931 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,(R Z4168 u78 78),Z670,Z670⟩,⟨(R u91 Z1381 91),(R Z5089 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z5796,Z2342,Z2342⟩,⟨(R u121 Z3150 121),(R (R (R Z7324 u40 40) u85 85) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z787,Z4406,Z787,Z787⟩,⟨Z1514,(R Z5177 u78 78),Z1514,Z1514⟩,⟨(R u121 Z2516 121),(R (R (R Z6419 u40 40) u85 85) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3337,(R (R (R Z7569 u35 35) u85 85) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3602,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1029,Z4682,Z1029,Z1029⟩,⟨(R Z1815 u100 100),Z5414,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2793,(R Z6937 u35 35),Z2793,Z2793⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1203,Z4995,Z1203,Z1203⟩,⟨(R Z2217 u108 108),Z5594,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7151 u40 40) u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,Z4222,Z687,Z687⟩,⟨(R u27 Z1398 27),(R Z5110 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z5860,Z2382,Z2382⟩,⟨Z3192,(R (R Z7372 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z822,Z4462,Z822,Z822⟩,⟨Z1533,Z5215,Z1533,Z1533⟩,⟨Z2580,(R (R Z6605 u40 40) u104 104),Z2580,Z2580⟩,⟨Z3415,(R Z7637 u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R (R Z7710 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z910,Z4536,Z910,Z910⟩,⟨(R u27 Z1570 27),Z5285,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R (R (R Z6740 u4 4) u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R Z323 u8 8),Z3743,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1102,Z4732,Z1102,Z1102⟩,⟨(R u101 Z1903 101),Z5462,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2832,(R (R Z6978 u52 52) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R Z586 u4 4),Z4080,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5045,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2239 44),Z5684,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4292,Z751,Z751⟩,⟨Z1461,(R Z5134 u78 78),Z1461,Z1461⟩,⟨Z2427,(R (R Z6137 u40 40) u104 104),Z2427,Z2427⟩,⟨(R Z3260 u128 128),(R Z7458 u35 35),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R (R Z7809 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z932,Z4612,Z932,Z932⟩,⟨Z1615,Z5328,Z1615,Z1615⟩,⟨(R Z2697 u100 100),(R (R (R Z6860 u4 4) u40 40) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z406,Z3792,Z406,Z406⟩,⟨Z1141,Z4923,Z1141,Z1141⟩,⟨(R Z2009 u104 104),Z5512,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2868,(R (R Z7014 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z630,(R Z4136 u78 78),Z630,Z630⟩,⟨Z1354,(R Z5072 u78 78),Z1354,Z1354⟩,⟨(R u101 Z2304 101),Z5735,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),Z7280,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z771,Z4358,Z771,Z771⟩,⟨Z1502,(R Z5163 u78 78),Z1502,Z1502⟩,⟨(R u44 Z2448 44),(R Z6289 u128 128),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3278,(R Z7509 u88 88),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z4658,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5382,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2758,Z6917,Z2758,Z2758⟩⟩,⟨⟨Z480,Z3839,Z480,Z480⟩,⟨Z1161,Z4959,Z1161,Z1161⟩,⟨Z2162,Z5569,Z2162,Z2162⟩,⟨(R u121 Z2935 121),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,(R Z4176 u78 78),Z675,Z675⟩,⟨(R u91 Z1385 91),(R Z5095 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z5805,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3166,(R Z7332 u88 88),Z3166,Z3166⟩⟩,⟨⟨(R Z799 u8 8),Z4422,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,(R Z5184 u78 78),Z1518,Z1518⟩,⟨Z2537,(R (R (R Z6461 u40 40) u88 88) u104 104),Z2537,Z2537⟩,⟨Z3373,(R (R (R Z7580 u40 40) u85 85) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3616,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1036 u88 88),Z4690,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1881 37),Z5422,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2797,(R Z6946 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1210,Z5000,Z1210,Z1210⟩,⟨Z2222,Z5604,Z2222,Z2222⟩,⟨(R u57 Z2952 57),Z7177,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z691,Z4230,Z691,Z691⟩,⟨(R u27 Z1402 27),(R Z5115 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2398,Z5871,Z2398,Z2398⟩,⟨Z3202,(R (R (R Z7376 u40 40) u104 104) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z836 1),Z4472,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1541,Z5227,Z1541,Z1541⟩,⟨(R Z2590 u98 98),(R (R Z6611 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3432,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R (R (R Z7771 u35 35) u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z916,Z4544,Z916,Z916⟩,⟨(R u91 Z1584 91),Z5293,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2674,(R (R (R Z6785 u4 4) u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z334 72),Z3749,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1106,(R Z4907 u78 78),Z1106,Z1106⟩,⟨(R u101 Z1941 101),Z5481,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2839,Z6986,Z2839,Z2839⟩⟩,⟨⟨Z602,Z4098,Z602,Z602⟩,⟨Z1329,Z5054,Z1329,Z1329⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5691,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7240 u40 40) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,Z4308,Z755,Z755⟩,⟨Z1473,(R Z5139 u78 78),Z1473,Z1473⟩,⟨Z2431,Z6171,Z2431,Z2431⟩,⟨Z3266,(R (R Z7465 u40 40) u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3545,(R (R (R Z7813 u40 40) u52 52) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z936,Z4622,Z936,Z936⟩,⟨Z1622,Z5337,Z1622,Z1622⟩,⟨(R u37 Z2703 37),(R (R Z6893 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3814,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4930,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5525,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z7026 u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z642,(R Z4146 u78 78),Z642,Z642⟩,⟨Z1358,(R Z5077 u78 78),Z1358,Z1358⟩,⟨(R u101 Z2313 101),Z5747,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R Z7298 u35 35),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z775,Z4374,Z775,Z775⟩,⟨Z1506,(R Z5169 u78 78),Z1506,Z1506⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R Z6320 u40 40) u104 104),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,⟨Z3282,(R Z7537 u35 35),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z4665,Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5390,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2778 u38 38),(R Z6923 u35 35),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨(R (R Z2167 u98 98) u108 108),Z5573,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R Z7127 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z679,(R Z4184 u78 78),Z679,Z679⟩,⟨(R u91 Z1390 91),(R Z5100 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,Z5844,Z2356,Z2356⟩,⟨Z3173,(R Z7341 u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z808 72),Z4436,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1522,(R Z5189 u78 78),Z1522,Z1522⟩,⟨(R u34 Z2558 34),(R (R Z6501 u40 40) u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3380,(R (R (R Z7606 u40 40) u85 85) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z247,Z247⟩,⟨Z1063,Z4704,Z1063,Z1063⟩,⟨(R u101 Z1890 101),Z5428,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z6953,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z541 91),Z3892,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1219,Z5022,Z1219,Z1219⟩,⟨(R u44 Z2227 44),Z5635,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2973 121),Z7185,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z697,Z4244,Z697,Z697⟩,⟨(R u91 Z1422 91),(R Z5120 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R (R (R Z5998 u4 4) u40 40) u104 104),Z2406,Z2406⟩,⟨(R Z3207 u128 128),(R Z7388 u52 52),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4490,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1549 u78 78),Z5240,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2594,(R (R (R Z6616 u40 40) u52 52) u104 104),Z2594,Z2594⟩,⟨Z3443,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R (R (R (R Z7775 u35 35) u40 40) u104 104) u128 128),(R u65 Z27 65)⟩,⟨Z922,Z4552,Z922,Z922⟩,⟨(R u91 Z1591 91),Z5297,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2682,(R (R (R (R Z6821 u4 4) u40 40) u88 88) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u72 Z381 72),Z3756,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1110,(R Z4912 u78 78),Z1110,Z1110⟩,⟨(R u37 Z1973 37),Z5492,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,(R Z7003 u35 35),Z2850,Z2850⟩⟩,⟨⟨(R Z613 u108 108),Z4114,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1344,(R Z5061 u78 78),Z1344,Z1344⟩,⟨(R u37 Z2281 37),Z5703,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3074 u52 52),(R Z7259 u35 35),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z760,Z4326,Z760,Z760⟩,⟨Z1489,(R Z5145 u78 78),Z1489,Z1489⟩,⟨Z2435,(R (R Z6204 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3270,(R Z7475 u52 52),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R (R (R Z7817 u40 40) u104 104) u128 128),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4636,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,Z5347,Z1628,Z1628⟩,⟨(R u37 Z2720 37),Z6903,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1150,Z4935,Z1150,Z1150⟩,⟨Z2112,Z5533,Z2112,Z2112⟩,⟨(R u57 Z2923 57),Z7047,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4160 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1377 27),(R Z5083 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z5751,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R Z7306 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4394,Z780,Z780⟩,⟨Z1510,(R Z5173 u78 78),Z1510,Z1510⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R Z6372 u40 40) u104 104),(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,⟨Z3317,(R (R Z7543 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3595,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4670,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1811,Z5400,Z1811,Z1811⟩,⟨Z2788,(R Z6928 u52 52),Z2788,Z2788⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨(R (R Z1197 u85 85) u88 88),Z4986,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2207,Z5583,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z683,Z4198,Z683,Z683⟩,⟨Z1394,(R Z5106 u78 78),Z1394,Z1394⟩,⟨(R Z2378 u78 78),Z5850,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3179,(R Z7349 u52 52),Z3179,Z3179⟩⟩,⟨⟨(R u72 Z812 72),Z4448,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1527,Z5196,Z1527,Z1527⟩,⟨Z2568,(R (R (R Z6569 u35 35) u40 40) u104 104),Z2568,Z2568⟩,⟨Z3388,(R (R (R Z7610 u40 40) u85 85) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3661,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1068,Z4716,Z1068,Z1068⟩,⟨(R u101 Z1894 101),Z5436,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2805,(R (R (R Z6963 u40 40) u85 85) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z550 91),Z4056,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1225 u8 8),Z5033,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5649,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2977 121),(R Z7193 u35 35),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z729,Z4254,Z729,Z729⟩,⟨(R u91 Z1426 91),(R Z5124 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R Z6052 u85 85),Z2415,Z2415⟩,⟨Z3219,(R (R Z7422 u85 85) u128 128),Z3219,Z3219⟩⟩,⟨⟨Z894,Z4508,Z894,Z894⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨Z2621,(R (R Z6622 u40 40) u104 104),Z2621,Z2621⟩,⟨Z3451,(R (R Z7678 u52 52) u88 88),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
