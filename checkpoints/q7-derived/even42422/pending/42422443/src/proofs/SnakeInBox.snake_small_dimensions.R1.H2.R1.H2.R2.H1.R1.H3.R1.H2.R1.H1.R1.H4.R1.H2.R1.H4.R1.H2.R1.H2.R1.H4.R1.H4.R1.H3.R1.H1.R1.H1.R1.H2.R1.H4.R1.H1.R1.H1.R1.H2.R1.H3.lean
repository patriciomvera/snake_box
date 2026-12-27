import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s13613 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1071964470836330564) (lf 155655) (lf 155655)) (lf 17114325179) (lf 16443547829) (lf 131954280759340)) (node (lf 119857371906203) (lf 14966972559) (lf 141304358904001) (lf 135802840023108)) (node (lf 828759099802157192) (lf 139103322218653) (lf 3195229) (lf 8191147077034557440008)) (node (lf 1515687) (lf 909419) (lf 131953073455150) (lf 6936669407425293664276))) (node (node (lf 2751668233) (lf 1153027620096901296) (lf 16980598971) (lf 9297996781644673400884)) (node (lf 121506572230805) (lf 14295916741) (lf 3326221) (lf 9445363544462503018504)) (node (lf 59927477755949) (lf 140202833862815) (lf 3309935) (lf 999873890375827464)) (node (lf 16711622837) (lf 1135039063399416036) (lf 1135030261064368224) (lf 7231970438291049119770))) (node (node (lf 113261375783055) (lf 663621) (lf 141304224653533) (lf 9372062987713613070400)) (node (lf 122608365592719) (lf 122609976533143) (lf 3162411) (lf 7231790284410349322248)) (node (lf 855780697969049742) (lf 140752589668572) (lf 16106676268) (lf 84671790792716)) (node (lf 68723839311931) (lf 8855513644349823500462) (lf 6862999529118679597084) (lf 122058407919676))) (node (node (lf 10182981059645553180693) (lf 15906480325) (lf 9445881518900173848766) (lf 12013600776)) (node (lf 125356406538405) (lf 14967087323) (lf 3260741) (lf 108860778528776)) (node (lf 1080969475564880016) (lf 1099008066820014244) (lf 1144000076923781148) (lf 8117414146134136815628)) (node (lf 139101174472891) (lf 1728691) (lf 9150449844055423057960) (lf 122060555403356)))) (node (node (node (node (lf 1155209) (lf 1153030364848586822) (lf 1155209) (lf 1155209)) (lf 1581121) (lf 2040055) (lf 131956428505132)) (node (lf 1286173) (lf 5839167571) (lf 9482770506747171569856) (lf 5239505895649074839560)) (node (lf 1342130966965370924) (lf 9298167940976811278492) (lf 3211615) (lf 7305757404690416893960)) (node (lf 1564839) (lf 1126030764565946594) (lf 864790094165835828) (lf 103364025614356))) (node (node (lf 17985404941) (lf 1459221260487139394) (lf 16846250171) (lf 1080969476167958586)) (node (lf 121508719730829) (lf 16443416773) (lf 3293455) (lf 6051171642093026263048)) (node (lf 59927477723149) (lf 8265145767599913156766) (lf 3424633) (lf 9445723832432693313544)) (node (lf 12416524441) (lf 1135039063399366860) (lf 139654084034686) (lf 11006509092))) (node (node (lf 97316511015049) (lf 1477224662940811272) (lf 139104127525053) (lf 1144046261109768278)) (node (lf 999903581552459918) (lf 15101255833) (lf 3326251) (lf 9445399573259522048008)) (node (lf 1450033) (lf 1876069) (lf 756690508969213980) (lf 9445426597056309575692)) (node (lf 33539064438813) (lf 132507192107185) (lf 8264979100320919928860) (lf 13153992772))) (node (node (lf 14429659287) (lf 6376005711) (lf 70927023841377) (lf 98415686582284)) (node (lf 126455515512999) (lf 14967070931) (lf 3195211) (lf 129751499767816)) (node (lf 1532083) (lf 1108016365720846534) (lf 1116985076229275688) (lf 999876089399083020)) (node (lf 139100905971869) (lf 8389566549) (lf 9298167911833444024360) (lf 792723699739787300)))) (node (node (node (lf 1220749) (lf 141300197744817) (lf 13872528070710259515448) (lf 139654083887148)) (node (lf 33537051025421) (lf 119861130461395) (lf 3547567) (lf 6493884492663606050824)) (node (lf 7315267629) (lf 69825498701911) (lf 3309929) (lf 8191237149027105013768)) (node (lf 2023591) (lf 1639378441399468076) (lf 1008911879311720512) (lf 8117414150532183326740))) (node (node (lf 112160656195725) (lf 14362984647) (lf 114852565098911132447113276) (lf 1080987068756918336)) (node (lf 8117414155484147122316) (lf 9003002017000365523092) (lf 3408153) (lf 7305550239107557474312)) (node (lf 61026184060943) (lf 53332690051153) (lf 3391869) (lf 78074720927756)) (node (lf 4094124059) (lf 13503584176538449985582) (lf 1144046256949018648) (lf 107763951239216))) (node (node (lf 96766755192968) (lf 1695949) (lf 115457138711704186634747966) (lf 9298276029010826690656)) (node (lf 55528894341157) (lf 136354475983060) (lf 3391797) (lf 7231817306008113594376)) (node (lf 1369121227842879528) (lf 59930162274341) (lf 837755302262030364) (lf 9395896332)) (node (lf 68723839311925) (lf 140753663541424) (lf 9298167905236374257692) (lf 130855037943876))) (node (node (lf 10268893321) (lf 7449731143) (lf 70927023611969) (lf 16577511494)) (node (lf 3288670217) (lf 16846119067) (lf 3211601) (lf 7231862342004387381256)) (node (lf 103916265447589) (lf 843817) (lf 98965710602284) (lf 9445723834631716569100)) (node (lf 4362592315) (lf 16980582645) (lf 9298275998224501112872) (lf 882802289357127728)))) (node (node (node (lf 1613973) (lf 9445602264933595545776) (lf 8389615675) (lf 1080969475362652206)) (node (lf 51129237020685) (lf 12544200348022960848916) (lf 3195149) (lf 630578719991365640)) (node (lf 4094009357) (lf 105785658228184424664121374) (lf 3342701) (lf 8191246156226359771144)) (node (lf 3825639449) (lf 132507057823949) (lf 1144019868133081152) (lf 107762474844186))) (node (node (lf 1216014783430770703) (lf 581701) (lf 139105067180253) (lf 1117024661869101120)) (node (lf 87421577519247) (lf 14967038163) (lf 3277083) (lf 5682263782215928414216)) (node (lf 131404458762415) (lf 15101321437) (lf 3383707) (lf 6936642381429482881036)) (node (lf 1548349) (lf 140203907735727) (lf 837755296490553372) (lf 140749300564016))) (node (node (lf 29139004497941) (lf 1925327) (lf 140203773386943) (lf 1135043461646352504)) (node (lf 10773348927599370633253) (lf 1794139) (lf 3440961) (lf 90169080578056)) (node (lf 106114751783057) (lf 134706081079461) (lf 1026906486611935260) (lf 140746884644876)) (node (lf 68723570810925) (lf 2007267) (lf 1144046257217454108) (lf 14898937936))) (node (node (lf 10404369013426366930962) (lf 14966972615) (lf 70926620958785) (lf 806241101328810020)) (node (lf 101716705222793) (lf 12839492374438441861148) (lf 3424597) (lf 7231916385199915925512)) (node (lf 9002839869819446395028) (lf 1621361843396968488) (lf 16107307052) (lf 9530114062)) (node (lf 12953575599) (lf 16980549861) (lf 864790088797028396) (lf 8117450201319434911804))))) (node (node (node (node (node (lf 286727) (lf 1153029265336959044) (lf 286727) (lf 286727)) (lf 12819226783) (lf 991351) (lf 1116998268757737516)) (node (lf 981886983952629915) (lf 16040714383) (lf 141304224751841) (lf 1112519963132674118)) (node (lf 3959808045) (lf 9298167940976811344076) (lf 3277149) (lf 8707655911099364409352)) (node (lf 1515671) (lf 16040960235) (lf 1116988374764159022) (lf 693635711844433940))) (node (node (lf 1188972293469052934) (lf 565315) (lf 17114816747) (lf 9298023803242437673012)) (node (lf 121506572230797) (lf 121510330785941) (lf 3162383) (lf 5460875831733246869512)) (node (lf 59926672416781) (lf 140202699612375) (lf 3342703) (lf 1062924286098538504)) (node (lf 12953526441) (lf 1080994218402152652) (lf 1144037460319125600) (lf 8117414153830718210074))) (node (node (lf 113261375897743) (lf 5436383241) (lf 141304224653501) (lf 9372081002112122585152)) (node (lf 855771350710796430) (lf 15101255893) (lf 3195179) (lf 7305577260705321746440)) (node (lf 1071961176731410598) (lf 15504023779) (lf 1144037459110920259) (lf 6936669403027247153164)) (node (lf 33539064504365) (lf 9372026984762365821102) (lf 7084360458003596869660) (lf 130854501072956))) (node (node (lf 1237015) (lf 15906611405) (lf 9408965512754617893054) (lf 1112479277041090568)) (node (lf 11745435815) (lf 14832853203) (lf 3342661) (lf 9127460872)) (node (lf 1080969475564830864) (lf 1892455) (lf 92368640770088) (lf 7305793435686459179020)) (node (lf 139100906021021) (lf 9224480056518695862450) (lf 9371810772940340330536) (lf 140752253354076)))) (node (node (node (node (lf 1220745) (lf 1071977664975962192) (lf 1220745) (lf 1220745)) (lf 70922862567473) (lf 2089207) (lf 131956696973356)) (node (lf 15944730714125) (lf 14430150867) (lf 9482761497348356702400) (lf 5682227753418909384712)) (node (lf 1342130966965354530) (lf 9298154428528259072156) (lf 3277151) (lf 7305793433487435923464)) (node (lf 1564823) (lf 1941613) (lf 131953476108340) (lf 107762072190996))) (node (node (lf 17985536013) (lf 125358554316997) (lf 16846119099) (lf 9298023806540972556346)) (node (lf 846763051944411276) (lf 134705007206597) (lf 3326223) (lf 6493893499862860808200)) (node (lf 1433647) (lf 9371954918371161129118) (lf 3449251) (lf 8781650052977196253192)) (node (lf 16711622825) (lf 1957999) (lf 1135043455203901560) (lf 129753378816036))) (node (node (lf 79724123619464) (lf 876623) (lf 9445872513900345000124) (lf 1117024664016584800)) (node (lf 999903581552427150) (lf 16711950549) (lf 3178801) (lf 84671522357256)) (node (lf 26941189365801) (lf 7315693637) (lf 85771571003420) (lf 90169349013516)) (node (lf 68723570860077) (lf 141303419363505) (lf 9297996768450533867548) (lf 120959433146436))) (node (node (lf 14429708439) (lf 7449747535) (lf 70927023841345) (lf 135799081926668)) (node (lf 26940786647049) (lf 16846151899) (lf 3260747) (lf 130851011411976)) (node (lf 33538661720085) (lf 1108016365720846502) (lf 1134999474738790440) (lf 1062926485121794060)) (node (lf 1135012671898730676) (lf 8389566517) (lf 1080990365681238056) (lf 7305793448880598712356)))) (node (node (node (lf 1351821) (lf 106115557171377) (lf 17249018041) (lf 1135043453861691436)) (node (lf 51129237069837) (lf 1744981) (lf 3178761) (lf 6936606350433440595976)) (node (lf 4094009381) (lf 69825498701855) (lf 3178861) (lf 8781532959386884407304)) (node (lf 2023575) (lf 139104396091627) (lf 131954281414720) (lf 882786896194338836))) (node (node (lf 1171471) (lf 15436726471) (lf 141304224768237) (lf 9150593972437638709312)) (node (lf 990895282651824268) (lf 1761367) (lf 3473689) (lf 639585919246123016)) (node (lf 7449468943) (lf 70925010329693) (lf 3416479) (lf 639588118269378572)) (node (lf 138001394393243) (lf 13503584176538181550126) (lf 756690502258327580) (lf 11811815472))) (node (node (lf 96766755176584) (lf 1794253) (lf 141304358887647) (lf 9372063005305799114848)) (node (lf 10773132750418941878306) (lf 123159665344664) (lf 3424565) (lf 693629114774667272)) (node (lf 1369129474381430828) (lf 130307497681093) (lf 864776900026302492) (lf 120955675049996)) (node (lf 35738221912093) (lf 140753663525040) (lf 9371954881531346681884) (lf 140750642741316))) (node (node (lf 12416393353) (lf 7449862223) (lf 70926889590881) (lf 1466448)) (node (lf 97318121824421) (lf 9224371956933029675162) (lf 3293521) (lf 8191093033839028895752)) (node (lf 103915996881045) (lf 8120999977) (lf 102264245534764) (lf 84671925010446)) (node (lf 4362592303) (lf 16712114405) (lf 9372080988917983051816) (lf 990888681219424304)))) (node (node (node (lf 1613989) (lf 1153027620231151800) (lf 17114833147) (lf 1080987067548958766)) (node (lf 51131384569877) (lf 12544308434414017740820) (lf 3244301) (lf 8190984947447971807240)) (node (lf 7315234829) (lf 105785658228184424395685918) (lf 3211631) (lf 8781541966586139164680)) (node (lf 8120639541) (lf 139104396091597) (lf 131955757809750) (lf 10335420442))) (node (node (lf 96217938927759) (lf 663623) (lf 139105067180221) (lf 1135039060378615872)) (node (lf 105014032031887) (lf 14430134471) (lf 3227941) (lf 81372987424776)) (node (lf 131403519221903) (lf 141302345490653) (lf 3408255) (lf 666609716033650700)) (node (lf 35738222026805) (lf 140203773452495) (lf 864776894657429532) (lf 107764756545596))) (node (node (lf 46732801155093) (lf 1925339) (lf 9445881521099734106334) (lf 1144050660901109880)) (node (lf 125906229469349) (lf 6376104027) (lf 3522881) (lf 96766150443016)) (node (lf 132504104607919) (lf 130307497435301) (lf 131951865495580) (lf 7231862344203410636812)) (node (lf 68723570745373) (lf 2007219) (lf 9372062967922403770396) (lf 15838576720))) (node (node (lf 10404369013426501148690) (lf 16040714439) (lf 141304359002361) (lf 135801497845808)) (node (lf 792726454291169416) (lf 12839492372788973043740) (lf 3539285) (lf 7305703361494888349704)) (node (lf 9002857884217955877012) (lf 1925227) (lf 136349106503724) (lf 130851414065166)) (node (lf 12953575583) (lf 16980549845) (lf 1135006070465789996) (lf 891820483728162884))))) (node (node (node (node (node (lf 286739) (lf 8191345268403510935620) (lf 286739) (lf 286739)) (lf 17114325167) (lf 1040503) (lf 1135012667535654956)) (node (lf 119859250954395) (lf 184724396580942) (lf 141304224751809) (lf 135805658841168)) (node (lf 1342104577880981538) (lf 8265136760400524181660) (lf 3342685) (lf 8781442887394336833544)) (node (lf 2023609) (lf 15906726115) (lf 1144009972528431150) (lf 8117261028144852451348))) (node (node (lf 92369178460297) (lf 581699) (lf 17114816731) (lf 1080987067951611956)) (node (lf 121508719730843) (lf 14832804037) (lf 3211535) (lf 5682236760618164142088)) (node (lf 33538124849165) (lf 140202699579551) (lf 3482023) (lf 1152996279988125704)) (node (lf 12953526425) (lf 1135039063399416012) (lf 136355549151352) (lf 882790194729222170))) (node (node (lf 79724190736521) (lf 565257) (lf 139104664527069) (lf 1144046260975550548)) (node (lf 999886538786652302) (lf 16711868629) (lf 3244331) (lf 666607517010395144)) (node (lf 1071953480082833550) (lf 15772459235) (lf 702645114417414168) (lf 693631313797922828)) (node (lf 33539064504349) (lf 9372022478413690945710) (lf 9297969746852769595420) (lf 140750105870396))) (node (node (lf 5838675991) (lf 15906480269) (lf 2105473) (lf 1112497968739041288)) (node (lf 15503532199) (lf 16846135515) (lf 3457353) (lf 120955406614536)) (node (lf 434227) (lf 131407143526599) (lf 1008898685172187176) (lf 882782498147827724)) (node (lf 106115557138589) (lf 8389599349) (lf 1080981569588084776) (lf 129757271130206)))) (node (node (node (node (lf 1351817) (lf 1071978764487606352) (lf 1351817) (lf 1351817)) (lf 11806492703664705601592) (lf 2023655) (lf 136355548954668)) (node (lf 33537051025429) (lf 14698586323) (lf 3227907) (lf 76974940848136)) (node (lf 3288703013) (lf 9298167940976408625308) (lf 3318163) (lf 882780299124572168)) (node (lf 2023615) (lf 1639370194860933164) (lf 864793392700719162) (lf 9932767252))) (node (node (lf 147337511141389) (lf 1630279) (lf 2072701) (lf 1080987068354265146)) (node (lf 990878240020267148) (lf 121510330671253) (lf 3227925) (lf 6936615357632695353352)) (node (lf 3288719375) (lf 9371950412022486253726) (lf 3187075) (lf 9445732839631948070920)) (node (lf 16711622809) (lf 13503584176538450182222) (lf 1144050654458658936) (lf 130852890460196))) (node (node (lf 792713258540826760) (lf 876635) (lf 2089087) (lf 1135039062526099552)) (node (lf 303139) (lf 16711852185) (lf 3211569) (lf 6051225685288554807304)) (node (lf 35737416622125) (lf 7315693605) (lf 783712106733486108) (lf 103363488743436)) (node (lf 35738221977645) (lf 141303419347121) (lf 1080987066340999196) (lf 122058944790596))) (node (node (lf 10330428896601853558792) (lf 5436465167) (lf 70927023808609) (lf 13154803780)) (node (lf 3288670245) (lf 14967070875) (lf 3342667) (lf 6493992579054663139336)) (node (lf 93091568025198314593337380) (lf 1108012517094375590) (lf 1144006673993547816) (lf 1071933684510752780)) (node (lf 1135011022429913244) (lf 7852564533) (lf 1117024660258488360) (lf 882795692287361060)))) (node (node (node (lf 1613965) (lf 141300197728441) (lf 1153058410315284664) (lf 1144050653250650156)) (node (lf 51131384569883) (lf 51132995510293) (lf 3211529) (lf 7231754255613330292744)) (node (lf 3020201997) (lf 105785658228184424664186958) (lf 3244397) (lf 9445615746041636225032)) (node (lf 9076653869361316282518) (lf 139104127639781) (lf 1116998270368809024) (lf 9445723839029763080212))) (node (node (lf 1216014782356905990) (lf 15436792007) (lf 141304224768221) (lf 9298167925027583557696)) (node (lf 1302559) (lf 12618104419007622332438) (lf 3162395) (lf 8190993954647226564616)) (node (lf 97318524477583) (lf 70925010329681) (lf 3441021) (lf 5682263784414951669772)) (node (lf 1126004373065261234) (lf 140203907735783) (lf 1080956280014962716) (lf 122057602613296))) (node (node (lf 1812111379) (lf 1925325) (lf 141304358887615) (lf 9372081019704308629600)) (node (lf 10773348923201055662114) (lf 1117015867253227672) (lf 3522869) (lf 8191047997842755108872)) (node (lf 1369129474381414440) (lf 130307497681061) (lf 963856091828633628) (lf 122055186694156)) (node (lf 68723839311917) (lf 958547) (lf 1117024659453181980) (lf 13288210502))) (node (node (lf 828746454143238280) (lf 6375989263) (lf 70926889590849) (lf 2023504)) (node (lf 101716705222821) (lf 1810525) (lf 3342673) (lf 8707601867903835865096)) (node (lf 9002857885867424759972) (lf 827433) (lf 105562780467244) (lf 103363622961166)) (node (lf 8523341883) (lf 16712114389) (lf 131953072652332) (lf 999895880608383024)))) (node (node (node (lf 1006706695) (lf 1153027620231151792) (lf 16980599019) (lf 1144046258425413678)) (node (lf 51131384569869) (lf 12544308438262509764628) (lf 3260685) (lf 8707493781512778776584)) (node (lf 26941055082509) (lf 123710025195735) (lf 3260783) (lf 9445624753240890982408)) (node (lf 8120705081) (lf 139104127590605) (lf 131956428898400) (lf 120956614574106))) (node (node (lf 113811198713999) (lf 5436399625) (lf 141304224719069) (lf 1144046259633373248)) (node (lf 122606218076303) (lf 14967038151) (lf 3309861) (lf 6051198663690790535176)) (node (lf 131403384938639) (lf 17248821471) (lf 92368640958504) (lf 8117234002149041668108)) (node (lf 35738222026797) (lf 140203773452463) (lf 1008892084880769052) (lf 12617121852))) (node (node (lf 46732801187861) (lf 128657491869900) (lf 9445881521099734106302) (lf 1144052859924365436)) (node (lf 15369314469) (lf 6241869851) (lf 3547567) (lf 103363220307976)) (node (lf 132503030849681) (lf 1099008066820260004) (lf 1116978479159509020) (lf 738667310071709708)) (node (lf 106115557187765) (lf 2023603) (lf 1080962877890134056) (lf 15972810832))) (node (node (lf 102815008792731) (lf 13893165199) (lf 141304359002305) (lf 1112497972765573188)) (node (lf 828755251310133384) (lf 139103322218715) (lf 3359063) (lf 792708306576998408)) (node (lf 1515699) (lf 7449976939) (lf 138548129792044) (lf 882783597659455502)) (node (lf 17114341567) (lf 16980549813) (lf 864793387331960876) (lf 990899676335702084))))) (node (node (node (node (node (lf 1161964990027153414) (lf 990900775847329862) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 17114325151) (lf 974935) (lf 1144019866924613676)) (node (lf 119859250970779) (lf 1728595) (lf 9482770506747171700960) (lf 140754065293392)) (node (lf 1342130966160048162) (lf 9298167940976811344028) (lf 3162463) (lf 7231970428395444469768)) (node (lf 1466535) (lf 16846266603) (lf 837768496401563700) (lf 9445426601454356086804))) (node (node (lf 1155085) (lf 1613893) (lf 17114816699) (lf 1144046258828066868)) (node (lf 121508719730837) (lf 16443482325) (lf 3244303) (lf 78074452492296)) (node (lf 59926403915789) (lf 9371954918371161194702) (lf 3252619) (lf 8191345235418162102280)) (node (lf 16711688377) (lf 1135037413930598604) (lf 138554572406908) (lf 107763145932836))) (node (node (lf 97316511015053) (lf 663561) (lf 139104664527037) (lf 1117024663345496150)) (node (lf 999903581552459926) (lf 16711950551) (lf 3309867) (lf 8191020976244990836744)) (node (lf 1071961176731410574) (lf 128658297356515) (lf 711654512695427100) (lf 8117261023746805940236)) (node (lf 68723570860085) (lf 141303419363565) (lf 7084387479601361141788) (lf 108864805060676))) (node (node (lf 10671562903) (lf 5436465223) (lf 70927023841401) (lf 98415418146824)) (node (lf 15503581351) (lf 14832853147) (lf 3162443) (lf 122054918258696)) (node (lf 1482931) (lf 131407143297191) (lf 131952670801960) (lf 990868890010124300)) (node (lf 139101174472885) (lf 8121131093) (lf 1080987067146305576) (lf 140752387571806)))) (node (node (node (node (lf 1613961) (lf 1153043558988234832) (lf 1613961) (lf 1613961)) (lf 106115691421873) (lf 2023639) (lf 138554572242988)) (node (lf 51129237069845) (lf 14698602707) (lf 3318163) (lf 6051162634893771505672)) (node (lf 3288702989) (lf 1826911) (lf 3342687) (lf 8117450172732132589576)) (node (lf 1368215) (lf 1639378441399517228) (lf 1008908580776837178) (lf 120956211920916))) (node (node (lf 147337511141389) (lf 127008023109831) (lf 114852675792889672658419772) (lf 1144046259230720058)) (node (lf 990895282651873420) (lf 134705007206549) (lf 3375385) (lf 7231763262812585050120)) (node (lf 7449485359) (lf 1843297) (lf 3219847) (lf 8781713103371979554824)) (node (lf 1531963) (lf 13503516619794991923246) (lf 1144052853481914492) (lf 103365904662576))) (node (node (lf 96766755192972) (lf 1486246157188972610) (lf 70927023726687) (lf 1144046261780856928)) (node (lf 29140078370853) (lf 16711950489) (lf 3309873) (lf 6936669400828223897608)) (node (lf 35737416605737) (lf 6778560549) (lf 810733704497758236) (lf 107761535320076)) (node (lf 35738221977629) (lf 140753663541484) (lf 9150593952646429409308) (lf 129755526299716))) (node (node (lf 1261038683667218440) (lf 6375989319) (lf 70927023808577) (lf 16577495108)) (node (lf 2751766537) (lf 14698569883) (lf 3178833) (lf 6936714436824497684488)) (node (lf 93091568025198314593337364) (lf 991335) (lf 95667175669804) (lf 1152998479011381260)) (node (lf 1135012671898681500) (lf 7852433461) (lf 1144046258022760488) (lf 1071946878650286116)))) (node (node (node (lf 1351829) (lf 141300197695665) (lf 8523849851) (lf 1144052852273938476)) (node (lf 33537050976269) (lf 12544308438262509879364) (lf 3178765) (lf 7305541231908302716936)) (node (lf 7315234853) (lf 105784551419033653416149022) (lf 3309933) (lf 891787498379329544)) (node (lf 3825639465) (lf 139104396091621) (lf 1135012668878323776) (lf 103364428267546))) (node (node (lf 1216014783430647814) (lf 126458200178887) (lf 141304224768189) (lf 9371954901322555981888)) (node (lf 52228882915343) (lf 12618104422856248573974) (lf 3195163) (lf 9445372551661757775880)) (node (lf 105015240155279) (lf 70925010313297) (lf 3539325) (lf 81373255860236)) (node (lf 1126003273486450842) (lf 132507192058031) (lf 810733698323677212) (lf 130853695766576))) (node (node (lf 29138736029715) (lf 1794255) (lf 140204578824415) (lf 1117024664419237990)) (node (lf 10773348927599370608674) (lf 136354475966616) (lf 3350935) (lf 9445426594857286320136)) (node (lf 97318524493969) (lf 134706081079493) (lf 1008892088102420508) (lf 130851279847436)) (node (lf 33538661785629) (lf 2056437) (lf 1135039057962696732) (lf 14764703824))) (node (node (lf 10404368998033204142098) (lf 7449731087) (lf 70926889394241) (lf 16577839214)) (node (lf 97318121808009) (lf 12839366271999406669852) (lf 3391829) (lf 9445471630853560107016)) (node (lf 9002857885867424759956) (lf 991273) (lf 123154966773804) (lf 107761669537806)) (node (lf 12953575611) (lf 16712114357) (lf 837768490630152236) (lf 8191345257408394657840)))) (node (node (node (lf 1122313) (lf 1153027620231119024) (lf 16980599003) (lf 7084387492795500675124)) (node (lf 103914386186389) (lf 14832804051) (lf 3293453) (lf 8781280757807751200776)) (node (lf 33538393350157) (lf 140202833862871) (lf 3285391) (lf 990866690986868744)) (node (lf 12953526453) (lf 9298240007368016167116) (lf 1117015862554853472) (lf 792718202181648410))) (node (node (lf 113260302041231) (lf 581641) (lf 141304224719037) (lf 9298276011418640646208)) (node (lf 122606218043535) (lf 14430036119) (lf 3326245) (lf 6936642379230459625480)) (node (lf 131404458745999) (lf 17248821469) (lf 9664225324) (lf 9445399575458545303564)) (node (lf 35738222026781) (lf 9372026984762366017742) (lf 131951864676380) (lf 120958896275516))) (node (node (lf 10182836931263069331474) (lf 14832738501) (lf 9445881521099733975230) (lf 1112466082901360648)) (node (lf 15369412773) (lf 6376087579) (lf 3227973) (lf 107761266884616)) (node (lf 1080969475564880040) (lf 1062975421309026468) (lf 1134992877669023772) (lf 792710505600253964)) (node (lf 106115557187741) (lf 1859763) (lf 8265006128515753967656) (lf 17180917840))) (node (node (lf 120409073885339) (lf 16040845519) (lf 141304358969537) (lf 107764152664132)) (node (lf 828759099802173576) (lf 139103322218709) (lf 3408215) (lf 8117360100739585015816)) (node (lf 1564857) (lf 893035) (lf 1008901983707070510) (lf 84672327663636)) (node (lf 12819325087) (lf 16443547861) (lf 1135009369000722476) (lf 999906875724660804))))))
set_option maxRecDepth 524288 in
private def p13613 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7403b45038a060bea27ac4f50509235604c802887530a0c02043a1874209541d4441f81ce0daa20ec41d083e0972469c12f0211234612f825c89b30d3440d441784fa01020b6c41702d9100e23a819d0806136410648cf87060e92466c41b08bd218616d886091970b84464c27f04b9231e29084390605231619f88ba9187096c1d148c1853e0a9c44848bf85ce0212200c3a90746107420048bd822e0dfc1a6838d01aa12fe25f8518903303bc08a88189177110418148b985020ca240dc38d103600aa45bc4a30995131626284bb104922d61c183c29167146c1d740d5819a0352451c111114522c61a183e286a30d4411448af857e08c2083c37f020d225604288950101109e1e3821c8403109c100845c89d713ac21748ad85e20bbc455c35306ae0f8a454c339060501ce1be838c80e301cc0388194914f0fe41ae48a584e61232451c37f10650a8e1518890818302fc060819491430cfc181489f857e065244ec381020d226e141803e903f098440f40b9817602e244cc2b905210abe1318445055e0c2a44bc383105122560ff8420903f0d6c43b4057825a033440f4007819a04340698057000d21ae1c1886a89bb13742964893823a00aa29bc0b70a6d00e613a80b700712166076885891230e1c200c38507c505ee200817a90a701540458852911f0454299c381019a14ca446c52107c60e1c12e44e789ce1422445c26104b9222624c8887821e00aa442c2ef07c5220e222852104b92206220839e8823127c24b84c709461042001c003006d21fe066802f1042209a154c2a9045521f6100842708c521ee1a1836a8a2309dc28848798976126c017487787060f241d1424f887e093a43ac387070a0aa615082a907c5138e2718873894200a2438c3fb089501de02a808f00ed20fe0668106905309fc4144811820e132427645338266041a298c497005914be04c802e8a5b0a54114452b87e60d0c1ae452786fe1232292c2df0a6d00d600e80348a3f09ec1184511803a04cc01b450784fa010a27cc427040206d2000c0b710a6000401a445184fa00fa208c0370006041a203c12d006d0f6604583d8880b09e42884229844608a2201c40308210ad620382b482db1014228416582ca05b2210c1690841135e29584f88993135c26444bf89ae12fa255c4d70955139e29784e689cb149427244eb8a6614c2003c527000d1236296848c89d314b4283424f89d6093a273c4e9049d1236273824e800f123400341478816051a28ec40d107d116e205845a836f05a40db44638816118a22ec40b08b91186205846082ef059c0bb436d881a0db21b4c40d06d10f7e206881086d710341b5413d850604f21eec3dd07bd142e1d883190a3a147c28545378116015429b802e90d709ec12e452185ca21aa074c13501d11436286852090b70dfc08d885a90df113c1d8486d823600ba09ec13d008102e605c819490d70b8c1f148698ea202443cd44b78a5e12da433c2ed017a02022f9c74d0f7e024c3cb44998a5e1262281c5030a3e13822f8c42508bd17a62f885e908da17ca3a0c867013a02543a048678ea602443ce48658b32164423685948a030a2c1f144f78a0213c2256c527095906d60b481b4867b114c19e44b1896213da431c4530785108621081b490c30ccc17c4513906a144a250c4d70941133626681528983130429684ca8a0314bc280433d867a0caa42fc2ed0101213e207840b064d0f7e0c383df06d512e6045884e887f147c25c4437886e10fc1f1485d82820f1241ec0ed10790e3e015881b071d20ee078883a899f1434267485b805e206c1c645178a1a145a29cc40b040214e222fc40b08bd06ae0d580fe90b3033440c44ed89da093a27ac4a109ae13d2240c1fd0902087a42bc181043d21560c1817f0185214e16f80b700ed062e0c5821e90a31374015484f80aa00a429bc077096a125a26ec4a109ae138a26dc4db09ba14da269c52b09a5213602d816e9097024c36544fd881213f2424c29f07c5211e20481ab09f921160c4817f01fd105620481ab08291d1e204841489ab026c3a34491892213520b7c16502dd210e205841b08b517860b381e7033e0ff40bb4529881a178226cc4d90a5614a20bdc16702f503260b3819f02ed0316062818b01911e4604787408f031e04049879090830ff4225465988120fdc0d08414896314cc25845e386c212ba2f0c34306d9134629984d08a73109c22f44fd87e210520bcc40102f10f66049878e82eb059c0ba417982ce05e21b0c53909f9051e20d845c828b05140c4814686bf0b9c040422186be0f641b0421d844205fc10e45df8bc6177c23685e08c7318e432c846b0cb506a60d480fe8423085c10881948a230af4118448f891e144226fc52709bd0ade0d180ff0433062410c4101880e0ada07dc0fb0302040241fc0e706860daa41ec11d107700ac41cc151106f126429784cc906b14b4260483386960e32418c49d105f147c28144c7891e131a416c38304b912f628684bc90570ba41f144c38a5e130a414c2ed04b9206640c802a904f0e040978106904b03b41a780d490470dfc1c64821898214b424b481f806e092c08344a38a5a128a25ac52d0969207625b852f0949206e28b850d093d206606a8817893612ee29384ba902b0d341c640e5881a03940ca48138506010a408c0e506d5) (q (ReplayFast.packedGroup 6 0xda611f823b06d10e2635f830686d31b8c012c00d004a208c338823b0cea00960078024868b0d2406a4025804a0da448b87d0804b009400789170cd904de04885f880e308ec3e4402580120092024c34507120f5c1ae4025804a245c02487eb00e2105c007876280e3245c01287eb026a04dc038800f12321d8a3f5c0250476245c0078764804b009400789170f4d009608a800f122e01241b4889d0fda08ec3f5827d082e08cc0128135026e245244ec049124609ac490827d082e22741b18232913b04ac44e84c3070222ca491c9170f911d6e08b811b0eb5248648b87c904761f1a44ec12b1139247e0b580d68913025c0b58489005d247608b80d49237137c1144919809200923d1c08b0f451e1620782d48f031e04048809d0f092456206891490b3112442c4917923204dc09a8239048201241b489170fa9246611c82410092105c3ea4917904609f40128233122b0f74038491389ea00aa367c3030d7f0b9c05540f981f21b3c04586be821709340854911853e0a42487c0f501e60652396c1df010d1bbe08c86ee8e5304643de47278e5a1c9c19a8728921b096c18549038702240a377c1150ddd235e2248263074d212e42586e484ef09dc16f80b711ad242e0fe83c28e3b1c743de419f850202f401f416782ce067a074c0f306ce03a2484c44d10ca11bc238859e8e4b0914392424f85be093c4294907858208da482c097013a1e52481c2770a6304cc208c4110055041e4428086800700ac24f8497098e128c001810680f306c404880790a612406035829091ff0c0c424c2a71091216617380a506111236045848d0a611bf612087b304821bf43ed476b823a0d3c42c46fd8dfa21cc3b5849e907320e4439419f833e0652391c27d0466105c0738722891b09cc2464317856602d418b4811825e0e04066881091fb07e40a148fb81de035247cc2450dc523de10587de91b307f42304429885206da451c367046d20ce19886e684df0dfc137482586fe045c41f43af87020eba411c27d0f111efe28b879d8222208a3b5c51711451d76227863c8107028c173808285870b0c185472388a2236420b43af825e0eba38bc239048a1c5a37ec75d04821dac00482450e461e7437e476b8ed61d7c3cec117019a0dfc41984bf10491d76120877f001200343ae477f848a0904371472384821c8a38ec0970f190f661ec871d01321e7238ec3d90efd1c6638e83350e311e3e129825b07491e26206840f046d1ae635c809d01321e2235cc7bf012e1e3a07cc091012e1ae2012c0f90049099e13582670e351cb619883370e5923d613382690e3123ce22483a091db0c8419282d48fcf0cc419b87e681f3012420b813708a209f41b480f9046608c41ee806b01c92276066889c911b098c44648d384c60e7c12d83028b5f09442d74863879a0a0409d838310c5123616f848c917b091439048a585b60e04452416982ce05a40f64879823a21e4412488585e22212454c499115122de129825b074d22a627888ea913313d4014487f82e2038241bc837046d21be14f830a906f103c035819480fb07ac03e81ee8b6f09cc437417382e60382217c10d085d067623a819c837f16dc0df453785be14da21fc08b087d136609384d89033043c43f479785d222620bac1e702e916be12c83a480f7207403d45998b5a166423a85ae8a1f098c28747738892136a18bc2db062d0f7e1a183de89bb137446a474185ca22aa2f9c2e11151136e17380a5061512d6066834f103109be11282db04de123224ac3490455124e07788bc85f70b6c17d442f8926128c24a84c300ad0da602483a8841b09e413f836883831e5c05b87c082cb1d042f940d181a205920cec19d07ca070420c820d09b610ba0bac19f07fa05d2084c77503621dca082c20508c101e641a84b502120414126800500f100de13b8036902f143427982848913205c06b440387ca100a21bc437091106860d081768a1f11241d2415382a620dc01743f387e61052255c4ab0a1d209e066882690cf2224278403584ea00d2291c407116e054227bc1a3043d12a61c088d28763014c20b43ad89e623b4286824d075900de1d8803685f313dc17c43a982760ea21d8c4a90a1a0ec2264c4c90a45027e04f886691e30d641aa83e28a1700fc02080b50256142a477c4f511a923b613e84f309de14342748319062a02d41598043046e04ac1b183b291d70cc413482849187094c46148e985060d9411948e784d60a12462c265006121ce091802a8a0b0d4c1ab852106050bde17c88730a0900b617b802c91770b841eac26311890a7613188ba85330a741ea829891cb063c07f48e38002125a470c0910001236e0fd80c70306086a2ffc27d046117f60d2821a8bf715742ac83730a9116260de8588806b02dc01a45f9824a00ba2fbc25f045516ee19085b9840e11822dbc1d303ae072430f41cf839e06fc2db81bb0b7506fe0e781bf038a17e221fc055087e01e20e7c5b90bee073c2fe41c7838e18142fd81bb0bfd071e46d85fd038e17e246dc1c103a217da3fdc8db0ff61c32000c4b5094609d400048df878e233a21fc43f093a00ba46ec40d08160f123fdc245047e1fea46dc2410476091c385483181e203b437a431b881a102c1df430d816a0acc18d42f790620bda183c30704a60c3246cc2030285235e227831880ef) (ReplayFast.packedGroup 6 0x22f43ff4257846a17aa0fac00d00260d6c216834903ea14b4270882f052a17ac12284050d321c8404c82fa83eb0034009835b0cfe1a043b280990bd610143ff822f11e210cc0fa422f85760a4412b823083eb0b6c3b2842d10060ccc17b41ad881a0d541ca839d041a097420e82e911e101a61cb839d03ea03740d68095081a10e400b800d06aa0e541fc86730a42097442482d705a201a4117836d030201d20d6c1f508721104006835506b6102427e817d035a23c442482d3057617aa0fac43908820bf417f81f5081213f4163817d052223c20fac39701ba0c04224801700260d6c2da842503ea09041df442586020bf422488948837102416843bb8812025203cc12f00f1075e339839d0776106c20580dd06aa0e541fc839703ae23c21ddc41b06aa0e541ce83f907761164229867308b90eee1ca839d01ba0d541fc83970776025423d84fd02fe051a1ddc40b07ba0834212825c83af106c1dd81d71086118c22a80948777005c00985310c2e110c220847b012a0eec12e82ef016202342da4617883611740c4817f06da13f404a453184f608c4147886a88bb2334205845d084a232222ac18908aa0daa258c5e706ee192a195c123026220e2124c6b904921cdc04d87528537046c3ed42498d721d32037c2ed05020caa036c28900da12c414d406580ca092403744e783ca0322242c4850569100e273831887eb0fcc1d04307854a0c1a1e1c3f505690efe3c5808b0e9d039e1df80e707850a8e298840283ef11240fb4229852608a20fbc50f054607da30ac26d12250e3e1bf838e8c27192c32684750c6113d627a88728c0b219c14246038d7e22da045c08b07ed176e329865508ea18da2e9c18302fe032a2e7c395073a0972298c5310c0a119c301453188de11ac30944038c2e181c23a861487fb11240fb438d86fe045c1c6417787fa05da0f9c1f308050ece22785b7076609341b18315056608d21bec37d04da14c228cc293092901ce09180730a32128443944e586fa136203dc0b7006a0b7c03d44c1848e1ba2238c8230ce10abe15785db08e2173a157c46f08f2174a151c25b055e0a8a259c203018d0d9e1b38232895f130441343f7895e1e641fb800f0d9512be120879a87ef091c3cd436187060f2428742b5834e1d1a143c1fd0be1092625784b306c2139415a8249050e089c15841a187ee0682036c06500d9178e032828900b60ad42f1806c8847108c42183a489db02a44624271870209c427645e9822a240a208c133022a10422efc2db06620bda2c2c8e30055160e2ef85e908d611d423b865288db15fc2c1846d0b0917b620086688bab0cdc3e445cd86661f62191c3230be116f62cf85a108ce168a114c851045115362a685bd0a950dbe2e6836f0ba915b6233856c83ef07dc28745b58baa0ddc2da415b83f2056c10f445f83fa117a2e8c7ef022a1db21ecc3d90ba21d4a212c425105517ae0f887fa8baf091438f45d18f221cda2e4c47308d21852127c275049d023e2e48093011e1cfa2e4c77101161e522dec14b0a9114ee23984690bb5121e2e484870ba113ae17383028627155c2a383130ac113563ec830b84821f32128c2510615050e0a0889b028507ee0fd80c6890f072c2de437184f6228a1b7c4730bad0236046836f0f0202643d1436f811a1ce20fbc255121907d643487bc836b10242058486812b02541b783770bd5059e20581fd02cd025632b83710bd902360da808d0e6a025439e408d811a13520dac0970f0105b60fb81b4822310640fa816d0a7604442754037826600da211c42308b518ee11188a48c430a0c41645cb88820c1a2e2c5c50f560d3c3e741c183821dd22e2c34b069a1e9a25fc91d097e1e722e0c853103a00d20edc2a70be504fe09f881283af11ec42141c98392070c0ec81d70b9507260e485c103b618820e4c1cb0392171230fc1d90396187a0dec1bd03aa073431046398c7618e4408863c8e2f0d4c446463b889a18ea31ac46f0c6907c61208716833b07c40ce4827821a209a19ec3550679237e17789108ce71004339450b84e6142a1d6c273075909fe17680bd04fd0cf61b2833c91730edc28e4531823614c2102c20508b918ee31c863b102311bc408463b88ce18ea408c4750cb91d8623486328c6b119c23686348e871804307846b0c21138e45c802e860b138c11440a185ce028418245c7854a21641ab83530a420f52001c123025a000a195c0bd0655170e22188de839f043440841bf839e06fc2e385c1037a170a2e3c1cd0386171a39cc7610e72023c3a1459788ce165a1a3c9090b450cf61c2834684070104101803e84ff09fc19e4925880219fa491c27d04650ebe1b183ae924304b441e491b821e240a2eec16b0bb9232e1c182631195246601286fc82a303b40a84679893e12f4066848906ea034a260c4c102a119b608781150cf119861bf84d882af029c0ab4401848219b400782470cc10f06131886a82d304ec141838307920f020abc44902d103ce1318401088a0e82060c27d104603cc07a80c102ad0c26228815d0a0d0b0e161830892230aec488491784761b8a48ac2410dbd0c2e12b830a9173246c24d48b385da02f445c489d848e1a3242cc33f0882098c46988c1073d1fb613188588fd7091c36c4741854a0cfc1e6844107aa234c35fc2e30e81055e0218157007d))) (q (ReplayFast.packedGroup 6 0x42e011824700e203e434b803b06c21c2406685eb00320a9436182570bed03e612382a10076091c011810b026e0ea412080f90892129c08a801904d205f4200802b093213c420383c7050a0cd436b86b70a6e1b22203c27b0f12098c1c1839f06ae0d4c1ffc521078103e613d878902fa03e21d4c27b007604dc187810b02fa008c2ff82bf0557014c18c41378046042c07d803b048e10041208137009a232c380811d01da158a09bc27b0f12098c31088e911960b9417185210e2222ac155822a821709ec3c4803b02fa091c200802306c20bfc08580f984821bbc200802b092e0ea400c840701f200041ff83350a45042e1b0817d0046090446587110daa1f043778019026e033408586c6894f1be449086ae87ff0d9c36b43a98d5e1b444708706863f22ac0c342ff84f60e0c1e4831b04c605a41b28883074900ee01187eb004600ec12386e480770bfc11d80230076091c18f804d01f60ea426e86da87530ea41ff80ed0a52159c1e384050e4d0ffe20287008753101435a431f848e0bfc11d8023063e1494202824108021c4400c82190d8e1f0437788d502d619e218fc2470076008c3534315863e0d0212bc34904ad00ee17f823b00460c54123803b06620ea201dc2db066209a401d85090482126446a86df00321aea18ac2ff0476008c123831507fe04ac41e86da87ff0c541d843a9876204ac125c1150056127c24c84c709e220fc1258284862b1b9c09d850704f60f2445a83250bfd0aa613084c905e20aa201dc3c902760ea401d850685670acc18a436d80a60d042b242ff848e0a86011868c8433098413d838307920c6c1ff887711560a84117402380120bfc3d482ff04320db4011876b0ea1008e17f802286db00943d942ff894e002417f4319896600fa17fc24104761014289823b063208641b6811d107a04ac28380b507ee002c00782fe86db0864012836c8a270904289431984320c6411d800f080a009412087cb0f621d3c3e684dd9152224a10cc0090432113426e817d0ea214c4045852c8a63113420282190ea2113426e817d07ee1de429887d889bb002410c800f0f921ea41a787510fae1374296c00b0f1908660048241043214b2298c8e30051086612082188a53047430a42198a62144c226852902fa0fdc00787cd04320b7c25c800b0f1514a612085288a63101422645298a5214b600787768a5311342028241001e1e9c3e58513001e1f34292c3310a47045430a4513801e1d3a253c00f04821e9a226c071087f08ec3ea442f883a2102203c6890d4a1aa435680f90d460334017810b904206c4085843e8633098c173862081d7022c04887828047003c3e4400781d6101c21784a7000e008a141c3330edd00ee14180b50076113418c4071847e01c4007891680e308e40384503847e1b8a280c12d021a148a270c2a3029e18fc3b08640899322b412e44b18f7a23dc3d9448989121b8a257c5cd0fad122607880ef0fd1121612287c889070d6c479447f84c61dca23dc8f111ad111613183c708890bae1c382ea88c722ac115445d867e172a030c16b012e018222cc08b1131113622688b488ab0cd430a42f985b60cc417c88ea845b08b411d42eb85d60972225c207116911161c18880886711040da8858884b0b84140825c883f11ac2d4430391820c0a20dc4c90b6d076e22281da800b001448f423b847609043e382470476003c37043ff879210ec46743f990661b921f8c41d05e50f8604983f6877f131c41343bb86fe20942898814873b0bb4396885e872b1f9c3f1437791862252089c1130a650db600787b086ab0d340768354836f10ac0db4311825e0c421b3c3c70b8d0d561c880d903a2055218ec04b0a950c4608684ae85ff1d3c3e685250f150bee1ff850085ef11ac23785aa85d3103c20d41a783fa069c23f821a85a710243c242d183062392138c199109908961128270859b075430f42b187e2121214ac27b06cd001e25d800685170b8c4374257824a122210cc0b707ed08360fc890a83eb1d6c3e74147840e051a036c1810431016e0cc805b00d9075e2ea87ca835b10340c68191081621720c5c1830315065e04b85f8830f097c152822a82fb0b9c1e04095849202cc2ad4069866a1f82032c069002e03740098355072a0e741cb8065032e075c0d6817d030e13f404a820d0a52097418e8230835b07d421d839701ba01940cb825711e206b404a82cb0f2d07d61cb801301ba005c0348065032e075c006835b073a0fe4225841d04f217aa0ebc443090602cc12485b4832f075c0fa8065065e01a400b800d00260d6c216834905a20a541458245032e1c7a14ac699048a1d920ebc1f503ad0a2e3fe8793052a1ffa0fac35b0026003400b81f5048e10b4120828a852b0b6c04c82f6832f026414a82db032d095e20683ba80cb0194123825700ca005c006801306b610b42f58241080a0a2e34a86c10e2202642ef425780ca07d6034800d06b6091c120870e80cb0194034800d06b6175c3fe406580ca075e00b800d06b61e4c12286c4832f140c2964065873a005c1fc835b00d207d415883e10516075c06f800d01ba004c1aa839704ae06b42f5822d0a6217fc20f82d100ca12c4242815f009a1672032c2d306ee0ba4188865b0c4e0b340cb85b100420192174c647090a057c026859a85a717bc18885e485a3) (q (ReplayFast.packedGroup 6 0x53404680f482cb0a540d541618f8a026c2a9855f03aa152a0a6c8b7010904fe2d385a508ea164a064c02300ae040409e827b0002032404a40f18aea11d42be40c9843a092405985530a92156403580f10abe07442a781a1019103c61cd842f01c101ae3d780f10db9001e0358006827b0f1c04ac10100ae025209cc01b080224941228666826f1ef43e082f904821fe208ec28f051a0b52085c337066a090440241018002003405fc02300a502e605f80b881f3166417b85970b2903de2b5856d0ad103d62a8855d0abe06742a940eb84f60ed4191823681b7157c29d8556817702ec09f40d58bb618d4328846b0c65034613d8823035903261b9855c81870d04029836d0b22053c2bb40c18ce609ec20b813d076e20da05cc725100502be4848598813b16442bf814d0aed01ae03581c30b1101ae2c381cd0b19008e0008023002e02ca02ac76705061da2011c06b00aa008a035c3c904f604e4035844b0a0d015602b8001001a00041e4809d07420d6406d80c10192015204ec1770bc203d4048c16300ab057c09d804a8047024c02b824900aa1ef41e4827b017204ec0118507116a13e40df809d0122086a04ec183042e031c2f8808480e30a5444f851e80c7193c325846f0c610156202800100c6015c04e827b00aa003406280af02ca00041e4804b018203aa031c05704f60154035809d015e05941c183c9063619cc00088c301f2018c03880f701ea243c02582c1120e0cb41de845304360582038c001079203541d04063861e0f2400083a104f601ac0388855018605dc03182c100ce038407b804b063a02e42aa85450ab2153c080819907da13fc26880d081f30f2400083a1015e059413d80c501aa03dc07a804b02ee03ae2a380b90381035607085e101aa058a035c00100d601ec07b804a8137241439f809b0ee103a615e832c816f02dc0e382cd0c46070c31540bf848e090438a409d80aa0f2400080570166027405f80c101ab003402540c186b2036c0648162817f0ddc1d0409d80ae02cc124809d00aa09ec000800d0173012c18e806b0a9e07640e1855f0842154203dc3c9027201ea05bc209037a071a04ec2470dba024e006800080f722d40fe815e80d70f2409c88b503fa058202ac05502ca02bc02b806b004700041e4827b027622d427c8507040e03a433980c108ae218c05f832102be17f40d3816711da21c4011807b0f8901ae02a806a812306fc23e807b839216fa035c13b0a0e0f2413d88b5040e031c03585fe80af005c000405580020f2413d813b116a13e4283820701d20e0c18d8673017a02e407a815f042e069c1a088cd00aa005c12480b300460e542434055804a207c123805680470924059836e8003008c02a86e300aa00042424077888e0e9a000c0150001015e120870680ab000400a80230077091c48a400180761ea401d807100021f52016c88510d5001e2b88573037615d2000c03b004603e401680010d321d94077805506c203ec3af80570e66013400e853d119600643b4873b04ea001a02bc03b00ad015601d800100ee00b407c876500761ccc3de802302fa1d1434c88cb0ed206c403d80550431015e335866904c6042a000c02d0076008c00083610892122407d805700ee01341e08563023a19ec336860280ef00b402b867304c6188417182e510460c7a02bc0f900761f22000c05700761ef4016817d0046232c000812501de1acc369872101221612000c03b005a05f43de800100ee1ef40928091005e127c25e80d50692061a03bc12500ee12f424f802f003203aa03bc0cd01a605ac00c8782800300b402b803b0f7a04940be80f90f4a1df4048802f092e000446587fe80af00ec3de8125005a008c02b84890046015c07d85630046014c02bc67305fd00b607c803b004604dc244802d0d321d9c3b2875f00ae1ccc00e80930e8a01dc20287688127098444b876904ea140202bc1370046014c20b82a9004604dc07d803b0912014c2b3402d826e008c01680fb009a00ec24481150ac500b6011803b022a1b8c01d87d702d2015c011813701f600ec244809d016e00ac24f84bd04c2188416c879f01260a841e387b9080a1fd4199802d0526098424a80d48543024c015849d105e127c25e8261070610143fa82a10f722184216839f069223ea150c38308860d141cf409d80761ef404e85b3003202c20b4c023026e0ec4095805704c2225c07d803b091219cc0b482a1078e20f43dc833306d90aa61db89228543098444b87d880af008c09b803b01f21fc4386811d0056127c24b84c709460a843be801d00ad0a8601d80230fe202de1d8812b107901de01a80b7094a12dc03b821980321cea09bc03b01f204dc3e486730792008c02581690032086405882578492156a0b4c26104f60e0c18d84c911160e7c11583fb04660d94442413784f60e0c1e4831b0ce600ec0b4813b06ca141c45a82070bfe0c9403580c70f920aa444540f980761d4425a80230dc600ee11d80f900761d2a085c62105ca0b8c18f403b807605f407c8023048e1b3412086f102161aa409b84050de504de16f80b70972006435e410b8216198c13184010c42232c17282e30de622ac22280190dee1af419a8458821709a446586f281f3008c038824701f21a5c332803b0802042c37d8893093213c4465824111ea1c2c14283670e31) (ReplayFast.packedGroup 6 0xff412c8387070a01dc1168849046219f2008c0110012113c19a840104761ddc33786df0f1600d41fb80a311be004c2ec80f306be22fc2e981ff02f2032c313806700b216c2064c0b708ca00041a080c881bb0cd423287d10e9e113c13280d18846193a064c33508ca0324062875700120352064c33508ca03143e840b7800202dc06880dd01921eda06ec001004a032406a40db850a02fe13e844f04d20cd405f40d584861baa068c0b700021f44064c44f04d20cd411d827d050a02fe27780bf075a13a409583630a0e0c3411b40b78482032405b844f04c611940688001011e1eea068c50f06f609a419a87770266205c2db40c9866a11940008341016e031622780c38c9e2364421807d0c2502de00082410fa101e608f807880db052409780b7020a18f40368149025e23f430e40c19112146a05fc27d066a09cc22784f309de0eb428684e906c616dc11b824d056502e62118610811f108c04740b78c3a236430c40af870204cc20d8112813b193c46c8630806b00d404dc4ab04ed024e099824a8123119c307408f82321842046c57902c2164a042c1030c5901fe4058333101901f6230845b02fe0f5c3a3407b867e10ca02ac15700a901de20782fa80e3045c1dd406984c6076a032c3ef04e1015e13983b280ab029c0fb40078332178a000c44d0ce6001c02a800100ae0cf41ac83fe80ab0004003838300ae098c19e827b00aa0e9a02bc18d04f60e0c0c88823063623741e4814080ab19cc4414007800200340034023804601a4257403f817a0e72016c64b00fe1932003c405000e00b42e183410002004c02b803f0002001c01685c304f60e0c09c8055074e10ec0f3845f010a038202ac00100ca001c02b802d00ee00fc2e1827b00aa062c15540558002001c01685c3007e0d6415a805700ee0134062805510d60a1c03d807100f902160d1808c80fb036c1898395101d01ee2ab8071802e0f6202ac057009a0004003802d119e170c01f8359056a0d6c1a481b9075602240ef886b050e01c4011807b03ae01a402a830505260a5416b81a50352056c04d80f680e3168c2cf85770b1e16842de83e502221ee202bc03f000e09ec1c183c9041e084c339831b00e100fe003802d0b860d04016807d00ee000400385c304f60e0c01f87b9010a0e8c1d384470876015c43582f3051e0dc408e81a902e603840f4823700260edc04780530a990216016807d00ee00fc0008007005a170c1ad80b880ef0004003833d070621ac06882ef05e204e444288f100ed00fe03e8001000e00b42e1827b070602141d183a7088e10ec02b886b05e60a3c1b8811d035221fc11b8013076a0244029803e812301344328909068e11e42d64085800201940008017005a0004003886b00fa02142ff828f05e6037c21581ea810b014400980ad07b2157c2ab84770aa501f6000801300f901a63f3806880fb00b443b83c900020374048402d84f60e0c016839b0636001c21d844700020cf409c83e3057608c202bc659082a0382016c001000e00b41e4807d02e2024c2408383005a0f24000800700fa024c0ee81e5078e19640b883990ce6015c132825304f60234042805307b217ea04dc46d029617242be4093805a0f1c03e865907920984132827b01260ee41da8539046e014c04d83150139026e011807b0216026c078857a813b15fc2bb81030b1d024e01683c7068200b40008007070609ec33983c900fa05c404683c70cb2099404987b90046030a047c08f0e92022c3c34093854603542c1807b09c2053c31a84730c8501f6016839907920f1c00080e1108a13dc01683c706820e0c13d802d0ce60f240008399000e03841e381eb0a7202340c081ef02ca211402b826500a602b4057807d0f72050c011809c811b211416880ff01ca038c1e2407b80f60ccc19b87f4805b00041d080df005901ee3fb83350fe500b6000826500ae01ec09c800707420d6413d838306360cf405b820d005a023410a8070811b014c10f853903da02342e98417077a248a016c38304f602dc106826500f6000400381390636039c04982150059024e0298341012502de1328001000e015c09c83a104f60e0c18d81ef03d602b40d988f10576147a059c5a50b52119c2d340b18c9e193423586308137043c02a407b80020e8406e807a8127167401185a908d2169a046c0ad03be041a03dc29504f6001c03d867307060c6c132802d04260242016c8af0329001e00380130001008e1ca87de800f00040068001000e0d64011833d0706024c339839900ae034401680b1084e001c00080df00ae02340038093072e0e641e38023071602fc43581b7016e1ebc2a9854b029e03d41f985488127024c02b80b2812b164c20f85a6812702fc02b825680ff119c327403f84f600fc10180c0800f024c000813d01f2008c02b810104f602541cd841d00362104435842d01920adc1c1809b011202c403f8829000e04da04dc095004603244228057020203e41cd886b027a09ec20e884101d6059415b809b02ce02342a9855d08de15820b3c057020204f401180c9056e03e404a827b07361074420809b108a21ac0758165070620a41248341055e154a04dc7c50136154c2a781cd0a9505360a6859282c307342c5414d8b4a11bc2d440f980ae02cc011813d0192059415b805702020e2c0b080f909f2)))) (q (q (ReplayFast.packedGroup 6 0x1c404ac01b0d1d024e0c382a5045e0d5c38b404f881e013a048c35306ae0a9413082e9118e22aa047c2ad0141016e3aa83350eb100d601a805a811b018c1da8413086d0216029872280ff09841c3887508c500d601a823a80d708b438d403580aa005402a8247010a101401a868d05ea212c41986e704d2226201ac07f0276204c05e8019006a1b9c03586ba806b20cc34d8269006a23aa042c055048e10143758833003209ac34688ef0d7501ae03588d480ff005403f80830d1a1ba4330801b0db1020e00086ea80ff005434684051066006400d807f012609ac47786a280ff09ac47786bc80fb1bd403bc381082101b613083571122132201ac03509dd01ae1988269092e00d6274803480cf149c24b886c80cb1314413405f82d6025c02f4039813600e2031c3d300020f4202bc11f02a5014608f809702a5000e028800300ae016e12386da80af000c028800f04821ec2028c0030f65013e20682348007000c37e87cf00a2000c37e804f00ab091c36f4051801a002437e80030e9e1e9c449849f0b8a1efa027c0030dfa1f22001c015001e000c029801b01f620c42b3404182420d52001c015001e000a016c1f306f1000e001802d113900d62ff83170a0d000e3ed8015006a013c007875100a6048c02080030ef1010613e8041025620ec371404f801e140c21f4045805609bc24b400384ea000a01ac0350f6900f61368002806b1f6401a8009048e1b9a01ac7e50fb200d41854037830e147449140358fb2003c01a82470d3500d6007802d80a6048c2bc401d869a03b425f400780220054232801d000e00d4224802d089e013a01ac00108ca00dc2278034806f001c016c0010fb900760088015002219cc000802d089e00dc022803d0816007201ec4650cba11dc239863d00ae196a01bc02d089e1194000803580460112016c0110ce6001c0008685005a007403f402d802200041d0860906b6174200ec2a504c21414469400780220054016800108ca001c421801d00220d04224801b001e087407d8053029a159c32c808d00d500b60088015066a167400e8011001e014a003c011002a08b4000833500b6113c022801d00220984232800f000e014c05988d908ca04fc03e8094803b007419a8011044e1194000805b089e01141a082f50036003c152802d108610e417e83010c8a00542ec80350cb60f9c01e81750c4e066c02e829909f612440b781c5006d00f600084651086004413080b90c7a074c2d4800f009608b401e82470e1100f60c3827d0b9d00b6008846504c20004211801108ca0984000865d00a216a431c81590c3a0e94016838702da040c317403584c2211c1588055006a012c2e7803d02bd016e0008011001e0162016c4650059016612386ea80af0f0c15a835711a5015642382b102c501461138659059e0b2c16380070c4e16c43228649047a0fac02d404588ca030a003c07d0cb20b3c1658035058e189c2d8864507e619242f78021000d00d6165822a805b183404880b8803b0cd41c58401002209841138465000206e4211802d089e00741a082f50892143c47982a50f1e19741ab83fd00a219141f480a70c72139c0ef86270c5e1064218853509a6135c03282970b620a241648648805b004413084650002108c19a8401045a00b4224850f11e601143c785af06ae003c15283fd08fe02a402886390166056402580351122010c48081fa80a310241638291112100b6008826108ca00042118341066a1674304846500a2084c0ac861b00aa00b40f0808480ab0ad427e83570741014619a84650162018c00d88470cb2179c31280cf0f59011e097810f11121332022c449005a102413184490a1e1e3c18140118022135201bc16d0c5d00c6017863b092d0076232809d0c9e082442181050c260fd40af40118022119400087dd089e011400e87b3006212c4036403184c619d4339800100b21d4408780b8803b00443e4804504c600043ee844f08ca011c02880090dc600c43bc801d00021f741c0803680a3119400087dd089e0114023804f8ea21ef41318001011d011e1318223000219d433984490a1e23cc02c805501720dec1c38751022a1e343d488f1051602941fb824f0ef2009447c403186d2011c009843f0062028c033404588ca0d040118001018a1f7201ac8230d05004619a823b006a01dc01a844f0476013c0088149066a1194000804506820144041820b0eea04c447384f309de143427480568107052410e863d10fa04142dd80830c5218640988108808b099423280d0806b013c0088149066a100423280010fa219dc01a80b700b208743e1820b008a164a05bc00106821674022c04501a900d6000867702920cd42008465006a016410e87c304161dec0a48145025a186201ac14908ca0d0401a859c809f00440008269066a08ec027860500ee1d5a027c14904d20cd4232804f050a13c424c88870eae1cc422781310b5204142c04077817e239a033c02504fa105c2288319026a236c0c180fd02c5004612080110f61016628780a911820ff2028c4ed006b0024028401180020cd405b80c90fa2113c131840108ca004406e836900b2011c01a84230c2200c40518301074a16bc32e837b0852142c31782df03961e8202cc269066a036c3b14011800202dc06487d104c611943a78423002100d628788f30152) (q (ReplayFast.packedGroup 6 0x12032c005033e02b202fc6010bea07e442b88fc8063043c01840478906004201ec44f0c0d00ce41183530a3a029c1b583dd0a0e062402f80c6805f0a94048822a80530304046401386d211c2007c2810009003604a80350082004c03b400b85020baa004c00f000a032c0028025006a0254005805b025e0e0400580930012003c002802500e624641318889008e146c01685b7089217cc03b400b801e001404c800901261174044800d00520252004c009001e00bc0668033021a002c01e8065012d002e017800f00b200cc066800b103221e4035400b8016022a019c005004a00d2017c005004a00d402c800f012a00cc04980cf00e600bc24b863b00ed00be087802f016e022a067c093021e001405e82ed0056127c26384a9035e021a019c009011a02540078059021e0f840198073006201da019c3e1021e10141fb8033087d032e0008099923201ca045c09900e100ee046808b00e10016002803a819302fc03940c5802a01ca061c25b070a0e1c1c988fe800b0014060c01500e600243bf40758326061403a82d2800b001404640b984f203a2034c069112100160028095018202e4006804e8173091405c8072818317a402040b9817202fe007804e817302e425284c3000a006c04a888f008102e60028511012902de00b804080970da421f403385ba00bc250822480532064020401384e6073a002c013000a003c202804f047e10fa010c01b008100160098019016e000400980b900e2013c03b807d0b820fdc002809d0132016412f82a509b6028c216838e800b01dc05b80330172001402c80270096000403e82db04ea028c29f8066800b01dc05b80b9009e000403e8071006600a424f84bd0b820fdc00980bf013604a404d82a504be01c400d822b00820d24002816b0042036205fc02700020294051831c8173003c00940b7811a0054009c07300261dfa059c00100f902c602e80728027002c0008073048a004a02ec239087d004e039807d002602c4038834b0082049c42d80cd00b902c602780938012023202ec38d0a2a12ec26f80d700ba0d42009c01300e601f41a5837f0236206a009c00d0026024a057c3f104b902a61a6811711f5023e04d809d0bf1001e187800680c3097c047405f84c21322002c125032e127c24d84bd095a018428c800500bd029e0c7836b046500e601c8328805b00b425840a3805a0a6a050c02d0e510276016871c813700b43de4097805a1db204ac02d0fb9024e0168698811b00b43a84085805a1a1a041c02d0ce901f601687da80ef00b43ec4073805a1f22038c02d0f1901ae016880080b700b43ef4059805a1f5a02ac02d100d01460168808809f00b43714041805a1ea201ec02d0ec900ee01687788073051c19340358f6600b6120802d00a200d401d8039047500ee120803a806b090401a804e807700d402d402d805a000402a4035806a0034120805104da00b4000803b0fa201dc3d3402d848200b401d87ce805b090401a800d00b2014401d87a71126127c24784bd099e145c11d803d00b609f41198363024617141c8883d01da0104016815480b700ec3bb4059807600d402c80250f61016601d803d0eed013e01d80350f6200943bb403d80a200f401a800d009d015601d87d0809f0904027803b0f61013e1208051009e015401d822100b21f342e2845509ca1f4c3e883cb0c15016601d87a680ab0144013803b03e901461208051001200d2028c03b0e9d013e202823a809b03b4188403b801e00d61208055048e08b4370803504d2091c20286e6806b08ec0278241006a013401d802702920e2c13d878900a2097c15281870032101400d822f0a3e08cc27a82bf06ca14ac19788a706ba0b5c18384eb07b601d405581a5011a000a028c07100a1013e0278241006a0134116803b048e016403586b106560dd4039405980b2016c026803b048200d40388187069201ca038c247080a0fe2027c22d048e1b840268027009d016e123805104d609a413384050e5501461208035009a13d401d404d848e005404a803b0482007401a403b84761304123803b00260054038403b8076091c02d801b048e020c123803b048200d40a4804d00021a9c098814500a215ba02dc241006a0004357869512361c4a01dc05b002a00ea038c24100021c4c01a812f0de2209c0868835099609040a8803480b7091c3748001009f0904027803480a3043c086868e8073030401c404f8292021201cc26b075e248a01bc20b00a100d601c82470df2005401c82470d221be401a80010e060dfc26c8070806b00e4123804f045a1bec37c8035006e1bfa027c039048e1a4437c804f00b601c600d86ec80b7091c01c80010cc21c0a027c039048e1be4382801b0072091c355826d0d2201dc3764037806e0ec201cc2470dbe08ec00a82470072006c34680010dd2198436c40398ce600d412386e50072013c353827d1046024a027c25f054a061c202801b0d4e248c2ff83df057e00dc43d83430a0e06040c488a7018e0b9c26d88a104360f3c0af40398ce6091c01a86e504da01c401c82a5030e006c117804f00b602441ab835311560cbc446843904a2022444c405b80fa1cba01cc25f0cbe1a7434f8133054a061c2028741003608bc34d86a100b61a3c4558039015e10e434584db0d2501c6123807106fa1baa038c69f0266) (ReplayFast.packedGroup 5 0x16a011c009006a006c1d0817b0136012400d8023017d01260158017008203b42ee4007818202340038009018200d41318307054a1b3a003c0070012030401a80510692016c024802b0136047c1498073004e138a028c00704c60e7c4698387070a0a7c153867307c601ec04240358882016c01a8007001f000422082630ce6020c03b800505c2003c15c8068806b10e422080010672116c01a40378056016c0468017012a04bc01b4035804a00b403b80950eba016a00fc01f0069008e00f8022805f0984017403984aa030a007c00f0071013e028802a8077002401d40278012027200cc00f109d005e0388009818202340158017003201cc122801900e6013c004810f004e08a2028c10f0119012e02180c480930a7422083888027004c02f400d80260032002c4250009002e00580048007004c001402d802600b2022c8b30009010e00986fc807f105c00240358026014a019c01300c500ae0098034804b004c10e4023802603ea00ac27d0009004e002804b002a01f400080130111005600a838b014600ac002849f097a0094027824500e602a40104013800a248c01185ff0576101413e80130ce6098403f888b0066061c05788b6804f0d3c0204015802a0232011c089000a0054011809b004a013c00c801b011a01c402080a101de03340b580d3097a127c0474023802a02340448023003600140008025009e024403e40238046009c04b82e70112001413e818711a2006c0244027800a008c05282e7004a098c224847f05860a9403985ff03e1008e0138023000a0bb405e804500c20014035809f05da02f4140806f01720cb402882c7010200fc032863902ba010a035c00505da02f404081e3010d01861008086804701141a0802300c2025c02c8005008a016c03b809505b6113c139864f0a860c2405a8381080501860028045020a16e4283804a80a30014022836900a101160028045067e00940358073054a018403a800500d601cc022806d087a10d4339809711be061c458892280db01141738067011101ae035800480cf0a9412f88a080ab248c00240458112011400a806d011a001408d8025009e00ac24f84bd01520102022c0050126019c09d80130ce601142ff829501760afc108890f02bd011600a808d000a019c0368025009e011411f8054808b001413f8001087e01dc051804480db02cc033c09901260054036808d003201f404a805900ee09cc16d808b01461504033406d800a024c00982610ce6025c13e85ff057601fc03683a28133101404bc04b0009024e1e6807d000a0094027801b0123124c0204015802a0226002807300d700943bf40138026))) (q (q (ReplayFast.packedGroup 3 0xfdc183807304460e04246400f800a00042208843001d002e003800b07aa00ca007c02b01820234224809b023e000402d800f005a009401e80948017098c00386730072097400a82a501610016003867304c600141708339003200e2003c01100b6000404a802b01820234087812f0046004400080070892098c02380130bea002c10482050e85008e0208001012a01340154011800e030419f87ed007611240da82630f1e0e941d088a100ce0e1c1c28349052601cc42483050bd9001e0038035000200ac060809b011a01dc04a802700f204bc1fb8057006e082445d833b09160b140224007800e0c3c0118011067e) (ReplayFast.packedGroup 2 0x14003801f047e000c21f400580e600140214003800a00fc2028187000622e402a400b800a012a003c00500860322002c007000a0cfc01940058106002400582e705c60b9416c80070ce600e4060800f015611ec002802f00e50016002800104460032007c00f0182023400b804f000a01dc000809505ce)) (q (ReplayFast.packedGroup 1 0xc0028073002e016406080010052013c04a852f0036127c1df8040800b000c02c8009008600040148095011600140188076800b101402e40038016) (ReplayFast.packedGroup 0 0xac000807d000a01cc00e80208003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13613 : (runProg 6 (evenMask 217) (s13613,get4 s13613 0) p13613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h66 h80 h85 h86 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s13613 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7746 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1592 91),(R u121 Z2981 121),(R (R Z5460 u56 56) u86 86)⟩,⟨(R (R Z666 u69 69) u73 73),(R u101 Z1999 101),Z3299,(R Z6540 u104 104)⟩,⟨(R Z1041 u116 116),Z2371,Z3743,Z6824⟩,⟨(R u91 Z1380 91),(R u37 (R u21 Z2716 21) 37),(R (R Z4822 u8 8) u56 56),Z7177⟩⟩,⟨⟨(R u36 Z161 36),(R Z1658 u80 80),(R u121 Z3138 121),Z5596⟩,⟨Z704,(R u108 Z2145 108),Z3380,Z6730⟩,⟨Z1110,Z2418,Z3824,(R Z6858 u104 104)⟩,⟨(R u91 Z1424 91),(R Z2801 u86 86),(R Z4887 u8 8),Z7343⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u52 (R u36 Z1830 36) 52),Z3198,Z5751⟩,⟨Z770,Z2214,Z3517,Z6754⟩,⟨(R Z1195 u85 85),(R (R Z2485 u80 80) u104 104),(R (R Z4355 u56 56) u86 86),(R (R Z6917 u16 16) u80 80)⟩,⟨Z1504,Z2855,Z5115,(R (R Z7439 u16 16) u80 80)⟩⟩,⟨⟨(R Z485 u2 2),(R u101 Z1937 101),Z3262,(R (R Z5970 u16 16) u80 80)⟩,⟨(R (R Z931 u81 81) u86 86),(R u101 Z2304 101),Z3637,(R (R Z6784 u16 16) u80 80)⟩,⟨(R Z1251 u86 86),(R Z2593 u116 116),(R Z4767 u8 8),Z6986⟩,⟨Z1530,(R u121 Z2944 121),Z5370,(R (R Z7474 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z7775 u104 104),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1606,(R u121 (R u91 Z3029 91) 121),(R (R Z5490 u56 56) u86 86)⟩,⟨Z671,(R u57 Z2067 57),Z3313,Z6713⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2379,Z3752,Z6830⟩,⟨(R u91 Z1387 91),(R Z2748 u85 85),(R Z4827 u8 8),(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z1737 u2 2) u38 38),(R u121 Z3149 121),(R Z5659 u56 56)⟩,⟨Z717,(R u108 Z2157 108),Z3388,Z6734⟩,⟨Z1115,Z2430,Z3860,Z6873⟩,⟨(R u91 Z1428 91),(R Z2805 u86 86),(R (R Z4900 u8 8) u56 56),(R (R (R Z7403 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z385,(R (R u36 Z1840 36) u44 44),Z3204,(R Z5834 u56 56)⟩,⟨(R Z774 u80 80),(R u108 Z2256 108),Z3525,Z6763⟩,⟨Z1201,Z2541,(R Z4752 u8 8),Z6931⟩,⟨Z1508,Z2889,Z5131,(R (R (R Z7445 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R u91 Z548 91),(R u37 Z1960 37),Z3267,(R Z6070 u104 104)⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z2313 101),Z3663,(R (R Z6790 u16 16) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2641 u116 116),(R Z4796 u8 8),(R Z7011 u104 104)⟩,⟨Z1545,(R u57 Z2952 57),Z5401,(R Z7504 u104 104)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1641,(R Z3075 u44 44),(R (R Z5505 u56 56) u86 86)⟩,⟨Z679,(R (R Z2112 u73 73) u97 97),Z3339,Z6719⟩,⟨(R u21 Z1099 21),Z2388,Z3799,Z6843⟩,⟨(R u91 Z1391 91),(R (R Z2779 u38 38) u56 56),(R Z4852 u8 8),Z7242⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R (R (R Z1813 u67 67) u97 97) u100 100),Z3183,(R Z5734 u56 56)⟩,⟨Z722,Z2168,Z3433,Z6739⟩,⟨Z1158,Z2437,Z3874,(R (R Z6886 u16 16) u80 80)⟩,⟨(R u21 Z1455 21),(R Z2830 u56 56),(R Z5053 u56 56),(R (R Z7424 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u101 Z1889 101),Z3233,Z5850⟩,⟨Z901,(R u108 (R Z2270 u100 100) 108),Z3564,Z6769⟩,⟨(R (R Z1224 u8 8) u56 56),Z2560,(R Z4756 u8 8),(R (R (R Z6938 u16 16) u80 80) u104 104)⟩,⟨Z1513,(R (R Z2910 u104 104) u116 116),Z5176,(R (R Z7451 u16 16) u80 80)⟩⟩,⟨⟨(R u108 Z600 108),(R u37 Z1970 37),Z3274,(R (R Z6316 u16 16) u80 80)⟩,⟨(R u52 Z1008 52),(R u101 Z2322 101),Z3690,Z6796⟩,⟨Z1344,(R u52 (R u36 Z2657 36) 52),(R (R Z4800 u8 8) u86 86),Z7026⟩,⟨(R u27 Z1554 27),(R u121 Z2973 121),Z5415,(R Z7644 u104 104)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1654,(R u57 Z3112 57),(R Z5538 u56 56)⟩,⟨Z689,(R Z2139 u44 44),Z3373,(R Z6723 u104 104)⟩,⟨(R u21 Z1103 21),Z2406,Z3817,Z6851⟩,⟨(R u27 Z1397 27),Z2791,(R Z4858 u8 8),(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u52 (R u36 Z1821 36) 52),Z3192,(R Z5747 u56 56)⟩,⟨Z761,(R u108 Z2197 108),Z3446,Z6748⟩,⟨Z1183,(R u108 Z2462 108),Z3881,Z6906⟩,⟨Z1500,Z2841,(R Z5090 u86 86),(R (R Z7433 u16 16) u80 80)⟩⟩,⟨⟨Z471,(R u101 Z1896 101),Z3257,(R Z5869 u56 56)⟩,⟨(R Z909 u2 2),Z2276,Z3616,(R (R Z6779 u16 16) u80 80)⟩,⟨Z1235,Z2585,(R Z4762 u8 8),(R (R Z6945 u16 16) u80 80)⟩,⟨Z1518,(R u121 Z2932 121),(R Z5189 u56 56),(R (R (R Z7463 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R Z643 u5 5),(R u101 Z1995 101),Z3283,Z6354⟩,⟨Z1032,(R Z2353 u38 38),Z3710,Z6819⟩,⟨Z1357,(R (R u52 Z2669 52) u56 56),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R (R Z7074 u16 16) u80 80) u104 104)⟩,⟨(R u91 Z1584 91),(R u121 Z2977 121),(R Z5432 u86 86),Z7691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7747 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1596 91),(R u57 (R u27 Z3003 27) 57),(R Z5461 u86 86)⟩,⟨(R Z668 u69 69),(R u101 Z2000 101),Z3302,Z6596⟩,⟨(R u21 Z1044 21),Z2376,Z3746,Z6826⟩,⟨(R u91 Z1381 91),(R u101 Z2729 101),(R Z4823 u8 8),(R Z7180 u104 104)⟩⟩,⟨⟨(R (R Z162 u2 2) u8 8),(R u37 (R u1 Z1666 1) 37),(R u121 Z3142 121),Z5606⟩,⟨Z706,Z2150,Z3382,Z6731⟩,⟨Z1111,Z2420,Z3825,(R Z6860 u104 104)⟩,⟨(R u91 Z1425 91),(R Z2802 u86 86),(R Z4888 u8 8),Z7347⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u36 Z1831 36),Z3199,Z5752⟩,⟨(R Z771 u80 80),(R u108 Z2250 108),Z3519,Z6755⟩,⟨(R Z1196 u85 85),(R u121 Z2516 121),Z4671,Z6921⟩,⟨Z1505,Z2856,Z5116,(R (R Z7442 u16 16) u80 80)⟩⟩,⟨⟨Z512,(R u101 Z1939 101),Z3263,Z5976⟩,⟨(R u91 Z967 91),(R u101 Z2307 101),Z3641,(R (R (R Z6785 u16 16) u80 80) u104 104)⟩,⟨(R Z1253 u86 86),Z2594,(R (R Z4784 u8 8) u86 86),Z6992⟩,⟨Z1536,(R u121 Z2945 121),Z5372,(R (R Z7478 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z7806 u104 104),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1621,(R u121 (R u91 Z3038 91) 121),(R (R Z5495 u56 56) u86 86)⟩,⟨Z676,(R u121 Z2093 121),Z3316,Z6715⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2380,Z3754,Z6839⟩,⟨(R u91 Z1388 91),Z2753,(R (R Z4834 u8 8) u56 56),(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R Z1759 u97 97) u100 100),(R u121 Z3150 121),Z5661⟩,⟨(R Z718 u80 80),Z2160,Z3390,Z6736⟩,⟨Z1148,Z2432,Z3861,Z6876⟩,⟨(R u91 Z1429 91),Z2806,(R Z4901 u8 8),(R (R Z7408 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u37 Z1880 37),Z3207,(R Z5847 u56 56)⟩,⟨(R Z775 u80 80),(R u108 Z2261 108),Z3545,(R (R Z6764 u16 16) u80 80)⟩,⟨Z1202,(R u52 Z2553 52),(R (R Z4753 u8 8) u86 86),(R (R Z6932 u16 16) u80 80)⟩,⟨Z1509,Z2894,Z5136,(R (R Z7447 u16 16) u80 80)⟩⟩,⟨⟨(R u91 Z557 91),(R u37 Z1961 37),Z3268,(R Z6072 u104 104)⟩,⟨Z1001,(R u101 Z2316 101),Z3666,(R (R Z6791 u16 16) u80 80)⟩,⟨Z1324,(R Z2642 u116 116),(R Z4797 u8 8),(R Z7013 u104 104)⟩,⟨(R Z1548 u86 86),(R u57 Z2953 57),(R Z5408 u56 56),Z7522⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1643,(R u108 Z3097 108),(R Z5506 u86 86)⟩,⟨Z680,Z2117,Z3351,Z6720⟩,⟨(R u21 Z1100 21),Z2392,Z3810,Z6846⟩,⟨(R u91 Z1392 91),Z2781,(R (R Z4855 u8 8) u56 56),(R Z7249 u104 104)⟩⟩,⟨⟨Z300,(R (R (R Z1814 u67 67) u97 97) u100 100),Z3186,Z5735⟩,⟨(R Z723 u80 80),Z2170,Z3436,(R Z6740 u104 104)⟩,⟨(R u21 Z1164 21),Z2438,Z3875,(R Z6893 u104 104)⟩,⟨Z1483,(R Z2831 u56 56),(R Z5073 u86 86),(R (R (R Z7426 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u101 Z1891 101),Z3245,Z5851⟩,⟨(R Z904 u2 2),(R u108 (R Z2271 u100 100) 108),Z3566,(R Z6771 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2573,(R Z4757 u8 8),(R (R Z6940 u16 16) u80 80)⟩,⟨Z1514,(R (R Z2911 u104 104) u116 116),Z5177,(R (R Z7452 u16 16) u80 80)⟩⟩,⟨⟨(R u108 Z611 108),(R u37 Z1972 37),Z3276,(R (R (R Z6318 u16 16) u80 80) u104 104)⟩,⟨Z1016,Z2325,Z3694,Z6801⟩,⟨Z1350,(R u52 Z2662 52),(R (R Z4801 u8 8) u86 86),(R (R Z7053 u16 16) u80 80)⟩,⟨(R u27 Z1558 27),(R u121 Z2974 121),Z5417,(R Z7661 u104 104)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1655 u80 80),(R u121 Z3132 121),(R Z5568 u56 56)⟩,⟨Z690,(R Z2141 u44 44),Z3375,Z6726⟩,⟨(R u21 Z1105 21),Z2407,Z3820,Z6854⟩,⟨(R u27 Z1398 27),Z2793,(R (R Z4879 u8 8) u56 56),(R (R (R Z7299 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z334,(R u52 (R u36 Z1824 36) 52),Z3193,(R Z5748 u56 56)⟩,⟨Z764,(R u108 Z2198 108),Z3491,(R (R Z6749 u16 16) u80 80)⟩,⟨Z1184,Z2464,Z3882,(R Z6909 u104 104)⟩,⟨Z1501,Z2849,(R Z5091 u86 86),(R (R Z7434 u16 16) u80 80)⟩⟩,⟨⟨Z475,(R u101 Z1901 101),Z3258,(R Z5870 u56 56)⟩,⟨Z924,(R u37 Z2278 37),Z3619,(R (R Z6781 u16 16) u80 80)⟩,⟨Z1236,Z2586,(R (R Z4764 u8 8) u56 56),Z6949⟩,⟨Z1520,(R u121 Z2934 121),Z5191,(R (R (R Z7465 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R Z644 u5 5),(R u101 Z1996 101),Z3291,(R Z6464 u104 104)⟩,⟨(R Z1038 u116 116),(R Z2354 u38 38),Z3715,Z6820⟩,⟨Z1358,Z2700,(R (R Z4810 u8 8) u86 86),(R (R Z7080 u16 16) u80 80)⟩,⟨(R u91 Z1585 91),(R u121 Z2978 121),(R Z5441 u86 86),(R Z7733 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7754,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1597 91),(R u57 (R u27 Z3012 27) 57),(R Z5462 u86 86)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R (R Z2035 u8 8) u38 38) u56 56),Z3303,(R Z6624 u104 104)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z2377,Z3749,Z6827⟩,⟨(R u91 Z1382 91),(R u101 Z2732 101),(R Z4825 u8 8),Z7182⟩⟩,⟨⟨(R (R Z192 u67 67) u100 100),(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),(R Z5634 u56 56)⟩,⟨Z707,(R u108 Z2154 108),Z3384,Z6732⟩,⟨Z1112,Z2427,Z3830,(R Z6862 u104 104)⟩,⟨(R u91 Z1426 91),(R Z2803 u86 86),(R (R Z4898 u8 8) u56 56),(R Z7354 u104 104)⟩⟩,⟨⟨Z380,(R u52 (R u36 Z1834 36) 52),Z3201,(R Z5813 u56 56)⟩,⟨(R Z772 u80 80),(R u108 Z2252 108),Z3521,(R Z6756 u104 104)⟩,⟨(R Z1197 u85 85),(R u121 Z2519 121),(R Z4733 u8 8),(R Z6924 u104 104)⟩,⟨Z1506,Z2858,Z5125,(R (R Z7443 u16 16) u80 80)⟩⟩,⟨⟨(R u27 Z522 27),(R u101 Z1941 101),Z3264,Z5996⟩,⟨(R u91 Z971 91),(R u101 Z2310 101),Z3656,(R (R Z6787 u16 16) u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2632,(R Z4792 u8 8),(R Z6993 u104 104)⟩,⟨Z1538,(R u57 Z2947 57),(R Z5393 u56 56),(R (R Z7480 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z7810 u104 104),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R Z1629 u16 16),(R u121 (R u91 Z3040 91) 121),(R (R Z5503 u56 56) u86 86)⟩,⟨Z677,(R u121 Z2096 121),Z3321,(R (R Z6716 u16 16) u80 80)⟩,⟨(R u21 Z1096 21),Z2381,Z3756,(R Z6840 u104 104)⟩,⟨(R u91 Z1389 91),(R (R Z2776 u38 38) u56 56),(R Z4838 u8 8),(R (R (R Z7194 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z1765,Z3158,(R Z5689 u56 56)⟩,⟨(R Z719 u80 80),Z2161,Z3415,Z6737⟩,⟨(R u21 Z1151 21),Z2434,Z3866,Z6877⟩,⟨(R u91 Z1430 91),(R Z2827 u56 56),(R Z4902 u8 8),(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨(R Z402 u104 104),(R u37 Z1885 37),Z3211,(R Z5848 u56 56)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z2265 108),Z3546,Z6765⟩,⟨Z1203,(R u52 Z2554 52),(R Z4754 u8 8),(R (R Z6935 u16 16) u80 80)⟩,⟨Z1511,Z2900,(R Z5174 u56 56),(R (R Z7448 u16 16) u80 80)⟩⟩,⟨⟨(R Z589 u44 44),(R u37 Z1962 37),Z3270,(R (R Z6310 u16 16) u80 80)⟩,⟨(R u52 Z1002 52),(R u101 Z2317 101),Z3670,Z6794⟩,⟨Z1329,(R Z2644 u116 116),(R Z4798 u8 8),(R Z7014 u104 104)⟩,⟨(R Z1551 u86 86),(R u57 Z2955 57),(R Z5412 u56 56),(R Z7523 u104 104)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1645,(R Z3100 u116 116),(R Z5507 u86 86)⟩,⟨Z681,Z2135,Z3352,Z6721⟩,⟨(R u21 Z1101 21),Z2403,Z3813,Z6847⟩,⟨(R u91 Z1393 91),Z2784,(R Z4856 u8 8),Z7282⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z1815 u67 67) u97 97) u100 100),Z3187,Z5736⟩,⟨Z724,(R Z2194 u44 44),Z3441,Z6743⟩,⟨Z1180,Z2443,Z3876,Z6901⟩,⟨(R Z1495 u85 85),Z2837,(R Z5084 u56 56),(R (R Z7429 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1892 101),Z3246,Z5852⟩,⟨(R Z906 u2 2),(R u108 Z2272 108),Z3570,Z6774⟩,⟨(R (R Z1227 u8 8) u56 56),Z2574,(R Z4760 u8 8),(R (R Z6941 u16 16) u80 80)⟩,⟨Z1515,(R u57 Z2917 57),(R Z5187 u56 56),(R (R (R Z7453 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R Z612 u80 80),(R u37 Z1973 37),Z3277,(R (R (R Z6320 u16 16) u80 80) u104 104)⟩,⟨Z1026,Z2329,Z3696,Z6803⟩,⟨Z1355,(R u52 (R u36 Z2663 36) 52),(R (R Z4802 u8 8) u86 86),(R (R Z7071 u16 16) u80 80)⟩,⟨(R u27 Z1566 27),(R u121 Z2975 121),(R (R Z5427 u56 56) u86 86),(R Z7662 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1656 u80 80),(R u121 Z3136 121),(R Z5583 u56 56)⟩,⟨Z691,(R Z2143 u44 44),Z3376,Z6728⟩,⟨Z1107,Z2409,Z3822,Z6855⟩,⟨(R u27 Z1401 27),Z2796,(R (R Z4885 u8 8) u56 56),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨Z336,(R u36 Z1825 36),Z3196,(R Z5749 u56 56)⟩,⟨Z765,(R u108 Z2201 108),Z3495,Z6750⟩,⟨Z1193,(R u108 Z2467 108),(R Z3987 u8 8),Z6911⟩,⟨Z1502,Z2850,(R Z5095 u86 86),(R (R (R Z7436 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z478,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3259,(R Z5871 u56 56)⟩,⟨(R u66 Z925 66),(R u37 Z2285 37),Z3620,(R (R Z6782 u16 16) u80 80)⟩,⟨Z1237,(R Z2589 u116 116),(R Z4765 u8 8),(R Z6951 u104 104)⟩,⟨Z1527,(R u121 Z2938 121),(R Z5348 u56 56),(R (R (R Z7466 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z647,(R u101 Z1997 101),Z3294,Z6536⟩,⟨(R Z1039 u116 116),Z2358,Z3716,(R Z6821 u104 104)⟩,⟨(R u91 Z1378 91),(R u37 Z2703 37),(R (R Z4811 u8 8) u86 86),(R Z7129 u104 104)⟩,⟨(R u91 Z1586 91),(R u121 Z2979 121),(R Z5443 u86 86),(R Z7742 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z7770 u104 104),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u91 Z1598 91),(R u57 (R u27 Z3015 27) 57),(R Z5463 u86 86)⟩,⟨(R (R Z670 u69 69) u73 73),Z2064,Z3311,(R Z6628 u104 104)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2378,Z3750,Z6829⟩,⟨(R u91 Z1384 91),(R u101 Z2734 101),(R Z4826 u8 8),Z7187⟩⟩,⟨⟨Z247,Z1712,(R u121 Z3144 121),(R Z5649 u56 56)⟩,⟨Z716,(R u108 Z2155 108),Z3385,(R (R Z6733 u16 16) u80 80)⟩,⟨Z1114,Z2429,Z3854,Z6869⟩,⟨(R u91 Z1427 91),(R Z2804 u86 86),(R (R Z4899 u8 8) u56 56),(R (R Z7401 u16 16) u80 80)⟩⟩,⟨⟨Z382,(R u52 (R u36 Z1837 36) 52),Z3202,(R Z5832 u56 56)⟩,⟨(R Z773 u80 80),(R u108 Z2255 108),Z3524,Z6759⟩,⟨(R Z1198 u85 85),(R (R Z2537 u81 81) u97 97),(R Z4751 u8 8),Z6926⟩,⟨Z1507,Z2887,Z5127,(R (R Z7444 u16 16) u80 80)⟩⟩,⟨⟨(R u91 Z544 91),(R u37 Z1959 37),Z3265,(R Z5998 u104 104)⟩,⟨(R u91 Z980 91),(R u101 Z2311 101),Z3661,(R (R Z6788 u16 16) u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2639,(R (R Z4795 u8 8) u56 56),(R Z7010 u104 104)⟩,⟨Z1539,(R u57 Z2949 57),(R Z5399 u56 56),(R (R Z7482 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z7811 u104 104),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1634,(R u121 (R u91 Z3041 91) 121),(R (R Z5504 u56 56) u86 86)⟩,⟨Z678,(R u121 Z2102 121),Z3326,Z6717⟩,⟨(R u21 Z1098 21),Z2382,Z3757,Z6842⟩,⟨(R u91 Z1390 91),(R (R Z2777 u38 38) u56 56),(R Z4842 u8 8),(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z1808,Z3180,(R Z5704 u56 56)⟩,⟨(R Z721 u80 80),Z2162,Z3432,Z6738⟩,⟨(R u21 Z1152 21),Z2435,Z3868,Z6881⟩,⟨Z1447,(R Z2829 u56 56),(R Z4903 u8 8),(R (R Z7423 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3219,(R Z5849 u56 56)⟩,⟨Z894,(R u108 Z2268 108),Z3550,Z6768⟩,⟨Z1212,(R u52 Z2557 52),(R Z4755 u8 8),(R (R Z6936 u16 16) u80 80)⟩,⟨Z1512,(R (R Z2906 u104 104) u116 116),Z5175,(R (R Z7450 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R u37 Z1969 37),Z3271,(R (R Z6312 u16 16) u80 80)⟩,⟨(R u52 Z1005 52),(R u101 Z2320 101),Z3689,Z6795⟩,⟨Z1330,(R u52 (R u36 Z2655 36) 52),(R (R Z4799 u8 8) u86 86),(R Z7015 u104 104)⟩,⟨(R Z1552 u86 86),(R u57 Z2956 57),(R Z5414 u56 56),(R Z7544 u104 104)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1650,(R u57 Z3106 57),(R Z5508 u86 86)⟩,⟨Z688,(R Z2138 u44 44),Z3372,Z6722⟩,⟨(R u21 Z1102 21),Z2404,Z3816,(R Z6848 u104 104)⟩,⟨(R u27 Z1396 27),Z2790,(R Z4857 u8 8),(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z1817 u67 67) u97 97),Z3188,Z5737⟩,⟨Z739,(R Z2195 u44 44),Z3443,Z6747⟩,⟨Z1182,Z2449,Z3879,(R (R Z6902 u16 16) u80 80)⟩,⟨(R Z1498 u85 85),Z2839,(R Z5089 u86 86),(R (R Z7432 u16 16) u80 80)⟩⟩,⟨⟨Z462,(R u101 Z1895 101),Z3251,(R Z5863 u56 56)⟩,⟨(R Z908 u2 2),(R u108 (R Z2275 u100 100) 108),Z3613,Z6778⟩,⟨Z1233,Z2584,(R Z4761 u8 8),(R (R Z6944 u16 16) u80 80)⟩,⟨Z1517,(R u121 Z2931 121),(R Z5188 u56 56),(R (R (R Z7462 u16 16) u80 80) u104 104)⟩⟩,⟨⟨(R Z640 u5 5),(R u37 Z1974 37),Z3280,(R (R Z6344 u16 16) u80 80)⟩,⟨Z1027,(R Z2351 u38 38),Z3708,Z6805⟩,⟨Z1356,(R u52 (R u36 Z2667 36) 52),(R (R Z4806 u8 8) u86 86),(R (R Z7072 u16 16) u80 80)⟩,⟨(R u91 Z1580 91),(R u121 Z2976 121),(R Z5431 u86 86),Z7673⟩⟩⟩,⟨⟨⟨Z141,(R Z1657 u80 80),(R u121 Z3137 121),Z5587⟩,⟨Z703,(R u108 Z2144 108),Z3378,Z6729⟩,⟨Z1109,Z2414,Z3823,(R Z6857 u104 104)⟩,⟨(R u91 Z1421 91),Z2800,(R Z4886 u8 8),(R Z7335 u104 104)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u52 (R u36 Z1828 36) 52),Z3197,Z5750⟩,⟨Z768,(R u108 Z2205 108),Z3496,Z6753⟩,⟨Z1194,(R u108 Z2473 108),(R (R Z3991 u8 8) u86 86),Z6916⟩,⟨Z1503,Z2853,(R (R Z5098 u56 56) u86 86),(R (R Z7438 u16 16) u80 80)⟩⟩,⟨⟨(R Z480 u2 2),(R u101 Z1936 101),Z3260,Z5956⟩,⟨(R u66 Z929 66),(R u37 Z2291 37),Z3635,(R (R Z6783 u16 16) u80 80)⟩,⟨(R Z1249 u86 86),(R Z2590 u116 116),(R Z4766 u8 8),(R Z6974 u104 104)⟩,⟨Z1529,(R u121 Z2943 121),Z5366,(R (R (R Z7467 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z654,(R u101 Z1998 101),Z3297,(R Z6538 u104 104)⟩,⟨(R Z1040 u116 116),Z2367,Z3718,Z6823⟩,⟨(R u91 Z1379 91),(R u37 (R u21 Z2710 21) 37),(R Z4819 u8 8),(R (R Z7173 u16 16) u80 80)⟩,⟨(R u91 Z1591 91),(R u121 Z2980 121),(R Z5452 u86 86),(R Z7743 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13613 ok13613)
