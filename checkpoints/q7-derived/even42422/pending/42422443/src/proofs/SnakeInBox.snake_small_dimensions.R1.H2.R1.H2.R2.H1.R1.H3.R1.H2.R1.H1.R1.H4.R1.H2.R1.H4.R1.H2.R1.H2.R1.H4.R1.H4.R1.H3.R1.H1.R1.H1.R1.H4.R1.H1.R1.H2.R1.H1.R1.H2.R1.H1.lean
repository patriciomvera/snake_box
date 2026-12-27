import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8191237164420267802660) (lf 57349)) (node (lf 15235063971) (lf 864777999537930270) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9298276037806919712880) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 999873892657643528) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205143286557491204) (lf 3539301) (lf 999906875724759108) (lf 9740205143286557491204)) (node (lf 828755251310133384) (lf 9371846792941266337816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 891794098066341908) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 122055186694156) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 8264952079822667284510) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038103) (lf 16577495108) (lf 14967038103) (lf 14967038103)) (node (lf 8523833435) (lf 78073916260366) (lf 8523833435) (lf 8523833435))) (node (node (lf 4093878299) (lf 1116999922857476160) (lf 4093878299) (lf 4093878299)) (node (lf 1466519) (lf 7822284274044454305838) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 8781289765007005958152) (lf 140202833862871) (lf 140202833862871)) (node (lf 116061638510497148122693696) (lf 9933160468) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1597575) (lf 3408193) (lf 11006902308) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 1026915282704957484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8657575997) (lf 135798813589512) (lf 8657575997) (lf 8657575997)) (node (lf 68726792429613) (lf 8191020978444014092300) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3342703) (lf 1062958370959097926) (lf 1155085)) (node (lf 26941055082509) (lf 9371657643955939688476) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 84666422288410) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 81373390077966) (lf 2023603) (lf 2023603))) (node (node (lf 6641530511650192507012) (lf 878307491728326696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 8855301938875533361192) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852185) (lf 108863664685126) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492541) (lf 8707556838504631844884) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569877) (lf 1026937276360065108) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825541145) (lf 8855446063959214129210) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 7231817306008113594376) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3244301) (lf 8707655920994969059354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 11811913776) (lf 9463472261)) (node (lf 3154452519) (lf 1144024266179592264) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 806225706555179020) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 7231862344203410636812) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105864873598986) (lf 3375485) (lf 122054381387868) (lf 9961593105864873598986)) (node (lf 130304007577765) (lf 7084360458003596869660) (lf 130304007577765) (lf 130304007577765)) (node (lf 102157552558725185994768402) (lf 16577232932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564565) (lf 738668410388643854) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429708439) (lf 1116999921515298860) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9298167911833444024360) (lf 434227) (lf 434227)) (node (lf 8255168603) (lf 1112518865231642718) (lf 8255168603) (lf 8255168603)) (node (lf 69827243663455) (lf 96766955749396) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 87421577519247) (lf 1035953271707844708) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104751532957909018) (lf 8855464081656258527296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604257418382426180) (lf 7305703361494888349704) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227927) (lf 8781541976481743814682) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617368583) (lf 3195229) (lf 13288128572) (lf 2617368583)) (node (lf 31339370061861) (lf 6641530511643681980440) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 882803942785318926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735783) (lf 9395732492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731940489) (lf 107215269789760) (lf 9731940489) (lf 9731940489)) (node (lf 105015240155279) (lf 8265105201110486532124) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 108863664209980) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 1071934784022216718) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 7084387488397454164012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492372788973043740) (lf 7305541231908302716936) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808625) (lf 8191246162823429537812) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6509813785) (lf 864774701003046936) (lf 6509813785) (lf 6509813785)) (node (lf 35738221912093) (lf 9298239987019668127816) (lf 35738221912093) (lf 35738221912093)) (node (lf 9003074083391570215076) (lf 8781532959386884407304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 1071941382300352538) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 8191246171619522560036) (lf 155655)) (node (lf 29139809902627) (lf 774711504548495400) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 806221308240166920) (lf 12819325103) (lf 12819325103)) (node (lf 15906726115) (lf 8781713103371979554824) (lf 15906726115) (lf 15906726115))) (node (node (lf 92918464454791) (lf 3506535) (lf 107760730210372) (lf 92918464454791)) (node (lf 12550791341) (lf 9150666008041444212760) (lf 12550791341) (lf 12550791341)) (node (lf 1646729) (lf 999897533499818004) (lf 1646729) (lf 1646729)) (node (lf 132507124990128) (lf 129751768203276) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681343016) (lf 9371846796239801221150) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150857) (lf 108859637858374) (lf 14430150857) (lf 14430150857)) (node (lf 16980599003) (lf 130851414065166) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 963880284506996808) (lf 51129237069845) (lf 51129237069845)) (node (lf 1368215) (lf 9371846805035894243374) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 6493920521460625080328) (lf 122610245099679) (lf 122610245099679)) (node (lf 3252619) (lf 738675005310926874) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 3195205) (lf 7305793455477668479024) (lf 873787397950718084)) (node (lf 125906229469349) (lf 1144008873016803372) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 1112511162878771208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788191944845590572) (lf 6051225687487578062860) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3473779) (lf 8707863110767084290118) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 7084306414808068325404) (lf 59926672416781) (lf 59926672416781)) (node (lf 16175079625) (lf 891797396601225242) (lf 16175079625) (lf 16175079625)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 1026927928699289640) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 8265042157312772997160) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711753881) (lf 753715) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 7231862348601457147924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537353364) (lf 1135023667417153620) (lf 10537353364) (lf 10537353364)) (node (lf 12416622761) (lf 9150485886046581620800) (lf 12416622761) (lf 12416622761)) (node (lf 6778806307) (lf 84671522357256) (lf 6778806307) (lf 6778806307)) (node (lf 3162383) (lf 84668569845786) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 8707863098672456384560) (lf 10000375941)) (node (lf 11745435815) (lf 1144037460319125600) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 882803942651101196) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826572574823) (lf 738667313292935180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96217938927759) (lf 3359103) (lf 1071986461069115484) (lf 96217938927759)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 882802288551682096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677893641) (lf 954870335063883822) (lf 1677893641) (lf 1677893641)) (node (lf 1482931) (lf 9298194933431208296488) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 15839158380) (lf 16846151899) (lf 16846151899)) (node (lf 115457101795695841518534718) (lf 891794094777925652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592731) (lf 1144039662764933220) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026805) (lf 9150666030031676768320) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382180388) (lf 8707655911099364409352) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162395) (lf 1062934181703286810) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 129749620588604) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 9150287705672744402968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035937878814244998) (lf 9530433550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485231) (lf 8707745985290935238668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 123158389719136) (lf 1204243) (lf 1204243)) (node (lf 12819226767) (lf 9298167905236374257692) (lf 12819226767) (lf 12819226767)) (node (lf 16443416725) (lf 491571) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 8707745986390446866446) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 900827140340645946) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098979476296319140) (lf 9298023798844391161900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 8707493781512778776584) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 891794098670321684) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1297071879068287000) (lf 1143997877900525592) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 95507501207548606221221916) (lf 9372026969911710318676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13208400242012121219110) (lf 108860778528776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309861) (lf 792723700545093668) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 11006607396) (lf 548883)) (node (lf 55528357437477) (lf 1080956279210246184) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 882780298319126536) (lf 17114325167) (lf 17114325167)) (node (lf 16846282987) (lf 639588121490604044) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 999906878006476868) (lf 7379382255801213173892)) (node (lf 15772115119) (lf 9372080980121890029592) (lf 15772115119) (lf 15772115119)) (node (lf 876635) (lf 16577101844) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 1071933685718958092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 878307491057238046) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333661736) (lf 9150359772062875484200) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101255833) (lf 1112511167039520838) (lf 15101255833) (lf 15101255833)) (node (lf 17114816699) (lf 6051225691885624573972) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946329101) (lf 1080973874818842696) (lf 1946329101) (lf 1946329101)) (node (lf 1515577) (lf 7084387492795500675124) (lf 1515577) (lf 1515577)) (node (lf 1008928926708973726) (lf 666607517815701512) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178761) (lf 8191093043734633545754) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8707746005082144538672) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 864793392700719162) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953567408) (lf 16577003528) (lf 12953567408) (lf 12953567408)) (node (lf 139104127639725) (lf 7305604284502109274124) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94567664820356) (lf 3375481) (lf 130855172161606) (lf 94567664820356)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 16107962568) (lf 999883787658313754) (lf 16107962568) (lf 16107962568)) (node (lf 2007157) (lf 8191048001141289992206) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 8265096200508301541416) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117010369560772760) (lf 129754385449052) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105000128748) (lf 90169885884436) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1302559) (lf 1080981571400237142) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9150539929242110165056) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603)) (node (lf 3293455) (lf 8191237158922709663770) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 11812208688) (lf 13221666949)) (node (lf 15503515811) (lf 1117024658647875696) (lf 15503515811) (lf 15503515811)) (node (lf 954873085387358340) (lf 135799082024972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438291503) (lf 792710506405560332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95668115988614) (lf 3178881) (lf 14899216478) (lf 95668115988614)) (node (lf 61026184060943) (lf 8265006121918684200988) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 12013928496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 792711605917188110) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 1116999921649516590) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 9298275998224501112872) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 16577839214) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1148555360443678910) (lf 7305793440084505690132) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 999886538786652302) (lf 1117024662070427760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504365) (lf 9372062987713613070400) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079493) (lf 999873890375663624) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293467) (lf 8707863086577828479002) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 15972810812) (lf 11208351879)) (node (lf 97318121824393) (lf 8264898033328603856920) (lf 97318121824393) (lf 97318121824393)) (node (lf 180324806475844) (lf 98415821193230) (lf 180324806475844) (lf 180324806475844)) (node (lf 1144046262788374702) (lf 108861046964236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5570256915) (lf 136352529252472) (lf 5570256915) (lf 5570256915)) (node (lf 131404458745999) (lf 9372026939125384740892) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641372183) (lf 891820486345408580) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583224) (lf 8191246159524894654478) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 837756402579759250) (lf 1135014320964337722) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104730989123072213014) (lf 9150611975841031946284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 6051171642093026263048) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590849) (lf 1071938082557362196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297089473536049176) (lf 864776900026302492) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592315) (lf 9150666047623862812768) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846534) (lf 999873890375925768) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457321) (lf 8781442902787499622436) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8781650068370359042084) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 810742500590780460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222010417) (lf 891787500996575240) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941613) (lf 666609714691473420) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 8781713136357328388164) (lf 7379454317793767399556)) (node (lf 128655344107682) (lf 7895918118056491204636) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 1112519959777230868) (lf 1925339) (lf 1925339)) (node (lf 2007251) (lf 7231790287708884205582) (lf 2007251) (lf 2007251))) (node (node (lf 117108525703317) (lf 1080971123556745246) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 9297942731852075089960) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101239497) (lf 1062958370958917683) (lf 15101239497) (lf 15101239497)) (node (lf 2072701) (lf 7305604288900155785236) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 1144024264971190339) (lf 6241361933) (lf 6241361933)) (node (lf 8120639541) (lf 8855446060660679245876) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 8781316786604770230280) (lf 70925010329693) (lf 70925010329693)) (node (lf 3293449) (lf 7305703371390492999706) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 108863462883376) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1080969473349779520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 98415418540040) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 8707556834106585333772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750407) (lf 3473785) (lf 1071965571556163654) (lf 25840603750407)) (node (lf 11611185293) (lf 7084333436405832597532) (lf 11611185293) (lf 11611185293)) (node (lf 131956429357200) (lf 1112511164757819428) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121131061) (lf 693632416530776078) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 900827139401121836) (lf 10268893319) (lf 10268893319)) (node (lf 7084346957107568115856) (lf 8412724196293774934056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 12013535324) (lf 6376104027) (lf 6376104027)) (node (lf 139105000128748) (lf 7231916391796985692180) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375596055) (lf 1080987068958376032) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 8855446067257749012544) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 891797394789285914) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 13153894460) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1144050654458658936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1071955127001006092) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 8781442889593360089100) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 97316511015049) (lf 107212988088350) (lf 130857722298476) (lf 97316511015049)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 64327135043605) (lf 1062946277069520944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 8781442890692871716878) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 954870335466537012) (lf 10268876937) (lf 10268876937)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556701) (lf 5682227753418909384712) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841401) (lf 8707745989688981749780) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2080612377) (lf 1144050657881211000) (lf 2080612377) (lf 2080612377)) (node (lf 68723570860077) (lf 9298167929425630068808) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820260036) (lf 882780299929878536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244321) (lf 130852219371546) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 108864805060676) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 8265006119719660945432) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512069) (lf 882786895388893204) (lf 13490512069) (lf 13490512069)) (node (lf 70926084202605) (lf 9395994636) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161191059) (lf 878296495538143256) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 6346436652957855711262) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248573974) (lf 999906875724562483) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523849851) (lf 891790800135438350) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952621714) (lf 1008913531800387648) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515671) (lf 9372080991117006307372) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 639585920051429384) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926621089889) (lf 8781650059574266019860) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6644080675) (lf 1116978479159509020) (lf 6644080675) (lf 6644080675)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 74775381377032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 11006345252) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 107763145932836) (lf 155653)) (node (lf 1368227) (lf 1008893187614048286) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9372063014101892137072) (lf 12953575599) (lf 12953575599)) (node (lf 7449960547) (lf 129751499767816) (lf 7449960547) (lf 7449960547))) (node (node (lf 9740205152082650513412) (lf 3359079) (lf 13154091076) (lf 9740205152082650513412)) (node (lf 828759099802173576) (lf 9298167903037351002136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646789) (lf 1112497969544347668) (lf 1646789) (lf 1646789)) (node (lf 132507192107185) (lf 8707863078881247084556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 1026927927625547800) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 8265006123018195828766) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430036119) (lf 1071964475467087940) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 122055320911886) (lf 8255135803) (lf 8255135803))) (node (node (lf 6241361947) (lf 1135014321366990912) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 8265006131814288850990) (lf 1564839) (lf 1564839)) (node (lf 123710025162911) (lf 639585922467348488) (lf 123710025162911) (lf 123710025162911)) (node (lf 116061638501487749844697152) (lf 8781713109969049321492) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335443) (lf 3440961) (lf 882802288551755824) (lf 1335443)) (node (lf 99517145063587) (lf 1080958478233501740) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362543153) (lf 999873890375589896) (lf 4362543153) (lf 4362543153)) (node (lf 13429788193594314408036) (lf 81373255860236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 1071965570348056646) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 6346436651858344083484) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1112496870435356698) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8707529813608332689422) (lf 2056419) (lf 2056419))) (node (node (lf 7822122132367603810436) (lf 900827139132686376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849681) (lf 9150449844055423057960) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950537) (lf 135802974634054) (lf 16711950537) (lf 16711950537)) (node (lf 70926889361469) (lf 8781343814799604269076) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569869) (lf 1035944475614822484) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639529) (lf 9298185936127558189114) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 7305604282303086018568) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 8781442897289941483546) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 1062946276331192368) (lf 10000343173)) (node (lf 6912548903) (lf 1026943870007279712) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 806234502648332300) (lf 1859779) (lf 1859779)) (node (lf 1135039063399366828) (lf 738667310877016076) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 81605370723245044522893318) (lf 3391869) (lf 15838576732) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 9297969746852769595420) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1062947929356861476) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 8191093037137563779086) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 9371954888128416448552) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 122057804218462) (lf 6376087579) (lf 6376087579)) (node (lf 69826438225983) (lf 8707655917696434176020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122606218076311) (lf 1080989267981631588) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325083) (lf 9150611986836148224064) (lf 12819325083) (lf 12819325083)) (node (lf 13134604257418382426148) (lf 792708307382304776) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375385) (lf 891797397205205018) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 1071965570347876412) (lf 4764852231)) (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 999897533097164814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 882782498953134092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 109964250185800) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221903) (lf 9371909845535072895004) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916693) (lf 6174507059) (lf 14295916693) (lf 14295916693)) (node (lf 974935) (lf 7305793436785970806798) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 1135014320561684532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 630578720796672008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023808609) (lf 108861583835156) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6510092319) (lf 900803498022076440) (lf 6510092319) (lf 6510092319)) (node (lf 68723839311917) (lf 9372026963314640552008) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820014244) (lf 882780302345797640) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195173) (lf 792723698397610020) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 108862657576996) (lf 286727)) (node (lf 55528088969251) (lf 864783497096069160) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 1112473779482869768) (lf 12819325087) (lf 12819325087)) (node (lf 16846266603) (lf 1062924287440945160) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001391241) (lf 3539303) (lf 122058944790596) (lf 92919001391241)) (node (lf 15772016813) (lf 9298239960631389061144) (lf 15772016813) (lf 15772016813)) (node (lf 745551) (lf 9932529684) (lf 745551) (lf 745551)) (node (lf 1007733) (lf 130851279847436) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840616371656237074) (lf 1144021517937393688) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124826914795126824) (lf 7084324435803647606824) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711868629) (lf 135802974339142) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 9530507278) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 1008916280780783688) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 8486511175887282241582) (lf 2023591) (lf 2023591)) (node (lf 140202699612319) (lf 666607515668217864) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 7231862351899992031258) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3227973) (lf 882802290162434096) (lf 1089541)) (node (lf 125905424130181) (lf 837768496401563700) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624272048) (lf 9127223304) (lf 106115624272048) (lf 106115624272048)) (node (lf 13429788193594314358828) (lf 6493947545257412608012) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293082253) (lf 3506547) (lf 8781650087062056714310) (lf 95118293082253)) (node (lf 33538124849165) (lf 8264898035527627112476) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101141137) (lf 1112497969947000858) (lf 15101141137) (lf 15101141137)) (node (lf 1859763) (lf 693632411967373326) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 1035935127954047016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 8855337967672552390696) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 1466460) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658288700) (lf 7305649324896429572116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537353356) (lf 1144030866671910996) (lf 10537353356) (lf 10537353356)) (node (lf 12416622745) (lf 9298059838636526469184) (lf 12416622745) (lf 12416622745)) (node (lf 106993846205060452603936802) (lf 8707556831907562078216) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3211535) (lf 10335256602) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 8781650074967428808752) (lf 11074117765)) (node (lf 11342766215) (lf 1117018061578109028) (lf 11342766215) (lf 11342766215)) (node (lf 11953940559313576148996) (lf 891811141905858572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 792710504258076684) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86871083442310) (lf 3383707) (lf 129750962896988) (lf 86871083442310)) (node (lf 26941189316623) (lf 7379562406379015110684) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 882802291974373424) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 738668412804562958) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825410069) (lf 1008913530592428078) (lf 3825410069) (lf 3825410069)) (node (lf 1532083) (lf 9150666016837537234984) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 15838666860) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 81370034962452) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218043535) (lf 1080990367493259366) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026797) (lf 9298239982621621616704) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681093) (lf 8781442887394336833544) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195163) (lf 1071941381092245530) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3162463) (lf 130849266434108) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 9297861658262689251352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575395639430) (lf 16577052686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 8781532961585907662860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 125357412974692) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 9371954881531346681884) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 1466428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023639) (lf 8781532962685419290638) (lf 2023639) (lf 2023639))) (node (node (lf 120407194837147) (lf 954870335869190202) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098979476296319124) (lf 9371810775139363586092) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701855) (lf 8781280757807751200776) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 999880487445692436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089471254331416) (lf 711654512695427100) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 95509714830349899919622172) (lf 9372081013107238862932) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13208400238163494748198) (lf 8707754990291166740488) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326245) (lf 8191147092427720228900) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1062939679261425700) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1116985076229275688) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 882803942382665736) (lf 17114325151) (lf 17114325151)) (node (lf 1958123) (lf 5682263784414951669772) (lf 1958123) (lf 1958123))) (node (node (lf 7379454313395251101828) (lf 3260781) (lf 129755526299716) (lf 7379454313395251101828)) (node (lf 102266259734690) (lf 6198817663272125448220) (lf 102266259734690) (lf 102266259734690)) (node (lf 12175328519692063621130) (lf 1062947928283119636) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 6051198666989325418510) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 954870333990141982) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 9371720700947792756776) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868617) (lf 13288128563) (lf 16711868617) (lf 16711868617)) (node (lf 16846250171) (lf 6493947549655459119124) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878293) (lf 1117002671837872200) (lf 4093878293) (lf 4093878293)) (node (lf 4362543157) (lf 8855274923874838855732) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621479582) (lf 8191020976244990836744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211529) (lf 90170288537626) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8781532981377116962864) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 1135009370343440442) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624272048) (lf 1071955126732570632) (lf 106115624272048) (lf 106115624272048)) (node (lf 139104396091621) (lf 693631314603229196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 94568470151309) (lf 3408249) (lf 13288603718) (lf 94568470151309)) (node (lf 11879686309) (lf 6641602571436743295004) (lf 11879686309) (lf 11879686309)) (node (lf 15034024080) (lf 12013748250) (lf 15034024080) (lf 15034024080)) (node (lf 8389599349) (lf 84671925010446) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 878297596391964716) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607913) (lf 9298113868637915480104) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 135805524607068) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105000128748) (lf 8707601874500905631764) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2080595983) (lf 1135024766928781398) (lf 2080595983) (lf 2080595983)) (node (lf 16711688377) (lf 9298113881832055013440) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 7231862342004387381256) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 107762474844186) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 8781713125362212110384) (lf 13221798021)) (node (lf 11745419399) (lf 1135039057157390448) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 999897532962947084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361578709332567834702) (lf 8191147079233580695564) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 79724190736521) (lf 3309953) (lf 8781713150650979549278) (lf 79724190736521)) (node (lf 61026049777679) (lf 8412580074508629049372) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045637) (lf 11812134960) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 8191147080333092323342) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1135014320159031342) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 9372080988917983051816) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555817045) (lf 1466496) (lf 53332555817045) (lf 53332555817045)) (node (lf 1148555360443547838) (lf 882786896999645204) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999903581552459926) (lf 1135039060579942512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064504349) (lf 9372081002112122585152) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079461) (lf 9127297032) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 8781650062872800903194) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355835527) (lf 3342687) (lf 1048636) (lf 13355835527)) (node (lf 101716705222821) (lf 8855193843688383250456) (lf 101716705222821) (lf 101716705222821)) (node (lf 180324806475784) (lf 1112485874916261908) (lf 180324806475784) (lf 180324806475784)) (node (lf 1144046262788341934) (lf 8707754992490189996044) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 82814444134824463330082835) (lf 138551552508028) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715618958) (lf 9298275991627431346204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672326) (lf 107758314094643) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114361) (lf 108861181181966) (lf 16712114361) (lf 16712114361))) (node (node (lf 981871590655615122) (lf 900827140743299136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515699) (lf 9371972904725949218860) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 6493893499862860808200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889525345) (lf 81372451143700) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1297089473536032792) (lf 900805697045331996) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592303) (lf 9298240000213807661152) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846502) (lf 9127559176) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178801) (lf 882795691481989156) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 999889285820432420) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 864785696119324716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 74772965122056) (lf 4362575929) (lf 4362575929)) (node (lf 68726792478821) (lf 7231790286609372577804) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 106507) (lf 3211631) (lf 1071964472044535876) (lf 106507)) (node (lf 128655344124066) (lf 8264852999531353325596) (lf 128655344124066) (lf 128655344124066)) (node (lf 15705260226) (lf 98416223846420) (lf 15705260226) (lf 15705260226)) (node (lf 2007219) (lf 7305577264003856629774) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 1135014319085289502) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 7379562412976084877352) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950549) (lf 1062958371697426502) (lf 16711950549) (lf 16711950549)) (node (lf 70926889607261) (lf 693635712649740308) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6241624093) (lf 1144024269602144328) (lf 6241624093) (lf 6241624093)) (node (lf 4362543145) (lf 9298167918430513791028) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 666607520231620616) (lf 6510338141) (lf 6510338141)) (node (lf 3326217) (lf 792718202986954778) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 8707755012281399296048) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 1116998270368809024) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 74775381598216) (lf 811075) (lf 811075)) (node (lf 1135039063399416036) (lf 693631317019148300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 14898937948) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 8264925057125391384604) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 11006271524) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 6493992582353198022670) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 1026927928967725100) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 8486511172588747358248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869907) (lf 14899634270) (lf 6241869907) (lf 6241869907)) (node (lf 16980541676) (lf 7305703368091958116372) (lf 16980541676) (lf 16980541676))) (node (node (lf 4228112399) (lf 1117015865977405536) (lf 4228112399) (lf 4228112399)) (node (lf 9150449853405299277976) (lf 9150593972437638709312) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 738665114269679624) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195157) (lf 8191246166121964421146) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 1062957271447273532) (lf 2617319431)) (node (lf 1384489) (lf 1144052853481914492) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 98415686975500) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090855) (lf 792710508821479436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731956873) (lf 107213659177000) (lf 15838740588) (lf 9731956873)) (node (lf 11879702671) (lf 9298023790048298139676) (lf 11879702671) (lf 11879702671)) (node (lf 12544308438262509879364) (lf 1112518862144634928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040562678857908) (lf 882783596854083598) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393365) (lf 1008913530995081268) (lf 12416393365) (lf 12416393365)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861204) (lf 6493884492663606050824) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841393) (lf 8781532965983954173972) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 4362330141) (lf 1144052856904466556) (lf 4362330141) (lf 4362330141)) (node (lf 35738221977645) (lf 9371954905720602493000) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260004) (lf 8191237149027105013768) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277089) (lf 10335813658) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3375461) (lf 8707755023276515573828) (lf 1122313)) (node (lf 6789194545579406164104) (lf 8855301930079440338968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 882786898811584532) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946225) (lf 1062926485121892364) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 878307490654584856) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 8412471989217083588638) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038163) (lf 999906877402497092) (lf 14967038163) (lf 14967038163)) (node (lf 8389615723) (lf 999877188910809102) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 7084360467899201519662) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 8190993954647226564616) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926621089857) (lf 999880489727410196) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10699552943005363372067) (lf 1134992877669023772) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228243487) (lf 9372081019704308629600) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 122054918258696) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 1062939679261163556) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 8781532974780047196196) (lf 286725)) (node (lf 1859747) (lf 1026907586123563038) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 9372081028500401651824) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 130851011411976) (lf 8255299691) (lf 8255299691))) (node (node (lf 9740205152083657170950) (lf 3408231) (lf 1062957271447470148) (lf 9740205152083657170950)) (node (lf 828759099802157192) (lf 9371954879332323426328) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490495625) (lf 98416223551508) (lf 13490495625) (lf 13490495625)) (node (lf 16175194289) (lf 8781650055176219508748) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 8855301933377975222302) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 108857825738803) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 999877191192526862) (lf 17114833147) (lf 17114833147))) (node (node (lf 15944730714125) (lf 1144021520621748288) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564823) (lf 9298023799943902789678) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 5682263782215928414216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 1071938083765469204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3547567) (lf 11811651632) (lf 1597587)) (node (lf 99517413531813) (lf 1116987275252531244) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575993) (lf 999897532694511624) (lf 8657575993) (lf 8657575993)) (node (lf 13429734148749317144620) (lf 8707529812508821061644) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206988890263601156) (lf 3359091) (lf 108860241838150) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 6420223628153316507676) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 891797393312735258) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 8781316789903305113614) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309074) (lf 954870334661230632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 9298023796645367906344) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101141145) (lf 122057803939932) (lf 15101141145) (lf 15101141145)) (node (lf 68727329235005) (lf 6493992585651732906004) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 1080980471888609364) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639513) (lf 8265042170506912530496) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 693629115579973640) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 882790193923850266) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 1071953475720151088) (lf 11074084997)) (node (lf 6912598055) (lf 1117015862554853472) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 98415686418444) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 3416479) (lf 15972810844) (lf 87420906365063)) (node (lf 130303739076749) (lf 7084387479601361141788) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1062939679999754276) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 90169483231246) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 1144021519279570988) (lf 1677910037) (lf 1677910037)) (node (lf 417827) (lf 9298185926231953539112) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 135804585246814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634747966) (lf 8781442893991406600212) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014032031887) (lf 1117018065000661092) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 9298185939426093072448) (lf 16845856923) (lf 16845856923)) (node (lf 13134568224772871192612) (lf 8191147077034557440008) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408153) (lf 999883785980575770) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 122052099670076) (lf 4764917767)) (node (lf 31338833158153) (lf 7084252369413516525592) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 9529876494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203907735727) (lf 8191237151226128269324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 116561319952468) (lf 11879456905) (lf 11879456905)) (node (lf 11745419407) (lf 8855446047466539712540) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 12013240380) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 8191237152325639897102) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 1144021519816441908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702322458773) (lf 8412580083304722071596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 8707754996888236507156) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4362313753) (lf 1116976280136253464) (lf 4362313753) (lf 4362313753)) (node (lf 33538661785629) (lf 9372081006510169096264) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 891787499184635912) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7231916400593078714404) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3473719) (lf 8781541981979301953572) (lf 548871)) (node (lf 55528894275619) (lf 1008898685172187176) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 792708304630841352) (lf 17114325179) (lf 17114325179)) (node (lf 1941739) (lf 1071931486695702536) (lf 1941739) (lf 1941739))) (node (node (lf 110512261177481) (lf 3178861) (lf 8707863109667572662340) (lf 110512261177481)) (node (lf 12550774947) (lf 9372026936926361485336) (lf 12550774947) (lf 12550774947)) (node (lf 876623) (lf 12013699092) (lf 876623) (lf 876623)) (node (lf 958563) (lf 9396289548) (lf 958563) (lf 958563))) (node (node (lf 83418980840616371454885892) (lf 878307490923020316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124835161333678124) (lf 8264916056523206393896) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150809) (lf 999907975236206643) (lf 14430150809) (lf 14430150809)) (node (lf 17114816747) (lf 8781713106670514438158) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069837) (lf 1026930679290298440) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 8855446057362144362542) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 7231790284410349322248) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 7305649328194964455450) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3260741) (lf 8191237171017337569328) (lf 872488965)) (node (lf 125906229502117) (lf 864790094165835828) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 12013600776) (lf 106115624272048) (lf 106115624272048)) (node (lf 132507057873125) (lf 693631312455745548) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 774704907479523460) (lf 3539315) (lf 999907977518104646) (lf 774704907479523460)) (node (lf 59927477723173) (lf 8412471988117571960860) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174882961) (lf 84668569772058) (lf 16174882961) (lf 16174882961)) (node (lf 1728691) (lf 7231817309306648477710) (lf 1728691) (lf 1728691))) (node (node (lf 1677910035) (lf 1080971124227833896) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607917) (lf 9298059825442386935848) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 974940) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 114852675792889672121417788) (lf 738671708923527188) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321998758028) (lf 1008923977362178134) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622837) (lf 9371846814931498893376) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 8781343808202534502408) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 7305793443383040573466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 129754184122416) (lf 13221601413)) (node (lf 15503532199) (lf 1135032460087623780) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 1112497969007476748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61030076833839) (lf 7231916387398939181068) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95667176464518) (lf 3408255) (lf 129757271130206) (lf 95667176464518)) (node (lf 34637904994319) (lf 7822284264148849655836) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995625029) (lf 135801497944112) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 7231916388498450808846) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410057) (lf 1026927929101942830) (lf 3825410057) (lf 3825410057)) (node (lf 1466531) (lf 9298239969427482083368) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 15972810803) (lf 14698569883) (lf 14698569883)) (node (lf 140203773386943) (lf 9932603412) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 1117019164512288870) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026781) (lf 9372026958916594040896) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681061) (lf 891787497708158984) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244315) (lf 84670986027034) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3211615) (lf 14898937916) (lf 13355786375)) (node (lf 97318121824421) (lf 9371648634557661675544) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1112518859862933518) (lf 1646665) (lf 1646665)) (node (lf 1144046262788374758) (lf 882782501369053196) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1812111379) (lf 126456924602470) (lf 1812111379) (lf 1812111379)) (node (lf 16040452239) (lf 9150666010240467468316) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 130853897093180) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 882783600880680974) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1026927929907249210) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451359) (lf 630578723212591112) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590897) (lf 9932865556) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10625756967207314882584) (lf 756690508969213980) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 95509714816837451367415836) (lf 9371954913417183887446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375401) (lf 96768029491236) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 122056797306916) (lf 1106053)) (node (lf 55528894341157) (lf 1134999474738790440) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 882780301741817864) (lf 1581121) (lf 1581121)) (node (lf 1925347) (lf 6051198665889813790732) (lf 1925347) (lf 1925347))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 130855037943876) (lf 7379454317793297612932)) (node (lf 128654538801314) (lf 6346391615862070296604) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794243) (lf 1112518860265586708) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 6493920524759159963662) (lf 2056437) (lf 2056437))) (node (node (lf 86321931657349) (lf 1008913529518686238) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 7379481348182792060968) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430052505) (lf 13289021510) (lf 14430052505) (lf 14430052505)) (node (lf 16846119099) (lf 693635710502256660) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361941) (lf 1135017070347386952) (lf 6241361941) (lf 6241361941)) (node (lf 3825639465) (lf 8855301945472603127860) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621446814) (lf 81372987424776) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 738675009874329626) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 891809489417191472) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 900825488254632000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953518256) (lf 1112519958971924488) (lf 12953518256) (lf 12953518256)) (node (lf 132507057823917) (lf 8191048000041778364428) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 94568470126724) (lf 3424633) (lf 8781713137456840015942) (lf 94568470126724)) (node (lf 11879686285) (lf 6862963500321660567580) (lf 11879686285) (lf 11879686285)) (node (lf 16107765904) (lf 98417297031204) (lf 16107765904) (lf 16107765904)) (node (lf 8121131109) (lf 8707556835206096961550) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517438318590189256710) (lf 878300894926897196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030800529) (lf 9371900844932887904296) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 130853897093212) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980590836) (lf 8781388850795878055956) (lf 16980590836) (lf 16980590836))) (node (node (lf 6375596059) (lf 1026943873429831776) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 9371900858127027437632) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 738665111853760520) (lf 15504007331) (lf 15504007331)) (node (lf 3391763) (lf 8781532969282489057306) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3424599) (lf 891820483057057852) (lf 1105927)) (node (lf 15503581351) (lf 1144046256412147824) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 12013633548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110620845065368920025317422) (lf 96766418878476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97316511015053) (lf 107212585435160) (lf 1062971566440939614) (lf 97316511015053)) (node (lf 61027123585039) (lf 8486367050803601473564) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995510293) (lf 16577331248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 96766553096206) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 878307492533633076) (lf 10268893321) (lf 10268893321)) (node (lf 33538930286613) (lf 8264925065921484406828) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605909) (lf 2023552) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148553160883421374) (lf 8191237155624174780436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581552459918) (lf 1144046259834699888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570860085) (lf 9371900862525073948744) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 1071931485487333384) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 999883788262293530) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 891820484533469252) (lf 13355901063)) (node (lf 97318121808009) (lf 7084324427007554584600) (lf 97318121808009) (lf 97318121808009)) (node (lf 180324806459400) (lf 81367887405076) (lf 180324806459400) (lf 180324806459400)) (node (lf 1144045712696983726) (lf 891789700623810572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 139651064135806) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9372062967922403770396) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 107764152762436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437688) (lf 8707754993589701623822) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981886983952629915) (lf 954870336271843392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 9298239971626505338924) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664186910) (lf 639585917903945736) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889525313) (lf 122055723565076) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1335331) (lf 1008892088102420508) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9372026976508780085344) (lf 4362592287) (lf 4362592287)) (node (lf 1108012517094375590) (lf 1062924286098636808) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211569) (lf 891802890870947876) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 129753378816036) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 900814493138354220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575921) (lf 98415418245128) (lf 4362575921) (lf 4362575921)) (node (lf 68727060930661) (lf 7305577262904345001996) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 122891) (lf 3285391) (lf 999907975236386886) (lf 122891)) (node (lf 1417261) (lf 8412426952121298173980) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 135799619190804) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 666610816350584846) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 878296496611885096) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 8265006128515753967656) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239449) (lf 1071965574978715718) (lf 15101239449) (lf 15101239449)) (node (lf 68727732019261) (lf 8191048004439824875540) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 963886881576763476) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 9298185932829023305780) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 6493947543058389352456) (lf 8657838175) (lf 8657838175)) (node (lf 3178765) (lf 8191147086930162090010) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 8781541988576371720240) (lf 4630683653)) (node (lf 1368103) (lf 1135012668878323776) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 135798813884424) (lf 1614019) (lf 1614019)) (node (lf 1080994218402152620) (lf 6493992581253686394892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 1062971565098647644) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 8855220867485170778140) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 12013830180) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 738668408241160206) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 1035935128222482476) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320592) (lf 8855446054063609479208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255152219) (lf 16577708126) (lf 8255152219) (lf 8255152219)) (node (lf 2089087) (lf 792714904452071444) (lf 2089087) (lf 2089087))) (node (node (lf 6375596047) (lf 1135030264486920288) (lf 6375596047) (lf 6375596047)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (node (lf 64328745918533) (lf 792708305234821128) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227925) (lf 108861986488346) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 1071964470836232252) (lf 4764803079)) (node (lf 22542605918217) (lf 5829873772398985314328) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848834) (lf 135799082319884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203907735787) (lf 882782497342455820) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456911) (lf 107213927612460) (lf 15972958318) (lf 11879456911)) (node (lf 16040468655) (lf 9371810766343270563868) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879316) (lf 1071953476324278320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 991351) (lf 78071500079118) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 9150395803058917769260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 630578718649188360) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841377) (lf 882786899415564308) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6509813789) (lf 702645114417414168) (lf 6509813789) (lf 6509813789)) (node (lf 35738221977629) (lf 9371972920119112007752) (lf 35738221977629) (lf 35738221977629)) (node (lf 1062975421309026468) (lf 107761266884616) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3326241) (lf 8781713113267584204826) (lf 3326241) (lf 3326241)))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 8781541999571487998020) (lf 40134926082057)) (node (lf 828759099802173604) (lf 9298023787849274884120) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646791) (lf 891794094777851924) (lf 1646791) (lf 1646791)) (node (lf 70926084202545) (lf 1071933684510851084) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161240211) (lf 900827138058944536) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7084324430306089467934) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134471) (lf 1112511166905303108) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 9530212366) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378261) (lf 1035935129564659776) (lf 1946378261) (lf 1946378261)) (node (lf 1564851) (lf 7084387489496965791790) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 78074452492296) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926620958785) (lf 129752305074196) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 1144000076923781148) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 9298276031209849946212) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 8707863076682223829000) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 7305793448880598712356) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 891802892347424804) (lf 90119)) (node (lf 1351717) (lf 1080950781652107294) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 9372081032898448162936) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 9127854088) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152083657170948) (lf 3457383) (lf 1071964470836428868) (lf 9740205152083657170948)) (node (lf 11745468579) (lf 9150611964845915668504) (lf 11745468579) (lf 11745468579)) (node (lf 13490495625) (lf 135799618895892) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 999876091680899084) (lf 16175177905) (lf 16175177905))) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 9298023791147809767454) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101255893) (lf 108863664390214) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 129751902421006) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 954873085252239432) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023615) (lf 8855337970971087274030) (lf 2023615) (lf 2023615)) (node (lf 140202699612375) (lf 6051198663690790535176) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 6493992588950267789338) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3178821) (lf 1062946276330930224) (lf 1597603)) (node (lf 125905692598437) (lf 1135001673762045996) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575985) (lf 999873892053663752) (lf 8657575985) (lf 8657575985)) (node (lf 13429788193594314407980) (lf 666609719254876172) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988891270258698) (lf 3391859) (lf 122059079008326) (lf 1206988891270258698)) (node (lf 59927477755949) (lf 6641584557038233780252) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 891811142845382682) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 666610818766503950) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 1008913530189774888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318390276241) (lf 9371810772940340330536) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950489) (lf 135804584968284) (lf 16711950489) (lf 16711950489)) (node (lf 68726792364093) (lf 738671706776043540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86321998758028) (lf 1117009268907638868) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526453) (lf 8855337980866691924032) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 8191047997842755108872) (lf 7181475939) (lf 7181475939)) (node (lf 3326221) (lf 891797393312808986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 122057602613296) (lf 13221568645)) (node (lf 11342766243) (lf 1135030261064368224) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 135799081762828) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 8707601870102859120652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 96216999387271) (lf 3539325) (lf 1048668) (lf 96216999387271)) (node (lf 1062946280693858444) (lf 7822257242551085383708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 98417297588260) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910025) (lf 878307492130979886) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 9371972902526925963304) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 15838576691) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 882786895388966932) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 1135032463510175844) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004372998078618) (lf 9371972915721065496640) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604253569890156580) (lf 96766150443016) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490073) (lf 10335518746) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 753724) (lf 9597689991)) (node (lf 10920724719606218145828) (lf 8264843990133075312664) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963880284776317062) (lf 12013649934) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407411994799) (lf 107761535320076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 792713258540826760) (lf 117660831580246) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 16576643132) (lf 14295802005) (lf 14295802005)) (node (lf 2089207) (lf 107761669537806) (lf 2089207) (lf 2089207))) (node (node (lf 87421711769747) (lf 878307492936286266) (lf 87421711769747) (lf 87421711769747)) (node (lf 828761849185206420) (lf 8855301941074556616748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825498701911) (lf 76974940848136) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743073) (lf 8781541973183208931348) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6510092313) (lf 1134990678645768216) (lf 6510092313) (lf 6510092313)) (node (lf 68723570810925) (lf 9298239993616737894484) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029808365639) (lf 8191246156226359771144) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260709) (lf 7305703376888051138596) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 999889283538714660) (lf 286739)) (node (lf 29140078370853) (lf 1026913083681701928) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 792708309194244104) (lf 12819226783) (lf 12819226783)) (node (lf 16040943843) (lf 78074720927756) (lf 16040943843) (lf 16040943843))) (node (node (lf 6198790635083801870468) (lf 3195245) (lf 8781650085962545086532) (lf 6198790635083801870468)) (node (lf 15772115117) (lf 9298275989428408090648) (lf 15772115117) (lf 15772115117)) (node (lf 647179) (lf 9933086740) (lf 647179) (lf 647179)) (node (lf 1007699) (lf 1062926486464200716) (lf 1007699) (lf 1007699))) (node (node (lf 83418980840616371656237060) (lf 954870333855924252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678120) (lf 8412490009113151242280) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16711950551) (lf 999907976914124870) (lf 16711950551) (lf 16711950551)) (node (lf 17114816731) (lf 1062927585975828494) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569883) (lf 1035937878545055816) (lf 51131384569883) (lf 51131384569883)) (node (lf 9076653869361316282518) (lf 9371954891426951331886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479638) (lf 7305577260705321746440) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3383707) (lf 738675007458410522) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 107763951239216) (lf 1409359877)) (node (lf 125906229436549) (lf 1135006071808557108) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953567416) (lf 9127780360) (lf 12953567416) (lf 12953567416)) (node (lf 132507057873069) (lf 7231817308207136849932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85771571798148) (lf 3252619) (lf 129755660517446) (lf 85771571798148)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079569) (lf 84670382047258) (lf 16175079569) (lf 16175079569)) (node (lf 9224480056518695862450) (lf 693632414114856974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833297) (lf 9371846801737359360040) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 2023516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792886373586534460) (lf 8191093040436098662420) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537304204) (lf 1026938375871692886) (lf 10537304204) (lf 10537304204)) (node (lf 12953526441) (lf 8855392024062220468288) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 693629117995892744) (lf 15772459235) (lf 15772459235)) (node (lf 3260687) (lf 882790195534528538) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 130853695766576) (lf 11074183301)) (node (lf 11745419427) (lf 1144040758854008934) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276696404162) (lf 98415686680588) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826438324271) (lf 7305703363693911605260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95668115996815) (lf 3441023) (lf 130856782774366) (lf 95668115996815)) (node (lf 61027123601455) (lf 7896071240443822080028) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132995624981) (lf 11811577904) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549861) (lf 7305703364793423233038) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 1080971124630487086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466515) (lf 9372026945722454507560) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 15973376110) (lf 16846119067) (lf 16846119067)) (node (lf 1148555360443678942) (lf 1071938082557100052) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 855771350710796430) (lf 1135033563021803622) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 125909316706469) (lf 74772965195784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277083) (lf 122056126218266) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134610055) (lf 3277151) (lf 15838576700) (lf 10134610055)) (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1071955127135223822) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913796782) (lf 891789698207891468) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570207763) (lf 131954482741360) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641470535) (lf 891820483057057843) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872528070710259515448) (lf 891790797719519246) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 1080971125435793466) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098977826827436180) (lf 8486529189186280128556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364418591) (lf 5460875831733246869512) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 1062930883168403476) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1297089473536049180) (lf 783712106733486108) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 95509714830349899516968988) (lf 8855473106447699329120) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143297191) (lf 891787501600555016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408169) (lf 8707655926492527198244) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 8707863092075386617892) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1144006673993547816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592305) (lf 891787497708085256) (lf 4362592305) (lf 4362592305)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427))) (node (node (lf 7379454317793767399558) (lf 3342701) (lf 13154385988) (lf 7379454317793767399558)) (node (lf 128655344124076) (lf 7084261378811794538524) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925315) (lf 1071955127537877012) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 666610814203101198) (lf 2007267) (lf 2007267))) (node (node (lf 99516339658901) (lf 1026927928028200990) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 8264925063722461151272) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711868569) (lf 16577511494) (lf 16711868569) (lf 16711868569)) (node (lf 9372081034554964132026) (lf 7231817312605183361044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878285) (lf 1144024264971190283) (lf 4093878285) (lf 4093878285)) (node (lf 3825639449) (lf 9371846808334429126708) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 7231916395095520575514) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1008911879311720512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 74775381041160) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 84671790792716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3449251) (lf 1062958372301406278) (lf 1171471)) (node (lf 15906250925) (lf 7084324429206577840156) (lf 15906250925) (lf 15906250925)) (node (lf 16107962512) (lf 882803944261713956) (lf 16107962512) (lf 16107962512)) (node (lf 8121131093) (lf 8781343811501069385742) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 878307491996762156) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 8855401018067335692328) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 135805658841180) (lf 1794139) (lf 1794139)) (node (lf 16980590828) (lf 738671711339446292) (lf 16980590828) (lf 16980590828))) (node (node (lf 2080563215) (lf 1035951072684589152) (lf 2080563215) (lf 2080563215)) (node (lf 16711622825) (lf 8265105220901695832128) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 8191093033839028895752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490067) (lf 882790197950447642) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 107758314094652) (lf 1006706695)) (node (lf 15503515783) (lf 1135043455203901560) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 16577036300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332567638062) (lf 8707655913298387664908) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9731956877) (lf 107212853870620) (lf 1071978765695696990) (lf 9731956877)) (node (lf 11879702695) (lf 8855301932278463594524) (lf 11879702695) (lf 11879702695)) (node (lf 64327672045589) (lf 1062946276330856496) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547829) (lf 8707655914397899292686) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 900827139937992756) (lf 101715094446217) (lf 101715094446217)) (node (lf 64325255864341) (lf 8412499018511429255212) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 5460866824533992112136) (lf 68725987057749) (lf 68725987057749)) (node (lf 9408965512754617893054) (lf 107762072190996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552427150) (lf 1135043458626453624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064438813) (lf 9371909869724328706120) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705543946405) (lf 7305793433487435923464) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 129752707727386) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8191246189211708604484) (lf 13356032135)) (node (lf 101716168319113) (lf 9150359763266782461976) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 135799618633748) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 999876089399181324) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 878294296514854936) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 9372080982320913285148) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419007622332438) (lf 107760126230596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 8781541969884674048014) (lf 2056315) (lf 2056315))) (node (node (lf 981886983818403986) (lf 963877535526600768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515687) (lf 9372026947921477763116) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 7231763262812585050120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 8707863083279293595668) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 2617548835) (lf 1035913685866692636) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 9298276029010826690656) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720617126) (lf 1071931485487595528) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244337) (lf 90166127984676) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 130852890460196) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1008900884195442732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567473) (lf 74774777397256) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722662957) (lf 666609716838957068) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 221195) (lf 3309935) (lf 13288308806) (lf 221195)) (node (lf 33538393350181) (lf 8855148809891132719132) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 1112485875318915098) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8191020979543525720078) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 878300894658461736) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783057) (lf 8412580081105698816040) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852233) (lf 1112519963132674118) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 84672327663636) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237020685) (lf 1008922877850550356) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 9371846811632964010042) (lf 8120705081) (lf 8120705081)) (node (lf 8657838173) (lf 693629113432489992) (lf 8657838173) (lf 8657838173)) (node (lf 3195149) (lf 96767358402586) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 999895880608481328) (lf 4630814725)) (node (lf 2751782947) (lf 1144019868133081152) (lf 2751782947) (lf 2751782947)) (node (lf 1630403) (lf 806222408020246540) (lf 1630403) (lf 1630403)) (node (lf 1135039063399415980) (lf 738667308729532428) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 1071978764487606364) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 6862999529118679597084) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 11006828580) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 7231862345302922264590) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546503) (lf 1080971124496269356) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497287824) (lf 9150593959243499175976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869851) (lf 1062971569863491678) (lf 6241869851) (lf 6241869851)) (node (lf 70927023726687) (lf 8191147083631627206676) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52228882915343) (lf 1144037463741677664) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 9371954901322555981888) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930162274341) (lf 7231916385199915925512) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277077) (lf 8707755000186771390490) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3178845) (lf 108857825738812) (lf 1543626759)) (node (lf 26940786663433) (lf 6198808653873847435288) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 98415820636174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090799) (lf 76971988451340) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 97316510998665) (lf 107214464483380) (lf 1071986462277091436) (lf 97316510998665)) (node (lf 97318524477583) (lf 9298113862040845713436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 1112519961656279088) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040503) (lf 9529950222) (lf 1040503) (lf 1040503))) (node (node (lf 828746454143238280) (lf 1080971125033140276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861148) (lf 7231754255613330292744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023841345) (lf 891794096254402580) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362330137) (lf 774702708455473176) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311925) (lf 9371981927318366765128) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099004218327990436) (lf 8707745983091911983112) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457315) (lf 1062934183045595162) (lf 3457315) (lf 3457315)))) (node (node (node (lf 9740061028098481635332) (lf 3457381) (lf 891820486949388356) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 9371810764144247308312) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512009) (lf 891811142442729492) (lf 13490512009) (lf 13490512009)) (node (lf 70926084186161) (lf 76974404632588) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 8412490003615593103390) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967038151) (lf 13154803780) (lf 14967038151) (lf 14967038151)) (node (lf 8389615675) (lf 1071934784022478862) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378253) (lf 1080971125838446656) (lf 1946378253) (lf 1946378253)) (node (lf 1466535) (lf 7379562416274619760686) (lf 1466535) (lf 1466535)) (node (lf 123710025195679) (lf 8707502788712033533960) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926084087873) (lf 130851816718356) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1351843) (lf 756691608480841758) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9372081021903331885156) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 8781650052977196253192) (lf 7315742819) (lf 7315742819)) (node (lf 3391797) (lf 882795693092667428) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c357521ba43612bc2548a34a43728e42558ba68f77071c90d4087917e1eea042c08700020212937c7a30fb607ca936c10d0f7b22bc3de526b8f9222f44134855916e2152934c4430c2a126a932c61724c9499e03380db0195499630a86aea4c71f2445e87d4a4c3019c06980cca4bf0bb491647dd903e1f7292ec49b24b7184430786aea4b310740f752578536007c0685255887a011c2438452a4a7007c14d484b859206c406847c58f8a212a928c5490c22126a927c54b02e94936102829aa3271a5c8c95235809648d2925c4430d5d49263099247857245a2922c1ff0525490e0ff8230a483126c1a58715078d205e45f8816a47f16642af523d875e10b28efc363024d123e247848b23bd48ee24c829aa2a30ae48a85227809607fc913523981ae454291bc06701b6033240cc89d10311e9e40f87a6a46b0ae405a47db913a1f6a919c7f5061948c630992058536481414b522f917e2182916c6130ce148ae309829b004e126a914c6130935489e15c8230a44b019c06980caa447066c2af52218266214290fc02d24254876309829aa43703dc90cc54b02e5485e5b480ab1479485601680a4a42712348ff52118dd61b9c2c7520f839a1044068520d83fe00a2905c37f0d5617ca8c4c6e7231148260168082a40f05fc8f680ed23b11f3e44e87cea40b07fc163520383fe0a6a900c2a923ff47cc05251fd89ce048a8fdc7270562068c31390f1014d47e631391f7912a219a8fac34f069a00a28f9d0f10c4d47c61318216a3df0bb406647f990e21fe28eac03923a947b604d80350322028a870c24321c147ae01a80a923d343c4312489590e222528f3c4990b21197632e849aa3071b9c20691828ea71b9c3a94455808e121c22a47a98f5222f43c84847908e124a3cac8af0f29479645f888ea3c7122407348cb86f20dd40e748c99196232237ac6e5076e1bd28f0c543037e058a8efc0ed02c547768e980a4a3b71eac414c8bf105147660b191d7a1ea1e728eac0a30892474e3d3881f106147461c481cea39f20dc45787aca39b1b8487051cb82b202428e4c10506bd471e1ba827ca38b09342fa51c3820a3d5a8e0c133097613da8dfc6e70b021d4c1c28504a37b1b9437a51798dca45e28ddc4ff0b2146e637283b722f146de3528734a36b104433751a9875e101c199842c90a31b7435b90eb0de246a442851aba35608d2884c26706e244243f651b383463d328d8c1a11c65201612091a08f1b1e34402435f86820d7a8d7c6e70e0a1d3a8d6c8c51095468e8d1814ea30f1ba48c351ab8c661cda8d4c8cb116146861d186dd23411fc645187f0916b18dc39b4823904622dc45a51a79fda3fe41528e44a34b1b3c39a51a38f1622ea1b7c34906dd468613586f10fe2228c45c519f86920e9c1b5519d82fe3c528cdc6e7080e1d420eac3a30dba0d0435c820f0de20d743ff88b283a307441c281d4a3331e7c8cbc8bf0fad465636786330bb2464e3518730a3231b4c39a518f880e10ca42bc857110f228c443518d8dca1b248c383770de9229637286cd075a1bd23e2c8c50f891e3e3c788a50d211f0e8b787c2a3171ffc3e2518986ee0dd43a886a30be5461e2d685f4a30b19842fb47ff918a1ffa8c1c7110ea5201e3c7880706e1220e4658882a30301f46ca517f86e244243e1517da22243aa8bdc2550cc617da8bcc6c70de945de36b836c8f8f1c1439a478b8f161f1a8bac34b0dce1c44357436986920da21b6c34906d945ce0ac8094877f0d0c1df51719106232c3f6516f919621428b6c7050ea145ae306916983fe0a528b3c1090f7f20b439dc89d0f7d0d9e1a483668e6f1cec34a87368bc71a8c2ed45dd8dd209442da85f2886b177434b85e2886310d41ba8430a2032c9c58e87631645001e0068007000214e40d184930152440441f5165977e2fd43bd8bf8a2c70dd41c18280a2c32f24600875f1805457e07b8172a2bb0134057515b8daa17628acc4070ea5455e02480aea2ab13fc2335153858a454602580b0a29f2244415c8af105545361c1842c89f31b8c27c4a8f809a114a234c43f08d12a1e02680b0850b0afc058427f84fe0ddc1424a77950e2a3c3108a76a29709542d685f2a29300dc15080a5228f0c2c8a2c79f117e1fd20b3c43f00e6035c2338029096602bc06680cb0276059c207858303a51e2605287a10f1220ac2255143874e10ba8a0c7a3227f2274432513d886e16fc225513b886e16fc01f844aa273183424d51378c0e126a89ac2050d5d44ce15e863ca2631a1c25b47e990e21fa2897c5470d5d44b634086070c7944ae168911ca253152c24d50ef806e43bc05251278e4e18a2052c09b0149449600c912381c6446a890c03f04c611bc02e8082a23f0af4058511d813a02fa88dc2b50161446616d80cca22f0ed413e5115876210ca889c4f522231a44429910f918a229a419c8bd1065443633d8624a2170dc43fe91099196201a883c275012544160a481eaa207009c00c8452a20322f43ce50ff80c602fa87ec681096943ee209870521d143e63ce90f7917a1ea287ac8bd0f9143ce3e588bf0f5543c644a88710f4943be10d90ed8f421f9645787e4a1d712ec27a50e98dce16143a941158222045401450e7881a1c441e3466b8dce19ac2fcc2550bf1439612685f2a1c70e4c1a0821507b60d72870c5a50bd1) (ReplayFast.packedGroup 6 0x43e4054534f881a1c443ab534d8b5a17ca9a5c5c310d620329a4c8870f814d1e341863ca60f129c98353458b7218f29a1c2db22d54d0627084e50d5d4cfe29c855ca67b20c499dc7a701454ce6164916aa66f1024948513582da15342a7913505314cd602384e7262d4cce3688734a663050c997c4cb02114c86990932ca29f00f48a7532d81da06240b143c78e2a0f1a09fc38f027704ec09f8028a65743dc05e53298f9e1ebc05e53278e3e4c9633f862aa647186c2b05321a4d64a6a98fc01d01214b6e15a92daa63b4a44926531b89ce114298cc6d50bb54c5e2438450a62b01b401453138e3e19fc313531189fe1192987d2ef08954c362378448815b012c056530b90be15728a7c625229e4a6a056c2b901594c2615a8a86a60f015c895530585ba19c2981c85d11094c0616c838ea5ff19d42ca85e509da118a97ec2db019d4bee29c8846a5f301cc16480d083fb07f401452f78a7e059297ac19f006a02a2979c4910abd4b962e785d70d5d4a6e26a844c8983133c27780ef09814a5e36485ad0bb5487e87a853f243e058a467c7b7119d487e00887dea41b179439e8652a40f00b405151eb8a8606128f0c057017947561549214841b08343c251c180ae44728c2c07323dd442603980d0a1d70b4487f50e1837e21e4469c009017923162fe82d10cad09c61388279071d230e03980ca917f015c3ce90f7223922f6036843f241922de424872a915f00b488448ad8d3a4a6a455c09b23a922a604f9206914f026c8f5478980721e220c2c0350309228e154921e913310dc972487f83364a5a43ec6e3238121e604f91e090ef1b8487048718dce46122f5c6e10bd517a637085e8889310dc224444d886e1132225c43708950f061a183c089e71b8c27944f58dc613d240fc6e321d51bbe36e86ee8de31b7437844f78dc613da3a3c6df0e8d1d2636f87488e8b1b7c3a244638872118a0b2c09f02c9117621c845c88c310e42304163813e058a060c09d01810d761a0835c86c30d041b040bb813a02ea061c09d018502f604e80bc88bf10e422f40a38136028a053c09b014d02a604d80a88f6f22dc3db481d903e20723f5c81f0fd51f4e40f87d28f67207c3d9480b917e202a3f1c8bf0fc503ce43b80f290b321dc42c484d90ee21320fdc8a303f521ae451887e907b228c41e485d918a229a3c3c8c50f0d212646288c2908b231443e4813918a204a421c87111a5206e438881a826b22bc09a4013915e004a41bc8af106d1f7e45e87de8f0b22f43c24841917a226241fc8bd10d51a464568690901f22ac348480d91521a422d5c8790b55151642e85448983212426044939086124a405c8410925202642284928fbf20fc2494371901e0dc23e0c80d06e11ede40583708f6b20241b841fb8fbe07ea09ac7c1026903ce3db80f28f0f1ed407940138f0e004a3c2c785002543fe250809d21fd482e023845288ab10f422a51c58dd247128b6c6e722d945ee374917aa2b31b9c8ac514b8dd2452a235c43f08d5119621f84648e9f1b9c3a747578dce1d5a3a8c6e70ea1132622084c88eab1b9c3aa40ff869e03fa1b5c34906d517d637485f48bf31ba42fc45f18dd217c2871c6c321c5439637490e48be71ba42f945f78dd217da233c43f08cd16de22185b6889f10f42274457887a115a229c43d08a514163758504a3b31a84905516b857645aa547c43d151d2276039911890df227443741858136061407691d901510a36011828d02ed4bc61599168a5df20a43c952ed856608d28cfc2310dae467a906c04524194bae2d8802885bf0b7c1c7489f90e2227a974c2b304654b9e39f86568413082408340bf80c6027421c87930f5620d40408083017a02fc22f813107f6090488452e580720abc2df8788a5c71c2c14c52e180d201ac1c752df8bfa195a884d20901020e848845171a2e2099a96ed14f0c491e6e02080ae8133207c3cd4097812e005404c52db8c260b7414a52d98e4e157a887c05d241108ee1b88691221e2022119c23b003208ca177c07105de033296bc1c1071d1f263e488bd25ab1f540f752d3a3ee18a2430c871077a206c1f5482590c222fc3eb81ee90230dc441288108f9722fc3e5524d8c2a4932968c38f00e20b9406852cf8abe4b360f99197a32e2182228c43d08a14ad62a581c725694b2e7d48e2d0306397a7d4c17f03323ea2964c7930f3f22fc3cf52c7844e09fa962c5a3096d4b0e39b92c1884e1c7c51e52bf8b4628da95ec5a309614aee21e805308a54ae62139072a1cf0d2c87352b792f226143b1898090cb219444e882ca4570b2491552b582e64ace00e80caa5631c3c3a952af8e4e189a956d1830ce14aae5a88b410ec62d4a954cf7d09aa424a953d14506194a96174838e811f019c021808ea54710c44f843c78696102c1e352a1832e06040cd8e32a53f0bb4068529d8e4e28f294dc6a30c2217d433a5299947e28dc3b18a3aa52f122c39192958b3e157a949c72315b54a461a583c6a51f0bb43098294a51b167c5de528b8d1212d2944c351024d4a1e3e48109117a1ee2942c41d06194a0e30b86aea5030ae493fc1ff05311fee40f87faa4af005492b527d84ee055c04748a7914e1a4293dd21715b549e607b8128a4ef007c11a5257803e08c2919c2ed0c26495a447c88f117e48ca93ad2690d5d49ce176922aa4e3)) (q (ReplayFast.packedGroup 6 0x10dc3c454e1892a0e04a6fc07923e94e76186945321fd43ce87b90fe90f34e748798878a9bb1e7405254db887e509c8aa807301cd4cae02b932b0f39536623e900aa9af037476254d5855219ec31354d383621642a68c07322a9533e4698162a99b067ca4f94cba2821572a64c19b1ff1531e2858466a98b018c23054c385da407aa60c0d7015d50060be9400a97f12640b7829aa97b0f0ca5dc3c50ea152e601c9464a22f02440498249222d52de048809304920552a5ad13f0ac5037e02080dea9671cfc2bb54b18f4e22828f9d1f3015152be031845ea95b0134228532d8a7e4cb2a55c2bd2953183414c54a790ca1582a52c7d310d1528e0cb8ff8a9431e943d880a5000202f2a4fc035033e028aa4ec05d08bd526e0c694038072028a991c437007213540cf80a30f3a1e843d187df105644fc991844c8f7305240be80ed02121ee487b90f52805462e1b0918b029d52664528230a92f09542f9549580fa4682a49c70522b316048ac4709849209f2127c02923ea093c1c747078e0e1c2424d474587fa1d12a48c015003e08e2a47c61325e1523635c86f0a91701cc06654898d7a0e741ef91c8a90f01b423385110121521632e8750a907181c31f54818e0a1d4aa22c0e3016548fe29c923ea27b02740df8543288a02f241ac7a10f3e20ac89e8835089551fe01b947d855e0292a3dc001014551e698185e8a8ef17ec38c863ea8eb1f7c4468626850b012c1425473a3ce45c62c784130ea120d602e8793106a02040418461074245c2a18c05d0a7250c2a38c7f110014d7e9af915ea8df099c3f785c2a8db126431e47ef908a1fba9dbc02f276d51ae2a59469834a457aa33c02d28cb06640515463a6561e42249c49328c344fc2ad545f80261e82a2ec1b301791ed642984f48f0f1e1c3da545b80ba4dae016936aa8b314fc4055457806a0292a2ac1db0619514e87b87f2a8a312940de80c0a4bb10fc92e544fa1ee50d2a26c01d0129512e2a581d6a893224444b87950fca1fec10d83110016079403f54478c0e19c2a22c7b3108d476e01984a108de47848ed844aa713184c9c4544382b6048a987c46f00664c3aa20c70b252150fe0a18126a87b1e4489041138052044c11c40998132020a987d1210b7e4c3aa1dc00900fd50162a49404a87315242a3940c901322544045437807e16fc226543580c6128405e54338a06119aa18c53d0a7600cc237845f010204c4224844b08be118426985a5222550be452852ea85b139c9fe5225a44a103c930542b8ae613b4233542985a20302a13c06d087e12048aa511b8082446a895c4a72255509626a884910ca4cfaa11c71f0b3e158aa10c3990ddd507e41f885ea83b20b4418873b0132507408452ef807a017423792eea83b0024040541b81da4f9a206c711081a1d42a0cc057007a4bbe9db92ef10914d7e2058176909300f49af472990921ca206fc0df282f0b0c05854158c2e4d02a09c0770be61192a08c1bd0b364f42a07c54f0a9a50362e585d10d5d502e89f8492a81347948865407a67e4f1c3d98868a80b185c24d540380ae123aa00c02f00ae4edc3c987910f9643dc24753ff836647829fec47908a14fee026911b81be446a9fcc5bf221b17f488640d980ce03620aac15d02aa0e3a9fbc79f23d94d6e306935aa7eb1b3c2ed53f389461f7a16fc0cb05be03329f8c44712f54fbe01180e9046e0d44083537783fe4dda952c2e525490b7e20782dea67f166c99f4b0d85fa2c3206cc0d922314fb607b8176a7d71e4c3cf9206a7d30dd40e953e7836a150c0b1420984121e129b5c19126d64eda8efc15b23bd4f960378071071d4b5e0e292d6a7c7213440753e1a72a126a8b8c24322e221da8d6c4bb09ea13748d68852a7bf14fc0d9816324c607aa9eec53f03664ca40b1415782ae4b829edc01f046d4f6640387ed04d54f5e92d912882a7056c0a9838ea7ab013c1b453d3887e44da9e8d3c7279f07ac9e6c7db0f5d45ce0219172a79701dc1c753c7894a4f1a247c1b3091e02f29e4c0ed02114f1e0de80bca78b13ec26453c380c612840d9817f278302f487c80a294430b1c51053bf8bfa192c31252ed83fe4bb29dec60722514eee02b8080a7734e6405153b7829202028e7c461239e02f29dac61322514ece14a829904924ec620482f2a75f16642ad53ad858a012c05a53ab857a02d29d4c2bd01654e9e8e9929aa74b1cec3d153a3854202929d0c2050b6d0836106810ca73f4e5c87f42d785ae0a529cec4a5037e03029cdc1210db2048a9ccd1d308954e5e3d5879f01494e5630586090d5d4e4e09081230db20da29c8c2050bbd4e3e11882350ba60daa9c6c46105921794337538b8c1618249a0538985da0a6a9c3c80b10d94e1621e849aa707153c1e28176a703096c04151fd80a247f29bfc2b70c794df698387a900fd4dee2ea92baa6f311848e790fe82570d44092c12b002e04929bbc2bb04694dd61508263242a4b2490453738c1a0adc14a53718a9a1aba9b7c885108a170a9b6c04f046a008c091536ba592028a9a3c60705824d1a9b4c2a122424b2490a5367833e135445553658f421e54040535b887a114c228935b09354d8e26a8108a6c343e487f535f89aa11229aec7ab0f3e029a9adc5490b964d029acc3a90db20daa9abc2c3150d4d5638c863aa6a7014c2ea8456a6a3) (q (ReplayFast.packedGroup 6 0x10c21f80f72b0e00a2b18c035014558be2d690e4ac5b0d1c1a08035033e0432b15c48122e549b601c83470682527c26a926ca74f00e49d3949eac530d141a08037043d49b60cf926d0f41589e21b88aaac4b0d1c1a084d50219588e02680b4ac430524083561f88f6482a8f8c345068247c2b0ec345068200dc10b561b86860d040cb841d07d14fe615193f8a84b0654a1254b781b652dab0cc59b0a725332b0bc8690f4e527a883c0e5220d58562cb84b2ac271a1c25a5611808a441a8a4c2d12291583e1638294ac1b474c97a560b82aa0252b04c2bd2ae91e6e070879aac0f015c9e356058a72157ab01c0dd113923063c788c10e55492e220924aac0353cc0e7416781ae02c423e948b050e059aa0dc17d283557fe0d287baa79305240be93c8abfb11dc25a55fb89062a3aa0ac07f0016086a906c4ff262248342ca5269887a126c9349414abf3141c23255f78d0a12d2afac4390a7212743ef46738cde19cc209861121d157ce2dc844eabe34ccc31d55ef81c64d5aaf6c3b9237957ae0288483263557a629b94ccabcf183414a55e5894a50aaaf1c04708f611421e3c16f078d578615a9444a95f11bca57557b837a12942cd85392af5577e0bd941082eb164ca5e817502f203dc0d755dd88fa13fc29655db88da5522aecc4a50179026604c8830a7e714e49f955d78d0a121425a5577854202a29e8c1bd27a122b64569290a96f019c93394b72aed575607b817083fb10fc03b81fcaba714042c846698cd2126aa47c2dd291d574637f872aab9f1b0c1af52cba5424b2aa9dc5692a7557361f3821506b9572e35f835e86d30e9c36983688e8f10443aa46f98ebe1be43a3532ba656481aae4c1832ad956262539588a8fb00e4a3e91d3286d43b6876821eab8f1044a4053eb805a015c9f5808296c31a0c5b055c587521b5c114836cab8716e49dc55b9ab72058aae0c05f00c21edaadfc405085d56f61d686cd06d14e36250938ca2ff45fc0a755bb90321e8aadcc48b0179232646487ecab6f1e5403f55b591d200a2ad9c47d097152de20794b6aaeb0384aba55b18006058a8e5c043239556be1889145014d56b612a82f2ab571b2437a557baaf615caad4c7b310e5569e0609453061956960cc80a6a0b70c2c1cd830c9cd3416c1528e68a74700dc9d1552d84c60a84188551d8b3e109ca8e405980b254b2ad1c05900fd56860d29156ab3f514c185559d81ae4542acdc4970ce956660ca9104aadf107cab7559780e6230c23381b109da15ca1b3c3ab06cd56563098674ab13562488e559387860a4aac8c3bd2501563e171948a81ab0ad406a54d1887e5342ac6c05f036e02f2ac5c159012d518ea318080aae755cc2f95277802a49daac4c7b1113e195aac3c01f0bba11a2ac2c49f08c1560e02292ecab0317c42fb86a3249a49a41c1854b252155fe23f957d80da11a2abdc8730f6602f2abcc53f03660592abbc067019955d602080b0aae716cc14a5571a28e029aab7c72307d555b60d981ef0fae1f543e590f7018202ec245956b8012058aab4c19b24b1559e8a080a6aacb174c2e686aeaac71c9c2fe91f28bd7090c2d285eaaac306f45ac555f83764782aaec4a12aa549fe15d927eaab717f4302934aa71b018c87b8833271a447206ac0d505b602c400a80cc850b038c14255498b4612caa43c48900820384a439548aab314fc0c18162a62f010498b55578336166c29c92d8a4c3065c054522580ce034c9309225296d555601c8448a60716943009303239950ae29c883f21ee166c9e381bd00aa50aaaa9c83321ee018ca5780bd09da534aaa8c47d0965118602e8460aa9f0aa405252138552484aaa6c82f112a188aaa5d10b2911552623f954781c212caaa2c1992677157c99d8868aa871aa434b85ad08a613aa264c0fd0991550621f847922a954fe8eb80a2aa7b532c053553b8266207aa9cd4f303ad4f2e03a93caa7ab049407b86cd075a4f54091408b81160ed40af5537838e05e2a9ac67709612f0e34484b097632ec42238bc2aa670cc491e4457809a115aa98c48902b214d2a94c47d2a5154be02e846f010154b602d8806aa57127c22f552989fe14aaa92c3610ffe5492a93c4bb09b95496459948caa471014a885521863e0a52a8fc43f093554760a481f2aa37038c21855198b4a08eaa8bc17f280554560398466aa272b2c566844715a554461d8842eaa1f11e422753db802a4f6aa86c32b0861542e0278127004608daa84c14903d1541e2769505894252baa81c2ab01512e46203842e96b7161455ac4130ea92ace7628ee70b7e3c1a1f2d2e507c3014c22b43d787c20f941eb8b9087a72ad41e68ab307922ada1e6cab5079a0f4c5ad4b618582520a5acc05728c6020a55acab516b20f745b055019ff6395a725c5692359046e08d8e4aa5c34b8401454ff80720292a7ec2e705d60e3aa7dc5d90576177a870d0f521ee129487054f986b23a629dcc0392771409e37486e70ce9392e36c836c9c7b38f47254fe385620abc7f14ffb9ff6409c1558fee9ff70a941508ffa9c8f0a7c72354f79c8a16fc74454f580ae02eaa79c40f08164872a78c0630942030a71fc2a905460a9c71f54218d725082a77c03923ba1122a76c49929d71ba4373866ca9d3018c02b8dc0a9cf015c0414e3d855a38f2a72c07508d1538e02781208f13) (ReplayFast.packedGroup 6 0x17f404d84370b3214e49f98493111a111cb7c558384ea560ab7dd6e701454e066188c2d071d4db601c8057242a4eeca7787a10286132c3ca938126d95be62fe86790c4546ce8d98f6ca8c7015ca31433b85660cea6e8c5391ba15bde33c9560906b00e441a56f58cf217f4b79c721033a47cab78c3632795565633c9594ad1f19e4b474835894220d29ddd21525924eeab77d6e724295836750960d1df95bb61578db8adcf129c02b879d0f4243dc3ca80bd223a5b9c04056eba7964552b74d37102f155860d19560adcf04bc1fd88af85a622bab72c5bf0c51056e0ad84e90a695b8e0cc92958e3e4a52329c6df0dc2194ab70cd9909aa37da941c29b249a4a0ab4fc5b92d3d5b7e8739232adbb0d441f456db833258162cd9604adb30d4411956d7833e1c7c8f956d588de443ab64c05d0101477e02791dea5af4b5c884553f82fe54fcb64560f8c26583ab69c42703e55b462ce842703e15b3e1a48126ad9b0064b07563b8cfe58ea2a0c6050a821f7ab65c2550bed5b260bf93e6ad8f077c18656c589da14c28a3d1472a9d185e30b8294ad870e9c1c753218a7e4c82b5fc4e906ca049aa52d6bf294a4cb2b60d1f70c555afe29f84d503121572b5ec2a72d77027c29f9474915b487487388acad731bac3738594ad6f0a9c393862aad6b1c9c0c7855ead67483c3878750ad6304c440f555b8c06556ab57c40308595ab626a89a0ad571b9429956a98bfa4fcab53c59b2aae066c9665431886e20cca1887deab2317ecac856a58bfa127c3ef511389a61334889541d90b213d23e8c0330292212426a819528391efe42487bf2d1115d63e88574a8eb1c9ca3a40f989c603e2992c7212649290e2cf8a42a96b52d441656a3836a150c2bb56a1a7421aba07cc0f92789080610085b6ad3f132ca85569d884e1cfc3c0569b877a0faaacac5fd0c4d4fb64248df2a6df06949f648b98b4a4dbc2f44887910e22e296ec85d110a21da93ec6e70dd209de1769594839717f433d81ca84df16fc96e40fb81f600a20e5c03f0b7e0a8c96e414586920d3411b413580065562075c27704de0e3a032c0eb00ca05142788134811f03240e5927d011d0c0e18182f9162d5a6640387ed04d15a5e09b838ead2b0a9c94252a5805203d49525693836a5a32b1ac1ff22d208c411a86152c695a460c99258ad1f17f496e408f811e074a0e5c04500ce072c064968ea4fb011403380c924fa4b5ab3bc04504ee59da97cc30d03624be2b47d27d071d5a360c09258ad170bc48845689830600cc0a480ed26c54abe15392aea567071c9598178ad0f0f1c14d567f8a7e59fab42c1f3232e158ab41c867112a4c9aa3ac5fd0cf651d240ec81d112d1f4639e925e8f9b0524a0d87d10f9a1fa4a0ac79528295a06007810cacff060c2ae567d884e16740f7567b90be555ab3cd5f5261714e42cd819509aa4c2ab3bc36304614a1e0a4941b02fa03b49435675912a18a2b39d673062147e6aab872723f159ce8f287f4acdb0654b3656718e7e2f32b37c0f7034a048ab36c4d5267d59262a59648acd710142155669884e0c42b33c19b0b36555c8cb9258accb167cb31c42103dd5986033804523e9597e17080cf080a0cf2b2ec17f03323c6a950c055270249da8cec19123393ea605092a11f51596e0d79649035559668a080a8acaf14fc0c6855eacab126431f42df80e20b7a235c6e90dd601cc235506582f6065c0c88fa920ca1eec7a5526b909249ac9965653a0221354798560dac1a21229bfc60d26fd5946374846aac9f066499f564d893e5272a48c23329220cd418e80ccac87150c0da8164ac4b183416d8296ac370d3c1a5817699d3183431d4ce3ac3633a4671829d0072590ab0dcccf056e338aaddc0a92b760fa2689c1ff266d338e01c8d1319c6028c3d2881b2c3633a29b8c54f26e1344e6898ccea66f0a6499b82949a275894689564b8036009c118564981ee05e2b23c6950d46177ab12c6870c1a0b6c14a820526861114aebc63d0bbe1b3c31f4ce3832e066467152e78c1a0a6493f939082a3128c973408f82a2023aab1c1992771344e6898c64aac30ac4ab1518b872e462a89ec4a52279123e0be848ea7bb060c9ee5135893244d2990c03d26414f7e0c193dea43f027c90f43d7894a55821e6c3d70799130621c84c0918b19ec46251fb813647eaae6c03d2c4947c601891f0a95f1284a5755798d765732a94c1832af153862d19528a4c300b493047b9805e1ee27f1c2a91fc54d9e1bf94e08b5710dc9b3443b887616aa079c34701e507ee1a281faa53700f494d46f981ca575a1fbc3f70df1531625094c4a91b0e64a4653c58a8e4f12a16c05128594b7696e844aa4ff183493f53a18c2a4e8208dc3ab0235591652c8a3f0ee2296ab21c0a50f4a206cb0d564180da11fc8834d298f46500a689cd131a5158fe0729612ac77109c186563988060bcab1bc67b0ca915ce29c8572ac5310fc89c561d8c9e15daa59c599296549b615796289a270274b1d963924da11fc689526da4da10dcb1b945f280601543d287e91036322c0218ce92c36333c0729107012632ec12d82ab2c3958e621b809d00c658e2b1ec7530ce158ee21b809d1856015cb1cd45f2c6f068c6745107808a441ab0dc2a52c3558d636b85d8a2ab10fc8aa545f868e0d1401c945f280546d68da866cac67)))) (q (q (ReplayFast.packedGroup 6 0x5cf60cd973cab2b0ac4aca483d8b6617ca406c83d10195d6e0ca8e62aeb31e7436084cd2ab61f7a2a2c8110a895d5e39184210f015d562f38690aea70ac483357518e161cd2ba7c4cb29595d360e380ceae2f5c5c3d0574b81fa4f12ba4c7190ac55c6e0da941b0a865c6a40ec19306b20ab4390881cae8f18349c251eb836a47aaba2c46f28b5286650c836713bd5d0e0e39648ae830ab4730443b8a7e060c94a41f983f210eab9fd70321215be638f96f8ae27474c6f9481dae26207431552b5835e4ad2b9ec7270ac5233e42f96048837106c467573b834a4572b9cc489296d5cde21e804723e9589615b9624aa0700dca8157358fa621cab99c047090a52dab98d72b1ccd24ee49a821312755cbe01d819306b2041ab96c81d2e255cae15882af1fe55ca61ac821ea1db06741ac90ed01515c9e16d9372abaf110c24b95d6ae3f0114950571b8f9621b42bb5719892215dab8bc82b08995bee31f86430c12177ab06c1992c1946de34c91b6a0cb066483256ef826e074ab2cc19902fe3692b15c06d2c555776af28dfcab87015c9db559388fa152cb76915503924f2a8cfc275008a07fc8cf958284e70b64136c27304da0e3aaacc2d92b25234e0d988d32ab141a60cb819920d14dfe23f963e849f093c096868726fe16e49dc91b3832246caaafc06d08fe119a127c12d02263df42d590c2847f093c129838e8417082c11f52e3a5c64cdaa37c6c70e694eee244963e8d3f0adc31f412d825a1a1c34f4d4b8d0e4dfa6a3c039034659644f1c723247d1a7e01c869f014a1e8441595c2825b1a7c0898039025a010c6a3815901ca12248d6809100aa01b485784a1014a278c50e879d064a43dc51a81df0179351e0898f06825b1a7c089803905ea04b41038d471a963c1c70196ef291e436211fc23f0b5251ba096c69f0202044c01c84370136351c6a58f07203a380c9dd921500ae050c3ce87a129de43dc3ca882b0996539c22583a104ba082c3c284bf025a4f1caaf90cd0942168caee90aeaddb168c8dd555fa7fe557c3c356e784060a6a970c6cf0e16559492593370a9a126a34fc69f25c21a1c9bf85b9032e4ee234fd2e10556044c01c844505ea351c6a58f07203a523c34f90d91c065bec0d190c2ad9f1c8c2b152e1ad9e1a1cb8f92e0ad9f044c8375677894a518ab06c17f1f91570e22585b926fd4b86ae1937e8bbb06ccaac4115831a36a2089c11501b2044a08ad60d0226039401c81152c8217740cb80a90f4220ac22585b92b05177601c8edf20c2018c052879d091243dcaa493c720d90456b06861900721114b8c819701521e84415844b089244ec55996530072583405487a1105644ec3ce81130bba045480545dda1ee00e425093c300c63e4c9e390150a96168caa941158086039421f806d08fe55fc04895f713e6177408a469f856609d402292a12b0607fc11896770dae176434f84430d4616bc99b829501ee0b64970560d82260abc1588ff92b0616e4b8f93b882af010c0498157012d562e2038670a86356f409353e3869e5b3a9b6c489220d4a861a4834d046148260e380caa35b1224ac54c8b8912552219dc2db0675044e6458112906b43fc32594c4830b06cc0c24113822620d46e98039014a1e9444a948f1c0a56547034c8f833206446c84c8b8562044c6e94835822600e4b768835227620c43d380a9115f065c6e94835822636e225ec5a30971044e08980dd2dce00e4b8d80a50f421e543c485b9097a037402a9118897b482412d9716822700e4b8d80a50f421e543ce90f711320bd408988af235a015c9dd936b028e323c6458f63097a20d28d6cea128b63bca457c039014a1e7487b94ef0996583402b93bb278e4dac0a18f750b46577225ec057094e557c457911c82275b9c01c971b014a0bd4080804f022612f4a4791ac897b00e405287a110561e543ce87890b7616f42dc94ef27c617f4419803918ca31a425e8ef2a35b42c441a8f08822700e4b8d80a50f421e54b7387890b72013c21f91ad291e0acc0ff8f092542044c9b651adae365b9c3228039014a1e843ca87890b72013c3d28895235a4f8e02b920904b64bb28d6cf091dbe565478544bd80ba12f4b268131010115060cc81911e5912f6419809b086e127cb52964d235a50c425e95270a824f8ab73c0392e3602943d087950f4a206ca7784cb11325b9c76280dd05b6033400e801500aa02049b581431e62049c091835102f63fe4b899020adcf226465d8cbf0f3a43dc17a803900ae5b9c9e3901f106a4054342900b2e4b168cb91c47d09615c862cb84b8ad870d24b61571d85ba4872b8dd71b05620a7401c971d01ba0b6c066971f01464ee43d085b90f2a4a82b8ed48f05620bd4b908edf2e3a41c2b90c2b12e3f0664833571d8bfa015c44c8039013610dca2f80a32772187c3d2889f2dce129c329522d85ba48b2b8dc2b12e3322647fc51ad906656143708833013617f424f964d286246b2b8bc2b305b649dc06652e986a24ba2b8ac3b3085d5c4e390842107dd5c4602792ecae1f1cf494c87650ed62912b86c34b069a0a6aacac7212b295c2e703970988de42cab83c5bf2041474e97a91d3253547a690a85fd23d15c1625287de8927128c24957038e3e5652b80c73714995bfe416873b021d47a62df91e8adfb007c00c8090a7e744fc2b044938e3e) (ReplayFast.packedGroup 6 0x407c3d596d311361fd409e8cbb197e02e488e806100ae017c6dc8041223602c47f6829d057a407433d88c520b60c2c1ff96988173209480f87ab2da61e4c79882d101723fb488d8db92bb64edab69c13d018202f416880571fda446c6dc54d9a0223cc402694d92005569e14e813d056a0af47f6901d05a2107433d95a6a6271074989561f8cf65a52412c8251fda1a1496255e3838e164aa6cd5db1091530e0588019266d4f9e2dc84cb08da111c2279002904b2094808531388622382412c2f52042109c2cf979e8af7120caa44575855256943d287a3112a44fc98984912dc504f6246813d1d8a129c80f857520422094722857b21fa57dc80e8fed055240449899213a1e256922bdc575027a3b14253901f094a40542bd8fed11471a1495e457b904a04f476284a5202a129c80f85750942402c17a80e700da119c451901d0d0212c42bd93d2914704f476284a12016129c80f957f0bda209472290210c3219fc95190030072484a412c13d1d8a129c80f85750b063fb425290152042109c808859f0942402c21f93b50c263e4c0d98183104a55b480e82c90d0212c4b698670904b122c2cf8427104a4a522c1c0e32bed15d609e8ec50942536209ec8a308fa160c80a88a300e6530c06680dd1fda4f9c722813d203a48dc6dc802d2a9e1e7441f91090362128c80f848b2a2a13b4af18597095e15d2af1c8a300e6530c06680dd1fda4f9c722813d203a48dc6dc802d096219dc8109213af46484aa61c583202a128ca6153e78b064054251901f114601cc06b91eea547587c98c95e28b07160c45192a3265f11f425a52a3a02204f480e848d01ae036c06e932f1c89160e45192a308fa230c25985832a294a8e9f388a3827a4074805849f203e4a8c33b868520423fb4bd080d701b639146dc88a32f471c7c80857a1a022402c951849f203e40842cf86851fda109c24e90152f3f168c2188a36a547402c24e90152f3e4a8c722579f893a40542d19011027a407424684b701b60374997cdb91fda519c15487a5112a4c4c810413d827a402c24e849f265e405480f8e452f3e036c6dc9011093e407c3408607093a4054245819928ce1e8c89f85a3096211b42419003277216e431d87190abe167c810579f8d024b1209ec13d202a128c80f979f08fa43f2bcfc13d202a035c06d8e451b7240440cc94670f4644fcbacd02113c63fe209ed759027a4f9e25694d0827b4f9c09e575980e648240958f92a7cf01cc9f3565f8b1619c2b12c681096d4cd68018f31266a36e29f3d3a901ae48247c9532f893a127c80a901f0d024a8e06b92c4a527169c30d86fb26954906a1c938482574a4c80a812b1ff24ea4722975902c206ac808979f234e0374343860d2c4a235cb2f9240a52704ac7fc93a92eb205840d592931fda469c20e8431156d4a4e06e868711ae597ca0292912c4904ae7fc93a91c8a5d6414e97a10f4a1e743d0881b21ea1e543de882b27ce405495180db01ba36e499790031c8a18347fc8fed083a00b414e816103564044b448f310b464a4c236847d095a112c224900b0b72132c02e863b01021c640a1812b07dd4a4e7fc84b10c6e40842189292a65f18349d48e45005a5d646608cbd270a50e4af584831e62113c0768149265d5e866608cbd2806498480197331b714f9ebac93a91c8a06d4b2193e7077a000cb1280a91fda1e8c3ed967d20415e7e0da95a50b361e743d190f50fb644fcb2181ef079e5812951cff927525d640b081ab056e3fb420e92a2a753035c9d4911f02c25e7602481a8a753035c9d4575983023fe22dac02d0151094612885b50be9526e0d99434a5e7029c3d287a3112a44fc9798628a54b07fc95248ab831a026c21b949b11565d649dc579b81b2093aa38c35d28e209a296ec397020a0d827f2c6e10b4a4b72562cac5054a0a847f94ac5a0460aac7f243d3895a18fa1e6c3d3079a2b1455f83cb15812b161ed83d115895e66bcc979b17761da45fc579b8ece1dfc5e857998ef61de43b08bbe827304dc09c80ca9c5b397c70c81891c595e5e3ac8a3c8c135c3c52445b78c1216daa63c51f298d5e5638f91feaf27033420780caaf235e3c73c81911ed95e3e0ca81991c455b4e2be849aab670634051413d8b4604f2263c59f2da504f6ad9847d01ba536a07fc4c7027a03faaecc0572bb15e3620384010e2d5e2e1a6834b05660a4abc4c07308d15e1e3e58162af0b0dfc1b982832f015e0e1a68349009e08dabc0c34d0692012c1628230aeff0d341a485d5046d5df6bb88d48ae1b1834b86577b869a0d2c9c44ce583323392bbcc29d29530d341a594a894cb107449b41dd85720dfc1be834d06960a4c14c861305e507660ee81e103b22b420eeca7903ba2992bbbc34b069228b65168a3107aa28f2bbad4532d2952ae1a6834b29552e4e1ef83cf17255ca62488560ae3b43e4a01523ba47605e2b0dc03b2e51512e1a6834b2e3905c61be838106960d3c0b8944b2c355dce3ba81eea89f513c3ce5771869a0d2c15b94a8aedf0b2490e571f84ea5c7abb6c2e30c0e1a0c337576b86fe0df41b9838127014c561a6834f087e4c52959c54b25655da60339736aecf2b6c1ea8ac4a7c7010c0ac93e2aba31afcae8576581da4f72bb1c19720bd5d86aab8e609ba337446e7571184b65c42bafc19702fe3e92baec79d2971)) (q (ReplayFast.packedGroup 6 0x402c0b38ec500ae1f3c7988149202a02bcaef9010997f1f3c7988cbd1b7205240958e45104a400c02680b9202a01742418a8f20220654a088ec501ae02c425a86351ff2408480e84212d4d32f641290030256391405c9015198232f43cd9733090a521c0bd8ec5295a402c80884cb222d1f3e80880b9202a32fc3e78f92997f04ac72288252006013405c9015027a0694b9d879b2982038c6dc8ec51fda06f48f087af0fb6404405c9015037a166c91548258256391405c9015027a209479880492022166c65f8f93034a1e6c8ab94c11b72038c7628fed037a47843d787db245755a47fc4cbfa02202e480a87cf8256391409e81b50f9e1ebc65f8ec523c250d405e8db920160154070922588fe472a65fc0b9202a06d40958e4500924ea480e8ff92cce448c7f647cf830602e480a81b50b361f3c3ed913f2c8607bcb0283cf1ff12096412846d020204ac72280b9202a330465e8cbf1b721e6c0209487244a05ec8058ec52022594c88bc063280d32fe412846d0256391405c9015027a11bc80590110a72166cb36885f107e50ac76280d72b2d209605c9015284a4042095d011222e400c412812b280520963ce90f7197e40444128ec50172405409e81bd286a50ac8054cbf904a3b1405c901508da32fc3ce90f70912581c6dc4cbfa22e400c412824f0072028465f51178906445c79880512635445e4128ec5222e36e402b901101724054a4f91a78f3a43dc9e35117a02202e480a88251d8a12140238451099632ea55ac1bd2bb24fdc3d54a038b3a1cfc5018ab5149132fe8d380a4904b40449158fed222e400c2418cbf1b7202e480a819928ce1e8c3ed913f2c9e132c2288051104a3cc2915d1172006120c65f8db90172405406e9613203a404429c819928ce40843d1913f2529445ea5180b9202a500c3d1913f2eb2404280fc0dd096d199e3338255107932fe05c9015198232f406d9733200632fc798901f28061e8c89f90112ca614e42d5855d08da585280fc541197f0364033923701b6010c24491169977593c0cc940710d20004096c7a728c904ae0d18ff8817f10840f940b9817204b47f694d7202202dc0968fed017204f465d8cbf025603940718db91c8a519c02b824f005a4dac3cf90031e6202fca16900a82574044236812b203a04b47f680b901ca038c2d184b11b72391433b86850332519c80f90210f4a1e8c2fe871f0b3e225489f862327ce158a40bc0472416114436a9474825b4044095901d102e48bc0968f93030614fc94a9020902f1eac3eb93b6825b3fe420e819b0256407415387270a9604b472280b901c236e406b8ec500ae04f440b83eb077a4dbc79894c9260e4474915901ea993066c0968e45017203846dc87af0fb620960a48824a8d30b4418653b7825a391405c813d01c2035c6dc8ec527fe47847c981b10a9651a47988149032a20962639020825b04ac80e90210aea4042095c8251f2604ac4128f93025a1e7487a90f7027a234c808515f88fe12c2095c12b1d89209630693352016457c798854b025a1e7487b80b9104a4e1472290032e8a36e406d80e50b4612247628fed096243ac340901ea49f596c927515f8a9604b43d287f922be3b14aff9743038e18347fc93850936008401380d12e4e0b241448fed234e575c20e86770619457e30693352016018c8af53358a96547a8afc12d0f3a43dc09e80bd036240442a5946922be05ecb2483bd223a0b243068ff90f4a206c24d802726e63fb48d3956f204104b60969011276e3914a4f8039005a4cd29dbc12d2022000c000813d276e3e4c9ee93a91d894ede096802b276e02d40d28824a76f404414e95a5057a3912455c049275504b605c813d025a391406b80e11d8a36e480888250092532415e80b5034a3fe47c981b327fe1ebc3ed9665204120968088f31032a02e40708db901ae3b1402b813d1e62209480188ab08da11dc2559401276e402c7c987910a96554a455c0b901ae3b140708db9104a400c798814900ae038c7f68cc1197a2a3ca1c9021270a131c30387d5203e43dc89548259e62330465e96530fa21ee4236846f1f26402c2a59593262210fc9e9849b06ee20f2096d465202102e605c8e450af6400c412901f027a32ec65f812d0a6e152c8088f932bb622aa096c12d1f2602e4722857b200604f4a6c85fb202256ce01c8437013614fcad954d9825a126c7fc8f93017239140c588d7017206aa096c57b2006536405c8e45104a407c7fc819728061e7487b9689093610fc010900b2bb648240968ec521d63fb2b44c0b91c8a15ec801819728061e9444a8825203e183480e9595204156ce3ef879d2b65569e00a8077269a114aa6ccf3101723914808857b2006576c2d554758c2a176a05cc825203e3fe405c804922ae06940588f9328ea3b140d995a6a8eb02e48089157034a3e4c29f809f009202c414e8ff9104a407c09e94d900e6402c21c80d5057a3fb4a3a901ca9b302e402480b122ae06947c9817b20223fe4412901f019603340d882c9053a04f406a82bd1fda407420e85fd0cf6487c3f9830c81733fe4798901101723b14bcf8015009a0104a6c9209200636e44168f930e765a22bcfc0af01623fe405c8ec50352071c95996d38512033a05cd011104a407c05c91e51052536405882b5057a3fb480e96998bfa19ec95740b9904a) (q (ReplayFast.packedGroup 6 0x22f4164862b1a4241ccbba90fe8c5718ac67090ff28a658ea5d1c34d069631c490e82c90c56317a313c681091a352434d86ab0bb649541a6834b18aa189c3d287f91aa65dbcb1d4627aa9e402c01c8cb6891b1a04bbd8677173a3524633976b069a0d2c62a91d50f4a1e7444a90f70c4e1234bb791c08c4f189c6a9872119d52e763428cd094672f145ce83c91745223ebbf976a8c571c8420f888f0c5528be51783c914655dde20f97768b1b163420981410ea61a94282580787f604bc40353e18ba24f82c02c587256129165228a470eb229228eec03923ba1132a3ac62d28e95beeb7d8434b0071d6450b58018eb62bd2bffc403063e10cabfec403064210cabadc0b501cd5bfe01e929b09aa5bfa70dd2452eb6386a897c70f225d567e0c1959eaff7060c0ca8f16a48b49140c88f52aff30a8405c57f1806a5fc2bfbc46f022539167228e7b0546390abfac32126e50b7e1c582deafe7125c32057f1833e527c9d2810eafdf27ec4fe875913f15fb63b7875d15e95fae2ab844721055e6ebcd819b03023ebabcdd05703063e92b98c1931ed5597620281d295ef1d8c57b519d95ce2ba43ac8aea9d57425cbcd8e8c95e33eac3b6875915e138b60c18eaa830f061c8ce81871c594bceb98909284e353dc733415784e2055a922c19f1ead46c615992449f572bbc579876115ed339e6738fab0306419a673c19b03023f1a54cc595153241b2623c43d15c718cc2ec418795c6061c709818f1c3d061e0c391b095c70674b2e4ae185621c9c9794aa1954231440cd8c46954306640cb8ce695332a645508ae10ade2baa550c56b0ad22b8a54cca9b1532159c55057dd87462142734ce69054e0aa472e424b84965f72ba7c46d2e9d5fa6aae8790825b04b443457e7a4d252b2bf2c195280d5f8e38f923ea9a7027487b87df017a14dca69576d8f66581ab3bc1bd2ced4e5e01c9397278d191e3238460a5c3183415d927f03fe18f4970863ea73300cc9cc921485df181c17782e32eda461c067867121f618ea9bcc06309424de2bf0c0dd226149bea33819924dd034e02080d301615f7e0de9116afbb091c014543f8b36593c0f984cb287d5f6e386874eaf6716fcbd9542189aa5332394c6810961185e1ac80048c2b092417943e580a607fc97882b30c2e185497283e50d5e1b6411c42978d72508439488b28443183414b4219806201fa002c221000a0862becc715266d5f5e05c97d5a082098c6f957d38092448a2f1c6950bc55f4635486a30aa15f3e9f98892af9b06f40d98fceaf97084c05c57c987060dd413d57c781ae447a9f0c43d28724f82be2c1a524695f0e0708c8aaf8319c433697bf84aa17d2bdec4ed285712940cc942aaf7757943ce9466af7305fc870879d2a2d59ee29c96892cf546ee2a591baaf6f005422857b58bfa0abc4535323813614e42529322af670abc38457b189aa5862bd7c60d1a255eb604b809300d60552bd5d18324395ea62c885950a923fe2397c6d509d61aa48ad472da1b65c1c84b468b8e5a1a2c39757a786920ea41c757a58ed22fea8b0c3c525052dde65e916116ee2f32bd1c377071257ac0af447b808e11ec0368094aeff098c05c5769a0b25afe2df80b8997b1cf465e4b678eca2d9aae8c3d52ba1575e21e95d682b71bcc0ad41b9809e5afa032c1b900c94a1e0179286898314e426048c5894e23129afc0f726bd33960cb8ce4a5bb014cbbf46c58d8a4b72b99d7692e65083601d820c841300ec10453038b7a4c0a9f7c01727dd5e86386849aaf3f1eac3cf93a2af2b152c934575981da062443c573b84c600b49d190ef0f42002cadb57178e2a1abaa3dd199280550aea15957b0f3a51ea9bcc6710cda0b242f29378ad4b129404e90f70fbe00349e3568988725a92a68c47d29a1487e0c684a70366487c3ce94650002000c9ee5653887a48a2affc1c907865922aefc48726f5567e0d98a9aab2f00c41318082aaa70af43205547889621942af54d9857a1834058849b00320f1c14c54d7a5c61902a6ac6a90bb5532e162863ca99312e431a8a8ea94719b48da92b0a85b0ae4aba54298a0e54529fbc48921f94f9e2fe94d4a76f482c02385b908a218a42659728a75311bc9c6536f8b9e4d0299ec4e108a14c7e0269122a6370abc33c85fd2f2948ae8f7861305da007c010849b019e0f1c90e5117894e50a2879c4852a8d4086331914a9d2303740664e8f8c664fd25f5c047090e02425f4c71f0e4e41ca5f3c017263d2ece5f38bb3176a1dd45f54bb38eb61da45d94be797ce2ebc3af8be89cb73a3c72d867b1d21407626a819f29964bd280ad093205e19fc84b50118346540a805c0370149400eaae879c9ff74d8497a4ff98cca3fb620887509fc73f8c7fd4f31803e00640494ec5a1e62232722c2a10552404a6dcc409053133065bb9161197f2ddc65f4cbd998245845bb8cbc99831d843b4875b179d32fe3ba8c0696ef1dec3b28b76997b1d843ac8bca96ef1dc46024b758ed245825b3c7590ec62ef2412c31b075e5aba3e7cb6716ea1d7c5bb470980725c5c054416780724cf4226413dab3e4472095c31d0e1102e60958e450172405409e8825200601343e78f31197a36e40a48cbf2016059c76281bd23c21ebc3ed8cc101c63fb4b6890209f270654a084cc1997a36e405c812b1c8a2094801804d197e) (ReplayFast.packedGroup 6 0x5372a29c2bd01a5512e02b94e70f5244aa993c539264e1c7c2cc946111254f7e0a197f0a5bb0d44b7f52db83524572955c2af24294a8e92a85ad2545449689292daa54b5c9c16d801f1d210bbe34397e101ba0b8ca4582eea41b0274b8251e9809e4a92880c34107ea442c1ae50f1880210ba805c3b3237904fe207813e9d8b103cb4b435d8d7e0f7c1ae48018a92163a1b6c6cd075a0db2192c32508611b1636086c50b8e1f0e43588008e5704c40a7468f826212ec08284f70f86053a26ec6bd06be200c3c6884d118e1374347872a99cb5f6c8d7863e9987036c25b4cc18bb632d65ae8cfe98bf1c6499d4c4588de093a621c46f08c131060a480ed27bd30fe07184b696bb2d74bbe8cd09813038c25a4b73abca1e725b8c47d08d12d766688b5d01c62dc40288cd116ba038cbe98c8d096e168c69594251a752dc60288b6f88da12d25aecb5719a23154089846d185a34aca3387a3227e2d7469d955719d52d7e2fe84a7108d12f6072848909792d5e668805101ca077245fc0e52bed176e66888bf008e0144355869b01ca495424284b908a2147404b82752ee2176a45fccd10e660dfc1be837307024e0401688bf16ad2a263ba877115112d5e5ab848316bb014495e4b5798ce015c69d93c70f561e7ca328d2a917f014445f4b1386960d3c2a59536962343e4aec4a338362483245fc4830f711cce24187328f73037425a4733a63e313c028873301ca03746048c3f00ae12c4af58c41032a05242d1941118a51cce02884b488575004ba787b8852703840eec4890969051665e8cc117a501460a28cd100a20a74a5481dd00a2352415180b883bb081c02881dd1a920aa462a8051054e051414e837f06e655d4141828119690776bbc8050828b014434381dd028a31541578d48828b1a1c028829d069a0d2c0a28293198505163438051053a0d341a5814505270a4c140c6ab0d360d341a482310466014c2ec414583ba051402841dd850a02e40ee8051055a33aa0a2c145055e0ac465a414598860ab46224051828a01440eec6871a9101460a2828105660dcc1bf838106fa051402880d9050210ac9c08c55005a0cbc18c948b1a2a354c0ee8733117e33fc237968e8e671864140869b0d56176c028814506323a4400a848d8906114a215c2b502890a060a2805101ba0a04543842a850318640a286ab0d360d341a582810bb617640298ec485030dcc34d8145237a014406c837f069252441408733091a354a399cb7116225f2c5ae448d828a014406c837f06e60d24a48828106fa1a9c24687510e662dcc5af97cb16251cce0a2805101b20d24a4880dd03ba17f433b873f0eb25dac1a580b918aa34ec01891f325664b2a028c1dd028a123435586a70d360df41b980510d0e47643a891bd0e665c7c2ed92551a92354c45f8b6f16e62dc4328876516ae0c845b24733828a1a1c6a481450d361a1c353873319d601440a286870d361aac67285db24aa0cb41a583491aa602e43908c5f146522fe62f80b88fe722fc90a405180a21fcc0298145069a0d2c6728ec5a5420a4e18e829299cb0acc0a247f3891a05148ec87f306fe0df41b9838119fe319c9c08c5500ae093c236846f272e34549888d3a80a3051434387f303ba19dc028837f06fa0dcc1c08d4919fe4e0462a91e9017101460a286870fe6077433b8ce5005601446a48c55191a354c2fe96f319d5339621e869b0d56176c1bf838108a611dca6f47f38856051415a8145069a0d2c5438323052510ae67f81450d0e10ac0ee81450cee5f4c6a48c8d0bfa16fc8a78d2a8857051414280b883bb12346a74145828a12348ec81dd2afe5e242548ec4828b0df4353848d19ca1d4466881dd06fe0dcc1c084330fe612bc06b80db18aa0a0c68a93810856223c96e814519fe013cba28c8c8fe7339466894a90c6e1fca215c3730d3646f46a984272201051621581449d8b0dcc1bf8ce505061a6c8de837d0d4e12343a88cd1069649fca54888f0c6e10b46a9910125561d7c3b8877717f1339624686888ae7166c2b94b8588fa5e225bec02d201602920eec1dd19a110ae31a92a083bb10ac0ee4b7ba42a43c4886442b891a47620eec48d0cee0dfc1be8373070210ac6a78c6727020b44253930700ae04f43d5888f0f3e48540ee8c54885755fc215837f06fa12341798d4f18ce3454b8682d101721aac34d85db1a92495467f8ec527f110aea25837f06fa12341798373008a339495086351a9e319c67582d1083a10ac353869b06960d245bd8b7d07aa1ce45c2544b8cee123412d837306fe0a0c8ec957f19a2353c6338b9d1a29487616884a702790a5e3ac8296a0174b24b6a4d218c6e1d644c14ce5808a0512670c5b92f052e8eb44879c973b018c25082d10279123624694ab1a92512c6688b9d174532de23b8a8e973b354c668837306fe2e74141848d06fa035c2568433084e0774355869b111e176c05c8b1f151e317e2df8cfe98974c3c05c4b9d973a123434080e117471a6c35387330fe70bd41b9837d085a354cbbb8cea8c5723d4313c76511e112363428cd1091a1a14bbd867706fe0dcc313825b04fa18ac12d834d069648741648ce52ae118ae1a6834b069e316c61f842706221fcc90e88bd21ee0b2487f8c4a8c4f19dcbbd8681091a35241a683490c4e011411b85b917460d341a5834f243a))))) (q (q (q (ReplayFast.packedGroup 6 0x24b44a79313186e38446b684a1006611bc4c884ab1372078c0f39462986f392c14e94ff0f3a43dc8288c45187630dc6c184a12b1a4f62989c38b087a39b47768de324c21e7487b94352c0e078c84885a313710ca621e8329065e425c1c5921d049e3a3290ec01b004210fc236921ca28f0e2c746914717ba0bd42189073262610749f8c8e1095a25ca989c46d053a0bd421890730716008421f841d032e1724486825b2e1645cc0d7521d81265c2a18cc0dd063223ba891d1c50cdd312e8e2892087a723b432488f48633008418c832f01990f46746838b87a248741c5951b0793006ca0b8430871741cc1e8912317ba125c00d843f2e1625cc1e980b1126e0e2c07184ad12ce414431e897f2bae0f24182822912410f4e1e8912305860b14828827f12425dfc703438b869610fc8918bdd2e1625cc1e8849700361104058893707a6038c256870b20a218f44bf95d72aca0c141bd838b050624821e8c3d1189610c482890db243a41cc15382b9126d312e5ee912307a2312a975c0ed0942018c9ee521d87a241cc20e9050989710fc8288e072166312c86d5123a0e603841e8931320a124d69f8897487a3006c89143cb87a20f2c1e7894287a324dc1ec898287930f2449b83d112a90f261e583c91269469e0f081df12f1468e1e883d51285451e17a9073086210744bf4ec5801e085a725c43f21652f7e88c824e97bb10f484b4b2f801e002c87a90f7165d2b26bb383c907be2b225ebc0b9055e5d025eac19d2a0522b616e88ac973f181ca5540bd893a018c0de80bd172f4f3492c42c185821a1c31f4b898b3e39e25b6ce55260e3a2a59bc275012d2cbe0d995b8869f59b474040fd869e03f4ab24b0984aa461c3364a8189aa52d494d499989aa14e44cb4561ac2e15824cbd4a72535231e5a78567166d21f600a84fd08cd21362378f62904741cc152905090433b541278ee690070e0c2fa91b48f8b110c975472ba186420c9fc90c48d6f52b454784cb0b725b042b0468b85da4f922b4c67b055248741688001228d13de8d391ec89bf33a416344dd808e121cbd644db876a3b12214c105303d0fee3829332874b208c21443718d9217621afce17032a394207dc06901f50c961d291a306490d762a595e286ab101420180ce864b1adc378431589761cac3e284de82ab402c3668b970d962f543638be50de6055418a8bad06be0f548788b9e862b1b345cb815515020e5c3658bd5020a0d043648bdd0d8e2f940ef83df29121ff4401878d22de213427b850f17b6155c3bb84dc82ab149c5ed815516120c540f18bac862b1b2c5ea86cd172e055458486c717ca149c5ed85570a2e2f5c35896af1c9654ec42987ff10b215a42ca86e306821b245ee831517120fec1aa957906e22db41208325165d0d561aa906c82ab0554a918bac82ab1b2c5ea8155026e1b1c5f286cd172e1b245ee839307be0d74ae7821302022cbc0458a4082ab04dc28b8bd709761b1c5f2852717b6155c37986c917ba1b345cb86b10d361b9440187ff0f1a213441088c72a4e136c080815f00f621f40aa823d0d162e2418a8ec5175a2cbc1c983df28e11a2e43e86cd172e548c3458393175921f63668b970d8e2f94202840b175a2e7cc1395d08d1704dc3648bdd0d9a2e5c3638be50d361b94a918bad07be609c214868b2e0e0bf40758b2e86bf0c545c486cd172e2f9435e83b3150204141cb835f0ffa21f4adf8b0889ef2a0435e84cb132e26645eb852d0dc612ec098881f09ee549c2cb974f093a14e49c3857690fb45bc3668b97072e0d0434b981b03c22f7c5ed850f17ae1b8c43e980708b208f42fa56af825e04cc540851717ad0c5645284030766402c3648315165e0c6c219431597ba2e5c12d8213017208cc18a96aeb04f0ee4293917917b61ddc5f2442987e610a2a92c1492a496096365900ab0471b8c1b8885909f15216bd09484a7cb4f94068582180fa51c2c0fc3972b9551c6361821328e16076459948cb0371b84122980684ab19b412a8670b03300dc15580a4a4eb501493a581784a217d42218028b02b55a473056cfab5215da9ecc3f304820e6c9ec55af8b3e5b3a3d4c48309651a363d494e68b9310740cb95ae8b8b171434685c8b027011c22856ab8dd65aaa762c2491d89604601c954eb01f2fc45f98771177155f624085ed2af9603687b85fd0fbe0034895580b8bee45ec12b80cc8dd31bac3748464b013553c87c912aae770a84b9d4bf997f22fec3b88bbeafc31a0ca41578786f20dd40eb5783874e0ebc11b577d892e009c200840305354ebe29c871f275d5de610182e52bcd5ddebe4923c86d71b4c1b5577584c600c4a25576f87060dd414155478c7e18f438c85b92a8d0d9e08b8366aed7107c14f830cae9f1aec37d85a70d214d1626a84370aba217c43187df105617ec9a2929aa8ef48bc40594770abd5c9e29c920cae3f168c89855f3899657cab86c2a9221a223444b90f70f4e44ac000954eae0b14e499d56f38aee0b2439e8670ad2f0a8c81252e3a5c618fab1dc1a5115548ee1e182d924755766bc387aa8a8f151c24d5537a1c2217a57ac48326f52bae5758af50ed62b9a575c7650efa2baa949c6bb25254dbe2418a8f26de52b2a30c03928c1537e25282d10e7e1962a6ed79303a517be03b85ef08d152ae3408670a9230af4af35461a71a) (ReplayFast.packedGroup 6 0x83c108895c9d57260c046843f064e25fc8c6877312fa25e422d850f12ed0e2e1c589949c2338444ed876b137938463bb875f137d348675589d70efa26f2625c3cb011a10f41da493d8a322692497c9d90ebe275a47bc70b28dd0f464c083d1130a34844bf4825811a260c4c087590ede26145ad8978876b10842139022872302344128391076a23dc20a83b3075e24cc497893091ef023419391a7125a24843ba8930876b0e444128c4b079610f4817808d092e006c0129059083e24cc33e90950cda1c148c8933311ee24844aa8975076a24f447d48f7887a006c01283af0762247c49288f7127b049c8e14933925a0ebc4bf4391879610f4817808d12660e4431b863320b24d9420f8936872324cc1c897f3127a2736ad59146927b02341e5843d205e20944e68e11075246a44aa893d126d46a621e9312939b10f4a1f4391926620946258619011a18d41c883b70752273449589d7138e258c35c85a50b822114c0e4eab8ee21ddc4dd492b811a24ac21e89458e46420a495c43d20b10e46412839118960f2c21e902f0c3202344958e11124224c449488a50772107c3bb85a50d76247c47b89270b82146c44089250f1a4722499c825075e24cca8688da926720941d7893312620e9c48f843d123a24f61f39058926718dc31993651239209662583cb087a40bc0468eab20b2107c95686370c664d9448e8937127a254c41291a9212a24cc3288944a6cb10f482c83cb205e009c00d829f017208e493f870b23214ab604683cb087a40bc82c841f22f24ab44bf89810cfa0f443bc90950e0a25e490e909a9d5702349b28eab255a0c9a9b2d3650d0210f484a936d079610f4817808d084e10c4046843d130a260c3ae873f12f2168c845536d887a42541e5902f011a4db48d48427128e0b44773916b246e09faa1fd31313054db67fc812b0e2249fa9b2c3cb087a40bc04692ad12424c4e20f9058a55b0f2cbbe842c925f1db44974c4b8bca0f2c21e902f011a4ab482c841f18954b2633085f0a55b110c21f85f5229b0ddc8a64c4b888610fc625897ca4b3110c21f89c1238a24a290ec497088610fc40151a7876e3aaa84dc5a30ea53ca637387052495254e41291a92b3525460828f288797009c4a8895312a2426c3198635011a10f48a391a720b20f2c90e83db126e1dc44a143db88861104956897113060f6c3b2896324b2276a956c44308820f9c1f1875912aa259c4c292598dae45d290ed21d128138467088930a43b275c1f18980a34f009cbfa5147888610f4013801b2932435e36485dea137254421e802720b2426c1919372a137426c21e801b282e399c15b92ed01720aac46e509b804e254e18e937292a30bd466082b72bae4b8421e8d00929f253c4a8876d12a53aae24b9179237a1b2431d4e4b86e61a6c8de49cd939a273a708c9210ee224ba4e6c9cd0ee225f26c1c9cf187726cc22d9078986f0f444ea89d10eca25fa5efc08d232256f438283d097bb06c49e04a65892e12541d9978d085d0c9e19389d313a21dc44bf4835906a26ec4de876d137120d641a89d30ef2275a41ac7730ede27421e8c3d10ed21dec4ec43d387a61da43ba89da87a727543af89d287a326143b08980871701f44844327864e260c3b68980864f1dec3ba89d686271dec4dd408d887a425c1c58e8d07a610fc41a970b064e023424b84430042436c12786870c7e0374748979305de23bc8b685f906250c9e41a843f064e0f445ee970b0225212e0de93c0864f0e2c7468bdd106a10fcb8590510552023449c8e4b106a23742568327127d20d65ee883501ca008400d843d09124db4b1f84b30122472c21a851d1f02431c39696ac906b0f441e9c82320a20234839843114c90c6629f9688811b10f4046909686270f4c86e408d80420234189831707a20c6433b84b508da2f7a189c08d063219dc1c5843d0626039425a846d1d550c4e010808d1d220c4c1e883191c9641cc14e843d109611b461b8de31dda426c930879d21ee20cc41a4c3788da0f44127808c909700840468e9107a20c6433b8e4b20e60a74258884b186e093a425c677096210f4425431387a2023418c8677087a425c61d831705c60c4c90e824e987710f484b84970886008421f8e910cde093c8e2970b01ca487261bc46f0b46360c700890d80c64e5a425cde31dda212c02e879d21ee168c9e39090865310bc1bb85f4811b0e2c74683190862414433b8e4b20e60a7420e819711c2243419380db0652248404684b1186e53fc3d287f906120b2478590730962165c0cb94ff0f461f6c92c81b10f3a43dc1c58497092a018c9cb90eb257a596c95690d6986f165c8289073087a3bb405e85a321210ca6218831920a241cc14e8e4b083a238419380db032e10f417f83291dda4d7487f432985fe00e49cf8f0a864f10c48289073083a065c48688e10cee0e2c24a843d00360094073832712e612c42cb884b0f4a1e8c194881b0fb644fc92c81f3036201f495e8df9035e596c70083bd2dba50fa425d26129fe378a194c41d00421e943d187f90fb60c244259258864f11b4193825b1c0e4984964910e864f107447084ab08da10f449082ff128e032448891a7064e378c016805d26ca4982193c46d007253fc3d087952d92381a18cce4b20e60a741c5914720a20c6419488ef2a1a0c9c18b80e512fe)) (q (ReplayFast.packedGroup 6 0x1cf438b851b06e21e34492833308611e364ac80270036096c31043f1811a1d741e98211088e0fc44c547178dca125c24a86cd24961c5c1f9c40122850fc6108844709961aec046801b004a149c452850f11fa255c0938989020a0fc442795270e463d321f8c3970422111c3c6957910d624e21e9c73d02620844046898317be1d6c28d897f12ea0d0e1b8852312f6111c4b941318422023420a81310e7a1d7c5ef892f07a6148c28d8371132a09ae4d48447138d04c61f98131011a348420a892b064d04c61f989db011a110c220843f11ba56ac364918d06e224c48ba89cf128a274c1cd8307048625c4370850f0a4e0d0c1f889b3121204c440387ed04d6148c1c548dd87e6271c10888dd137a148c4ca84470a3626a246ec3f30bf2265429481e71211188611b97ca8bf322944e38211004e006c22389a90d961bd411b83ca87e702343bb894107e617e470889451ff21a5437a89168bf30fcc4a082110a36188446e85230bf2163428784110cca3fe45ad87550d2a1bdc38885650a4e1bd448c891307ea252449289a311fe2674493896a9293111c49489c1120626bc4b689278736090c098845b0686608a48cc923130e263447e898912d2263c1cd82430d7a04c437184bb06860fc4a8c48dd8c4202343ba82111386360a310c08d0eea110c220843f2b561b248c6852706e20f4c4d2892d120a272c28791750d7a0e6c3708243136225bc098834307e20f3c40387fd239222944af43f392820234108862107e6146c46e891907a6148c1b8858c923302343ba8211092e10fc287882516b6312c37b85270a4624648c683710cdd246632289191322248c4c3898d131225a433086bd09760d0c7f2898e9233270c3308927088e253449489c1120626bc48c896c924f252449289a311fe26744b5891985fa1b8403e81311231237610895ab0a46163462586950de916364cd89c9088e26aa1f9c08d0eee0844221843f1c22252c2c683f3135a1b8c46e95ab114a1bd48e289b512b61b2c4db83410726267c1228447131614a448081312a9523760468917128918864a0808d0eee18844a2894b122a237448bc917136a0dc61b889cc92330d0c9ec49178b72249c013801b114a08dcbe5895a91bb0fcc04687770422110c21f95ab114a1bd48e289b512b61b2c4db83410726267c3708245088e262c2948901291204bc88546219232237414e8941139a5fcc1f18527122e18848374917922e077c4814919928202343ba89190a4e077c4824d838a46264246ec9410a46237425788e291bb146c10884af11ba239422388eb06e318d41b84913922e111c4894941811a1dc40468d21082a25041934c4b882643a261dc4471369270e4e1844713492f7e708898513061d744bc49518d8626143b3897e928f1b1c7258f28928b25144e9877f137925163ba87771371250625788f08d8b1b1495b492f925e1dc43b289da927f1b9c3828051249524ae25788f286e3110c21e83708d871b0c3bf8769137d0c4e4958313137124ae3bf877d13a11b1636289bf0eca26ea362c77d0ed62762361c9d50ed626e2194c9b50efa2712108c211065224ac49f89828bc312bc4704211925624fc1088329011a0c9c2f0808d13ae1d944ed8329064e125c0138295092e009c7fc8711053117862138421204a0cbc4794211927e1b14ade86c512c6084437a843d0036009436589a90bc22424a1891c28bc3110c21e843f0a52145c8e28d83132908464b182110bc2271c361843d1262084c7ff8941011a149c2cf89bc928310f422089091282142c36584eb13660404098851f0716462a4a0c909087a006c01289a9286225422f0c443087a1782362c211088610f41b88207004e006c4528237088610f421f86f5238a1b2c4e786c50a52145c61d89948d8b271c2d289a912c61b1448445e18d92178249fc2110e6d24ee4e889d50eb2274a49bc76313a1100e24b84032b15220e0d2842f2b7e1004b2d4881928625043b6893e90f7006c058886b865a10c2412c585230504a600d80250242147409446dd8a4612d2194c3290b8310c41fcc32d092e009c190829487b7110c21f92c886530234108843d07f20f6c8498679212a0b7419443f987a223ba1edc3d1042210f480a88ee87a3543424b80272a4210c2194c497088610fc90e83290cdd0f2e49889c72f96258a108c211079610c21d1c3a307a226fc3ac89bc87a31d8c3b789da8747275c4ec875d13750e4636884ea8423312c1c88211074624dc182897f04b6023424b843d004e006c82c829f0172526411a8299130218cc1de83da8747312c0468497004e220443d82bb2b7a0c9c1e883a30536439c34094bc8747312c046898313021dbc4bc86b307220e8c36e8bdf12f60f441938619051217e4208866512ce25f43aa88250686090c2d28581122217044bb83f910d604cc3e045f9888610fc33185f890f722041088c4b072218640468443087e18e431b897b12fe0bfc33e893b128e081c2e2887b110621dcbdf897c91030af414e821118960e4412d8619011a125421e8027003610fc4aa8395128a18e431b897b046e25fc10986c30b8a0bfc33e8ffd1c8222044a390050f1a0a249398fff06c23fec75f49459896023421e8983128a41625efc08d088610f431a83270d9253ea49dc08d2b7a2f7c1934211879610f4817420f9276) (q (ReplayFast.packedGroup 6 0x23400d83c90886009c22080250ec623c437283710a42142ca4c86af10020da4107812111aa050446f88d702063cba2b7c02111d1125624a87670ec226ea24ac937137110162028021011a23b4474440585ea08445ae834311ce1b4479488f482531b1c794402180422394094840505ea08445ae83430da23ca428c8b6f133504a61e48343087a009c00d8441065a0ccc47386d109d604a48d58368880b0234202876100360f24057802106861254012856f134e243c29388f7024605dc0c3456f8a3614645b78992880b00844d2851916de26421e4c34300360094218856f0e6e17c41e484052286544409385192c2515be2b788e8880b125420084052cb515be43d87c70686239c0d586d10f9a1254046843111061d9c3b183b30ade2742476c76711dd21ee1a1802111ea1c1499988e48f8f0d0c47386d110f61f1c47a88ef0ece0232473c02111c9221e3688f288f9b10f422084ea8be30d0c39b83c9035d100e3b08779137d0c6e221843f04aa17c2010c31b0686110c013801b08820084012808d08061b9c38284070f9a239cada888711de244c3bc86af0d8e23c2443c64506861c1437384430882014433086af11da1b3c36386d311d623c446f8877110e5232473c343080643ec46c949311ce04cc20394810aca1c14373831b0886110448986af0d8e5f744784913842215ae1b98b5d05ea10b2201c08d068623d42b588ef0ec2100a2b5c343088610f42b586cf15c515ae265856b11d2084425483d291b708441b8852307a515ae04683430ec6100e41a88f0828305042b5431b89960d0c46d831b0f9a23d420188ef068602343b091b911e1100e1a187cd11ea0ccc8dc8913011a084447883d30ec612a4474431b91b6110c21f831b238a254a18dc8db080648f424b8443087e0ccc18d9122922718cc34445678912024a0a0c5650ace0504473456b8ad6236212ac49700360084012843f04aa605c336490ba0de3f8c72395008283110421f81410a09242612480cc920b102493f490384925f24179413182620c9c4c143a3864e0e8c4ed48ff892e110c21e88ff0d92089c480c63f0bb123fe221843d21ad1a0e01d868291fb1264a3948f38b2e2542471c17f165d2376019952e8a8f11042a348818dce44ba217c769085d0f9e01a83e690d700e4225484f809259ba41ac6c720151fb624298128f9b101c8b643278e320c9a3c6c019223d1c5e01787cc8d1f17f49814415882a2dd2341c2ab21d919ae01a96d68bc310dca2f442f8cee32fa214d4c9150d0fe6017962087e30acc8cf43e785625bd21edc19b2cc90d0e4798327864e02341a183db106a0fc419b80270036008401288f10ede56d21edc3db095202341d1834307f20c9c203842f0bc20f6c04683430eda0c9c1d883a7120a257ca4688b30ffe10a41f388812a1a23ba214c429127917861938431068623c42f083270bf3125c01386828bc30d0c19383f1063e23c21edc3f107b617841938497004e17e4335868386560a52335c34311e117e618f84b48bc30c9c04683a306860f6c1fc840702621acc3b6899107e20bd42178443087e0ec44998905292a0904121894f0cd6272a1fcc9d90eda27521edc3db07e310c419343db87f20c9a1a1c3430a360c9c1d986e507460844532842f06fa101c92586c90a461632107c20f1252247c10a891c87a723ac471844711c90e5e61d899e86870c9c1d9808d07460d0c5c883d286870c9c1d1808d092a006c012839707b60d441a189bf02aa14a428f890b0a2626ac09381050b1e155c2ce8f6a86870ecc8c7840720161a541a143db864e0ecc1ed83a3114a25921edcb91064d0e5e19383a3201611b41b883b304221a54365858d080e463c1a1c6850ea10c9e1d18131042202342218441130a17e44aa8327068625e43b9897f06e20f6c1f8897b12fa23ec1cb85e1088e25d436591750dea259c49083d5048660822f0c131011a0d0c4bc877327e225fa1a1c327026217e44aa83430a4625ca1a1c1310686143c4bb851b12ea0844223897b2b563aac4908527072a23ec03e868e8687146c4ba834304210c9e0468131064e26043b785e112f117e609888a5130202343b789790bc20c9a1f8c37112f608442908975088e14a44b943d393aa1dcc4df43a38262023439e83d307e224ec1d18759130202343ac84310adf0cdc47843a387a6023439e83f1127624ac1d143f18ec21d6c4eb43d38e7a02341e983f10ade146c2fc87170f1a258c108843f0a1e148c29389b3132a24242238397138e56ac8c689310d06273a38bc3490e2d1e36046875b07e215bc28d85f9042210fc4af850f0a46149c4d88991120a270c1cb95ab231a24b44e5868380fa116c34745f993521d6c4d2456f8ade1d6c3ae89b88adf274c3b389bc87e31cf40468495003600941f8856f0a52148c28f89090a2626f445289a91366163c4b181270ace04142cf8f6a8adf0dc41f885f913290fc61b8805107a61cf4046875d07e226d438b852706e22574291851b00360094093851b1342240c082898d087e143c4d7856f24b2116c7b1456f8036008412d809523010fc6046875d07a60ecc39e8495087a006c01283f10a52148c28f89010a2622944cf89ad0b1e256c09381051eea3db439f856f0e3e4aa47bf89150d0659aa1f8c08d0eba0f4c1f8878d304a267a3c6c05107a6) (ReplayFast.packedGroup 6 0xfee26a855c87e751dc3d543d3881e474417943d1afb20a621e5d32925ed0f2643187bd02150ea630692e2874b101ca4043a38d8222e21cfc1a325b10d16306829a83b70d141a3878483b307640f181df03b6299a1cbc54f24b90e2eaaf957f24aa1fb4b17850d08f50dc629f88a886df0d64b40961a851b00cc2264173803603dc024817326be075c146813a86d71d7c3b28a56821f15940de8a028217043c001810a86d3018c25093dd00064f0a1a1c01b081a4ed48c14331888e044a194c3830bde1d5a18fc01b25625e843a941d582fe0752189c5372ca5084600d854b24e907569ae949a829f11dc23395a708c904cebbf9046826311f4a8a4129852a45a49c84105855a5a5a081c41d20b10236328909480430664425401b8422006c09883d10041009e2039714804b410433d90c480371cdc0108497004e006c25584af02661b1c0ea808d0a36009479481050766040c31c8298820b006c01084ab22f204ca012c021003612ac09986c70d4e1cd200dc01b128e023400d8021004a12b418984070ad6041418f401b8042023400d81290265006e046802700360ca425886370c6646e44529499029d0ca601084ad106a0f220eac34b0e160752094c4ad0251075637286c72495040e081893513861da42c64133804a00840468133186e0754198843083ab00940468133186e07541d186cf088610f42ef85d90c72592c1f9927e864f429c86790cd208e3c0c74082a906370b44135c039273d083e03182a9272d04ce01084af004a023409986c483ab00940ea808d07460c7c61b41d5804212bc0ea83370d8a02320eac021095e023421886c4829f083c05c4133811a1704094c49513b2100c4ea40258206053c0128129064e09aa094c31b004a053c0948021011a0c9c09889d7138e101c35a813308665ffc17a8331129e24c428e838b100904ce0988327004e006c1d783a72f060f2a012c70526660234099814f0252040c4e1877b004904ce37387050652053c08181d50266257422383fb12b10ca622184410be107560a78025130208b444341338e0a053c09481030266221c4e18935080e02343bc839722b2075218fc021092e543431e873683ab5444298413387321ae45ae82f50d360df41b98129020602342168132829f075408281290e0a0df484d84b082670df4382843d08820c4c3a990fb0b021594488897702661bc442888b1117625d48b7878b09f213ac28e846f0202053c47d422d96ba0bd41be836883ab08b418d81310042101c19389d707320c7c4b8950d2a66250c8d181d4863f0c9c22184410e2245d48c1882522b21b542b2891b136648844d4431b825212c2116c32704590956359839f074a1bba116c12912c61b5c221843d04aa08b42ef42558dae125c221843d120107560ea89308253170401084af00a204a40828130825304a4081805112f6111c4ba8887026104a60288103025202320a0c1370a6504a66908f29110e1b3c1948447133e1df44d341058d9e3ca2081c31b00a20414081814104aa04a40984255820604144b9898b06e2264a0a0c9731316266c3b5808c820b040c4c58255020a0c7c2039115068626440a0836986e610b21a1c0511e521b443638534863f0954081898b133602343b1883513250c6e08184b0820b041401041419e52023436387791325041618f85f90041040e08189910282264c082899b0ec20232082c103132204140a08993004202343bd897306620ebc8c741418282266c19389471329050608283b7028245e44ca41418206125c082873d13221c6447f898d0c7618740a04105820a09561938994820b04144c981031322008424b8027011a251c4cd876912e60eccbff90f10535041649181031322009c00d8105131a02343bd876112e6266c20391430c42255a0a0c99113360c6c12a898f0c924362082c10313220234193877b0ec226544b9899b0d9e101c2b58f28820712bc0104025820a269a010c02102060da401288e5004201441a186d11e520504315808c86d3146c46d41059326111c4e2402589960844082810306d2149c01283d286d3041408183690a1e0dac01284cb0282084404688eb0b1a111c3b2899286d7040c1a18441087e1c148df402582820234313802106861b3c0124369820a132c010810311b614c2082c1410206148c2928105073a0e7c4834105868604141b486cf11d50da60a08021011a0d0c221843d06d21d9457189c486d3008402883431e521b0c4e441058d820504010834306d20dac0828907116a1bc447c88b30ffe438a1b5c369020216e40108343004e006c3e389610da622d41b5836f075208d23e3c08d02821d941a188f511be1c148c84369804201441a187c711e21f341b48f288f9b02340a0876511e91f1e47886c10282023437888b30ffe1084ae746c380420d0c2218c468043023408180210686238447786c30ef643ec47888d90a4e077c46a46c3811a008447088ef0ed223d22f8c3490da61aba2b7c70528dd101645a84b686e31df40464313862625e44c0877912fd040e1b8808d020623a21e4c8f30d8625e21b8c3430d8e23c4474808d00421df447043698da6237a0a0c02111c1040e01088e106861dfc3b588ef004b24fc47a402188620bd41a1821116ba239c3688f2911ea15bc2028333065a0bd41088b5d0686239c3688f290042)))) (q (q (ReplayFast.packedGroup 6 0x2fe05f906c938306f4b0393cd126d26fe01c9544937b5f6c3a7870f07e12636b748023131926ee0cb905c9373258c0cb947a8317062c90349b7b0324514bb544bf854a26da1a3c4bf068d26de95394fe936b2c4490a49978e46265a3a3d34f0e8e08824d9d8192282236a4d8ca7f00fa2c9a217d799085e26c43be876b180526c62179799179a1d8c5e449af89fa11924d6c60d057618fa4d5d16b0c2b241430a48d58eaa1d3c1ba869523790bc617888d4935311ac96b471b8a7a1c6a4a1c93d1285254629f8950910f0aec44349a18b3e5d5a35cd77f1c0909563b88254829b1ae40a6498d8d4a26824c1c49913191d9e3b987668d171dd44c143d189320f422f0d77b0d150b7e1bf82de882b1cf420a440f81361782047c40f011d1e1e04e980c868f0d1c3c346e38dc6444a4d3d6cb2b01269617e93d8829b0534a9245c9854a17224d1c3932201268634e91608d1f1b84347468ba4fa1a2a4cfc67d29bd267604e8b5e93374a8cabf42df87120b7a376c6ed15e10f96bc583e4882b1d9420a499783464cea412c6970d461cd2181c303104a2c724cac69723790e9e1d382329327264c77281b31f61264e0de81b51d5917be03686eb090217bcb0547798ee61de21f1c5ef0dd20f8a304d2992e1e18243be8a588f6f27ec4fa877713e11dfe4c9877f15da1df456b477f8efe1eda4c9cae715ca1dec568499194a229543ac8a52931f2fd45f9875f17710f8e9e59433071d0f661ec83e31461263638a8d128fff28e43ff8a5292f325e44c6877b0ed229624c6ca510eca29524c5c2bb0465262607f80288ef31de43bf8bce8ce319c4b454987930e2b5c55782fd1579261e4c3830105fe2aa24c3caa5060e2ae24c2d80f130a2fdc3bd8bbc930b1dd43b9876d17751d9e3bf876717a5260e3ad8773177d0f3e5648abf15860f3c560436bac8a0dacbcb8a3a93032854c018a1292ff104c18f497da33a5fb457b8af292f72fe45b38bf70ebe2eea375c6eb2ca125e651c8a3b0ec228fa4bbca2d145e0f3c1ef8a2a92eb07fc15d82388ce3104c207867092e7110c8d2442faf3245945f887651771051665e814516ee10bc3b68bd092e306541fd496f8292015c7c9496792ce2c724b6d02506b23a524b5c049034a02d24b4c4132901259e5a0875f168525967f582a520d9258e0de8197126d25865b9946492bf06844f1418f831e43824aec25b00fd256e02b802092b300d47954957a9ba032a4aac0e90051254e931893292a3060c0d984a50b365a4c4a7c7d70faa1f2c87b94ce929b01b4912494b808624924a4c0ab152d1c2601b8709043e132c94443fba53621941fd4947854a351a4a2c4d5132d250e79282a51e4d22ce16488b2928324f47f482a51fed24fe49e8fe7054a3fd249cc359033a24e249ec2ab05424092243c047090e4cf23a9d647123a1d4c584424b849609f249dc4d506b224e6762810c926f1674b3140898096454cbc09785011211ea3dbc77915b11c6e2cf871b0abd1bfe2dc935487d3098417e87b707830fa41f788150dfe0f0249ac019275524ce213859f03dd24c601b93c2925f00d40c89351278d24b6213859f177124ae1a883ee9253167ca664927ac8e5f442a886990bbd249607b8028924703849fb4921a81e0fc2368c6d108861cd248fd77f1ca902660198099089524761c191872369243e15882a92049139e1528dce847f08fc9f2433985660ce222ad36123d908a60bd815920ae121c27391fd121e115411486c4923755848124919832e3d1a48bc19d2049245684181a320b1244e0cc81911edd24460cc81911ee1243e2738159024923c60cc88f0920f07fc014490181ee477a47fc74b26f123ee29f96b4906b182c41a48f9a36a0c7c33648f7a81a113a47ac29d28ed23ce2dc886a82531b3c09448f1832e41aa477d5d9286923b6371846291d70d640ce810a8c8f10e432348e9853e3982473d6df24bd238689f88e08c8f1f7c419864691cb03dc09348e1ae9218ea46fc2a5014d23661de88d891b7068c4f148d986b20fb22fcc06321ee20cc88e85f92869235ea0e8888856b0ad450c48d58e9a19c245dc79111b922e692d83f091670ef411048b19dfa03646f9488783fe0ea243dc2bd0c1a1e34a6b485785460a7c83748518a6e0fc2425d48f1b0120d62a483f0904b0bdc5c1481f9d4a069475b4245848a207c42b85e8900b1974828842120491ffe3af8a54870f0e341c381cf2d711f3624a906c8f8f501c866436f80760a7c1b7478b801e586a388c727009a52b422984cb0b724b4cb9e47078e4e488a22ec6e10dc61172378c2ad06df064c1b746efa9da4842369c1492ced1b1600b944c8d8716e433446b58f5e1f6cab446b3833656ba334c60d2265197620e92b88c7b526c0d98639a79a0f6a319c29f06b21c8c1f7462b83365812313c19b1c5918860cd81831b3d187604f94588bf306c416492fe81f7110c2a8401b803603ea2f8c01b24a1176600d92748b83006ca42413b803604ea09fc01b027d08fe00d823e8497006c125458d803644da2c0c01b29b115ae00d93bc8a63006c8f444f98036598224dc01b0cd1125e00d9228892b006c9da447b803647d2221c01b0e0d110600d9404887f006c9eb443d803644a2203c01b2271100e00d865c87e3006c24d4029803600a219cc3f106710e8e22483a30895) (ReplayFast.packedGroup 6 0x8560ca85fd0cf21c7ca11886710c622543de97030c4608540855101854a16d267dc045145f183415d927f22d607fc9d98409145d33de82883e71e7d33ce6798cf7158240aa67cccfb19f22b048164cf1a0da5bdc8484a65ad321c9cbe7493b8c1a110421e90fa87d317f4b1b41898312299217bc2f707d115b6253856c8343068449d4a1180f6284249cc2ab127105ce0d28172989b00dc98d42d7aee20b5a5afc03f189925961568b5e88330a7c20c4633927a259220fc41f0c651a962ce8cf0872f1a941cb446988ee11a287dc2bb2f5d3d4624c94a285bf0ddc16f44c98a9a13221f4c24107d124ee01e893a927300d449c410f8c8a043a047c4f9011d18ce0d0863299e319f4b4e43978d3a0e5a677ccf119de2bdc7a850f188861cc211ac23526b208e24aec95d046d267e2f2899ea1db0a8c993413d84c6015c25382d105425dd409e846d2a6943a66e18df5183e306c56048b3ae7e42320b2d1f72df1030e87b90f5018622cc0b24bd5af3e4c1a16bc60d056e579c16b93009593192c23148eb85562f543d287a10fd21ef43c5c8eb2be61e2c5644ff5833a093c5ea93a51fe9438ebbf944a959300dc56450d7856202a284dc41d053e0c225c3c03100ae098c9be4b7f8a96101a234c4692bf200549fe4389871217cca724b15970e2c541838b7ea02b018c80a90fea0d306f40d98e34a04726f4546401b917a49fc1e1801aa02b56243d6873d106e541c2c74c4d8b7e0ab4b474b0d88d63132181c3031619195636086548f0716e4b6c432588421acc391878303e613541925005833a3fd27fdc1b327813fd61ac80390216041c223800f0d0517262e4906c95cb409457290509c7f0ab426a81a116bd0ad61ac82b483c313540f04e3d9c7e38f27f4cebf29f23b6a7c9d22f2529234e4698f989e53509c7bb4eefa84e405a19cc2750671256601b89589dcb2b8c05345d98daa17625aacc271af6308c57b8d928adb43dc2b64b0d961a2d525b1c1ff0572125c24a83d093bb01f44ee4b0d961a2d8a517ca2f271d284617a977f14213b163cf8ae32429241e02a8906957f545c0d98abe9d6f4554755c2bd12eb183400f807705324ec4af347018c1a554a36fd2f903d11a360928e188caf0aec93f916b26ee25d4bbc84092f4d0c1617d83050d1a470232ac6592ab6202c32b86550e0216949a546598dbe1b8432c48ada9e622b2725c5bf07f530ee8aa84ff187518863108dcf03023692723c2bd0c1a530a2c0c581118514c6027916b12ea0d8c2984e41832624da716c25b25d138468b590189b3f41a4a014d83a91e5afa623c1b12375268e027892487f3268c1fc4bf9809a11e45fc8a8f0dd2311a690c1b3279e4ffa689c031005e3cb2684d48f2e553416a478d0484e74bb413992f09a0b0abc1588ff4997f1c9c8124cbd82d65d1a47bc60b271623da509ca13204904d63cf87cb026a5192623d2e50bae0e5a61dc05529a52a760d983708d3f183434f47138dd22f7a318c71315390f361e68631079d2f7e2e88bde986f1a8c98e4c03af2206bc4fd487d90fa2fe623c933c97ef11e4aa095a726212fc6934845097bf4e544904bbb8e7a48b2509c2b114252ee623c9541151e4c4403b934c9747066c4e083fc972f05b424b4b9180e6140c27f8956970706c4acc4b778a725a925bad48f01712dbe15b822095ff1444a8a4a9d8e2a0fc20f0c0ed007a14fc0c183fb25364c840f09166940b5afc21a8aff153a02ac5024aff886a5afc57f444d8c1a0af4334863f0b721c64a5a844c96cf19ecb4c82d1112e1fecb4a4b5f8e4e2cbe2df9437165e20bc2489674965f529ca1b40fd8336166c597401b83fe49fc02283c5003603f4075937696b7152c9274b2f837a2e5cbef43ff87fe3bba588c7270f4a1e8c44a913f2e524aba57bca5114992bc645e83c301fd2b96390872320852b8e15282a920dd2b261ac819d020d2b0e15491dc8ae3116c2b843ffa142553c3ce90f70f4a227c3fc8d0507fe4282560c2a914a2029255fd0f9222d29463d28a510f392af620f84be91eb23d43d54ab9aa9a4a6a335c19f0e3e4bd433587a309224fca557c1b1294929ce8b58a67920a56b21ffcd0907fd2996076932d03c204221ffc3ff2145262623395871311106620c8261061117e625085f894b300dcabb49ab93564dda52bc2a106351d16a2780a68837498cacc43fd894a166c29c955707fa217c2fe96a487fb06f429c95570336217c43490f7107e5a943ee93c72b1a03042bb860103de01843a283fd0835294e0188b5894a31fe444f90f707fd293615494568bdf03ac2f748f98c2623e223dc38106fe01e423d4a3b96fa0bfc1354a3983065a8cb9a9642939310dc4e49306928b06844a24a318e0e47dcb5b47878e6e10d4526456d8ada1e1a4adc4a5118b00b44ad456d918a15b488b4a2f86ee0bca516cf6701ee3f02508c27f142128aebbf8d669433439c9014a138346559c1cf4a038d3253524fac14914e5278e0de966693b7018cbf249d98a7206642cd953c93af1074b5349d58a722e8a4e9c02d2a8927460a4973a939f49941f849cd83665a324e5d00906b23d822f5c78b2e5d0ffe154867b0bfa0b44253970d0ad244ac46290eb222e416c32a82430bd6017c1ff934893931ecc4ce49c788f254524e2c487281a4952345c68b2f4a2ef24e1c4a727fd)) (q (ReplayFast.packedGroup 6 0x47b43d1913f03222a6c84f8eef8aea42ca54dd035153641426c3d09d165e4292588c4d519750c963c088bf162247b43ce90f7094256343d1913f0fb61e9442181910912361c95e86772186436c2cf832520dd361e03184f721992c460c891ed00724f0c3d1913f0912361c95e86771c321354a119051162241ca70cc4951f8d361e03184f7208e42ec2ba90d0917f02dc127846d117d2a6e26a94228f8f16fc1ac83ef134a00123c0c1e112921e043e38f7d01c255d47b68489096a22d47a0843101c24b047c047c783c21e044a48d8721861e6c0bd97c309aa41343e390a9216e06f454d966c8f8f018c3e34d8783c21e044a48d872aea0a740708489096a12cc33b85971c32453c24889709c334544b5f4d8781c21224be184b30b2e427c3cd817b208242ec05e90668f03388c74489491cf2361c2d18e190cee39c40ca84d51caa3a342cf84270e3e508c433885f0c26210c2fc873d0f01386673c8d871b5f122495e4d879ce2135403197e51d012b0e0d7979108622b5a4a4c489117d251626a97e485d7252457e42618a7225120f0c2611bba098470181e104c20bac6c38d952d7e2b0c1579712958736c45618db49b0f0bac0f0826108fa36bc6c38d91222a51f43ce84cb2bca364c27f85a322aa538429680751b770ee40af4daf84c20bd460981e105d636bc15785bf23a651f4a3f84cb0f4a1fa4342847d0dd248b46dd8df109fe168c8aa94e10e9a14b41dc93ca9b7713dc005961b1b9d36be6da96bf274d09860f082612abe13b423f94271a5b422ca159082955f4004a158ffe84c3557c276847f03c20984a1390cd2856430a44cd01316123bba130c2eb03c22abcaaf84ed08fe509c1308f7528563db2130d4272d7e02e4a3f87a50fd249b43ce90f711320abc8e984591b5e42ec2398d2d094a13dca2888392b1a002c03082cd21de09844034daf855e474c8204ac389aa2b0a597c1bd2cf92abe23f88be83c32abc6ee8aaf1c062abc6ca82eb2d7e0bac5578e1908fa160c6dd90d70cee371c151922109aa06540f0914f243a2cbc2fd871f087a36ba910cdf9103a373a86bcdf308fa4af490e4dbb9b6a36ec0ca84d521ad38666b38aafa90e399ca438e2308fe509c7408b091cf10baea478aaf05d637747018dc70cd737cc6ca82a909aa381c2f7c67f0cd50baeaaf850300da1bac02282eb262a17ba624d42b1e7d2bc682397b91f3d2abea478af118922abc6c68d5f1c32184c9249281246a125c6ed82c902da5d646d04aaf88fa359c9108d971c16167c5848dfd09fe168c95e93110cb6198421e8595155e36aa910c47d1c3248746c98d9b2bca48d438f885f02f6581290ecb091bf5386623e8e189893523c5788d6708fa312470cd2bd2622198c9244c499b8637e46f8859d084e184c9249281092e48d4164816d02f655b46d24af1808a01b4aaf86eb243a3864a43850318922bc270cc47f1c32509ca438e2516123a0a70cd55f08fe521c72a922113c62c2470c52218a06509c03686eb008a314c578521d80da1bacaaf8045290e140c6278af0a1af4a6c432c86528452c26af2930a95e317bc175c61305d62bc49014881a7422202382c6a30e0a5f02412c6810c0e2472144c28923062e7a401c25106890b06340860705822094be0880329012476584891d063d0e7e39382b121ae47cc3d18491227e0e7a59fc4af167d486695580b8a02340448a0839ea40f557424c93a8a3fb248414e912ca3eb594c30982b9250248d40b68982987f1a1461f51e98d0a039a8e8c0c10f3945e60d9813522f147263068850a38b3f2c9e190a293d7039c4f54a5d8d0e30fa2efc6cf0b5a177a0f2c2c3288907660ec8a5d03ca2a5a07dc0fb07e10b06340860705821d4c31d51c38d0e039a8dfc4a51bda231485151b5a15632ec85140c1894a1a0487b883f018215dc164873d288d46ae69591a98c0e1a04a75892124a9469e2508b58a3471c9cb4d4e7d89961fb255dce7d23461d148514303895e0c0a4c3c987095e2b4455d82fd1555468e86482a91cf907960a181e703c93f4e0d981bd1fa5467e0d592cb13e14676b5f908aa32f06f4af287d52ad1463e15c81ff246a125c0d283d0a31735944f18d5ca30306cc5814a0d895228328bcc7d712652c0e0c1843b1537465c4994a6f9f8e5ee485d4a07940e27fc1838a0083cb29bc58181e5153545d67af85751ed145be213871f2d0945a624a8e3aa2cf3e742158f3e9eb337847ad94011f6938568fb942291ff184447f4d0b806200bc70a48a9891622a263dd1412b4931e623f806d2c652bde0cc835e94af03846e14a4d9f72295c7c7489b92820c6a32cc1b1036606f46d2946b1be10d060c8803505a2129c33d82a9149a602444d87a1001219643de810706822bda48ccc791eb231ec52882a91232029a683c8350c1a269c2a392412d4122866838d0b27c1226e44d88a1113e1e7c3fd94a128aa029a14dd7df217904fe09f829aa2cb0ae48975161a10a587c82b4c1396ba304a88ad4b9293e3632616c1ff009e249415995590dd201d488a8c2d04d9445602782b3254244528acc1af2431451e0cb82b10e4247ca89cd3712a3d44de0de8744a26703a490c512f8a9a153cab2946ca2534b9495d5123a79e478288ac04f056607fc92189252ab25bc2889c5bf2df1030e87a956b0185442e30e87ab28b9) (q (ReplayFast.packedGroup 6 0x53ac6428e1f1ebe3cf48b2846f271a50f47964753894a11341a7843703c2181c34094eb013a0bd437f8b5d1c3e581c0de859b0a721eac3d687af106e21bc2bb873d173e19b42f28c431c3a4cbc18b912d2fc251dc1f885df225e061a226c34f089a015c8f684f70f46434485d913f09aa1acc83646ff8d02181c2c182c3050a11f43a9912c889b07841a781491176251487e86ff01c6113491890ba8dff07841a7814911761bfc4a2c03308da11f43e886d3213922ee340860711750d3e0f0834f128a297401c856b0d02168c95e97230912363c9e18d8494bb07842b586810c0e168c95e972308da12246c78d571b0a4e3452e81b30faa366c6c88d89030624ca479d461271a0a7441388f3225925161a781e1128a358492051d18b364742920cd911b26166c0de853923a252e26b0c1e109121ca46b094b90f3a48a47ba4d619ed63dcc4dc8f4a928b0d3c4a2834f1b2925160f086810912489471148e18b2e11b4394434f83c21a041a7856b0b464af4b91846d091223846d181b324d63792470c681257a1224236856b0c0e481c41388491b4a214491e434f83c21a04303834f128a3584394859711c207848f6879d217648a62cb8607037a21440604945869e0784031922908da12242d58944a4531a0430387290b2e488c470c4d5274e527c0cf85b911c21e8a911c06309ee42ea4a2c4f71be10d3e0f0834f1ac21ca42cb90fd128a1bfc0709223089b13543948597007a1a0422652238c0e0fc429b8df11b8606f406087d524811bfe73c81e10e52165c3408607032a1bfc87b883f24e51bfe26a882710be4a6c37f85629ac311b4244847d1bce50946f249458b0658fc6b28d611612358a2add7c10bea0e0c18f434f83c2181c340834f0e5211b4244938d104e4fb21a7c1e100c6116434086070b2e0d3c2368489271a209c42482c124510d3e2cb80630d02181c87e8945069e03841f885370ab643dc9369248869f018c3408607069e43dc41f922324e7474c740434f90be0d3c73c526d89aa00f4226c195089949269e38df08ab7209c42f922909aa4a6c37f855aa453370c9248df0a4474f1c73b494581ca038c6b289451ac50916903879083c309140f08f56a40f48a495e8499244507860f09207048a01ec05b865b092a498e841907925d63eca92cd7e92b85481e1228f57048a481c8458ab503c1481e122908b03c20914903896f21ad481e8928324a22b581c84050d7a05642043359088864b39944b78e62848b09147be8325048a078403d80b70cb6232c86b94192141435e97790c2864b09147be824503c20c947448ab521990c9619290cd209a19ac86d48cb88de42ba192c58308da0c94a0c90bc8bdf42f4821866b2195091612285ef1196445486b4c3f8aea3e02465c5ef048a232c2d18c3f1eda3d047c09181092a3c7a465c2451c4521964328448848b078412285ef00f602dc46584d5293e16ac0cf87a308de44fc32d94232165232e2d180a100f602dc88a80e72aa2015c9b5846f213d09162f785a303c201ec05b8245240e196e23e915500ea4c442f686e909fe168cb91844100a2198432d8595266a151c46586af02be14b43658532a40f506426a846f1ce205240ca8c3f207245bc8594245a40e091423e93110b465004b918fc70cb610f2122c5650c8a091484f52078b4602dc236846f213e13fc9889155003e01d495e86610cb6165499a96008387070cae9424588de128401981492b86518c3c98791036e20a487b88330896112487f94af188616ec1224bbb88de237490387908bdf17bc5dd8f74a49715d47bd4d838a7e5b8a5ddc5ef03c23db45dd8f4113c63d325ddc6850a7212942cd9607037a1ebc4378abd977615da2f7cabd249642ec26a8d83208e17bc86852518e4e41b26c1d0bb1b064e9a2f7c2a90bdd492e55e81e12176492c26a8149032a411c868916f8b3e45ba925c1e1157a42ec740858308da506245dd3a911752af60f0805709ee078455e896f224a48c6820866b218d2af60f0896f1cf1276e55e906c8cd705240de9607279a5b42192c0330da507861928ddd064a380c19289db0cd607844ed83251b8e445605b8685191f44541274b118aea38020f0c9db064a07846478d8f1bce2c446f24c8f80c6128401c92311b2606f464793c0a463018c27b8dfa93b70c940f08de9064a36544ed832500c612846f99765092a36a24edc32503c237a44ed83251b29276e91883252496276a927d3af20e5492e6fd80632492166c6f95249837a4f1c3d587af245e1f6cb369241ad22373a4edcdc51b8613544ed523d81da05f40d988eea4630c948928d66a453168caae911588da4af2192c325222a424a912c0e10969488e236938ca22b07841928949222a488c81490750aea41fa911d223205e0aa40ea90830aea12547db522380c64914050921d0552029c3a287a50f3a06f440d90f7210243fc1649221a0da48c48d1c41d2345487679c84f7205944562448e6701c255d4be184b5096610c445a8597222a40a483f92c120e9445621880e1243a445421880e1205e278c9609072a43b1e6c0bd9081205602f482b5115a05a4b0484848bf90be4a523c0c4310e6e2b6a192c781064a22fc88a51d3894a06f42cd85392de6514288acf7d21af3d047c085751ed92a6e03184a11e7a008479f432583c21e0445f8325215e) (ReplayFast.packedGroup 6 0x2dc0f0832509d21cdc21881b91ac6356c07392c11ad906e6028854b0b46484407b80f902b206e421f44e9820a36bc6b3432583c25f4c08283250d0a5c943428e71240e217c2748e78864b04141928e8903c20bd45ae85a30d0a1bbc310866d1ce118862a585a301f211f4310466d83c20bd45ae85a30d0a1bbc336854b01ee00cc02b88ff240e2eec3c888270286020c89d844b089239e412d8e8d017216e4265950b0b3e013c8ef8123114a464444189848cdb152c2d180f908da11bc738862189fe564c988858f02b617b49384325820a1a1425e8d66820b078408283250bbf58ec2acc6070d02177c16285592905177e30383f10d02249c31d8559a36e03ea18bc6070d0253acab2934685f71a043038b9f0cda0c5c89685df2fc10a3690b8780820b0c9417d80b70c420a340e88105219a07848c7843511c10416310810520de41347eb8951218504160de80b703a218840f08ce7231e281408280b8851b0c9417d862103c2069414690cd05f60c9431081e1034a0a34836807b2176066c91a843504fe5afc0998aac851b06f4b0387ab0f5e1f6c146906f2186166cab4904c851b20a403d8431100a1cdc91a843504fe5afc05c828d163e2b4c5e285592fa92386099807b04fe4674be68afa8c435f4c0f04325864a3a022adc43125850c9617d96070f5e1f6c0de83251caa39e42cd9814864b3a04b0387af10de06f42528685064913a671b8e8908763a321fec43725f50c9673c85390b362af217dc32507fa078405b963b0d020a4c31081d12fa613a46d38df11b8a41b420e81b3086238045828a971402167c055956d05f62bf2274c60707e25f440f097d30c0e0fc429b86811ea2201432c847d0ab50ff619284e91acd0d3e303868129d603dc2a783fd117605ec14e855f10ce206c1a744e9891258fc0f080b70862201427481d120d24b2c0d58a9689d31a0430384892c7e20141f88f510a6e1ca42cb8159008653ac05b80f70a9e0ff40bd865918a639dc743906d0e46157c433881b11760a741a7c3ef06a2049c2749333069e4dc245dc681225a4694a4146598e52165c0de80c125a90ff62a780f702e24e6c9b88735069f16b431d4325864a0d3c0f097d307fa19646fa8dab1bfa37244a8906e8cb302dc1fe81d1069e078447086210cb222ec6d3906d0366251232cc1e111c219646e78945854e463c50248e1afa6370c6e28d9d03064094a9b955687fb0d3c0f097d307fa37d46fe8dc90b3641bc0cd80bd1bd6213623e919687fb078405b97d3069e069402495a12eb605cc29b83fd109a22ec836819b0e4e10743c048bb93c6374a297c73708622014839871f0cfe14ba426d7d3016e56840d280492eb605cc29b83fd1be21d4e6e7841d0e6e10c46fc859d0cfe1c84297cbcb095e2ef21feca571b8a3034607859b037a409438383fd10d21f741ed434f83c25f4c0708431016e0784ad081d12fa62014be68a00864b0c941a78d691ab6462c6b1444d96063a321d1c85f087641421a7c489069e39ec72b8e830b3641bc0cd9197017a39ca1a7ce811cf20d3c4f18e60869f06f425290252aae217c87b883f0ae613b4aaf94351c9d0c9621b8685129235a46b28d63037a166c29c832510be555c6ae4325894a20fc90685770bf61cf498241e1869e3d5c0f083250b461a04b91856b069e498a192c34f1eae0c94050834f1c360e8c02b834f03c20524226908128ce4dac3d1846d0fb61ca42cb80bf212111360a4802d00ae1b4c47093d0864b0d3c7ab83a3069e0c941d1834f03c21bfc86b896f21150e8e0f0834f0d020e8c95e84890b465c8c6eb8063094215ac6d08d8d2eca37621d1c34f03c21a042268d8d1eaa1224b1f92251c363d7439483a31e711136226834f03c214bc6ed8dd9037a14e48e8949e8a5f113424481e10e52165cb1f834f248a00d4303852f293e1e74914909107e214dc99d862b8e4641b2297c34f03c242048159089074748a41d1444d869e14bc226848908fa375a226c52f069e078487e844d01c21bfc6eb8ddb1bb2378c6df95e5032a0e8a297c34f03c21a0430384a100c614bc236848926f2376c6ec873d278e06f429c856f8b365b3a297c34f03c243f422680e10dfe376c6ec8de31b7e4f1c0ca93cd165d11360f08729069e357c7328e1b1cda58fc9148e4d07471f54597434f83c20d3c1d1844d0b461a04b918f630c0e1a0401992bd08da168c90388bb26f2209c0a183f10b0e112422584cb0b7214bc2b7863a889b07841d1834f0b461a0495e846d2e4615ac0a494010fa22eec7dc43a3889a3dd41a783a3089a187625288c51ed90e96236824f01cd0e8e2268f75089a0d3c0f086810ea60e8c23e97230b2e3d047b691971e990e8e252803300ae10dc1d29607037a1eac3d687af245e1f2c41487950fb618ac1d18c7d1ebe3cec6408f192b2e17740c1861d089603c494996048747129401981bd16b2581c3d7886f0f5a20dc3ca87ab10521a0430386190c8a4de4a62873d0486213489083a2909b3c4c79e859b2d4518ae2378f5f1e763c647b481832cf90e9601986070d0253ac1f8854f128a21341d28e1d1e7631fc1eb826322ca3caa1d2c607006601ec340938d26f21e44413885f29ce112c12d85b90c761c641d28a0729965dfc3159024940f1a0405b80e71c2e06f4b128c4b140d251630383f10d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a42fc468f855260443d2806d129607d407b87e902b21a3c2fcc159008606642fc468f8086419c0cb85f9917a5afc38480b8841f083c06080070902509c48794ff0f3a41041a7d5e5208d083e00381e101ca2532003c0070d0a1a041079093018240bc1a79082874b4a74839434f8aea425a107c0070d0a083c06086810e0a42ba107c0070182083c2d180c1069e1a0433b90c321b652e430987a50f3a17e4421873d134241ba1a7c0c10d021a142d1834f074a00e42ba93c3092a3f6a1d2c039278638621a7d04d20a2410438f8660841f1a043428063094200e417d82452a9e083c3ce90f7058315d49e390d084d7018c2508039086e0274154954f29de1e24135879d0d8216ec165883303b61174a8294c509764734347888523fe1f7c37e885c800f0e9483c83a5069e030400392071005001e060834f074a001c30380a1016e0b0407388e121f90b06160800691c311b49c688038f3a0ed684194671bb90e961a780070182028405b83b50b4612c41d29624876b0ed4060834f214e10dc47081bd094a379482f819726550ed600380c11006168c258846d0769200e1a780070182028405b83b508da200c87e82f501cd200e23782c11b8d0ed630388f2869f122495e834f06fe1aac2fa88f8869f001c24492bd2c7e0304401834f205241d483f90770332109c29c8658869f030424492bd12920ed4394859703c2056402180b706d223d48488fb1092e18ac21385371ea20d3c83648f58332018c2508439013a06f429c93c711ea1d124a4c0630182420484493c70f5e1f6c47fc96320ad0ed6244963f018240ac828902d033214e41da86589007122495e84370072200c47f94b90f3a12243948597257a181c28f90ad07e22516836890b8a6e265a47fd09d214a26e482f48038c0e122495e88ef29721e7487b90ff05922e7c3379183100523be85d90c71372419a470c51f2eb9091603184a1208200848234007848a001c06088e120f64214818819911de481c3ce8ee491df03048428199206242340de8ae30e892386122907911c2091406082a90182420c0cc95a50e8a1e740de9207211523860608007048a40ac47092070f3a243cad248e1818240ac0cc902d121e44da122c0070182091485780c111c2481c3ce8d9e91c3018c25088c580720bea122c2450e09220e81a8dc112b640da3a5c5751f851c1684f8eef2071147e41f90f72e4e0cae2fd91d285f7430c01090cc848b243c12294ff240e1e72122c90f0072083ca7f87a50f3a206c87b90ff0592243c03184a1014200840cc9221208d083e820820f2175001e060800705f60914195879d240e41e2195c32b291e5cac28f432b9bbe519c84242fb800e030405b8c8e848b12f4003c0c11292001c12284a10656342417d879d21ee50d40de908a800f02dc1278705084234140034421919637aa003d0a7037a12942109397136a17ec6f280071b991c162378e031bf6374c158890c884353fc3ce90f7107e108485346ef8942018c8e7466d9f2e0da4815462185520abc7f345dfa0be42944b1909c8a3f51fc90a8db28843581c8e98de48657423484288c51bbd0bee90a88af014d091683b907512b6375a0c7ce3d121504165158e54818304140c780c105f6181c34085a32c4a20d40f080f929d64af424480b701ce01242b5972507e24d9c18b85372f3611b4195805708425dfc2ef851f03663e2c7d682452b2d147e02b85370ad6147c018959716b21e4c250922f20aa21fc83f451f9f16147c7fe45df9f5e41d47ff81b30942294a210cf97205240ac3109024865715acbcd8dbf06563762060c18f03c2177c210818f020a393473281bd1cc614e42cd80c10faa55a472e4421831e04140f097d31cca39747318539033639b44e084211abe122432c418f820a063c849451f894223bc0018b58831f063c24a81050a3e19b484146b5941e2c3c0558aac8cdb3ecc0d98b03212d147e08282fb031e168c812866d2055063e17d81050a3e424c05b86b51326063c82c90832cce422a175c431100a0baa0c7cf97205a40948159557031e217a35ac1e12b420384377908d1bbe40c4842906f037a166c35a96068ddf0784ad080e10dde420c84589e320b11bbe6658cc9205a36fc8158ba32049147e0828e6685f704140f097d31ccd06e6244815901ca2cda082c10503720bec28f4621836612844a7855b87b6414228fc6810b4620d425884890d0212dc05b832501cd0cae6f48da9094206cc4a789331c0d0c9615e88ba862f5594a6542fb837204142d18681096212dc2b5972503c203e417a97d316ba0c5c17d874b1d1a22ec0d592cb06561dfc28f8529114a049218bc6810c0e2d843828316837304140f080b7064a06e4024855b00f612545b1843504fe1bbcbbf88830c423f5c0d988e08c43168c31048e18066232c8d390ae91075dfc24a96bf141e02e41518b0f0156339c55646efa09a40942d190410cdb1c9c330c73708624144402928c8ab75f0c2ad8e028c4311f427f972508ce4c4400f8661039e16522adc55b2f8612546f98da903662c0c703455baf86371a1e5c3cb2b22442a226c5a32aa106e619281b91d1202dc73c807b01ce39542ad8e8c83733a2419281b91cf2395471b81b3089913a68c08e74839f53cc09d81ce83733a2419281b929ee10d471e82c7086220145b241b9820a) (ReplayFast.packedGroup 6 0x3d2a335c42b0cd63e6a315cd9102fa3692160d5eb030d07c62c1818683d704cc00395eb090607c40f582c1295a1d4c26586bd0e26205c0d4862a902f3f542158f7a8c57588c14e915d22ce02dc0e884270c563c740d982ea8c57167c0a4862b2d091f26b4194228e27364c7008dc51b4e167c21381b30f924cb235ec0072bd61d4c24188f28583001c24195eb026607c40f580b703a241a40d386bd058238d47298e211d0e254c99646bd816e27aa160c00709061fb426582c083d702dc0e880070df21a142c184b120d2069c2cb8a9f03d638d47108c411ac907ae252853903d6231432c86bd2c0e25bc3d78e131c4e21bc3b496a28d7b35b46ab8d590ed25c6a0f8c133000e57ac0f887130ea61af46f887cd9f8a10ac7b546bd8f9a1af47b9842b1f991f366fc8dc30c7236923a9c1a90f351c4e3898e768e67039c25947139ca238cc73f8639965e43843ea41f1800e57ac24186f90b0618e473b4133800e57ac09981f10e26066c3e64713ae621f320f8c0b7026605ec0b880072bd6120c0f8819503361c4cbc8879b295a2a3cb1184cb09c216e414e873320de31dc5ef47338e66581c3d5922f249d1cce6c493271b351c4e2c1978e83e302dc099817b02e2001caf584830e66205c3cd94ad151e13840f887530bde1c4c41245ef8bde3dba3a9cc21117507c6003817b2c460a742418a8f0b721e6c8ae81bd2bd61d4cb0387ab0f5e47943ed880503e23dcc0c9907283e316740f881491e7a4c947a547538c321d4c6e14817800e57acbc847338266001caf584830b065e42146c607124104ce00395eb09060a3440b873311f23a040038483295a138454795eb11fe242c02b813321aa350c6a28bde8267120ca5684e509c22a3caf5859f0266181c34094eb1a762482099cd3f1a8241247bb925b084e00bc0a483f103e6153c3ec9129026656da485cc2518522f7c6fe48ff800e2a3c2dc94ad0996434430c859f0e3e508c4338869112a1f7447f906d0862201439b81f324f605241538f3e91ff371433f96b70f9923e600384832bd60a3440b87330b063a0247ac1492b32448c3eb848b1f251cce00387330b0623cea5684cb037a4cfca03885f10d2015c03195e50fba37bc49994e88e6706f400380b70e66039c16084cb08a2014c13f810513fe27b40b596528e67001c342873303d62314303938529d623862a6854f17be57c422748c59ad225bc71241eb8b3606f419587d510be07acbf18e27029235b2195d0f7107e0cac5bb4817800e57ac24192550fda1be43c488c51d02489487980e10f3655d428e8097086222d4113906d2b8a205c1f8816d12ed23160de800724aa1fb426586f9008e0a3424180b7058243cc07095750a3a10c44028be7012e2804113978704951e260238825262a46a2160c59b0a7206f4a03855d00c6217c43495e50fba393c4998e74851b001caf5848305820a347b590c11cee349c6928583295a2a3c81f84e109ca16e492d8bdf07e242f42a7867f2252403c40e87cc851b001caf584830c72160ca568a8f09c220143c48c21183a0a3445dcbdf1be91e260de96070d7a1ebc7b987db2a110a3630c8737086237e46e18dcf0e420a9c14646bdac0e1ebc3ed81bd094a1674597912302923cf231cc1bd094a387c73f8d630b3a052489142c1800e120c37c91ab0582430473b90bd207e4894aba865d086222d414e906d0e4249ea160c1bd000e1fb427284e10df2120c05b82c121e6038428e8431100a2facb7e8a0100d254e2160c00723561be46288c4f05820e5c894899a858306f473f8e511cde0b04b3e448182fe4caa160d3cd2869083e04e84a52eda0ff20f0d4350f561f2c9e1817f2b61030631c9434800f001c06080a1016e083c0f082c1073b039c22642c1800e12040f0c2c1211603041ce800703c211f4bdd439d83c20b0406091150f5e1f6c84088ff21110786060820f0582001c0f081011bb611f40de8dd90332166c65d942b2bca1f5442f81ef03d60c56b02839d0d7a0c52160c20f000e0304050847d0e0a0b043c480b70142039c87e880311764334bdd88029177015c01c90bd094a0bea401cdf51bfa2dcca5c4789818202840038705058211f401c88030f1229bca32879d21ee581c86687290b2e00e453794650f3a43dcb0387a3227e0adcbf087192cae3f3a401c0070182028438282c10f12200c47084a5118a4f4c2a782b71175231602b88c491c30284382847d219a1ca49e985970a6e00e4836899721a1200e060800701421c1485d80c10f1212940de932b032e419a3c4c0070182028438282c1041e1e2423e803929721e74af28dfd0e524f4c700859712891e266f887099bf226e46e7470588fa1134a6d84818d0a5c92160c00701821204382805708fa1c24a5c879d21ee0b041a7470980ae243c9cb90ba8e0b083c240800708fa03046f994b90f3a57945888dc48a3f37c4bdc8da48903001c23e80c10226120428f97bb21a252e43d1913f0332167ca1184470d1f2b84836451fa17606f4ba989b4890303043428437041e1204a5c879d0a3e37ea240cdf3041f083c003955f09da1204a138d2d0181083e00380c1041e00e4aaf84ed0902509c2fc942b21a24334836859f12164f4a2fcd42711dd083e00381e10182083c347942714de60443ce90f50f4a1fa41548481284e57947e785dd11c6)) (q (ReplayFast.packedGroup 6 0x13440a5871d0a891f262cd8539037a2ddcb0e94508f8b064401a8ffa8f071384ba541adac521e0c0b681ac878b1a5435183c513191e2600190ce8e974144812895f0e951e0eac3834517851d2e828819f020233dc391904922d60d147f5863311b11c4e48b96308e0f4af4028862a8d7b014c99e91288d1f000c862467580064252335c4a70bfa28cc99546598c320c9a32bc003209d06760ce91008c73000c6ea462b890618342a38d0727c213942274561833e1582310d0e9000637da2f7c0031c0916c60018e088adf500c3d087bd006a13549d387830219150eb8e90ea846316e496e823087bf434c33e90d487bb0f741ef8ab08a635a648fb870689d314dc62f9654882b0a9493043f78cf60c341fb92de86570af40d4893507a10c4eb4c8727083a0b9c449825b103224ac91342e78cf65a6420e967283130624b3f4235a6a6175402982bb03fe08d40c0c04f0a6201bc32b407980f20604b0742c1894a06f42b7960683d728c483941e1832a073e0a4916e830b16744bd4181a206081498c40ff8906114422785350a5a005450186c9237a4a5c1bc8b710a0902fe30990272e2e480a03cc6132d9a1142001c007090602fc95e8051030201e405080b70af6039c3f684e509c2168c0f8838724b657ac16084cb241616e433b872929b6110489480ff00063efc7b28a9d2141000e4ac862101521e9444a86250922000c8ba81850e963ee2001cf99206a000c82840ff800e03fc0e783691e423f7cb29859f2bd1073e7e48931202503fe07f82a903aa3f1c2ba8fda81ff41441f8853701fe3c4c4948f9a81ff06cc0f04079830202fc00380b70af6120caf585a3257a014407f80e70cb60134a568a8f0882138427281f1070e496c9a095430b62073c03c867521ce493207fc0bf2f8603fc00395eb0fda138424192bd00a2168c27281f1016e06041608387099649542dc94270e52110497281eb1c62393c2748e7283d7128403181eb05ce38e4bb28e2485cf0b9c0d997651606389a173d1691c520a8c3e441eb80c6128471597651c2d03fe0038483017e4af402885a32bd615ec0c080b703d6039ca56844109c213940f8838726de09fcbeb8431100a06a46738aa880f35ea4173850101fe01e43e241f18a96484421f41eb800e120c05f92bd00a257ac3f694272f8613842728e6f1c3e314421f8e33062648f2001c53f0332167c38f96e32676217c00190f50bb9060600380bf0267120c45140bf8266028400395eb2f22001c09980bf2bd606040f5832b03e2167c2f7949f0a861e8c26587db0fda105438945ef9e7e45e478e4543800e0c4ca66432b83d6060409980bf0142001caf58483016e150c07390fd096a12cc028859706563ddc86a8dfd209215e60a4842724dd0caeaf5832b24963cfa195c483293e1e8c89f832b08a2113c02985b90af2380482889d1203515e62ba90468a87001caf592550fda1e2426584e109ca150c7bb90d51a8234fc2cf925b10a253322a1c0072bd6150ca4f80a705523cfa2a1c0070fda132c3d1913f284643420f5d0bb030304cc05f8007090612940c0895b1976132c3f6845100560084a3280630f3a1e8caf287db29d22cbc6f74181800e04cc05f95eb030207ac7b98f1b0c723cf20f5c03509ee47b400487a32a7e1f6c7cd8b2f1f99060605f81330142001caf58483016e06040f580e721fa17bc6fa41eb8302028400395eb090649543f6878909c213947b79043219634cc698925b006a2cbc1f887d70a9e1e7c8948e45015106060de84a5000e243c99580a70e8a1e743d190f70fb64f1c02a818103d637e45978dc283d7120c37487ed2e6e1384272957d26e249720c0cd87206902fe00384830d0a12c42cb86f902660284af580b7017e07440d381eb030207c414694670f461f6c89f8543082a3c722a1c1b32cae5dcc54f4415af9a5662146cd93153a369a0f8cfd5153a3dea0f5c0bf000e120c34284b10b2e1be4af581eb1f8a3dac6f881b3029222a469041eb817e001c24186850962165c37c95eb094a06f40f58a9f265612946c88df91b4a37d4b8d85430ed2196205fc00709061a14258859705ea176c37c95eb017e06040f88415051a10ac7bb90d5029249bc2bc946708a21e8c265851b0a3a44fc54485628af33ddc0a4800700a6405c475906e8857181ca758920851b30a41468dfc882b120c34284b10b2e0bd42ed8453089e00ac26584e109ca51943d1913f0aba14dc1f886071a82496a0f8c007090602fc0c086850962165c17a85db2bd607c4a3387a3227e0cac22785b90d1d0cae26584e109ca1574a1185371a8a22e20f8c6850962165c37c8d931c0200d438f831326750606003868519760cac265879d08a200aca3240bf800e120c34284b10b2e0bd42ed95eb017e07c420a8d27030242f220ac007094a06f4b0391230f5605243cf8c871ede16d430391fc83e30bd42ed86850df230840c08df4817f001c24186850962165c37c95eb03d63dac8608df123da05243d187db017d07ae30c800709061a1425885970df257ac25281bd265636446fc91ed09ee1e743d1805500c620fc3ed8de503de11a42f6846709da141c287857908a2113c20a805327e9060630388e1270904ce00395eb090604cc0f581f105821d4c0c081950306066c78a41818c561f340c0842b0cd63f320c0cf1b0302) (q (ReplayFast.packedGroup 6 0x10f4bef9076833b0ffc22a83c100260ce42c8902b1bb243ac3d5879f033a415a2c8c063006a51943ce90f7225640ba19cc0630872129c0c880350202027403d833928ca4f043ce81b1036e06ec87b883303b644ac87f87cd243a0b4c2d1854b0b22557427684630c9a179c23a87df107214ec29e88070f1e15160a584d706ae5fc219cc33920550ffe22a84a70782064401a80a1016e0ffc031854517ba16822a2c3ff00c611542a28339207e4f1c87c87128a8b0ffc0318455094e00d4a3280210f3a43dc895904687ff11541e080350b760ffca3285450f3a220c87b93072fbe379a1ffc003078211542dd8191006a02dc81a909d07fe5f7c57a87ab200e1e7cabb45458fda132c92a85b9078211542dd8161032200d4080946519761e943ce90371a1a43dc168970d222e44ac85481bb15ea402431985448b77120c05080b70b4615ec3c1854b257a4844073805124aa17643f644558782000c0098035014202dc22a94650f4a22542dd903d20fa347c68e84830b7a15ec3c1843d257a039c2fd88f70cee495485a85b9055218922ded0ab236a39f48df45bb88aa000c1e08013212a00d4a32879d21ee50d40d884a100c6008405080b70b421e222d4c48324a24eda2d0c4830b4615ec21e92bd0a965ae407380510b2649543f6870d09a316bc9a044558782000c0098191014202dc8438d35208a34dc851806308aa2aec0de90bf0af6152c07392690fd9115657a860d128210f449790be8783000c01a83c1238a0f040018a9d1fb10f060098191006a028405b84a70782519454e879d21ee11546688f991f2e327c031848300423e742bd92bd0882039c33b89c50d7a49547d08f870b725ed222ac013006a4c1c87597df1b4632946548ca71f5a32ac7dd92550fda2b0427093e11f7d0f060098191006a0f046578f9b1f7232b47d78ac121d6120c7e487ab26f61e7cabb8f8e8783129c0018013032200d405b93c301da1f1481a907500ae0b441ff8de510f2495424388a121390d06677907a86730b4422a420d965e4f349e340138682168400991ed0f3a43dca1a81bb21fe20cc25080630f9a13dc0c8840f2b1a00d49e197450f4220ac3de87a510361fa444a87a7088a001c04e80b9041a431486182d309a25a22106c0b923da1e8c89f844509aa4e9ca3e872d0d6641ba009c5a1041a47b43ce90f721fe0b24ba28101002637cc07283388027081c1a080b7041a093c23685a123da1e7487b9435037606c487f88330942018c3e684f70322103cac6803527865d143d08445000e10dc08080a1013a13549d385b9078237ec7018e051b5216ec009420d841a41048f6879d21ee168441984a100c61f3427b8191081e00d49e18341041a1e8405093a70b525afc82645a9a09a13542228007086e16ec1039435037606c487f84a12b1a018c080809d208e413c7cf801385a6004c0d791328b43083481c8341213e4e9c2d096bf215d1686222800721620d0405b824f08da427c26a93a70b720f048f687a10f7a58b441587950f4e00d42b78057029201fc71697f08adf10dc6f58c19133a106638e85bb0b7a14ec29e880c87830394b08827527b6025c1a893de86830d0410683c12176410405b8687191d0f069d385b91a9641442cf91c928410d068f687a3227e1f6c3ce90f70aca06f4b3694350bbd0bde0728c8a841b47b43d187db0f3a43dc2228007032200d41a0856f041a135417b90c9214642fc9e1860d087a3f2a17bc1bd2cfa50d485c420da3da0d043ce90f7088a001c1068565037a50d48da420d8ade10641a091ed0f3a43dc2228007006a0bdca1a81b12786083217bd0b5078246d2106c445000e47b43d080350322059c1668d4d0f7a1e7441990f7086e0404050809d0942018cac687cd1fb2168410680e905ee456483642f78f421ef43d2881b0fd20d6417b89388b430b3416582c91a9a040404e85a101d2456470890d28b431e142d480128adf106416682cb088a001c1a08d4d23da1e8c3ed87a10f3a20cc87b87a5103610dc0c88035013a0aa42b784a100c62434ac687c702ce51f42dd85bd0f9a004c077870308c613d4429885b10aa217440888750c02052c21187df03e61bf429e85a10cfe4802381c2cd0596353404e91cd0bfe221444587df10ba204437e87030a7a108c1f5906a8f9b1b8447647c789aa11140038341218917fe2ff860128f11c7623984488adf11140038341216110661a091ed0f3a43dc222800721fe42c21e0c60d087a3f0454e90a286830bd48f6879d21ee4c1c89590eb2fbe2afc0048341054210645714341a3da1e7487b91172256002455f97df21d64c1c17a87a50ff20f0420c90af05a219ecb638340883311140038191016e183420c9009087a3e3220cc10122d60aec30a856f1f72183421e8a2f008a379a1e0d1ed0f4a22549fc879d21ee445c0dd912b157e43ac168881b0ff2064438e8d191a3641bc20c841d06b20f0238ed1ed0f3a43dc88b81bb157e5f7c875912b05a21e940c881010c1a338c2a28629887a3ef22a2c20710361fe4687906d083210744e583c1ab820f020fdc5fd055e51f42df913b08e6135426c86830c4a18a441d86790dfa22da009c7bd002604240fd814b0f8113462fe82af28fa16fc89d84d509a213643128629277e151433c86fd03f223022a2c2b103225ecc71f90050f8e) (ReplayFast.packedGroup 6 0x37ec5848df284ab03fc8f6879d002611f40ec95e52115076607f9082835b504c2334185802611f4ac38057094e47b427b879d21ee470498382c9208e4dcc866906d07ce4342087c01308fa03fc0c880350202132c087807b00ae05240c2838903b243942f9837704ae057c23384fd0a0e06b48ad825523da059c27b87a1219a1ef4b5f980902164ba4823425580ae09520ecc01308fa03fcac3810f030a0e24265805702022dc44d784652bf2005428681ad22b613ac36c81d904ab13dc84541d98292015c0c8803523da059c27b87a1219a1e544ae96be830b04043548184821f004c23e8101021e119c232801500ee550c2f9410f802613f428185070a1a043c0d6c013016e028423e84b309621a1c073957f01fe06440808185292e17cc1bb838303ae10cc0d681d8830b1a5c275410f8026142c286850709fa13b407f81010e5e0e4427586950db2043c344801308fa1d3c12a8431085d043e0099723002611f43a7818504aa0dac522810f0666167c04b8df084ab004c868942b218d061600980e5065e0cdc19a8185046650ac1a040ff802611f405080b72b0e053c27684ff09fa0e2c07f84e50a0e143428584b32e46039c19b8687137a43c412a8185285638042cf897a830b37c40c28df884ab1a1c17a801309660cdc19783230dd20f940a4805721e219dc2538035051a0bec05c85fd055e29dc47591ff0fe6095453a428da8ea0a5207fc013029e13fc1c584fd09da11f4374819102020284228950f002a014c5b891d9269a0ddcbd19177137a0a340a480ff0c3223dc2e88bdf281a4e148de81a701f61bdc38a8a6d14c629845358a6907aa0a5a07fc14900ae004c23e845100a6064407f859727a242ec02b819102924f4401a94650f4a1e843d188950fd21ef489f83c0851b004c23e845100a6543c374810106ae37c41a08bdf05190d5e009942b1be50d066fe8df11b6e31347004339a046067603e8b4e826700d40cf936281df120c35e40138266129c322819d032200d405083c5002603bc2d182f71bca018c9e18da52782099e0d8817481df04cc00983c5094e015c3e28645032200d40508bdd01dd07ce24192bc81df0d047e34013878a159409984a70672067417a8013032200d404e94650f3a1e843d390f710661e543de958d07fe10e403190ff03b61f3416982d503e6052403f80ef0a7614f41ab97f1072a20443e0885b0fe213d4133846306b65d521abc53d0a7605243e684d70aa649bc1cd881110b61a4427a85e708c503be16a82d3094e018c3e68439013a211c30286030c9a118c07784cf09ae45f2077c0352fe204242b0839501de1afc11d41f38aca115401a94650f3a43dc87f82d31066129c03187cd013a10e40ed943503e6052cc03883908e907ce2b28455006a51943ce848300c6027421c81db0f461f6c3d38a9d094e0bd42ed819106ae132c26787ed08a2113c02983930a6e07cc2aa855307e216bc2d192bd28ea3a3c36b8b9a872710e4b4488470bf610f42a38dab18164f821abc56508aa00d4a32879d1066129c03187cd013a10e40ed90f721fe56343d187db0f421ef43d381912fe2042407781f30ac2211c37d86bf0c06193442e87b508c507ce87b90ff05aa0b4c41984a700c61f3421c958d0aca124429e835708c613b427a94d310b6165c408839303e50d5e2f384751072201c1ab878e88ab00d4a32879d21ee43fc16a82d31066129c03187cd013a10e40ed958d0f4e54aca62864d0bce211c29d853d09ea214c42d885d0a8a20421ffc3c5033a0ffc02b82f71bd10ffe01a8a9d078a04cc2538191278206c42d18645014205d47de43c58266129c0ce82f50672176c0c8803508aa16f4a328a9d0f4a1e743d087a3112a43dc3de913f0bb234447dd84830bbe06c42dd911d05920f1435e906d20120aac2d083ff0b5242a22ddc48300aa002402b85ba8bbf0ce42418133094e06740c8803527824cac02a80090b7716ec6f345d9907e43dc25387c88b7b115484e81bd0672120c09984a7033a064401a91ed09ee4cac3d08055001237943de85bb81ca1fb402393310121115601a80630266129c19c819d24465194010879d21ee43fc164845520da168657a868709060bd42ed8d4b0d3e4dcc5b785b90b9607d400c870b0d06114465c934088ab00d491194650f3a43dc87f82c902661e9444a8063094e008419c8483033a115402992bb08a216e427085a10b2241b22d0cd4107c916462fe82b1224d115601a922328ca04cc3d1913f0f421ef43d287e9112a018c253802107820ce21ffc03528ca1e9440d8191055623ac1ac814903be37f439383ee8783120c0c890cd01720abc83685a90f1605246fd413382660f04031800307fe13dc85f43ff806a018c2508021219d0f060998339000616f2099c339033a04cc00190b0826704cc01a93c309064af433b86871fb210f42fd90c521b247ec8384339802619d401a83392786018c250819d05ea004c0c883c116ae0ffc22a86870b22519401093c10f3a3ec467e81b121ee43fc1648d4b0d3e0f148d2459189ee420222ac03500c613dc8408cf121190ffe0ce82f70783004c6ee8339002600d49e180630942001c0c880a121063ecc010932b211606c41a0c5a302eb152c0ba4339802641e20cec013006a04041e0845507fe067483a9029068251943ce860d21ee)))) (q (q (ReplayFast.packedGroup 6 0x602416884a7013a07220ebd3070f561e7c90a82a5274610dc3d688370f62227c4148057005a602416882f5094e1914009809d016e250c5718c7522d628bc533801516e23d240e4c46f295e13bc4359555060a19520dfc05f00da4c1c3d5879f082a41b20c5d5eb2101061682b814fabd63d2a087c05f021e06fc03684a70901043e02f806d021e1e7487b89c2821f062c836410dad561aba07fc0131e81025629c94b280bf01b404a810d1c02017c6e282d10cfa276a02fc05f021a37f407f8de7012a00e434397231be2165c0cc9629056e13a2086c095007201b4074870880c356b45b8405f812a004c02f8d931b1626e46cd405f80da17f404a803901fe017c6f38c23184e11f45608dc51be252e490f87a51b4e22548368591185a16fc6db405f80da03fc04a86190072129c05b81bd2f7203a43108da51836307c6f2824f08fa22bc6e7940327820ac43d2879d0016018402f87e921ee30b423994511b6a20e416a85bf100e0d4c10f40ff81fe025604a95eb1bb903fe6fd803900c601b425381bd115e4f02054ce031856371c6178ac0812b004c6ca406d800643142f7895b0f11006eaf58f22802702540098003003601b405484ff01fe053c6f040ff800602a48f6879d21ee004c23e915500aa43d424785a300da02540c8801b006a129c07f93c1188e3682054c06d012a000c00d8035015203fc6ec8ddb01d351942ec879c81530254009847d0006006c054406d81d20254009847d0006006c8f6879d021a043c0368df72bca37fa087d5dd1be901b6009847d030a015423385030016043408791ed0f4220ac3d288950f4e10dc04a81910036116408080a1016e26740fd806d1be2147c6da81bd056607fcaac81d71ba206bc1588a9480db47b43d0882b0f7a1e7404a801308fa064400d84592bca5734613806c830b04348f687a110561e7487b87a7086e03a404a81910036004c22c924909ee103c6138dfd00da2672086c00323da1e8c89f879d21ea43dc21b80e9012a004c23e8191003600d427f85a322aa0154247810d094e4f04a6981b10bfa46ec6d5410d8322168c27f8e09021a36b42a58133839204cc2c7410f802611f400d80a1016e039caa4800323da1e74009847d012a03a400d80350c42579408080b7100637145aa8dfe81d3004c23e80030036028405b80bb01d2095c00180e901fe02dc050801b002611f405d8095006a37644b08dda81d302dc050801b002611f405d8095000602a601a8df712c237fa04ac01308fa006c05080b7012a02a405dd54923864af204acab50006025405d818521a502ee009847d0006006c08084ff0b46455403a814f035a1aa434b84eb29c236ec2964095812a000c02b91ed03221e7487b90f5091e1e8c89f8013015203a408681b101760b24087413388fa4c4437491d923125baa087c47d22aa01dc00f93110b465524b91832f2ae504362d196ed237614dc7e592951fc103a62d191ed0f4a227c009847d032219ac33b92bc8153000c0c28003156a433a04acab523da1e7487b809501524c1c3c440a9956a000c0c2904a812b004c05b80a100360e72036c03509aa10649d3401b8006004ca13801b00da0764086406d803617e4009401b8026509caaf84ed08fe50ac867801b0172004ca13838b00da4dfc01a94650f4a206c3ce847f2abe13b4a1590d1069e107c836406d806a51943d28895002611fcaaf84ed2856509c00d809500da2aba04ad3a72d7e4332036c013284e423415788b28037000c009957f08fe02a4022964100da557c00d85b321ca025428886892e45006e009847f008a01b408089890152006c21e838b01d10436009838b2abe13b423f908f020f50ac84340e9a1b242548679323218902a60099641016e55fc23f937b000e29ca00dc0132c8255fc05b864514e6004ca13801308fe1914aaf84ed015250ac1c5964101d247b43ce90f7047a243c00d40e9806a33cc84940a9802619141c59641006a02a467c90928153004cb20957f016e29cc8f6879d21ee004c25387a5113e5904054912b001255fc2f282d107d207fc11e91ed0f4220ac3de8045032200d426a929b021a16e41a88239053a006a054d641208d006e009957f23b247b43d087bd0f3a0114b20806d0dd611fcaaf80b70a06043c0fe801b0b5a050c04a80eb04aa579426a89ab002611fc0c88035014201140368101117a262407483c3021a464c0d7906d158e0f5456f401b808a004c0fe957f0b5a01b423e9587032200d400d829d04720d444aa8106803700d4009819108fa07f4b2086ab2b0e03fc37480a90f3a43dc099828d153a57947d88cf90036424a146d0812fbe40aa099c045002601b412a8955026509560c8803501521e7487b82552fbe42ea12ac0132c82410211ec29b208507f6009847d2b0e0954146957f21ca525c0fe823d0be60e0c1bb91ed0f4644fc3d087bd0f3a43dc3d2881b021e10cc47784d50e960b448959117170200240ef8132847b004c036847d016e4dfc0729107012e22640a18ff520dd07f6009828d2afe17cc11e90e500da095423e81ad030a03fc0c8861903fa0bd40729107012e5afc21a851702ce283c52584d9234107f62fe801300da47b43d087bd032200d414b8045012a050c0fe80e927de243c09985b9004a229a14bd6bf2e1a4e9c820428d84aa095e0c2801308fa) (ReplayFast.packedGroup 6 0x1b6036890f209a2b8c036c489020e01b400d818505a20c6ca7f87a50f3a1fe487b912b222e01548b9825b0ad20c2c33e90b7091245cc12d8569088a001ca138c79037a2afc7e84185a09a041c00d94ff0f4a2254812959520a1041e0838ae300361114003904e820f006c0368043020e06140df8445000e02dc0dd818a837f111400380132f7224349cb8a2d120e40320ddc185003653fc3ce90f70f4a206c0368039088a001c858904f21b24f0ca1a8fd90362592486288f1234641c20c5c0a1064d061600d8445000e01b4a138c79088a001c86797b91fb1041e00d8445000e041c2df90d8820f01b40ac804300361114003810729fe477487787a50f3a132c47187e9000a0d4409380f71fb1041e12d806d040e0564021801b088a001ca7f91dd0f42132c415886b08da45cc3628055024e4e5cade95310b46433a036c01b088a001c009848900da557ca1384ed020e3de4a158f70820f006c036957f0bca557c27694270912004c0838c491e79041e253803900260b440838f2901d23dba083d81129620fa2053cf3f03764142036c01b088a001c009806d1efe00e400980a71eca31f46408ac0814f00e403185433012244a036c039088a001c21b80131e8a3cf47a18f3b094e06642fe80631536500c2d1879d21ee20cca6990ff09da118c325891a8037004c03680a72bd61fb400d8b571e7e3cf463994271e760da4bca8f128037029c3f684e509c249542dc95eb003601b4009970d020e3ca47b78f77192a324c7b2836904223c82083c0a72bd6006c001806d00260284aef838b2f22250c08390eb0f561e7cad28a591e59041eaf58f6118fe320c31540a780263d5c8178489014e45cc02a801b00da01ec89587ab0f621e7c8f287f9113e041c2d1810f212612c433b818505420a9449d8ff2830b44ac3d887f905a2040c186410f85a2129c2b482a90cf651fc9f383e90486416c13488c907ed041e24480a722e6015400d912b0f561e7c0ac86c5008601b40839093055256940c54107800602dc9d181fb2001029e00d806d04b6029c083909300da043c33b8185205a509c8148b7f0cd9061612d806d2116509c00d860d127610f40c28fff20ea0a845ce4185803645247fe83691f15043e244801b00da4af48af9081205a41dc0cc90eb0f561e7c46f906c820f096c00d8569205d029e2d1902d212219f42e4401b800601b4009801b014e57ac92a84871ef2326464b93e0814f006c001806d211e509c83e908706d22dfc7da401b800601b4009801b211e40cc84c8f5b284e0aa483e81d51f6a152c07b8185210e417447881b12b4a1074393817910c21e9200dc00300da004caf587ed1ef23d1464c8c971f06509c15492691ece07542a5801a80db000c03d801300da06f408795eb2066029c0cc8cbb0b3603a42ec80010faa217cabd9411062a07ba053d5eb205501b62b2806d014e041c15082a5002606fc3f684cb19763dbcaef8f2c837f004c7a3410780be01b4053800300263db465d95a509961e743f685d91eb5029e24480032bd6041c82e82a5210e06640de80a70e8a1e74af2907c820f5f7c3d5879f2bd64e8c08382a520de0a943cf93a32bd605640218489000602dc7f98167a2d607ec30a86c4820f029cad2819704523fca036c4a500be01ec03682a9037a528444a87f9113e059c08382d10cf615a4b8693e70ada0fa482d86bb0f3a090c2d2947f04d21fbc2e34107abd606f42448003030a41f4aaf84ed020d061600189bb0e89059e30c80030026059c48c8f5a82cf06f430c800300be02841c592550fda16e4265970d1976244455d406d80da043e0098f390fda132c65d8f3c80db57ac81585390b36284a02fc05f00da043c0168167030a558433c895b21a1061602f895b20d9059e47781672bd6017c009818b030a42240cb89c0821f017c0878057005a01b425382fa821f043caf5816780be004c30e8f74821f043c0b341bb937240920b3c1bf00be411c4ad9040821f017c03684a702ce06f499591b303ae043c07b868700be00b403684a71a96072434f82c923821eac3cf80a302f64e0c8d2416780be01b425381d720da065ca01879d21ee470416481c8821f10dc087805f005a015c03684a7002602740ec868703fa41b4658819728064cac6a582b7110e0ea43ce81bb036e16e47c881f502ce0aac877878504ba09941a341fd814206f4965932a83b306fc0878f9e83af06fc02f802d00da129c0eb80a50fe61e7416490f723c207240de902c83930adc0e441d780be00b403684a7122a028c3ce90f723820b240eb93391589075e14e81c98d0e18346a581290d3d06fe087805f00da191405b82f5260e1eac3cf81bf0392075c0ec95eb01ee48549d182a503fa3fca0ecc06d00be06fc98387ab0f3e00b400981d91e8e0a9405241d980da017c0e48bd515ea02e20ebc01303ae3c5c57a8bd51e21075eaf58fb283934c1c76287aa837f017c03693070f561e7c02b802d30124854152906f00da017c0df81d703b24c1c3d5879f242a0a743d8889f05ea191405b8ce30392087c49f897516e2267c411421f81ee0bd40fec04f03f745ac0ff89050052094c17941d980be01b498387ab0f3e4854152829d274606fc0878ae319423e240e4927f1f4e260cb1441c9a60e1eac3cf93a3242a10dc3d688370f62227c4148057005a)) (q (ReplayFast.packedGroup 6 0x2ec236860d087a59649dc85b91a96001c6f48007014e371c6f981150a850086af580071bb9006e0bf801a8003029c0008057005a0084c0490c3014e000401093070f561e7ca33402180ea0084af5902f004201d4af58055209a001c21a80a1016e5afc0738fe31441015601090410042409403a95eb000e017c2d18001005a029c25381a32656028c0d8879d2d7201dc82685fd205e11b4003805f0b4610dc2378055207101de0538001094e00b40d180a30f3a43dc8e082c90f421e543d28895265607fc03a804f00423344003805f01f2015c9f5808104b658d414e80770b7208dc1a8836525060ef40ef95ba80ef068c2c893b9206101d601080131e82000401680a700ae004cc048f7c8003001c0098d95014e001c02f85652bd601d403b8001007244ac60a8c111bbe1eac3d88a5123ca1fe444f810e80ef00840538007015101d60038dc70043008486180210026048c8418007004237cc05b824f08da10dc0038021014e004c02f812305ea055c2fe85a30c8a311484f8d2f22aa4c4402a801500ee01d49a6883d0f3a09cc90c415796ba33d2091d5eb1ed9008609180a702ea17f40038021243e36a202ac0a7094e001c61d805e8043001c02f85a302ea004c010819900aa57ac6ca405580c610e405385fd094e001c02f8ddd0072500c3ce90f71066534c6e990ff09da055a010c02103320152010c00700be168c2a5921105ea00ac01084830bb62fc2010c037007200ac0ba800700be168c2a5921103860bd40098c13004236346d9959306c657fc159826d248501560ba8007002601546c795eb00410156003805f0b46029c253847d22aa46ec02a8bdc8043029c00380b71bae305c01c824f28ca37343d087a7004220ac223856e82eb001c7014123824600b40538175030a51943ce90f713863f5a0c2c00700be168c05b824f188a029c2538199265606c48dd842082eb05d4af58123212505d609180131ef9048e09181752bd6029c253802d28ca1e7487b91c1033220cc3d2889f112a001c02f85a30bfa015c04e8185031610e4b4494d30a7e13b40ab8fa48317001c02f85a3014e062caca867920aa11f4335418b814e270c7db4185814e129c01694650f3a43dc8e082c903324cac0d887a5112a001c02f85a30bfa015c04e80b7086e56cc62287df29a614dc27f85931f4e439c2c891b12d7d05d6003805f0b46029c25386450a9657fc0cc932b03625924a5d859282af2b24ab04123814e00b4050979101461e7487b81231386004c78f4123814e129c0509791265606c4003805f0b4619140ba40a78006029a086d46701ff466449940a7814e42c405b80a1000e03fc073844d00bd03fe003805f0b4603fc23e84ff2622561c0d686a30b6604342a584b3257a0cbc99b410d89fe168c8b896ec81ff42c4053c01301fe043405b80a7188a4252053c10d02ae048c05390948247001c02f85a3021a00b49e18fa32066152c23781232089055e003805f0026028405b81572bd6120c05d8f8282af0434009800700be055c0c294670f3a0da42d180a1016e42647da80bb0a9611b4aae41859ee257ac8434157800e017c2d190c5021a00b49e1846f000e017ca5c879d2aba152c7ec4123a00652e2086c0071c0903feaf58f7e81d315ec84a40a788de09ac1548a3a80430ac49098590800f001c07284890006004c07480ff0042509c4a6955f2f7a3de2010c0e90006004c7bf80ff01d2029c00380e50912000c17a8b572396015403490952162354401c84a106d2055c0108fd92bfe433a07fc68f01d3001c072801301d203fc84f894d1ed903fe07480a7000e039424482f516ae004c6978f6d2106472c01c80692786055c7e395ff11dd03a6053800705ee004c0748f7501d2422c244800701ca472c034805502b22f9cb7e8199094e00e400d93c103620bd45ab8fcf1a7a48ec0ab40e981fe03a400084a7037a4f1cad4809481ff425c01c80e8814f57ac00380e50af61fb426580131eea32ec7b6406da83e025200dc0391ff5001e036801b007211140038013021a048c05380ff030a3cd49e182a10c1a3c8c486843d1ef1061600989430635029e091801b0026062c0c28f3b284e029a0c5c1230036111400380131ece509c7bc8f8513723d3a0c2c123021a006c00981851e56509c7978f3713723c9a0c2c12300263d8c00d93a30f3a43dc091942705a2004cbef88051ef641b433e84be8247048c036860d003600e422280070316061481e9035094e52e4074879d206e43dc87a843d11a50616091806d00361114003818b030a0664bb1418ba84e58acabf962918f25f4487241858036500c3ce90f70f4a1fe40918489021a24fc0c2912b05a201548b9825b061210748304185888a001c858412380da1834086801b0072111400384a100c6048c0c2843d0316150c9e081bd219d062e22280070332226c478412380da183400d8039024610f4122412396ae01b424481590086043400d8fa928061e7487b90ff0592048c01186c5068a062c1c191c683174a442208af082473ea4a01879d21ee43fc16480a1035600e4091939b2726138c1ba8c37020e09120c2c45900724f0c0c28543033229320c2c039278611140038fd882cf06f4825410d821a01b400d8445000e02dc67d410d808a01b400d8445000e02dc0ac848902cd041e2d188350219) (q (ReplayFast.packedGroup 6 0x1943ee94f1134a07b205ec003001a5f4c7bf800d01c6029c0018195007a135405e97c32e3e55247048e0d08da219205ec00d050a029c00181951c0a433c06f85390b364364b5f83fa814f000c05380bd030a055c4b790ce82af0034be98156830b008c001904b2c0e1ebc3ed855b204902f605e80f18046195a05ec003001a038cbe9954908da50647bf40a7837a008c001800d014e506423690cf2a92038c82740a7836606c40118003001a020c7bf97d328d63e8a041c1bd0046000c0068f792fa6059a011c003001a02f407880a7030a020c1318023037a3f4cbe29018804702f40c2808304be098c011846f006612840018d4d286a1bbc8ed94630f561eb437088770b4a051c4148837110a222422494af108a216426684d30b8613d42ff820e8107008c25080bd00ae00cc237809916b2020c1eb81b70f261e4441490f71066112487f8c43295e133416585a511ae17a2053c0f12bd6008c25080bd000600340539095006611bc5ac81b1036651ac7ec40a7817a061407880230942015c03d8003001a1ae4be280a71fb1061607895eb0ce903c601184a1017a015c00180f102ae4bbcbb28789212a061421e8fd8830b120c24c800d257a01442d192112fcd05de026845309a252b20b1c5a30a9649620abc0031efd03c605e896f0006166c0de96070f5e1f6cab48f4e8047008c00190cf017a000c2cd81bd2c0e1ebc3ed956920e103060018f5b12de423a011c0c10b46000c011843d02ea13fc30690b48047000c01184ff21723f040ab90628047030417a8003001a02dc0788fdd00463f02078c177084e167c2d18565000614fc0c181b302ae24ccae487d7059a48bc3e5871b2a52058c1df80f1102a204c42a88cd09e61d245f68bb7027a466a0bbc00321b905d621e854b11fa04f42c740c1800605d48588003018105d62d180bd0006060c0d990b12e4605d433b94f50f621fe4b4a907082eb0b240068619000611f45dc84ff2622561c0d685b307e2425414a924d248e0a741e38a04818304cc7ec40bd800600340ba8177017a521cbe19609216a434c86f81bd018102f60bb819b02ea000c2d88e0d0c1a167c0ab8dad087a37fc05e884d1bd9055e2cf819b0a7e06cc4e687d702ae253a0bbc175001a18e4b04906e82eb17bc00680e102c3186417a87370862201496083a482af48bc43f414184c6426a09ec5490e1a0fc2091c483085104560e580b881534c7c006406188fa561c23e805f057a1834a488eab1b72018202fc6871811008e23e8eb680431cfc2cc8b4f142e12bc5a14013809a4d6a006c02100260034011800300023a247458e671d0257ac1c5853902290086009800d0046000c0008e6703e60bdc34440138026008c00180011d1239547458b671cc1004e000800d01ca004c24495491d01004e21b80230006000404e84a50a7206f47458e891d1a17f49c38094801b000405481230042017c2fe800d1cce083c740400d80060004054800d0266399c0098e708267152c2d184ff026646ea009c021027a209c00080330f22004c011846f25de0204a738e230b725c44a7b400d80be048c000800d1c6d04f6091805f0bfa129c04e814102c214fc09e84370fbd0506010805f094e43dc8f081b10b4602a400081411cce38dc738854b08de55720a0c5a3237638da09ec123015200040068e2e803714040a095d2802700046b3801b024602a4009800300023a0429c8e8b0002272472a401b803611f405b85a30e65006e0008e710152048c01080010006399c745846f0942000c000809d016e17f400d8e550f660b4433d89c907fa196429b85a3202902a605481238046000474440a98002000c74595eb000600040548bf7022a14fc74680212bd6167c2d180030002388cbc88e3704ce23d208ac001013a39c4bc88e8d2d1222fa087c85f111a5be4af993ae8153000474095eb0002388c2ec885f000206544b797e31ad901d629f940b0875008e001800101523a0403a80230002183421e8e551d1a38dc2cf842705a25722054c023000239540548074818719f4b3840a9800203f473040238046017a034c06904f20b5a011c6870d3e1c6415b860d1a961b3cbb8810f022a2dbc14c82c9040a030c0118539094e166c0de812301520252091c001013a317489c93711cea05dc21c94f102f60fca061c539094e00040de80a9012a38ec0c180c3119d02a60548872822b1a1c34f8d4b0d9e5d42087c0010d0e352c34f8e810d9e110439a407788da2122008c437101201da006c10f001a129c008810f8a7e17f4253910b133a00243e985dc81f3555c5bb885e802300449ee40a98f665142053c437030606cc1e5408188de112a03bc2ad2dc901d60008e8a80bf00040018e8a804300046b3401b80022db2009c0011ccd001e0258a2e8003001c02f80010c1a10f400d80132bd6008405384a721063ecc0c681b32655006e01080570002001c02f80a7094e02dc03a860d087a01dc127801b1f3d01de003805f0002028405b846d017501d603a8001000e24ec02f40758042001c02f85a3014e04f405c40138002001c02f8013014202dc05d84831eae0084053801300ea4c1c3d5879f29723db203ac0b70142001c02f8001017611b4009824f1e81008600380131b2a0004003805f014202dc010805588fa02ea010c021016e0284003805f0002) (ReplayFast.packedGroup 6 0x25bc0328f7d0bfa018a030c06100cb02a401e4061837a012c006803d2fa6008c253809d00c2446c29c8d971b1a17f421b880b10da02546cd406180c206542cd8539009601947058e4b1bc50196091803c80c306540de8539009600f401184a7001a0254436922f2cda4a5488d8dde8097003401e97d301c6008c253809d01be57bc16181e50d0e05ec03091310c7e165c2fd804b0a72018c6ca93451bb9018e29c800d007a5f4c011896f0582083c39f8f5c8097003401e80e30586018489897d30d0e017c292846d0c8657bc14296fb0d92000cb8f863f2fb6012c7ba81492832279c4f289e90eb24242030c00d007a57bc1428d4b2c8e4692025c00d007a038cb8f80df1bf500f602580650046018487587af0fb60b4401e800d21a2167c213867d2b924e747e7829d12d655d47ba8dfb032a5472025c5a300ca008c03090eb0f5a20dc3ca87ab10521164025800d016e0304031838701f203c4019846f010252bc46e944b21c611242dc84ed0286096c1628233099650ba07cd7c3009a120c23d801281e3008c168909702063ecc2cf95c880c70304006804b106a168c032802300c243ac3d787db0f5a20dc03182d1000610f42a581752c7617ec90884ed295e54ac23692bd0cee0144ac481770e7a425c7ab85930b3e2e0a060c00d00965f0c032802305a2381c2cf84272b922dfc6d4406180c2012c011806505a20304859859f084e572430686288183012c00180c100190186025803d0006003405b8061214d030605b8060817b01240d281730169012e032803d004602f40258b6720d9012e05e802300ca0b4401e8003001a43541ef859f084e57247e880c11bfa4c1c3d887af0ff21f6ca34830f053a098c80b804b016a05ec0d284c702923dda060c02300ca0b4401e800d2aea521c14e939d215102f6032800d0b465f0c07892bd2e4602f4701846d0046000c0068057260e1eb43d78795106e1f6cae180c11fae060c0d9893321b5030623685a302ea13b428485152a56213c7b240bd800602f4011806516ce0302078c0030d110306839859f0a5d02f62d18689096d019603285a30182003403285a320a2167c41a80bd2c76409440284310e462ef499987350d8e538481c863d1f3d02f605e806516fe06a2074cdc7205e1f447a040bd801a01942d190510b3e000c05b860d275610f400c949107a6567c7cf40a782920422041c16528450196823803d80ca00f4828406b8336409201ec065001a00f407081bd0a72008c253873f012a0b0443987dd07b636f2032c1bd0046129c032403d837a008c253803d00cb445c07e87af10de0254839403da04a06f4011800d013a00f404180a704b601948a88cd10b3655d4a4384890f360104b0480931e62025c8d6829d00d605741b38753017a40c466d8f43262e13741ac84e109ca14741e19265027e2c0205ec59b017900f600691510046027401e8db1290e58247f3967b1fdd029e0068083014e01960748065223e01240268dbf12de3ce2074c0230bfa03e2053c59b0046003404e9575290e1224b04829d014e02f62fe967b0e2240a2053c00d2aea0a74a43819b037a166c29c8023094e40c481d8cd919ae57ac98b92551e86132c2dc8359000a1f843f387eb21ee20fc39d913f098253c42bb85730216158c16982d50c9e19443a084f102961c940fc823a810714e401184a7001a027400880832c124132041c03d1b8d019601e8dc8802317f43938010807b066c4e090508047000c006802300ca020c01e80bd1b96059c82580e12aea12243cd8041094a05ec074903301e23d140ac95a117ce029c7d181331fe20af482983a312ca20fc265857328625b12099c00d0046000c04180bd285a372a078c0bd0046000c04e800d00ca020c6e5803d209603a48199487207a55d414e81672cda59e4433885f10c617ec3f490f70f7a4094a7881a10592491c7f840e98f3605ecaba829d01c257ac98b92551e8a132c2dc933f10ce1fa48a890250c2e3fc205ec00d0006020c07180bd2236062a01ed7c3031a372c07197d32e3e55246cc96e11c1238342368195007a2192041c0650046000c0068057010603a40a4802f00fe1e4c3c887cb21ee123c07880e319be33447d1843d02ae05dc81992ef026640f20bbc48302ed055e041800300ca03a40178057029201fc3c987cb0f2243dc2478023001a03c40718fa30a96168c09e88010b2613fc0d89435207903c607481010106168c03d80030af65524aa8846d28323d640b1907c81d3020c2d18003001a03c407197d3050a5c7c2bd8f831f0a10d47ad96bf1485030657286608107020c0118003001a25bc82580c1050a4062060c96f001a01940178057029201fc3c9906d0fc6021c0ca81012e5e0d64007810b043a132c26a85b908ae0302041c15701060612053cf4f2fa64092032c003001a019405380f101c65f4c07493090181029e0328023000600340c680a7035a40ccaf58f44835b5f4c7ad93fb1b310636be18dcb1bc2038c2bd40a780ca000c00680a701c6048c0c5d3091bc1048e88d800c814f0654032825b0046000c00690331b96412c241931701c255d404b85390a3a048c14e84b920a619dc65f86b680cb096c01180031a9a003405380bd19ba372c07094872f8612243cd8097235a40f40b3904b02f6050c7a2859b2cda217c431886921ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4b2742cd9c2a5c0a165c2db05be227488c80cf003e22b210bc359032600ec14f826302920b1408582170e76002c3cb807e858b05243f387e90e761e64b97800904310b062cd941b036a106a000c0011fd10ade000896c856b000442542b18002207a14dc0010c4d0a5e0008820851b00045594287800231b213cc00118c509ce0008eb884df00046bf426b80023602134c0011d5d099e0008ef484cb0004774425f80023b5a12ec0011da1095e0008d7284ab0004630425380023a9a122c0011d4508f60008e9c8477000474f423980023a52114c0011d2d087e0008ef6843b0004770421180023ab2107c0011d5108360008eb2841300047584205800231aa0fec0011db907ee0008e9a83f3000475d41f5800235e20f6c0011ae9077e0008ebe83bb000475e41d9800235c20ebc0011d2507560008eb48397000474c41c980023a820e1c0011d4906fe0008ed8837b000477f41bb80023b7a0dbc0011db506ce0008eec835b000477541a1800235da0c6c0011d99062e0008ef0830b00047694177800235ea0bac0011df505ce0008f0482cf0004767416580023b8a0b1c0011de505760008ef882af00047864151800235ba0a7c0011e11052e0008d7c82830004773413f80023b2209dc0011d8d04ce0008eca82470004760412180023c3a084c0011d85040e0008c6881fb000463240f98002319a078c00118e103ae0008c6e81a72f1c5d684471769030600e8015024102f60e396d32e85029e01780a6816f0004785409d8002383a047c0011e0d01960008f0280c3000476a400380064104011c0011161000e6f980230006003403084f9008a50b40328c512e710196030800d00ca011493381ff027648dc172942d00ce036cbc984f915425e44075808e80cb011403392370592036c33d957104b6159a030c0010c32191477e8d2f1a56018405c90830e56072c44b846d0f4e52dcc0880411cf1008e6f980030046430a031c16b034d008e306800d00460034a29806500c648dc164809d1cf2419c4db90c6813b390c7fb94ff0f4a1fe4942406380c6420a032c0650cee036c0ee4065800219f4780406380023bf4030cd2f2e6500f606b84b680530a1c014402581ae454a001c003004a36d414f8dce804b00046bc829d2472139c6b140038006003414e80d31cf2003417a89410c1a008e93f9267078e0fc2009c6e50c1100360008efc80072b8c14e95751cf60a9c72f4001804600346f98003001a431400093070f621fe400982d105ea003400180252d2a419a011c03d00460034be190ba80af1cec104403f8cf22072000c003001a431400680011cf2008c0068057007e37c488d903e807f015c00697c3007e370a02bc02300f6015c836803f2049015e0118013001a015c81f828501c65f4c8078f6b055a052415a405780f6018401fd7d301c60a1400985fd001a168c2bd9549096e11b433b803f1a26420c05c9067055a09ba01fc013001a373c6da8df916be3762011c003001a431401f803d0046018c02b85650026003405b85fd00ca10dc4e4913d0a6e02f47e3406580c6008c98387b10ff2004c168803f2bd61864006916080c700f401f97d32bd6008c02b84a50aca004c001800d013a02dc822902b0bfa10dcb0387ab227a202c7cd8537017901860069040807f00f4030803f001a008c02b814900c64f442ce90c680c705ecaf04023807a018488d802280c300348208061002619ecbef82d10f621fe4b4a800d20cd0186006868e80bf1ddc5ed403f801a3db2011c00d1be5004e009800d1be60184b04803c8027000c02f806500620034078801308da1b4c7b6401381e200fc02f96070f5e1f6c0de80630026018401e800d0182008c8288e412049008e032803100c200f407181e50d0e05ec01140f1807e00f400697d3208103062b28f3d1ea6038c1618687265e33947b980c11ebd00fe02f96070f621fe4031806505a200fc0a0907280bf018c03280f100be098c16893070f621fe40a0906d05ea4af433b8805061d017e03180f100c200f4006805f208103c6030803d00ca003423697752082038cb8f90ba8027018401e8065001a01340788013170e5dd40a1814908da52b422986d50b9657ac2708f6b190a041a009c03d00c257bc00685db199a40fc241801281e30194103800d007a0184af7807b2fae015cb0387ad0f2a08640a480f12bd63cf2078c05700ca081c006803d00c257bc03d97d72c0e1eb43ca821902921ec43fc82d10282053a060c73f08de2902054c38d06f6057cb5540819cce11bc738403fafbe0b4401f4065817200f4030800d050a01948a98a57275a05ec8288081127640fa040c9c1204901968a980e1001a37cc02b93ad02f6003449d90bb041a431a031c00d2189018600690c2809711f4374403f8cfa1ebc43787b1113e129c39f859d037a5c640a8403d801a000473c402380ae1b4c0a4846d2e424f42006c00d007a0a1405c800d007a038c984804b001a00f4be980e3004600fcbe1954908da424c70194191ef900fe011806100964332011c061001a00f414297d301c6008c03185a32f865524aa8846d007e37747ab90792802058c7d9403f801a00f4be98023007e44ec032882f1f0222548894065832a1354a0c88651c0d018e2fe919d1eea434484586790e3e2ae2030c04b001a00f4be9802300c2) (ReplayFast.packedGroup 6 0x59665a859700a20df41b982f5084e10cc0618d031a6a14e40b2817109aa325c9f18c33006605d462c899719d905d606b81738dba25e20b8c0510d4e1a6c39a8bb282cb0144353851b266605120a8c59706fa1a9c3ab805106e61a84b9995eb0906176c25a87b901ae10cc0a88d251912350c612857918a505462ed81511a72316c61c8c9b2c3205242658451089e014c2dc973b198d05460288427018631646198d35192e04ce0a4926e822b01445ae822d084e0452091c46d09060a5a084c46f0b55038e23c887d2819009601280df809a5f1c000408988220c7a012c0010112182c06b83f10a9e21ec0448001004a591a055c411019d0226306802b80020fc406b82bd0f1a0a64723816d0165001e402859f163900160018df68003001400081ba800b001c30383f101be15342a7868129d6001499994830c76120ca0690fd015605c2002c04d000e181c1f880df0a9a153c34094eb2c12115c9fe847b28190006003860701be10f437f802b0326001c30383f101be15342a7843d2c120404044800103f2095c15b818504ba06340a4966d09aa0f22000c0070d0258240158001041e07d4091826306b20b143618004800310740158193000e181c06f843d2c1200040ec810903be0b440a4859b2599000600386812c1200ac08080e303421b0c00040e38056582426a82170295037e003860707e200ac080832a8057001c01580df047658ec2ac80df005657ac11d40df800e20d419240898c0e1a04a758089062d001e003814e8057001c01580df035a57ac0e140df8aca0724b1d95eb0ab100ae01580df047a038c49181f481c70af42b2963b2fa61a04a41844304ba07f420e90fb04ba01ec091820f04c6086a06fc007037900ae015819b053658ec114402b8aca001c01580e3057a037c455963b03da074409981bf043a0ac409f81b5053e0baa099c445092e249c89640df83861a04a418973225900ae003860d057a1e3488f8299016601240e18b970351001e00382c32fa6038c06f941726ae0794343802b003205ec306869f052a0a6416c9441087a05b4b14813302a2072c11e823b03f6166c29c82208267183400381e501c6505c00c82c305321a1c34f829505b2510421e87191a9616e40bd9357026606dc0fe899920d904ce003828501c64d5c6a585b90d0e1a7c38c81e5282e0064161860d05320a5416c9441087a04cc0bd80df06b205cc0b2817502ee0524b7f4173800e038c9ab814082cb001c6a585b90d0e1a7c38c81e502f62664006413383be07740918261021104a62cf80b6800f1914094963b000e05cc03081290c1a10f415e95750c8a5dfc13f87470cba10c45858b27141604cc39f816502e904a60b98061057a55d409481ed086209fcbbf8805161508862379546843709a40ba81d1036a2be4bbb8afc8253018415e812903da083a10acb270eba2c92107c1fd053e048a0f6c1ff03d904a615e812903ef02c4bce80b2825305cc03082bd2aea19140f6820303fe04a4b1c890302ca04ce839829f026505963068165095e19a44b9863e82cb109c2cf977f163904a603082bd03da07fc0b281f7053e10c4099859f025107de839816500c20af42cf8431025308840f681ff2aea101c38a92912f920c0c30684450cd204a431f41ed87a2101a0b9c2bd02e5059615e816502e755d40a5416582ca57ac0a0416582ca01840a08483039202e4a5684cb042e06ea000c1df04c6072c0db8001053e0b1400241658c8a001a08ac67d179900fe00f823124ed002e01f814b0c3205941038173022a07dc0f6800a83ef16e4547828c83db098c01882a30cf65124886400b82e60594151800d04c60b9c01881ed05ea00fc103827f022a19ec2fe8619041e52b454784cb0b72443444688911126225c42087950fca44fc3fd91f1000a086c188800b03ee108c20b807f03ce051c2b1855d2b96122c3fe8653100d083e14684350d6907b60b982f5007e0594103827f054619ec00685fd0c3206540f6828d086a453c0d082630d6907b60b2800d032a081c0b98115054600fca568a8f099616e488688910f2a1ef43f2836f03da082601d8263029250ec053417380c2038cbe9817304124c240e54209841205cc0719309036d0826006816502e606541568359263e06ccb96970282e75f4c0b2800d007e05cc0a88e3f03d905ce0b2800d02e6052426a8e3f042a41ca0b9d7d3039105960b281730171069638f818b8b3e109c9674173850a01820b2c00d007e05940f681d9054e066c1894165837600340cd82a706265dfc173411588da045201fc173059a0afc01f97c32aea0a743cd85fd02ca069411d8239045219ec8fc416582ca10dc15f803f2f8655d414e9487041e06140c5906d0412127cb5d420f857e00fca4385390b3606ec2988167041e027cb3d4165859a0afc01f879b290e072c0d28164859b0afc01f97c300ca14e4166818d0b3614c40db42cd857e1354aba829d0f3605ecbe180650a7200fc2cd82cd07f641442df82b914ca077216bd42d05190afe03d8002807f55d430c82bf2fa60a340e481bb017200fc05b42118cf202da0b2c165036e08440c68439093e5af20b9c485295a132c3cd817b2aea0a7403d85fd2f86000c16690730e22166c0b94115890604540a0409980ba026216ac83f11a10b4e34081f310490b46b368108825b)) (q (ReplayFast.packedGroup 6 0x175400680372c32075a01bc4cb006e04b2110c04703b1085e3f681d9042e08f42418253295a114404e805303ae26cc114421b8aea08e210bc7ed0906113ca56820f0b2e02740028459104a003429c8191005e4cec10ac0b70e3e023a107c4b323d212c20fec2a5037507b603297b1039107ae0d9857504c9079617e8b2a83bf058c622814083b3003402ac1e5016e053c02a800503b2027401681df28ca06643d287a3112a44fcb7c942300c2132c2dc833102820f8405c41e5829e01540ec809d189a02da0efc055029e076404e867b0bfa47ec0dd41dd828e568a05dc83908e1015602a800503b202740dd8539005a166c4cb80b680ab023c05d816300ca076402a40bb80ca001402e81d9013a02ec236812326ea07720ecc14f02f300040b2c00b011d052e07b80cb019e575400a806f06961024a21823e81871cfc0ef80c2821f19fcb3440f9881605bc0e940bf85da00f424184e109ca594c07c92bb0b9e02fa07cc2ed00f1001607c80051acd008e0bc801d241d00160118dc7000a37cc2ba8e06800b00147014023800a008c70140a581ba446400f82db019e5a1c1f840238296037444e8023021e38145ba80a501f2359c2cd85392022374a052c0a51bf5043e0528dfb03ca05946f4809b0906000c0878e0682cb000c6ee81e50226124c70340a58296079406e80a51bba576c08940a581ba15ea03ac49f00e900160b2814b2686059415d94a9000a30c4970400582ca45ac6e380a503fa07b4002837b187a30d461497fd084e167439f81de800b02940ec800503da03e46b28d6d0b3a371c21380a51ad61cfc251816524fe0ef430683f103fa28e46ac816d1aba10c40cd8adc83b3059415d94a9029608d46ee927f0c6218341f881ed03d6434410781d90b9a174c9b890fa841f02942cf800483d7059415d94a9029608d46ee80a503d607642cd800483d7059415d94a9029608d46ee927f077a18341f880a50b9a174c9b880051b525964a5c91d72c8507660b282bb0c1a02940ec8004814b059432280a503d60ad20fec16503da4d3c93f41f58c160fc20b2c1650171031e39182a5018d07b60b281dd927602e20ecc3f10c8214dc0ec41659ba6052c95281dd03ca0aac0cb8dc7083a05946fd41dd83ca0aac0cb8dc7083a03e40ee41eb85de02920f2c0f91acd05960528e050aca26f42188e0702ca1cfc5b541dd886205943068ab7087a06aa04ac4a3012905960528e05014a05940ee8e071bf61cfc2ce89bd0862077e5df84af147d07760b2862f01f2077421e8431233d07760b2862f014a03e4257843d000a381c2cf8183886206ac56841659b8e02940ee81650cba060c0ef41dd83ba381a0c1c0050332060a0efc0f902ca10c456b8b7f0355060e07c809d032a060c6ab41dd8cfa38120b2c0a51b8e10c47038e05084e26f40618dfa818f167c0cc8c7b0abd029607c8d67018e1ca42418ddd1b8e052c236858d0d020294896829d0c0e18ec38c817f115e53fc3d1913f1be658146fd40a5807216e49dc886b033220c43d384e70149031e0a581650b1a1a0430384ab0b46031c6ee81dd2a2a19c4c02925e83bb165c3038681123a18ec38c81dd1be505960a5858d2c4a168c0b241dd90a226fa0c1c0f902f6060c3dd8d58836f168c241872903b903e607c8dc701aa03e412b9125036d03e60a580d703be00ac7018dd3029600ac17a841d0e4e48ac0f287370d1203e20f2c67b1c09077e0fa922b000900ae0ef860d080e153c01541df880e0af43c683d083bb120c38341d98e3226fa0dfc2150eee1dac5a941b7836e002c13541bd83d641420dbc00104dd064e23585cb22960e242f991d922120e0c49081d2818f1a042c680c7032611dca8a84c50aa21c3c92f41938b1a1a044128f51225a0944144938881f7181c3408483104a18ec22784e101f5031e3038681032606dc00a807300e2031c3379187091906de34081a101d610aa0d0c48d0b1a006417694bf253d064e0b2858c830b0bb406e974d059505fe92f854b0b16239a0a8c73f02a105de959840d06b905d60e392b3087a0a44067416585da47bc067801f00de53cca5f81d281571d440e680aa82a3292452084a914a9045606b84b4821f14e4b44810e81f310c45e540f1ab4a4504b02403d80a203ac0f985a301e25c8c07c8051096e0454258846d162600f462a837f06e60a0c668837d07024e0467f8d1519664da40bf974501724ee46708c8c822b0bd406e8b5d04a903c607585a300a2330c07c40eb81d60d341a5938901f103ae6608d4f06fe0dcc17a805101d603e466182830d5a0e048ec8b850a0a00f41be86a70eae0d2c07882c91a7604540a888c7111e49fc140829d00a20dfc1be837307020d2c1a48c5527023524675802d0bfa47548ff8b93254d054633e8d52822b0df417a837f06e6014407580f919860a0c8ec86a70eae0d2c08a81510cf6223c93f8d48822b01448ec80eb06922e641a58ba106fa1a9c3ab81510d36223c93f873917e60f5467540f1a3b203e417a80eb06fa1a9c3ab805106fe0dcc91b8283022a054407882ff171e19245c54151967a2cec3248b42822b34ec2cd8d2a81e32fbc5fa8651171903ae1be86a70eae01441b9815104f203ac078873f022a09542ed82f5084e10cc061415182a20df435387571a7605946a9417181360664a0187a707f9) (q (ReplayFast.packedGroup 6 0x1a8c307963c81cf00042d1817681cb120c25a40e18a46051205bc26d067502d60cc8e66815b5e440d7897c813b1c8c38f906e8133580c000408fa1b205448664087800201bc0e080ca80f3153c0fa406d894601b491f40699d1a431cab1909680cb000406e82e1038a033a02bd2a500010156323879c807f000406a8001004a015c01f80d70ea6001496d94d100ca5dfc02a4065800200fc01280d72a924b6c21a875304fe11b40028057141e0194b5f97fb035227b2032d0930fa23df202bc00129a2000406b95db00ca10dc01f90c31eda3f1c84f80b92f865afc0be809f01da44ec0028099104e20b40a4805d00ad00fe00080d7007e02b2032c00101ae15ec84140559e8240bc7cf8055207101865428a830ebe29e202ac46f0f7d00fe0008175035100ee00080d702e900e695a8000806b00040e38034806f0b6c000403581ba4bf2017cfe3031d00660008685203d00361548b7a8017186439b8be9058e10c44028b688003003400580b70032027400097d3011e018438f867f0b3e109c39b8431177a2f2c2d184af00ca568410681d1036a2c1a00cc0b7001657ac0a0800d007200d401b814f005e00642cb85a300ca14e44cb81ba805f00d40478037029e02dc00595eb02820034030802f00ca251c0dd4037816e002caf58141020603f400681010c8a015403d8199006e018433e842728061e943d187f90fb6131c499812f03fa0c341888241059e0e848bf4037801a191402a84890016056401a808f040a039404b96fd00d2472a01ac00b2bd6050401c80b7001a1c7c01a8055029e17f410881990aea47cc03082af037202e201ac00d016e00d42ba8060806b00d4002800d016e1c7c00595eb028200e405081df0e0a01940cc859f2e0900d600680b700160564244857500c21a1407284bd2dfa021a017c6810002168c25891e32c49006600597d3013a0bd404781230e51002e006802f000a00646d7800a805f006400581c903e6050495e846d0fa100660e4801903b21a140308195003200140a4802f03b21a04b298537011e069405b402f839200640ec868500c2006400281950292002c0ec8681092e14dc01792ef0cb6058a017c1b3005e062a00cc1c900a2006401a800b006e1fb492a8205287249a201bc001013a4e9c0a04035800202740e4949f0f4644fc2dc9255028202dc26a86b30375006601a81c90016085400c402f805e099200cc0370b720a3405b801904ca5f0c04e85752b06063200cc59f003213542b188690f4e5f0ca4f809c806f04a400c8a81028100d601b803504a6002cbe182f70436027201ac0370fda495436a84cb00a2002c00c85a32f860bdc270809d0d1200d4a4f81f10f4644fc3d087bd0f3a43d4a11818904e500de00582450242167c14387ed24aa1b5426580512f860bdc270809d0d1210fca66853f03a900660bd819f0f360272005c0190282003400581ed0139002e005800d003201940e481630a72000401b848901c21e6cb0a817b05ae0fea01bc00508de5092017c71f0365002e23e800d001600640178583006e0272017c02f013a003400c803783da0502017c00d00320004a438005028201840e4808f016e13540f0400b801a019400c800b0392050402a93bb005e02740cf805501ca14e4127846d006e011413a9107012e050c01f829d0b36407201bc5390b360a344b8402f80aa039429c80010f360a140bd828d091258541fd400b80ca006401780370396070c12284a3001617f40b8809c806f00dc0d6818d04ca002c0f5809c806f015424485392f620274070879b2c2a05ec1fd816500aa055c2df942d027d00be000809d00ca006401781ed039500be0a080012f62027200cc065001a00dc00c80550716087c017809d0002002c133402f83f601543f684cb2c31006601b8019000a120c37c87ed099600bc0fd9619016900be3f684cb290e01e404e401981d600bc23b803b0032014c9fe84cb00f305e40de4019807601e417a8685037a132c9fe8019010f0b74bd5922c80f311dc03d80a1041e11a407395fd21fa198c03c403b88ee027400094ad0b06132c01d8121048a097c0ca8149250e131c0ea87d70fb22fe40438795041204ea01dc09d000211dca568cb70daa43c42c1807b23ea09fc98c85ed08d2119428680612efe166c5a08a710e3e0524129402f806e07ec241819502920574017809d000252b42c18267099645bc0b3402f82ba166c0ca802f0a72586499d84cb0e3e113c4128266806f00342418037042e132c01d81bd013a00042c1825f20a208e405a81952846001443181490f7a042c8fa82b703f106f60de86f92c3208e20dec005025b00b4096403b8906132c01d817982f2586412941798a7216642ba94cd048a27649bd82a103ad00ee17a84cb013a0004afd85b9016a001401d824504a643b48fa81d6816b0274afd85b909ca0004878804d0a72120c14980e12aea43cc33b96150862147428d809717ce089c1258375063e0dac0de81208077000401d81210292275c839403b8b720134000808f264e0a7405a817b039d00de10b84cb006e027400680552aea0ae400680550f3605ecafd85b9000205e40e1813f02ae00ec99f886710c61fa43de86f1043900de2658037001a10e429c859b044253340e14221ac9e217c2cd853901365aa4a668244806f120c11084530996) (ReplayFast.packedGroup 6 0x4144bbf803d089e57ac02b84af01524e2c1f8827f099657ec01b80dd019203641b6811b0a66162405240dd9556078c54940d980262a9c8288aa505f22a8c31b83dd20e503562418099089e1b4467440998906113c27284cb2bf657ac92a8005014612c495e851b137a43c40529791035e0262052ce8d21a204b486340a380261a2203ac97b00ea1dbc3b1877d17a501d603a876b0eee301a03acbcf0eba2f4202bc013090612d434480010026120c22787a90a3a114c00a80cb257657ecaf59255000a09fcbc88083197a069a023c0131cb500de2418acb15a6113c26592bb2bf657ac92a8013000a02e413f8aa92efe01f4beb8213020a5fc47a040198002011c03380db0fda12cc28e80908027000403a80a10026036400280dd01fa006401b80e50f52120caf595f7137a602c0c381a713ee27f402b865113de0c7404181390a3a5edc4ab4057800203640028075002602840c3802d0136028c3ce90c5014a42c4afa90ce806f000400980dd01fa006402b80750142004c96580d50f3a1e843d18795105644fc0858103022600dc07690a6822743342cd90c28217422c84990972fc6420a081c0750206433401b90a68207000403a8437107e20cc06c8005005a026c00980ed00ba00dc237849d293a443c98681db21863f5c86d93b908c213bc26996a30e361cfc7f240eda15e427cbf190b281ab000403a80a100264b2c06c94030769006600080dd0af60004076807501ba5c7c2d194d1097211b400c9079022642ba00cc00101ba168c25c80d52e3e03640028075005a004c081975f01461e7484a846d00ea028404d801321263ecc18c8018820701d401b80d5021503b600080d500ea0374b8f94d101da040c01b810ba1b21594000849f01b2001403a846f006e017401680132c1a028cb13840f27721e743d087a30d8220cc3ca913f2b0a59343e690c311ba436c2d284bb2d621c6c888410381aa000403a80dd2e3e424c06c80050cee00b484a90970bfa451c82c40eda0f242bc03a80a1002603b47de81030f46427c89f8d828207545c03a40eb8be24d0206ac185000102663768fab30022bb203ac00101aa000403a92a51d1101d600080dd00ea03ac04c92c51d0103f60008b91026103ae000807505b600042b280dd0026036474880cf00de59740e9833f067a0acc8b140758002037444e80991cf20264746868500263a2c71b8e710bfa027c21c807481830004039954108f202b41f140b58002149457f40ad86f24fa2040c0010a3250a2011c0010a96071c206802322d901964c2877900ca1ddc3b78bc880cb1de45e5877d18010156345898e806f000406c97f7000900d60008379070a07049f240138026120c23680990102015400cce790226420a009c00100aa020404c80dd00ca021c01a80570e6e02d486390670e4200643aa803d05be004cb558c03071e056c05688a5201600dc74880cf018205a44bb40ad8002037404382df007a0194b55838f097200d4299853509861414039948b2b0e0c8418e8925023e0eea009d51100260e3c0a983b9015902d6000806501ba0154040803500ae1cdc0758755218e419c85d90c50e4202d205bd067032e39e204cc0d50001020600080d50002037444e8080810727cc4ee89ec810300040418099075a0204293851b00aa015c06e8be90e6e300c07b810b024d02d639f8a5a8133000404080b7095219dc032803501d6020c2cb805501ba0264af5979101fa02d42dc810b08a502d605280b902061c7c05a40a5800217ec05240b58002037405a84cb08a2042e00a911882073a3486e97b51f0103f61bd80810b2e015401e80530d7a4aec228854f0b72132c1f885fb17d202d62b191f70c4502660008081016e00d403280eb0eaa020c2cb805501ba021c02b80ed01fa026439b836a8133000433b837b01b20014199832d013202e4b5f82712ed200c405a839e81fb000402a80ed0e3e02dc041837b01ba021c02b806501fa0ccc19680990f0d03f6000805501da020405b803500ca03ac3aa80dd01fa46541b540fd80aa03b438f803500ca0204075875501fa2f145ff876517f903f602b8736816f000406e8065010200d4075875501060154043805701ca02dc076871f2e021cdc4c8861f0cf2425474590cf1a8e41c2076c00101b2001485990972fee3a3205bc00101ba039421a837b007a02da047c17b29c65e42041c00101ba021c03282df007a0e3c02a808301ca023a041c00105b6000406e8055006a020404382df007a01941c780eb0952023caf58e91002a114422984cb0b7235446aa97910105026600080dd05be0c84b6192571d21020600080dd113a000406e80550f52006401a80d9000a03b4040809b01325c2423790b10926429a076c00101ba019402a87a9006a00643aa805701da3a347408e8b0e3e167439f873717f503b600080d90136044c04cc3b5211641e44ea9094811f000406c800508d6340468b97f718ad015600080d50002037402b806501b2001402a86770d0a436c07387550132602c85790c3219a166429c90d909461cfc744808f28ce1e74527883f0ae1015600080dd113a015c03280ed0b4603ac00085a30b2e037407280d9000a26f486d8e89212642bc86690c321b2026c46585390946519c02a808e81db407c00040eb8002037416f86852b1e0b8c06786730bea)))) (q (q (ReplayFast.packedGroup 6 0x14bbf812f001207440e985ad252e17cc8a593f506ee5e8c19481c12b7e028c0a28e27008e27d2009c009001e004c10f95eb090600f400c8005001a5dfc01b85b90172388c7468e71029207240e9805309fa3a040188717021e38dc5ef8e88802757ac0078019000a0034bbf8009006e16e422c80591d1202e47118e8d0546004a02cc2d3006d014e0078009001a23a405c400f801a120c007404d83f6058c505400f809a035c06f8450801b57ac01b85d50012003420e823b1d1239e4bc881af0e4e08b2006c0370baa003406b906702c241ba006ce61001357ac0509791006e00242ea85cf00a6006401e848308a2003c00692bd0b4602a407580a2801f00dc00485d502ee3db461f8f7c801b014c2418451099600f401b85d50b9e175c00c80050b72052400790c302ae34bc85d82a9001a03bc8f590c51f8e18449b883f0801f006400280a1025a062c866916f014900260048019000a00b401b977f1982003c076817700b21e843de805b09964f240ed8187025a2f7c3c1818a80b70064002802d00125dfc007803700b21e740bb80ed1982076c02d8451002e02040c593c527c102060768cc10032001404d80370582061c03c892101c617ecafa8140801f006400280092efe039408987a10f7a1e943f4800f02ed016e00c800508da11dca2d8140801f002400c80052efe00dc2dc80b90292039415785eb03b100260048019000a00b40078059a8ca055a007c00f0012055a007c0192bd60024002844503ae167c0cc87a30fb61e843ca802d033e063c0bb8149220a04cc042807f07ea109402e80590175002602d84770392012c01b80090baa0064002802d0b7202e415089d121de003c01e95eb03a613f47ba8bdf2a7e3c7a02dd5eb006e00242ea8019000a02842dc97910172274452c8c911eda32343d187db1f0218340db893312423dd40da8f1e80130064002802d014e57ac8618f7d28ca05243d080090f2a42bc02e807e8013074c05395eb12260064002802d014200dc2dc973b01023ccc8099017198a519429c859b0f421e8c99d81330f2a1ef43ed81dd00fe4414004805b07f1020601b848303a200f402582390032014c2eb80ef27fa020428684b12042070406081af14bd0306b1781e3072e0302053d5eb003200148ea87a10f7a1e54154814b006e16e401684831f0206440a489d100fe002405384cb08a2014c05c414ba3aa45140874013829200c4087400b8026002a000c14b000102ae05580008307004c0c1423f970a0002003c013000d045608a8000847b004c902417f82fe000211dd59d0001064e0c980008473271c00040bd817a0002074c01301d108d62c080008303060400042318026247a116c0130f0108a60098ac2844f004c57b4221a30a000210fcb0d000108760098ae484371b7c00042179722000210ac9a90001084e17880008423004c319420f802624f2106c013128108264ab8000840b004c48741fda47200020fdc013100904c6098800083f30d7400041f5a5a200020f9c5e1000107c694f800083db004c26f41eb80260d7a0f1c0132edd07869f2800083bf0d5400041db80265f5a0ecc0132049075e009905083ab48ac00041d3a9a200020e8d7890001073ebc98000839b5d0c00041cba41200020e4d5150001071e8f78000838b4acc00041c3a0ca00020e0d109000106f690780008377004c96341b9a91600020d9d4c1000106b64618000834b497c00041a1a46600020cfc01319a5063e0098cce81a30344000407180e20002037c06f00010636009904c8317004c82341898026413a0c3c0131f3d0616009904482fb004c728417980263cf20bbc0131e8105d60098c7282e3004c715416785ca00020b2c2ed0001058e009843082bb004c216415b802640ba0abc013208105461748000829f004c79d4141802640e209fc01304f904ee00982828273004c13d40db81b60002033c067000104be009827e819f033c00040cb81960002066c0cd000104a60e380008247073400040c5818a0002064c0c9000104860098e52823f004c72c411b8026385a06bc0d7000101ce0398000806300c43fa87f70fc65052089c01328fe47b4792410b80262014083c9e1146a01f450540df8026000425980370daa12d4a3a83f101be457498c8105019e0bb494541058afe05acbe84019890a0062081c27700010186030810315221ddc53f41038eba1dac53e40fb802610c432e919e81db004c66a40e580265dfc82640dd96a62d243288b18805f004c01740d9800201c448440d580263952035c01300d6394205fc01322990226000897f0112033a04cc0012cbe034202bd28f000100de00080130906113c01b80572bf602fa02bc001006e120c2278453002a1a0439492bd0102068407d40378002120c2298015089e57ac01e925500ae026406a84af01524e2c1f880372d6626f201bc0130862000401e8483089e026492a95eb00ae035425780a927160fc427284cb08a6005488195fb000a00dc0d3843d02d64dc406885b722f6531c05281a700ea18dc89a4037807a120c227809924aa57ac02b80d5095e02a49c583f109c21394229801522064aecafd80d92f2200dc575850b0a420db4a6391bd06f20ddc1ba85f70b6e4d049b881070c62110c0e983cf15310366af595fb2f22004c000809901aa120c95d9255000a) (q (ReplayFast.packedGroup 6 0x39c02c821100da0622024c01305421504213940313e21e8c0d387db01ce59f4499900e8077004c004805325e6386c213840700c627c2010ce7900260a740a78e8b00260a740a780390cfa00ec2cf8021014a0244bbf8a0c8043004c14e814f007200ec33e80472a920244bbf80211d0100ee05d96150176057c009829d029e00e438c8067019606c40218427257e00ec0ca8e210d4a0b5404a403b80ce032c0d8806d1d0100e638c80530066047c0be80670086167c0658059023606c403694a5024200e40b8401d80060612009c1590076011c0b180130c6e016a009c163008e007400984a9027d00ee0b181d50e6e02140518012803b02f401d9157020e047408b9549011200740ac8115116a058c024823b28620daa083c0bd09665524044803b003a056408a88b502c601241b585270a36049a05ec159017a02d40ae81070a4e04fc45a84b8820f00ec0218033017a02d406c8427020d0576aa48088817b059c044803b0086056405e815c82cf05640b38163116a25e20b3c16306d5010e05d804282bf03f407a83b1012d033e0af8166816b0ecc07e405b82e612da01dc15902c600ec20288b50b46033c0b9403b80b602d401d8088816b016c0b19791035e02242d187b680b7058c02d9791035e02d202dc1630026016c0ac86350e01059e3ff8a15060e28f20afc7ff0eea1d6c51f415d81f600ca0adc6930d3a1cc2067d5c712d2033a09fc13f147e28f43ae8a36827f04fc52d8777149104fe3af876b148d02d64fe89f10ebe27ea021c0b500860012078c73d0f9e1d6c3b48b6881b3036401e86e5076e03c4077813e82b3011c514815b14361da43af876b0eca288c5138a1f144a46e429384a902b1056e0238a2901fa03d41d883b302b228943b08763144612a450f4047808e02220acc9df1412287403e8096808f0214023874d096e1704332858b019d053e02b801f038d051e03980eb231a4f6a0a0c14100aa1ddc3b58c04828301545e6875d179504ee3ae8ba482730594309812b01a104ce0d2812f92fe460c0d0412b87e20f1c11e412983f60c42089d6ef015a001404b80450255043e0048e6682175dfc00641058492035207ec1df02b903de7c08e8d28b642ca07ac1df00d503ce12d81432d3d026e101809a81e3036406a40ef80ce02ac06d80bb008a024c06540ed962a03b40f28ba681db0bfc1808b1a81d709341db80d481d329f403e8b2481cb0fc4203865f0145038e25684ab085d03860b19791035e03840fd8ad5159a2b3c733845b1cde135470e40e182c65e440d781fb1595037e0948b5a81b7019c05580cc8053019c02180290199024e04984db000901ee03d815e81ab01ec09d40c180f604e2048c07b025d001604880048127024c0024097812e001205dc489000902d60ac800480830104002404380860012055c0db00090116022800480cf019c0024013802612da054d2cb0305002e5eb800a814f066407840a5942200ca00ec0f70039021604289bc813f39a40294035870200d2011c023235d026e03882588123019c048409380ce024a041c1672dcd012e0258d228103035c058406b875e057202ec03301ae004406a94670f4644fc0e9818b03ae236c0ec405983d6089c0c881788067004411080330022026caa84033802208fc0dc847d006606b403d8407046a55440979497016a0414041808100d500ce00881b9035a00cc11f866701fa547c0b7927e8067004411080110262085c00881b902ce08fc2f981ff22a201cc4d19193043a300a008c05d0066016405381d92b42014c8a88141030e06240ab80b9013e14fc24f80110056063200ec01d01ea082204dc5a303ae058c0518737137a004a042c13d0155017602c81d4808f15f42c2849b019d00ce01980d4807f011c21e4033807e05dc0a0803f0066055c0a08199010a075a02cc03f00fe029405381410067055c02e805308de026c019843728ce06643ce87a10f46103cb1393b9106620fc3ca913f099a134cb6a88dd0742051c02c849d0b3657d4b02845d1886169c30d86fb2e9e090c7f2820b101e20443a187852d4603ca02cc05328ce1e843ca88dd2daa11bc0cc93b92c4e132c0c5814304b616e4a3387a3227e1e8441587a510360664029846f00b20634a85835103b2081439383ed07de0ef40f381cd11f6061a053c03f00f6014c222814f02f211bc07440a5828201fc04081d700fe055c042c05308de589ca0187a10f2a23749dc8ce3028e07640cc94670f4644fc38d879d1066017423788db10fe310c22f85a50dc502060cb81d880ff035c06a405b83aa028a02cc053017244ec0c6403f82ae05049778052807700ec01f40538012056a023c129038a0a440674037836207c2018c0310eee1df45794031806227ec5798ae90ef612bc57740318eea1dc457689f9095e2b9a00cc1af0356013c472401381c212d2006c1bf12cd002601b8019000a002406b8a870376120c3d494ad0a3a058c0854009801a002406a400f81ae0752006c037007a120c0098031001a012c0e881d301c6182c0c9400d801e00247388019000a0024006800f2bd6388c0a48e8d1a165dfc02e807f0f2e1f6c73c9791098d00c600c80050012003400795eb002600c471181492efe00dc2dc80b91ce23a2c744805d05460864a0487928063003401b85e3002657ac241800f0032) (ReplayFast.packedGroup 6 0x132400680eb2b561b94257801f007a273c24c820126e100c60d780190446268a00fc0010156003400f831f005f0e0c1ba80c0803f000406b800d007256ac0f68ce9005e004a00dc5a3002b00540fc800101ae0d0c06f4015802a003400080ab002f0c7c1c1837501a90056006800100ea016437283b70dea1a6436580ab095a03ac082809101aa074401a8071048e14144d1808b0a59003600680ab000100360b1800d0002005400b801b16a21df43bd8b41095e2d3200dc0010ee21dd43bb8b3f1695005e006800116462c943b6876f164212bc58e401582c6003401d806500721b9c00084ad008e074c09e8011002a0fc42e08403003623f41ba81bd09f6005c00f853500f600c431680a280631b6c1b2977e803f1b5436c93db2efd005e0289395014500560068163007200ec0328001008e04f47fc81d3002212b406b854b0b16161c06885330a56005400f806f00e2012400b837500f60464965800d0002261c0188adb0ede2b62024c1d30022002402886e70e9a1a041c781532efe0eac39782368077168c0b1800d008e00e60008075095e0512015c1d30021009e02e815680430664086401d8b0a25fa006c021000200740e9800d017e0ecc01397152b7e5ffc20080d103420152006c01d03a600f400486e5000200ac01c861302ca07c40378071007612b434083f1001a1254438874d143207d421a86f3110100ee01c802b03e2007c02b806f02ca184c00080ab003a074c06b803d0dca19bc109918d03ea0eb40a381ec807300ac00e802100720164206803b0a26110400b91e71fda494c0de403b804212c401cc02b003a00042568441001a005c7f6840d037a007c1a280a2801b008400080ab001a00e40248594805700740e98021000202ac01e86e5024600ac02684ad002e003401c807d00c20ee44d3803a809b005c02c402b803a000406480c50c2600ac04c84968057000406280d70d0204e200ec01d005604bc0b2861300025c5401080ab034a00342568039092e01f403083b903e6016c09b80f9010500ae000801d2e2a0084055875500b20034256803900fa018428b81c9002200acbbf403b819204dc04d838e80570084000801d2e2a1d5402c80ab001a12b401c807d00c20ee401d802b0d9a262c051402b800202ac010801d2e2a0164256800d007201f4af68060803b0e0c1ba8151003a011c02d8001015612b402681d10022054401080a3005645ac085405b808e00f40818497237a1a6434a86970aa208542fa4047825e26f200ec02100be069402d847d0a5200ac023801c80bf460c20981a111a9016e1ba91bd0d2e0e0c01081a50be607440158059808e0502015c15106ea0e0c01095bf00aa0342010c001095e168c0998163004100760008141095602ac00e802b0ebe2f8c0ce8a8c8043000425784ab0156168c293850f137a008202ac00101560044004900b114a17dcc1286c927b65dfc02a8059095a017c02d8b33168a037459684472129017e59d8b4316622ce45948b17088e023202dd00b0d9260943ae8155166a5fac5a34059969e2d343ae8b3c80ab0004055801101ae002433e80b9212a3a2c9b490b0809b0dd41c189950be5012603e851700c1011e33b876700a900fe004859f210500ee36491bc807300e45d5813b175900e601c8bd90ed62f9201cc75f00bd00860e48011003a0084015875f06722f8a015ca8b17c201f45a640218eea0c1c3b48b52803b000425784ab0156007401089b10eb603a2010cbab0eb62eb200ed21b14f601f45904017863e04f43a8401381e21f3c5b5877516f100060098001002e0a7400e8081016600ac00a8041019600cc0b1802102d2215c0fd8a3d013a0f647fb402180260a740fb801d8026000400b829d0012007401c860d080e011c3208927007600cc048977f0042260201dc01d007500e60098017005d00760098017005e005c01c801d019500e6033803301225dfc026401d8002004c14e860d0c8200fc0238407010e002407c92e70d92058c00e4021808e000405a813f0a46552200bc01700260a740008021008e0dac07e80f5074d008600b8013053a03644528232802f004c14e8001007a053c023801700720054022822b019a032c01980cf06d604fc37286c90b46028c01080e50b9a4dc4056403980260a7401c801703fe011ca4c801c8073005c02380012b560daa00bc1df002e01ac0ef8013053a450c9214017808e004c14e81fd009e03f41d883b3045e005c000808f035e5fba010d1bd003b0dac000c013053a00740a7802103fa00e42138013053a00740fe804902c61cdc93f8407000205b44f8404980260a7400e81fd01f50086009802100660a7400e81fd009203ec39b800182f649fc2038079078e4cccbc88aa10001012600980210066109c14e801d03fa058c39b80fb13e249fc0b684068043004c14e801d0e32002403380cb036200840298049033224cc3eb922f026a5b6c02c8ca3039633f202cc03d01dd0126001814f210d008600e8021000600f405d80ef02b643f469b402180ce032c0d8801d0e32167c0cc80211a52066401e913f0ac61354021817501dd00860cc80ff2805007600e802b0e6d007600e803300425fe4009401d803a00ee03381cf019602ec06d9549022612d200ec013053a053c01080430176057c03380cb036200ec024801d0e32))) (q (ReplayFast.packedGroup 6 0x4400a8007005e00ac022803c802b003c0b2801d000e005c00580010006008c15080210286025c12d8015004600c400f40038002000c862402180460a8400d801f0332466402440078016000402080070366020400281110051007ea7f800c803b000405d401b8362004200ac2c9001d0046004800b0195003e00080da80170004055400980ce000600080090142003c005801c8013003c004801100020054017810f261e00d200ac0090022007400080d702c1003e004800f001a006c00f801d0212005200dc0090022000400791d50f4a206c154801d17d201340d1804f06a200240088001001e0aa400f80210019003e11d8016801300240e9818b0012014c00e800f29721e8c89f80012aae0762007c00900fe00ca004c00903a600043eb879f23aa48bc30c800f003a0004bb0805a801f11f406b81d5003500260048001054e0132004c00f001211f40008619002e006e05181148013003c004801d000247540cc87a503a622543fc81290076015c03e82c9038206c4028859b0096433ca77855727cd003e004801d0002003c8ea81990f4a074c3fc803b059207040d880510b36016a007c1d30002003c039801d1cc23a0401b966680130074000867b001205ec0cd8199032a006c0078e6080373a2c7bf80d722ad002633b801d000211f408a81d30cf6006c004872720e1006e0e9805b003a01cc2cd803700a1002686780a71d1500060068025002e008c0128027003611642379369007e002405c80010b72016200dc01b003900c68a280388037007c0e9805b29721e8c3ed87a50ff20664bd8812d0b36132c02881b1036a0704164801b0062008c00a804300aa5dfc05c820f00710156098850300e624044d180552b0d009601280268003000407b403d807a024a004c001001201a202dc00121a1016601e818080af07ec10d4055807a53f2028c1fb03dd013e0fd83ee809b0004839404b8012422a024c1fb03d1011e0008f94808700047ed400d8012003201fc0011aa900ee0fd830c807307ec1844035800239d2018c001009500be0008e48805b000479b402b80023172013c00121b5008e00081d6804353fc3d0882b0f2a00b423788dd16fa4c340799398803f0004859401d8002431a00dc00108fa42ca00cc0ab0085005e0008e8c802b00047c04013800200f464e80ee801b000484b40078156010405781a90156019c06580db008202c4057828b02d60fc2000c1fb000e02840068737000202ac0b1844323220054009805d00321e9440d801720da068c152956f077a008406381b10a6e0fc4b2d83cc802f004c00c87a3227e001c00687192db5004e00a90bb002e003400380010156028438c9067016e0a9420a87a50f46206c42187db07d61a9449b83bd0026431200bc001004e02aa00ac001015600ac00a8565000202ac00381c30036005c10685b50f4a1fe4a9680b88037001c2b281c3002a003439b84430e6a1b1c0b180a10cee19f486284970ad606ac56c877f0ec215f456e4015801a1cdc00080ab000e1c642cf80148033001c00094670155005e006893b0e6d001e00b800101ae2e240034017801a1cdc340849702fe04ca003c00101ae07ec0068007235e008c2d180a8800f003422187350d8e00040fd816301c6001c00d8ba4800f005c00081630156035c00c801d095e08c40488006803b00040b1800d08861cd436380e30156035c017801d266646940fd801e805f01740be401f97822ebc223810e803b003422187350d8e4ccc8d2800101ae07ec0b180090cfa39ac06987611761006e00085a3095e12ac00b800d08861cd436380ab03f6058c90d8ba90ec22eb400c805d2902571c01780ec8033000406b8e78802f000406b8e790002035c00687370886464499980191276005a00cc17b25965e440279278802f000405580d70b3e00342219333232207ec38c801720da14e496781430292006434640178002035c055805d002e19f474580010156003439b80d70b3e081c22187350d8e4ccc8c891a503f6058c38c8497225a14dc14e855f259e219c0a1881b00320fbc0a68ad8802f0004055800d0e6e017410384430e6a1b1c35893332322469406b81fb02c6186400b8681125a2f045d78b95179208a490d83990202111c1b087c30b89005e00080d70b3e003422187350d8e4ccc8c891a503f6058c0048719137a038c00b8e6b1d0a544c29c801902864b3a00bc00102c6003439b84430e6a1b1c07180d70d264ccc8d281fb007a002400b8e652a2606040d74017800202ac2cf805d03f6058c0614015a392274a006c1630019004e0d881a0801b005400080d703564b2c00981fb000200345688adb0ede1dcc56c8ad72b561bd425686cb2a2600fa009c5a3000212ac00a80d7259606ac004800d002e004c04f8047007256ac28d81fb2a25004e00084af003e011c00084af002a035c0d5800d0072004c28d8527044a04940fd80150002035c96581ab04522b6c3ad8adc802f000425789ad003d005600d8015001a000400480ab01ae12ac257801f002e0314064801d007200d4287851b01d6149c0e4803100224f54bc880e1009200ec0954049801a00e4ad58ce8807700e4366800d04b62b8c009828f079e052c837401780360004055803d001a005c01c86e5076e041406a838303c100d600a801b000202ac01c851b0a1e) (q (ReplayFast.packedGroup 1 0x5ec41b8805b0396011a002c00f00360004005800702ca000c0068045033252e43d087a310561f6c0248143002601dc0024007800202ec005800f0002) (ReplayFast.packedGroup 0 0x20064007801b0012002c003801502ca000c0068005005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35986 : (runProg 6 (evenMask 217) (s35986,get4 s35986 0) p35986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h102 h103 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7526,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),(R Z4773 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5869,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),(R Z6877 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z163 u8 8),Z3783,(R Z7754 u110 110),(R Z163 u8 8)⟩,⟨(R Z1039 u116 116),Z5020,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z1853 108),Z6199,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u104 Z2888 104),(R (R Z7027 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨Z1210,Z5240,Z1210,Z1210⟩,⟨(R u108 Z2203 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3117 57),(R (R Z7162 u110 110) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4544,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1385 91),Z5533,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,Z6746,Z2414,Z2414⟩,⟨Z3288,(R (R (R Z7289 u52 52) u116 116) u128 128),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R (R (R Z7563 u52 52) u116 116) u128 128),(R u65 Z27 65)⟩,⟨Z909,(R Z4807 u8 8),Z909,Z909⟩,⟨(R u16 Z1622 16),(R Z6008 u110 110),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2771,Z6912,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3825,(R Z7784 u110 110),Z247⟩,⟨Z1107,Z5072,Z1107,Z1107⟩,⟨(R u37 Z1971 37),(R Z6249 u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z506,Z4272,Z506,Z506⟩,⟨Z1236,Z5369,Z1236,Z1236⟩,⟨(R u108 Z2265 108),(R Z6598 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3173,Z7185,Z3173,Z3173⟩⟩,⟨⟨Z690,Z4600,Z690,Z690⟩,⟨(R u27 Z1402 27),Z5689,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6769,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R (R (R Z7674 u52 52) u110 110) u116 116),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R Z4867 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6034,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2804 u102 102),Z6949,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z324 u8 8),Z3873,(R (R Z7836 u110 110) u128 128),(R Z324 u8 8)⟩,⟨Z1134,Z5116,Z1134,Z1134⟩,⟨Z2086,(R (R Z6388 u52 52) u116 116),Z2086,Z2086⟩,⟨(R u57 Z2954 57),(R Z7089 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4360,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5401,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2290 37),Z6680,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3225,(R (R Z7234 u52 52) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z761,Z4676,Z761,Z761⟩,⟨(R Z1473 u21 21),Z5739,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2562 u52 52),Z6820,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3425,Z7368,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R (R (R Z7701 u52 52) u94 94) u116 116),(R u1 Z100 1)⟩,⟨Z1000,Z4908,Z1000,Z1000⟩,⟨Z1788,Z6130,Z1788,Z1788⟩,⟨Z2837,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u104 Z392 104),(R Z4008 u8 8),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1182,Z5165,Z1182,Z1182⟩,⟨(R u108 Z2145 108),(R Z6498 u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7126 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨Z1331,Z5443,Z1331,Z1331⟩,⟨(R Z2354 u38 38),Z6722,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3269,Z7260,Z3269,Z3269⟩⟩,⟨⟨(R u16 Z784 16),(R Z4740 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1514,Z5784,Z1514,Z1514⟩,⟨Z2592,Z6846,Z2592,Z2592⟩,⟨Z3488,(R Z7397 u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7534,(R u1 Z9 1)⟩,⟨Z885,(R Z4784 u8 8),Z885,Z885⟩,⟨(R u91 Z1590 91),Z5954,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2732 101),Z6881,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z173,Z3791,(R (R Z7758 u110 110) u128 128),Z173⟩,⟨(R u85 Z1070 85),Z5051,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6214,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7031 u52 52) u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,⟨(R Z1222 u8 8),Z5276,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2251 108),(R Z6579 u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3137 121),(R (R Z7168 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z678,Z4560,Z678,Z678⟩,⟨(R u91 Z1390 91),Z5550,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,Z6752,Z2421,Z2421⟩,⟨Z3322,(R Z7309 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,Z7643,(R (R u65 Z34 65) u69 69)⟩,⟨Z924,(R Z4812 u8 8),Z924,Z924⟩,⟨Z1628,Z6012,Z1628,Z1628⟩,⟨(R Z2778 u38 38),Z6918,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3839,Z7788,(R Z272 u38 38)⟩,⟨Z1111,Z5077,Z1111,Z1111⟩,⟨(R u104 Z2054 104),Z6259,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2942 121),Z7056,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z510,Z4292,Z510,Z510⟩,⟨Z1240,Z5375,Z1240,Z1240⟩,⟨(R u108 Z2269 108),(R (R (R Z6657 u52 52) u110 110) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,Z7205,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z4616,(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨(R u91 Z1422 91),Z5714,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2497 57),(R (R Z6775 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3382,(R (R Z7347 u94 94) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7679,(R u65 Z66 65)⟩,⟨(R u91 Z967 91),(R Z4888 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),Z6062,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2811,(R Z6958 u128 128),Z2811,Z2811⟩⟩,⟨⟨Z334,Z3880,(R Z7840 u110 110),Z334⟩,⟨Z1148,Z5136,Z1148,Z1148⟩,⟨Z2112,Z6453,Z2112,Z2112⟩,⟨(R u121 Z2974 121),Z7093,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4388,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5410,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z6690 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3237,(R Z7239 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z766,Z4692,Z766,Z766⟩,⟨Z1501,Z5747,Z1501,Z1501⟩,⟨(R Z2567 u52 52),Z6826,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3441,(R Z7385 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R (R Z7720 u94 94) u110 110),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),Z4918,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1814 u103 103),(R (R Z6155 u52 52) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2847,Z6998,Z2847,Z2847⟩⟩,⟨⟨Z406,(R Z4024 u8 8),Z406,Z406⟩,⟨(R u85 Z1188 85),Z5176,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2159 108),(R (R (R Z6517 u52 52) u94 94) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7134,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z647,Z4476,Z647,Z647⟩,⟨(R Z1355 u94 94),Z5462,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2389,Z6728,Z2389,Z2389⟩,⟨Z3273,(R Z7264 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4750 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1521,Z5813,Z1521,Z1521⟩,⟨(R Z2616 u52 52),(R (R Z6852 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3495,(R Z7506 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R (R (R Z7553 u52 52) u110 110) u116 116),(R u1 Z16 1)⟩,⟨Z896,(R Z4795 u8 8),Z896,Z896⟩,⟨(R u91 Z1597 91),Z5989,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2740 101),(R Z6900 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z189,Z3813,(R Z7762 u128 128),Z189⟩,⟨(R u85 Z1083 85),Z5056,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1885 37),(R (R Z6220 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R Z7036 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨(R Z1227 u8 8),Z5324,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2256 108),Z6584,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3144 121),Z7174,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4576,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R Z2430 u103 103),(R Z6758 u110 110),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3351,Z7315,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7649,(R u1 Z38 1)⟩,⟨Z930,(R Z4838 u8 8),Z930,Z930⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6016 u52 52) u116 116),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2788,Z6923,Z2788,Z2788⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3858,(R (R Z7792 u52 52) u116 116),(R (R Z296 u69 69) u102 102)⟩,⟨Z1115,Z5086,Z1115,Z1115⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6275,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2946,Z7063,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,Z5383,Z1244,Z1244⟩,⟨(R u108 Z2273 108),(R Z6662 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7211 u52 52) u116 116),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z724,Z4636,Z724,Z724⟩,⟨(R u91 Z1426 91),Z5722,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),Z6794,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3388,Z7357,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R (R Z7684 u52 52) u116 116) u128 128),(R u65 Z70 65)⟩,⟨(R u91 Z977 91),(R Z4898 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1760 u102 102),(R Z6080 u110 110),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2824,(R Z6976 u110 110),Z2824,Z2824⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3887,(R (R (R Z7845 u52 52) u116 116) u128 128),(R (R Z352 u69 69) u103 103)⟩,⟨Z1158,Z5141,Z1158,Z1158⟩,⟨Z2126,(R (R Z6478 u52 52) u116 116),Z2126,Z2126⟩,⟨(R u121 Z2978 121),(R Z7112 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z593,Z4412,Z593,Z593⟩,⟨Z1307,Z5415,Z1307,Z1307⟩,⟨(R Z2325 u110 110),(R (R Z6696 u52 52) u116 116),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3259 u128 128),Z7248,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4712,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1505,Z5751,Z1505,Z1505⟩,⟨Z2584,(R Z6834 u94 94),Z2584,Z2584⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R (R Z7728 u52 52) u94 94) u116 116),(R u65 Z126 65)⟩,⟨Z1021,Z4945,Z1021,Z1021⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z6166 u128 128),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R Z2856 u103 103),(R (R Z7005 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4040 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1194,Z5189,Z1194,Z1194⟩,⟨Z2188,Z6535,Z2188,Z2188⟩,⟨(R (R Z3076 u44 44) u52 52),Z7140,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4508,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1377 27),Z5496,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,Z6734,Z2403,Z2403⟩,⟨Z3277,(R Z7281 u110 110),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4757 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5847,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2641 u116 116),(R Z6869 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3512,Z7510,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7559,(R u65 Z22 65)⟩,⟨Z905,(R Z4800 u8 8),Z905,Z905⟩,⟨Z1617,Z5995,Z1617,Z1617⟩,⟨Z2753,(R Z6906 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z193,Z3818,Z7766,Z193⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5065,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z6228,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2933 121),Z7043,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z498,Z4240,Z498,Z498⟩,⟨Z1231,Z5338,Z1231,Z1231⟩,⟨(R u108 Z2260 108),Z6589,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z686 16),Z4587,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1398 27),Z5634,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z6762,Z2438,Z2438⟩,⟨Z3357,Z7334,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R (R Z7656 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z934,(R Z4855 u8 8),Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6026 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,Z6929,Z2797,Z2797⟩⟩,⟨⟨Z317,Z3862,(R Z7796 u128 128),Z317⟩,⟨(R u85 Z1127 85),Z5104,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R Z2063 u102 102) 104),Z6384,(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,⟨(R u57 Z2950 57),(R Z7067 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4332,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1248,Z5397,Z1248,Z1248⟩,⟨(R u37 Z2278 37),(R (R Z6670 u110 110) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7228,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u16 Z731 16),Z4660,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1430 91),Z5734,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R (R Z6802 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3412,(R Z7364 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R (R (R Z7693 u52 52) u94 94) u116 116),(R u1 Z90 1)⟩,⟨Z985,(R Z4902 u8 8),Z985,Z985⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨Z2831,Z6980,Z2831,Z2831⟩⟩,⟨⟨Z385,(R Z3984 u8 8),(R (R Z7849 u52 52) u116 116),Z385⟩,⟨(R u85 Z1176 85),Z5145,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2137,Z6483,Z2137,Z2137⟩,⟨(R u121 Z2982 121),Z7116,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4436,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1324,Z5431,Z1324,Z1324⟩,⟨Z2348,Z6715,Z2348,Z2348⟩,⟨Z3265,Z7254,Z3265,Z3265⟩⟩,⟨⟨(R u16 Z778 16),Z4728,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1509,Z5772,Z1509,Z1509⟩,⟨(R Z2588 u116 116),(R Z6842 u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3471,(R (R Z7393 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z139,Z3774,(R (R Z7737 u52 52) u116 116),Z139⟩,⟨Z1032,Z5005,Z1032,Z1032⟩,⟨(R u108 Z1846 108),Z6193,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2861,(R (R (R Z7023 u52 52) u110 110) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,Z5193,Z1203,Z1203⟩,⟨(R Z2195 u44 44),Z6549,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3106 57),(R Z7144 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4528,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z5508,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,(R Z6742 u110 110),Z2407,Z2407⟩,⟨Z3281,Z7285,Z3281,Z3281⟩⟩,⟨⟨(R u1 Z840 1),(R Z4765 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,(R (R Z6873 u110 110) u128 128),Z2646,Z2646⟩,⟨Z3550,(R (R (R Z7518 u52 52) u94 94) u116 116),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R (R Z7527 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4777 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1584 91),Z5870,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2712 37),(R (R Z6878 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z164 u8 8),Z3784,(R (R (R Z7755 u52 52) u110 110) u116 116),(R Z164 u8 8)⟩,⟨(R Z1040 u116 116),Z5040,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6200,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2889,Z7028,Z2889,Z2889⟩⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,⟨Z1212,Z5261,Z1212,Z1212⟩,⟨(R u108 Z2205 108),Z6562,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3124 57),(R (R Z7163 u52 52) u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4548,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1387 91),Z5535,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2415,(R Z6747 u128 128),Z2415,Z2415⟩,⟨Z3290,Z7290,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7633 u94 94),(R u65 Z31 65)⟩,⟨Z911,(R Z4809 u8 8),Z911,Z911⟩,⟨(R u16 Z1623 16),Z6009,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2774 u38 38),(R (R Z6913 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R Z7785 u110 110),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,Z5073,Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z6256,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z7050,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z507,Z4276,Z507,Z507⟩,⟨Z1237,Z5370,Z1237,Z1237⟩,⟨(R u108 Z2266 108),(R Z6600 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3174,Z7186,Z3174,Z3174⟩⟩,⟨⟨Z691,Z4604,Z691,Z691⟩,⟨(R u27 Z1403 27),Z5696,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6770,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3376,Z7341,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z7675 u110 110),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R Z4883 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6046,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2805 u102 102),(R Z6953 u110 110),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z326,Z3874,(R (R (R Z7837 u52 52) u110 110) u116 116),Z326⟩,⟨Z1137,Z5125,Z1137,Z1137⟩,⟨(R u121 Z2093 121),Z6390,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),Z7090,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5402,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6686 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3231,Z7235,Z3231,Z3231⟩⟩,⟨⟨Z763,Z4680,Z763,Z763⟩,⟨(R u85 Z1487 85),Z5740,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2563 u52 52),(R Z6823 u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3432,(R Z7369 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R Z7703 u94 94),(R u1 Z101 1)⟩,⟨Z1001,Z4909,Z1001,Z1001⟩,⟨Z1791,Z6150,Z1791,Z1791⟩,⟨Z2839,(R Z6995 u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u104 Z395 104),(R Z4012 u8 8),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1184,Z5171,Z1184,Z1184⟩,⟨(R u108 Z2147 108),(R (R Z6509 u94 94) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7128,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,Z4464,Z640,Z640⟩,⟨Z1347,Z5457,Z1347,Z1347⟩,⟨(R Z2355 u38 38),(R Z6725 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3270,(R (R Z7261 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z787 16),(R Z4741 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1515,Z5785,Z1515,Z1515⟩,⟨(R Z2593 u116 116),(R Z6847 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3489,(R Z7501 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R (R Z7535 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z887,(R Z4788 u8 8),Z887,Z887⟩,⟨(R u91 Z1591 91),Z5968,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2734 101),(R Z6882 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z184,Z3792,(R (R Z7759 u52 52) u116 116),Z184⟩,⟨(R u85 Z1072 85),Z5052,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1879 37),(R (R Z6217 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2915 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z482,Z4120,Z482,Z482⟩,⟨(R Z1224 u8 8),Z5316,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2252 108),(R Z6580 u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z7169 u52 52) u116 116) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z679,Z4564,Z679,Z679⟩,⟨(R u91 Z1391 91),Z5567,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2424,(R Z6753 u94 94),Z2424,Z2424⟩,⟨Z3337,Z7310,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7646 u110 110),Z35⟩,⟨Z925,(R Z4826 u8 8),Z925,Z925⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6013 u52 52) u116 116),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2779 u38 38),Z6920,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z287,Z3840,Z7789,Z287⟩,⟨Z1112,Z5081,Z1112,Z1112⟩,⟨(R u104 Z2055 104),Z6260,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2943 121),(R Z7057 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z511,Z4296,Z511,Z511⟩,⟨Z1241,Z5378,Z1241,Z1241⟩,⟨(R u108 Z2270 108),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3181,Z7206,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z4620,(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R u91 Z1423 91),Z5715,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2511,Z6776,Z2511,Z2511⟩,⟨Z3384,(R (R (R Z7349 u52 52) u94 94) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7680,(R u65 Z67 65)⟩,⟨(R u91 Z970 91),(R Z4891 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u38 38),Z6066,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2813,(R Z6971 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3881,(R (R Z7841 u110 110) u128 128),(R (R Z348 u69 69) u103 103)⟩,⟨Z1154,Z5138,Z1154,Z1154⟩,⟨Z2117,Z6455,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R Z7094 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4396,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5412,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z6691 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,(R (R Z7242 u94 94) u110 110),Z3251,Z3251⟩⟩,⟨⟨Z768,Z4696,Z768,Z768⟩,⟨Z1502,Z5748,Z1502,Z1502⟩,⟨Z2573,Z6827,Z2573,Z2573⟩,⟨Z3443,(R Z7386 u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3750,(R (R Z7721 u94 94) u110 110),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),Z4919,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1817 u103 103),(R (R Z6156 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2850,Z6999,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),(R Z4028 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1189 85),Z5177,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2168 u110 110),(R (R (R Z6518 u52 52) u94 94) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7135,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z648,Z4480,Z648,Z648⟩,⟨(R Z1356 u94 94),Z5463,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2392,Z6729,Z2392,Z2392⟩,⟨Z3274,(R Z7278 u110 110),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4751 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1524,Z5816,Z1524,Z1524⟩,⟨(R Z2618 u52 52),Z6853,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3496,Z7507,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7554 u110 110),(R u1 Z18 1)⟩,⟨Z898,(R Z4796 u8 8),Z898,Z898⟩,⟨(R u91 Z1598 91),Z5990,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6901,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z190,Z3814,(R (R Z7763 u52 52) u116 116),Z190⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5057,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6222,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),Z7039,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨Z1228,Z5326,Z1228,Z1228⟩,⟨(R u108 Z2257 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3149 121),Z7176,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4580,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1395 27),Z5594,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2432 u103 103),Z6759,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3352,(R (R Z7316 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7650,(R u1 Z39 1)⟩,⟨Z931,(R Z4847 u8 8),Z931,Z931⟩,⟨(R (R Z1657 u80 80) u128 128),Z6022,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2790,(R Z6926 u110 110),Z2790,Z2790⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3859,(R (R (R Z7793 u52 52) u116 116) u128 128),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1122 85),Z5089,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),(R (R Z6278 u52 52) u116 116),(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨(R u57 Z2947 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4316,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1245,Z5388,Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R Z6664 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7212,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u16 Z726 16),Z4644,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1427 91),Z5723,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),Z6796,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3390,(R (R Z7358 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7685,(R u65 Z71 65)⟩,⟨(R u91 Z979 91),(R Z4899 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1761 u102 102),Z6082,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2827,Z6977,Z2827,Z2827⟩⟩,⟨⟨Z380,Z3891,Z7846,Z380⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z2134,(R (R Z6479 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u121 Z2979 121),Z7113,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4416,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1318,Z5417,Z1318,Z1318⟩,⟨Z2330,(R (R (R Z6698 u52 52) u116 116) u128 128),Z2330,Z2330⟩,⟨(R Z3260 u128 128),(R Z7251 u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4716,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1506,Z5752,Z1506,Z1506⟩,⟨Z2585,(R (R (R Z6835 u52 52) u94 94) u116 116),Z2585,Z2585⟩,⟨Z3449,Z7390,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R (R (R (R Z7729 u52 52) u94 94) u116 116) u128 128),(R u65 Z127 65)⟩,⟨Z1026,Z4948,Z1026,Z1026⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6188,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R Z2857 u103 103),Z7006,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z429,(R Z4044 u8 8),Z429,Z429⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨(R Z2191 u44 44),(R Z6545 u110 110),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u108 Z3094 108),(R (R Z7141 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4516,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1378 91),Z5498,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z6736,Z2404,Z2404⟩,⟨Z3278,(R (R Z7282 u110 110) u128 128),Z3278,Z3278⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4758 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1558 27),Z5848,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2642 u116 116),(R (R (R Z6870 u52 52) u110 110) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3545,(R Z7512 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R Z7560 u128 128),(R u65 Z23 65)⟩,⟨Z906,(R Z4802 u8 8),Z906,Z906⟩,⟨(R u16 Z1618 16),(R Z6005 u110 110),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2758,Z6907,Z2758,Z2758⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3820,(R Z7768 u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5066,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6230 u128 128),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2934 121),Z7044,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z501,Z4248,Z501,Z501⟩,⟨Z1232,Z5363,Z1232,Z1232⟩,⟨(R u108 Z2261 108),Z6591,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3161,(R Z7182 u110 110),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z687 16),Z4588,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1399 27),Z5636,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u16 Z2439 16),(R Z6763 u128 128),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3359,(R Z7337 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,Z7657,(R u1 Z43 1)⟩,⟨Z935,(R Z4856 u8 8),Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6027 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2800 u102 102),(R Z6931 u128 128),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R (R (R Z7833 u52 52) u110 110) u116 116),(R Z321 u8 8)⟩,⟨(R u85 Z1128 85),Z5108,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u57 Z2067 57),(R (R Z6385 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),Z7083,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4348,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1250,Z5398,Z1250,Z1250⟩,⟨(R u37 Z2281 37),(R (R Z6674 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7229,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z732 16),Z4664,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1446,Z5735,Z1446,Z1446⟩,⟨Z2547,(R Z6805 u128 128),Z2547,Z2547⟩,⟨Z3413,Z7365,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7694 u94 94),(R u1 Z91 1)⟩,⟨Z989,(R Z4903 u8 8),Z989,Z989⟩,⟨Z1773,(R Z6098 u128 128),Z1773,Z1773⟩,⟨Z2833,(R Z6981 u128 128),Z2833,Z2833⟩⟩,⟨⟨(R u104 Z386 104),(R Z3988 u8 8),(R (R (R Z7850 u52 52) u116 116) u128 128),(R u104 Z386 104)⟩,⟨(R u85 Z1177 85),Z5146,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2138 u44 44),Z6484,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2998,(R Z7118 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z607 108),Z4444,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨(R Z2350 u38 38),Z6719,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3266,Z7255,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z780 16),Z4732,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1511,Z5773,Z1511,Z1511⟩,⟨(R Z2589 u116 116),Z6843,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3472,(R (R (R Z7394 u52 52) u116 116) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3775,Z7738,Z141⟩,⟨Z1036,Z5008,Z1036,Z1036⟩,⟨Z1848,Z6195,Z1848,Z1848⟩,⟨Z2863,(R Z7024 u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1205,Z5202,Z1205,Z1205⟩,⟨(R u108 Z2197 108),Z6551,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3110 57),(R Z7158 u110 110),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u91 Z1382 91),Z5510,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,Z6743,Z2409,Z2409⟩,⟨Z3282,(R Z7286 u128 128),Z3282,Z3282⟩⟩,⟨⟨(R Z852 u21 21),(R Z4766 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1570 27),Z5852,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R (R Z6874 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3551,(R Z7519 u94 94),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7529,(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4778 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1585 91),Z5871,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),(R (R Z6879 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z166 u8 8),Z3786,(R Z7756 u110 110),(R Z166 u8 8)⟩,⟨(R Z1041 u116 116),Z5041,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u104 Z1857 104),(R Z6210 u110 110),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2895 104),Z7029,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,⟨Z1214,Z5264,Z1214,Z1214⟩,⟨Z2222,(R Z6577 u110 110),Z2222,Z2222⟩,⟨(R u121 Z3132 121),(R Z7166 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z676,Z4552,Z676,Z676⟩,⟨(R u91 Z1388 91),Z5540,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,Z6748,Z2418,Z2418⟩,⟨Z3317,(R Z7292 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R (R Z7639 u52 52) u94 94) u116 116),(R u65 Z32 65)⟩,⟨Z920,(R Z4810 u8 8),Z920,Z920⟩,⟨(R u16 Z1625 16),Z6010,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2776 u38 38),Z6914,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3833,(R (R Z7786 u110 110) u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,Z5074,Z1109,Z1109⟩,⟨(R u37 Z1973 37),Z6257,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7051,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z508,Z4280,Z508,Z508⟩,⟨Z1238,Z5371,Z1238,Z1238⟩,⟨(R u108 Z2267 108),(R Z6654 u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3177,Z7203,Z3177,Z3177⟩⟩,⟨⟨Z702,Z4608,Z702,Z702⟩,⟨(R u27 Z1404 27),Z5710,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),(R Z6773 u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3378,(R Z7343 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R Z7676 u110 110),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R Z4886 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,(R Z6058 u94 94),Z1712,Z1712⟩,⟨Z2806,(R (R Z6955 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z331,Z3875,(R (R (R Z7838 u52 52) u110 110) u116 116),Z331⟩,⟨Z1140,Z5127,Z1140,Z1140⟩,⟨(R u121 Z2102 121),Z6391,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2956 57),(R (R Z7091 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4368,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5406,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2299,(R Z6688 u128 128),Z2299,Z2299⟩,⟨Z3233,Z7236,Z3233,Z3233⟩⟩,⟨⟨Z764,Z4684,Z764,Z764⟩,⟨(R u85 Z1493 85),Z5741,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2564 u52 52),Z6824,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3433,(R Z7383 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R (R Z7718 u94 94) u110 110),(R u1 Z103 1)⟩,⟨Z1003,Z4910,Z1003,Z1003⟩,⟨(R Z1812 u103 103),(R (R Z6153 u52 52) u116 116),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2841,Z6996,Z2841,Z2841⟩⟩,⟨⟨(R u104 Z398 104),(R Z4016 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u85 Z1186 85),Z5174,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2157 108),(R (R Z6510 u94 94) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7132,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z642,Z4468,Z642,Z642⟩,⟨Z1353,Z5458,Z1353,Z1353⟩,⟨Z2382,Z6726,Z2382,Z2382⟩,⟨Z3271,Z7262,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z789 16),(R Z4748 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1517,Z5788,Z1517,Z1517⟩,⟨Z2594,(R Z6850 u110 110),Z2594,Z2594⟩,⟨Z3491,Z7502,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3577,Z7537,(R u1 Z11 1)⟩,⟨Z892,(R Z4792 u8 8),Z892,Z892⟩,⟨(R u91 Z1592 91),Z5981,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6883 u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z186,Z3810,Z7760,Z186⟩,⟨(R u85 Z1073 85),Z5053,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1880 37),(R (R Z6218 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z7033 u52 52) u116 116) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,⟨(R Z1225 u8 8),Z5320,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2253 108),Z6581,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3142 121),Z7170,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z680,Z4568,Z680,Z680⟩,⟨(R u91 Z1392 91),Z5568,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,Z6754,Z2427,Z2427⟩,⟨Z3339,Z7311,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7647,(R u1 Z36 1)⟩,⟨Z927,(R Z4827 u8 8),Z927,Z927⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6014 u52 52) u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2780,(R Z6921 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z7790 u128 128),(R Z294 u69 69)⟩,⟨Z1113,Z5082,Z1113,Z1113⟩,⟨(R u104 Z2056 104),(R Z6269 u110 110),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 Z2944 121),Z7058,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4300,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1242,Z5380,Z1242,Z1242⟩,⟨(R u108 Z2271 108),(R (R (R Z6659 u52 52) u110 110) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3182,(R Z7209 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4624,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u91 Z1424 91),Z5716,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),Z6777,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,Z7353,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R (R Z7682 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),(R Z4892 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),Z6068,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2819,Z6972,Z2819,Z2819⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3882,(R (R Z7843 u52 52) u116 116),(R (R Z349 u69 69) u103 103)⟩,⟨Z1156,Z5139,Z1156,Z1156⟩,⟨Z2122,(R Z6472 u110 110),Z2122,Z2122⟩,⟨(R u121 Z2976 121),Z7108,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4400,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5413,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6693 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3257,(R (R (R Z7244 u52 52) u94 94) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z770,Z4700,Z770,Z770⟩,⟨Z1503,Z5749,Z1503,Z1503⟩,⟨Z2574,(R Z6830 u94 94),Z2574,Z2574⟩,⟨Z3445,(R (R Z7387 u110 110) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R (R (R Z7723 u52 52) u94 94) u116 116),(R u65 Z118 65)⟩,⟨Z1016,Z4920,Z1016,Z1016⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R Z2853 u103 103),(R Z7000 u128 128),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4032 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1190 85),Z5187,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2170,(R Z6526 u94 94),Z2170,Z2170⟩,⟨Z3052,(R Z7136 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z654,Z4492,Z654,Z654⟩,⟨Z1357,Z5472,Z1357,Z1357⟩,⟨Z2398,(R Z6730 u128 128),Z2398,Z2398⟩,⟨Z3275,(R (R (R Z7279 u52 52) u110 110) u116 116),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z800 16),(R Z4752 u8 8),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1525,Z5822,Z1525,Z1525⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,⟨Z3508,(R (R Z7508 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R (R Z7557 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z901,(R Z4797 u8 8),Z901,Z901⟩,⟨Z1606,Z5991,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6903,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z191,Z3816,(R (R Z7764 u52 52) u116 116),Z191⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5058,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z6224,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),Z7041,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z496,Z4228,Z496,Z496⟩,⟨Z1229,Z5330,Z1229,Z1229⟩,⟨(R u108 Z2258 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3150 121),(R Z7177 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4584,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1396 27),Z5604,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2433 u103 103),(R (R Z6760 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,(R Z7319 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7654 u110 110),(R u1 Z40 1)⟩,⟨Z932,(R Z4849 u8 8),Z932,Z932⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6024,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2792,Z6927,Z2792,Z2792⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3860,Z7794,(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1124 85),Z5090,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),(R Z6358 u94 94),(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨(R u57 Z2948 57),Z7065,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z534,Z4320,Z534,Z534⟩,⟨Z1246,Z5389,Z1246,Z1246⟩,⟨(R u108 Z2275 108),(R Z6666 u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7213,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z728 16),Z4652,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1428 91),Z5724,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R Z6800 u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3403,Z7360,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7688 u94 94),Z88⟩,⟨(R u91 Z980 91),(R Z4900 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R Z6086 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2829,(R (R Z6978 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z382,(R Z3976 u8 8),(R Z7847 u128 128),Z382⟩,⟨Z1168,Z5143,Z1168,Z1168⟩,⟨Z2135,(R (R Z6480 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u121 Z2980 121),(R (R Z7114 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4428,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1319,Z5424,Z1319,Z1319⟩,⟨Z2335,(R (R (R Z6700 u52 52) u116 116) u128 128),Z2335,Z2335⟩,⟨(R Z3262 u128 128),Z7252,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4720,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1507,Z5760,Z1507,Z1507⟩,⟨Z2586,(R Z6837 u94 94),Z2586,Z2586⟩,⟨Z3469,(R Z7391 u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z7735 u110 110),(R u65 Z129 65)⟩,⟨Z1027,Z4955,Z1027,Z1027⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6189 u94 94),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R Z2858 u103 103),(R Z7008 u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5191,Z1201,Z1201⟩,⟨(R Z2193 u44 44),(R Z6546 u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7142,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4520,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1379 91),Z5504,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2405,(R Z6737 u94 94),Z2405,Z2405⟩,⟨Z3279,(R (R Z7283 u52 52) u116 116),Z3279,Z3279⟩⟩,⟨⟨Z830,(R Z4761 u8 8),Z830,Z830⟩,⟨(R u27 Z1559 27),Z5849,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2644 u116 116),(R Z6871 u110 110),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3546,(R Z7513 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R (R Z7561 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z907,(R Z4803 u8 8),Z907,Z907⟩,⟨(R u16 Z1620 16),(R Z6006 u110 110),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2764,Z6908,Z2764,Z2764⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R Z7782 u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z5067,Z1095,Z1095⟩,⟨(R u37 Z1969 37),(R Z6232 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),(R Z7047 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z504,Z4256,Z504,Z504⟩,⟨Z1234,Z5366,Z1234,Z1234⟩,⟨(R u108 Z2262 108),Z6594,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3167,Z7183,Z3167,Z3167⟩⟩,⟨⟨Z688,Z4592,Z688,Z688⟩,⟨(R u27 Z1400 27),Z5641,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2445 16),Z6767,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3372,Z7338,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7658,(R u1 Z44 1)⟩,⟨Z936,(R Z4857 u8 8),Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6028 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2802 u102 102),Z6947,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z7834 u110 110),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),Z5111,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2070 57),(R (R Z6386 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2952 57),(R Z7084 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4352,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1251,Z5399,Z1251,Z1251⟩,⟨(R u37 Z2284 37),(R (R Z6676 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3211,(R Z7232 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z733 16),Z4668,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨Z2558,(R Z6818 u94 94),Z2558,Z2558⟩,⟨Z3415,(R (R Z7366 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R Z7695 u94 94),(R u1 Z92 1)⟩,⟨Z992,Z4904,Z992,Z992⟩,⟨Z1786,(R Z6100 u128 128),Z1786,Z1786⟩,⟨Z2834,(R Z6982 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u104 Z389 104),(R Z3992 u8 8),(R (R (R Z7851 u52 52) u116 116) u128 128),(R u104 Z389 104)⟩,⟨(R u85 Z1178 85),Z5147,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2140 u44 44),Z6487,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7122 u94 94) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1329,Z5440,Z1329,Z1329⟩,⟨(R Z2351 u38 38),(R Z6720 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3267,(R Z7256 u128 128),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z781 16),(R Z4733 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1512,Z5778,Z1512,Z1512⟩,⟨(R Z2590 u116 116),(R (R Z6844 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3475,Z7395,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z161,Z3776,Z7739,Z161⟩,⟨(R Z1037 u116 116),Z5010,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6197,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2868,(R Z7025 u110 110),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5211,Z1206,Z1206⟩,⟨(R u108 Z2198 108),Z6552,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3111 57),(R (R (R Z7159 u52 52) u110 110) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4536,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1383 91),Z5521,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R (R Z6744 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3283,(R (R Z7287 u52 52) u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),(R Z4767 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5860,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),Z6875,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,Z7522,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7533 u110 110),(R u1 Z8 1)⟩,⟨Z883,(R Z4780 u8 8),Z883,Z883⟩,⟨(R u91 Z1586 91),Z5872,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2729 101),(R (R (R Z6880 u52 52) u116 116) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3789,(R Z7757 u110 110),(R Z167 u8 8)⟩,⟨(R u85 Z1069 85),Z5044,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z1859 108),(R Z6212 u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u104 Z2901 104),(R Z7030 u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨Z1219,Z5266,Z1219,Z1219⟩,⟨(R u108 Z2250 108),(R Z6578 u110 110),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3136 121),(R (R Z7167 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z677,Z4556,Z677,Z677⟩,⟨(R u91 Z1389 91),Z5547,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,Z6750,Z2420,Z2420⟩,⟨Z3321,Z7308,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7640 u94 94),(R u65 Z33 65)⟩,⟨Z922,(R Z4811 u8 8),Z922,Z922⟩,⟨(R u16 Z1626 16),Z6011,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2777 u38 38),(R Z6916 u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3835,(R (R Z7787 u52 52) u116 116),(R (R Z271 u8 8) u38 38)⟩,⟨Z1110,Z5075,Z1110,Z1110⟩,⟨(R u37 Z1974 37),Z6258,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R Z7052 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z509,Z4288,Z509,Z509⟩,⟨Z1239,Z5372,Z1239,Z1239⟩,⟨(R u108 Z2268 108),(R Z6656 u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3178,(R Z7204 u94 94),Z3178,Z3178⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4612,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1421 91),Z5713,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2493 57),Z6774,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3380,(R Z7344 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R (R Z7678 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u91 Z964 91),(R Z4887 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,(R Z6060 u94 94),Z1726,Z1726⟩,⟨Z2807,Z6956,Z2807,Z2807⟩⟩,⟨⟨Z332,Z3879,(R (R (R (R Z7839 u52 52) u110 110) u116 116) u128 128),Z332⟩,⟨(R Z1147 u94 94),Z5129,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u121 Z2106 121),(R Z6398 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),Z7092,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4380,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5407,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z6689 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3234,(R Z7238 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z765,Z4688,Z765,Z765⟩,⟨(R Z1496 u94 94),Z5742,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2565 u52 52),(R (R Z6825 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3437,(R (R (R Z7384 u52 52) u110 110) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R (R (R (R Z7719 u52 52) u94 94) u110 110) u116 116),(R u65 Z115 65)⟩,⟨(R Z1011 u52 52),Z4914,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u103 103),(R (R Z6154 u52 52) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2845,(R (R Z6997 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z400 u80 80),(R Z4020 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u85 Z1187 85),Z5175,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2158 108),(R (R Z6512 u94 94) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7133 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z645,Z4472,Z645,Z645⟩,⟨(R Z1354 u94 94),Z5460,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2388,(R (R Z6727 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3272,Z7263,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z796 16),(R Z4749 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1518,Z5812,Z1518,Z1518⟩,⟨Z2606,Z6851,Z2606,Z2606⟩,⟨Z3493,Z7503,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R Z7552 u110 110),(R u1 Z15 1)⟩,⟨Z894,(R Z4793 u8 8),Z894,Z894⟩,⟨(R u91 Z1596 91),Z5983,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2738 101),(R (R Z6897 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z188,Z3811,Z7761,Z188⟩,⟨(R u85 Z1077 85),Z5054,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1881 37),(R (R Z6219 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2924 57),(R Z7035 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,⟨(R Z1226 u8 8),Z5321,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2255 108),Z6583,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3143 121),(R Z7171 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z681,Z4572,Z681,Z681⟩,⟨(R u91 Z1393 91),Z5571,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2429 u103 103),Z6755,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3341,(R Z7314 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z7648 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z929,(R Z4836 u8 8),Z929,Z929⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6015 u52 52) u116 116),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2783,Z6922,Z2783,Z2783⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3854,(R (R Z7791 u52 52) u116 116),(R (R Z295 u69 69) u102 102)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨(R u104 Z2057 104),(R Z6271 u110 110),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2945 121),(R Z7062 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4304,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1243,Z5381,Z1243,Z1243⟩,⟨(R u108 Z2272 108),(R (R (R Z6660 u52 52) u110 110) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3184,Z7210,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z4628,(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R u91 Z1425 91),Z5721,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),(R Z6778 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3386,(R Z7356 u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7683 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),(R Z4897 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1759 u102 102),(R Z6078 u110 110),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2821,Z6973,Z2821,Z2821⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3883,(R (R Z7844 u52 52) u116 116),(R (R Z350 u69 69) u103 103)⟩,⟨Z1157,Z5140,Z1157,Z1157⟩,⟨Z2124,(R (R Z6477 u52 52) u116 116),Z2124,Z2124⟩,⟨(R u121 Z2977 121),Z7109,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4408,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5414,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z6694 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3258 u128 128),(R Z7246 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4704,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2577,(R (R Z6833 u94 94) u110 110),Z2577,Z2577⟩,⟨Z3446,(R (R Z7388 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,(R (R (R Z7727 u52 52) u94 94) u116 116),(R u65 Z125 65)⟩,⟨Z1018,Z4930,Z1018,Z1018⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R Z2855 u103 103),(R Z7003 u110 110),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4036 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z5188,Z1193,Z1193⟩,⟨Z2181,Z6533,Z2181,Z2181⟩,⟨(R Z3074 u52 52),(R Z7139 u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z660,Z4500,Z660,Z660⟩,⟨(R Z1358 u94 94),Z5494,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3276,(R Z7280 u110 110),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4754 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1526,Z5843,Z1526,Z1526⟩,⟨Z2639,(R Z6855 u128 128),Z2639,Z2639⟩,⟨Z3509,Z7509,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,Z7558,(R u65 Z21 65)⟩,⟨Z904,(R Z4798 u8 8),Z904,Z904⟩,⟨(R u16 Z1614 16),Z5993,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6905,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z192,Z3817,(R (R (R Z7765 u52 52) u116 116) u128 128),Z192⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5062,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6226,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),(R Z7042 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨Z1230,Z5333,Z1230,Z1230⟩,⟨(R u108 Z2259 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3155,Z7178,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z685 16),Z4585,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1397 27),Z5616,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨Z3355,Z7333,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7655,(R u1 Z41 1)⟩,⟨Z933,(R Z4852 u8 8),Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6025 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2794,(R (R Z6928 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z300,Z3861,(R Z7795 u128 128),Z300⟩,⟨(R u85 Z1125 85),Z5091,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z6362,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨(R u57 Z2949 57),Z7066,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4328,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1247,Z5393,Z1247,Z1247⟩,⟨Z2276,(R Z6668 u110 110),Z2276,Z2276⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7214 u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4656,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1429 91),Z5725,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,Z6801,Z2537,Z2537⟩,⟨Z3408,(R Z7361 u128 128),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R (R Z7691 u94 94) u110 110),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z4901 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1763 u102 102),(R (R Z6088 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2830,Z6979,Z2830,Z2830⟩⟩,⟨⟨(R u104 Z383 104),(R Z3980 u8 8),(R Z7848 u128 128),(R u104 Z383 104)⟩,⟨(R u85 Z1175 85),Z5144,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2136,Z6481,Z2136,Z2136⟩,⟨(R u121 Z2981 121),Z7115,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4432,Z605,Z605⟩,⟨Z1323,Z5425,Z1323,Z1323⟩,⟨Z2341,Z6714,Z2341,Z2341⟩,⟨Z3263,(R (R Z7253 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R Z775 u80 80),Z4724,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1508,Z5767,Z1508,Z1508⟩,⟨Z2587,Z6839,Z2587,Z2587⟩,⟨Z3470,(R (R Z7392 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7736,(R u65 Z130 65)⟩,⟨Z1029,Z4963,Z1029,Z1029⟩,⟨(R u104 Z1845 104),(R Z6192 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2859,(R Z7022 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,Z5192,Z1202,Z1202⟩,⟨(R Z2194 u44 44),(R Z6547 u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3105,Z7143,Z3105,Z3105⟩⟩,⟨⟨(R Z669 u69 69),Z4524,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1380 91),Z5505,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z6738,Z2406,Z2406⟩,⟨Z3280,Z7284,Z3280,Z3280⟩⟩,⟨⟨(R u1 Z833 1),(R Z4763 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1560 27),Z5850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2645 u116 116),(R Z6872 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3547,(R (R Z7516 u94 94) u110 110),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7562 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z908,(R Z4806 u8 8),Z908,Z908⟩,⟨Z1621,(R Z6007 u110 110),Z1621,Z1621⟩,⟨Z2766,(R Z6911 u110 110),Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3824,(R (R (R Z7783 u52 52) u110 110) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,Z5069,Z1106,Z1106⟩,⟨(R u37 Z1970 37),Z6248,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7048,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z505,Z4264,Z505,Z505⟩,⟨Z1235,Z5367,Z1235,Z1235⟩,⟨(R u108 Z2263 108),Z6596,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,(R (R Z7184 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨(R u27 Z1401 27),Z5671,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2451 16),(R Z6768 u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3373,(R (R Z7339 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7673 u110 110),(R u1 Z45 1)⟩,⟨(R u27 Z938 27),(R Z4858 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6030,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2803 u102 102),(R Z6948 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z7835 u110 110),(R Z323 u8 8)⟩,⟨Z1133,Z5115,Z1133,Z1133⟩,⟨(R u57 Z2074 57),(R (R Z6387 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2953 57),Z7085,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4356,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1252,Z5400,Z1252,Z1252⟩,⟨(R u37 Z2285 37),Z6678,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3219,Z7233,Z3219,Z3219⟩⟩,⟨⟨Z739,Z4672,Z739,Z739⟩,⟨(R Z1469 u21 21),Z5737,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2560,Z6819,Z2560,Z2560⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R (R Z7699 u94 94) u110 110),(R u1 Z99 1)⟩,⟨Z995,Z4905,Z995,Z995⟩,⟨Z1787,(R Z6126 u94 94),Z1787,Z1787⟩,⟨Z2836,(R (R Z6986 u94 94) u110 110),Z2836,Z2836⟩⟩,⟨⟨Z391,(R Z4000 u8 8),(R Z7852 u128 128),Z391⟩,⟨Z1180,Z5163,Z1180,Z1180⟩,⟨(R Z2141 u44 44),Z6488,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7124 u52 52) u94 94) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4456,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1330,Z5442,Z1330,Z1330⟩,⟨(R Z2353 u38 38),Z6721,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3268,(R Z7259 u110 110),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z783 16),(R Z4736 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1513,Z5782,Z1513,Z1513⟩,⟨(R Z2591 u116 116),Z6845,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3483,(R Z7396 u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3780,(R Z7740 u128 128),(R Z162 u8 8)⟩,⟨(R Z1038 u116 116),Z5011,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u104 Z1851 104),Z6198,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2874,(R (R Z7026 u110 110) u128 128),Z2874,Z2874⟩⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,⟨Z1208,Z5216,Z1208,Z1208⟩,⟨(R u108 Z2201 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3112 57),(R Z7161 u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4540,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1384 91),Z5532,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2412,Z6745,Z2412,Z2412⟩,⟨Z3284,(R (R Z7288 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4768 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1572 27),Z5862,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),Z6876,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3564,(R Z7525 u110 110),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35986 ok35986)
