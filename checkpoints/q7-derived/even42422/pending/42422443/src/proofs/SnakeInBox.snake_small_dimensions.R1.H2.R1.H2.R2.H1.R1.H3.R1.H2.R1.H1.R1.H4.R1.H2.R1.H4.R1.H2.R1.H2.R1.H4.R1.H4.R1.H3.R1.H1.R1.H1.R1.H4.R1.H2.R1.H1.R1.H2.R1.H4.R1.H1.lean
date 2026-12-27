import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 57349) (lf 57349)) (node (lf 11342766217) (lf 1144021519011135528) (lf 11342766217) (lf 11342766217)) (node (lf 1614019) (lf 8486457122796149047324) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 130853897093200) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892968593) (lf 3473717) (lf 13892968593) (lf 13892968593)) (node (lf 106114751783057) (lf 1117002671837872200) (lf 106114751783057) (lf 106114751783057)) (node (lf 1925315) (lf 9371846801737359360040) (lf 1925315) (lf 1925315)) (node (lf 139104396091621) (lf 140749300564016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421711769747) (lf 3514795) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 1026907586123563038) (lf 16711688377) (lf 16711688377)) (node (lf 14430150857) (lf 8412670162993851039802) (lf 14430150857) (lf 14430150857)) (node (lf 8389599349) (lf 999887084515360800) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342732825) (lf 139651064135806) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 1144039659342381156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976811278492) (lf 891811141637423112) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852565098911132447113276))) (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 1089541) (lf 1089541)) (node (lf 1450157) (lf 1008913530592428078) (lf 1450157) (lf 1450157)) (node (lf 7822338331541218279556) (lf 1117024659453181980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 8117261021547782684680) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827363070096) (lf 1135024766928781398) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1695943) (lf 9372080988917983051816) (lf 1695943) (lf 1695943)) (node (lf 13503516619794991923246) (lf 13288210502) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (node (lf 138001528610971) (lf 954857688666898476) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101141145) (lf 1135039060378615872) (lf 15101141145) (lf 15101141145)) (node (lf 16980549813) (lf 8781650074967428808752) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954577) (lf 1144021517937393688) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 1080987066072563736) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195735) (lf 16577495108) (lf 123710025195735) (lf 123710025195735)) (lf 139104664395965))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 1135014320561684532) (lf 11879702695) (lf 11879702695)) (node (lf 1646665) (lf 8486403080700132130846) (lf 1646665) (lf 1646665)) (node (lf 8121000009) (lf 1152996279988125704) (lf 8121000009) (lf 8121000009))) (node (node (lf 84023517438318590189256710) (lf 3293511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515699) (lf 131956831969382) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 9150548925446248644652) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 130856782774366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120958896808090) (lf 3375485) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311925) (lf 1144016569598197818) (lf 68723839311925) (lf 68723839311925)) (node (lf 6376087579) (lf 1135039060915486792) (lf 6376087579) (lf 6376087579)) (node (lf 17249018101) (lf 1062957271447371844) (lf 17249018101) (lf 17249018101))) (node (node (lf 8265006124671624741008) (lf 1116999920441557020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96716463925156082222497824) (lf 1080956280014962716) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332690051105) (lf 15838666860) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951))) (node (node (node (lf 92919001325701) (lf 3211553) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 647235) (lf 1144046257351671838) (lf 647235) (lf 647235)) (node (lf 1941739) (lf 107762877497376) (lf 1941739) (lf 1941739))) (node (node (lf 10330428900450345598984) (lf 3408215) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543157) (lf 864776900026302492) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 1135039059170656302) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 792721500716531744) (lf 2056437) (lf 2056437))) (node (node (lf 12819112095) (lf 107213659177000) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021045) (lf 1008923973939626070) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492374438441861204) (lf 1135039062526099552) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 8781713137456840015942) (lf 17114816699) (lf 17114816699))) (node (node (lf 6912548903) (lf 1135014319085289502) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 1080966175619760156) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490593) (lf 1112497972765573188) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808609)))) (node (node (node (node (lf 90119) (lf 141304224751841) (lf 90119) (lf 90119)) (node (lf 12416524425) (lf 900827139401121836) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 9371900838335818137628) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 84671522357256) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 113261375783046) (lf 3408183) (lf 113261375783046) (lf 113261375783046)) (node (lf 132503030833321) (lf 1008922877850550356) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906480325) (lf 9298167911833444024360) (lf 15906480325) (lf 15906480325)) (node (lf 132507057627309) (lf 120958896275516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120407194820755) (lf 3211625) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 1144001176435408926) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950551) (lf 9298167921729048674362) (lf 16711950551) (lf 16711950551)) (node (lf 8389566565) (lf 9445723845626832846880) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625612834976808796184) (lf 878300893584719896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 1144040758854008934) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034775) (lf 12013748250) (lf 53332690034775) (lf 53332690034775)) (lf 141304224768189))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 1941677) (lf 1135014320159031342) (lf 1941677) (lf 1941677)) (node (lf 1630279) (lf 6346436652957855711262) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5704458259) (lf 3473729) (lf 5704458259) (lf 5704458259)) (node (lf 1482931) (lf 131956428505099) (lf 1482931) (lf 1482931)) (node (lf 53331750412361) (lf 9371783753541599313964) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 130855172161606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6241394717) (lf 3506547) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 1135001673762045996) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008923978503880856) (lf 9371900862525073948744) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9298276040562678857908) (lf 9445615774628938547260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863938201) (lf 878300893853155356) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 7822131141761518780444) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612319) (lf 16577511494) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345000124))) (node (node (node (lf 13355901063) (lf 3522841) (lf 13355901063) (lf 13355901063)) (node (lf 11879702695) (lf 954870335869190202) (lf 11879702695) (lf 11879702695)) (node (lf 5436416071) (lf 9150539910550412492830) (lf 5436416071) (lf 5436416071)) (node (lf 1621361843396968520) (lf 96767358402586) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 14429659287) (lf 3260747) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 136355549569144) (lf 2023609) (lf 2023609)) (node (lf 6241820755) (lf 9298167914032467279916) (lf 6241820755) (lf 6241820755)) (node (lf 141303419347121) (lf 140753461313646) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 52229017165851) (lf 3539325) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 1135012668878323776) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853147) (lf 1080989269122383956) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 8707854102468317904964) (lf 2056315) (lf 2056315))) (node (node (lf 15369412777) (lf 878297595452440606) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268019740704) (lf 6862963500321660567580) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313297) (lf 17181335680) (lf 70925010313297) (lf 70925010313297)) (lf 141304358756543))) (node (node (node (lf 110512261177481) (lf 3375405) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605737) (lf 1116999922857476160) (lf 35737416605737) (lf 35737416605737)) (node (lf 876611) (lf 9297933724652820332584) (lf 876611) (lf 876611)) (node (lf 1925347) (lf 122056528871456) (lf 1925347) (lf 1925347))) (node (node (lf 101715631349897) (lf 3178845) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1026906486611935260) (lf 4362543145) (lf 4362543145)) (node (lf 52232641372183) (lf 1080969475765305396) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 7231970441589584003104) (lf 2056439) (lf 2056439))) (node (node (lf 12819095707) (lf 107215269789760) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 1117010364996714582) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839492374438441811996) (lf 1117024664285020260) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889607277) (lf 1153042459476590672) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15503532199) (lf 878300894658461736) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 8486367050803601473564) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821409) (lf 990899682174271556) (lf 17248821409) (lf 17248821409)) (lf 70926889590849)))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 548883) (lf 548883)) (node (lf 15704899756) (lf 131954482970668) (lf 15704899756) (lf 15704899756)) (node (lf 11953940559313576148996) (lf 1080987066340999196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879456905) (lf 3359035) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 1117009268907638868) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436465223) (lf 9150611973642008690728) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 140750105870396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104750433446281242) (lf 900812294115098664) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711868569) (lf 1144046259230720058) (lf 16711868569) (lf 16711868569)) (node (lf 7852564533) (lf 7305793455477668479024) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756967207516209176) (lf 954870333587488792) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 1135043455203901560) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 12013928496) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 900827139937992756) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 7822194193255813709854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 8781532959386884407304) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5704687645) (lf 3195205) (lf 5704687645) (lf 5704687645)) (node (lf 4094107701) (lf 1135030264486920288) (lf 4094107701) (lf 4094107701)) (node (lf 184724396580942) (lf 1080973873275011116) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 15838576720) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 103914654638235) (lf 3408249) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 131953476108340) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867118911640) (lf 8486529204579442917448) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974935) (lf 8781541995173441486908) (lf 974935) (lf 974935))) (node (node (lf 106113677861009) (lf 954870333855924252) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356260913) (lf 9371657643955939688476) (lf 35738356260913) (lf 35738356260913)) (node (lf 8265145767599913156766) (lf 14764703795) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2089087))) (node (node (node (lf 9740205143286557491204) (lf 3277083) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 1035935129162006586) (lf 16040468655) (lf 16040468655)) (node (lf 44535120437257) (lf 9150611968144450551838) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 10335420442) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3260753) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 1144050657881211000) (lf 1564839) (lf 1564839)) (node (lf 7852433477) (lf 1135039059036438572) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731837104) (lf 7305757414586021543962) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10551960982613844549654) (lf 3441023) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 95509714830349899919622172) (lf 131954818285640) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14698569883) (lf 1144046260975550548) (lf 14698569883) (lf 14698569883)) (node (lf 8523833451) (lf 9445732872617296904260) (lf 8523833451) (lf 8523833451))) (node (node (lf 15369412741) (lf 900827138461597726) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744829) (lf 9297933718055750565916) (lf 141300197744829) (lf 141300197744829)) (node (lf 12987084341976450695200) (lf 1112496870838009888) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445881521099734106302))) (node (node (node (lf 7379454313395251101828) (lf 3440943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381430824) (lf 963880284506996808) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695949) (lf 1080966176425066536) (lf 1695949) (lf 1695949)) (node (lf 68726792478765) (lf 103365904662576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 828750302635278472) (lf 3342685) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 1134992877669023772) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 1080987067951611956) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 882793493264105504) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843104918) (lf 123158389719136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 1035951069262037088) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 1135043461646352504) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 1153052355081388112) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1035923583082487942) (lf 963877533915988008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9445602264933595545760) (lf 8265042150715703230492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106993846205060452603936802) (lf 108863664291910) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 14167680481138641207360)))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 878304193596047406) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 9298185919634883772444) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 122054918258696) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3506491) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 1026938375871692886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449731143) (lf 1135039058768003112) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007367613317292) (lf 122058944790596) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 16845873339) (lf 1116985076229275688) (lf 16845873339) (lf 16845873339)) (node (lf 16711852233) (lf 1080987068756918336) (lf 16711852233) (lf 16711852233)) (node (lf 16712114389) (lf 891809488611885104) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357598865) (lf 1035935126880305176) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 1080956279746527256) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664186958) (lf 16577429564) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653501))) (node (node (node (lf 4765048839) (lf 3195157) (lf 4765048839) (lf 4765048839)) (node (lf 1360121175547961382) (lf 1026927929504596020) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7896134315035445444742) (lf 1080958479172468766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040425) (lf 8707754990291166740488) (lf 6913040425) (lf 6913040425))) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 1117018065000661092) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150867) (lf 1080980470344876076) (lf 14430150867) (lf 14430150867)) (node (lf 140203773255855) (lf 129757136912476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 103364831715482) (lf 3506553) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570860077) (lf 1035930178541109306) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255152219) (lf 1080990367828721736) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 8781541999571487998020) (lf 2023639) (lf 2023639))) (node (node (lf 7084274890716363292816) (lf 1026927927893983260) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567473) (lf 7379454319987958022172) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371950412022486253726) (lf 14899634270) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747998))) (node (node (node (lf 9740205152083657170948) (lf 3440927) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040583343) (lf 1144021520219095098) (lf 16040583343) (lf 16040583343)) (node (lf 110514274869385) (lf 9150620975343705309214) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 130852219371546) (lf 8255299691) (lf 8255299691))) (node (node (lf 2214797335) (lf 3391829) (lf 2214797335) (lf 2214797335)) (node (lf 2023591) (lf 131951597060120) (lf 2023591) (lf 2023591)) (node (lf 121510330785989) (lf 1080966176827719726) (lf 121510330785989) (lf 121510330785989)) (node (lf 958547) (lf 990876586591518746) (lf 958547) (lf 958547))) (node (node (lf 105014166282395) (lf 3309953) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 1008922874427998292) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 1144046261109768278) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8707854103567829532742) (lf 16980599003) (lf 16980599003))) (node (node (lf 125356406538372) (lf 1026927928028200990) (lf 125356406538372) (lf 125356406538372)) (node (lf 106115557171377) (lf 1080959578549895196) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490653) (lf 882808893070671932) (lf 141302345490653) (lf 141302345490653)) (lf 2105473))) (node (node (node (lf 221195) (lf 3326257) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 1035937878545055816) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695939) (lf 8412616109902717845544) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517228) (lf 120958090969136) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 85232590831888008332066826) (lf 3342687) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 837756401773658142) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 1080969476167958586) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 9445615759235775758368) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793629) (lf 16107307075) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 1144037460319125600) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053717661) (lf 12013600776) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419804)) (node (node (lf 3288670217) (lf 131952670171176) (lf 3288670217) (lf 3288670217)) (node (lf 565315) (lf 9150485866255372320796) (lf 565315) (lf 565315)) (node (lf 1053968771944571074) (lf 135804450734160) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304359002305))))) (node (node (node (node (node (lf 90117) (lf 141304358904001) (lf 90117) (lf 90117)) (node (lf 97318121824393) (lf 878300894926897196) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 1080980469271134236) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 135805658841168) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892968607) (lf 3506485) (lf 13892968607) (lf 13892968607)) (node (lf 132504104607919) (lf 1135017070347386952) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925339) (lf 1080980470076440616) (lf 1925339) (lf 1925339)) (node (lf 132507057823949) (lf 107764756545596) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 102815008792731) (lf 3539297) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 1035914785378320414) (lf 12416524441) (lf 12416524441)) (node (lf 16711868629) (lf 1080980471284400186) (lf 16711868629) (lf 16711868629)) (node (lf 8121131109) (lf 1071944679627030560) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528777241) (lf 878287699444989976) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 131956831551590) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298154428528259072156) (lf 1112497968739041288) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792886373586534460))) (node (node (node (lf 73733) (lf 9482770504547611443392) (lf 73733) (lf 73733)) (node (lf 12685025453) (lf 1035935128356700206) (lf 12685025453) (lf 12685025453)) (node (lf 8412634141899923931268) (lf 1135039057962696732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 7231844327605877866504) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 1144031966183538774) (lf 434227) (lf 434227)) (node (lf 16040845519) (lf 7822257251347178405932) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 120959567364166) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (node (lf 16845856923) (lf 1026915282704957484) (lf 16845856923) (lf 16845856923)) (node (lf 16711950489) (lf 1144046259633373248) (lf 16711950489) (lf 16711950489)) (node (lf 16443547861) (lf 7305793462074738245692) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454623) (lf 878288799225069596) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 9150593950447406153752) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862871) (lf 13288128563) (lf 140202833862871) (lf 140202833862871)) (lf 139104127525053))) (node (node (node (lf 1237127) (lf 3408153) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1144021519816441908) (lf 12819243183) (lf 12819243183)) (node (lf 44535120453701) (lf 9371846796239801221150) (lf 44535120453701) (lf 44535120453701)) (node (lf 8120999977) (lf 8707854069482969071624) (lf 8120999977) (lf 8120999977))) (node (node (lf 10268893331) (lf 3162443) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1117019164512288870) (lf 1564857) (lf 1564857)) (node (lf 14698569875) (lf 9371909854331165917228) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363565) (lf 140752387571806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120958896832669) (lf 3391869) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738221912093) (lf 900825488254632000) (lf 35738221912093) (lf 35738221912093)) (node (lf 14967087323) (lf 1144046260170244168) (lf 14967087323) (lf 14967087323)) (node (lf 16712114361) (lf 1071964470836330564) (lf 16712114361) (lf 16712114361))) (node (node (lf 8265006124671490523280) (lf 1135014318951071772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288241712) (lf 9150341751067296202780) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010329681) (lf 16577822828) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985919))) (node (node (node (lf 110511187370117) (lf 3277089) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189365801) (lf 1026927930309902400) (lf 26941189365801) (lf 26941189365801)) (node (lf 745551) (lf 6862963506918730334248) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 108862389141536) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520954929289) (lf 3424599) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 900805697045331996) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364932) (lf 8264979113515059462196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007267) (lf 8117360113933724549152) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 107214061830190) (lf 14966595743) (lf 14966595743)) (node (lf 103916399599773) (lf 1026938372449140822) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839366271999406669852) (lf 1144046261780856928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 999920069864292432) (lf 16846119099) (lf 16846119099))) (node (node (lf 6912598055) (lf 1144021518340046878) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 9150422815860589019164) (lf 141300197728417) (lf 141300197728417)) (node (lf 17248821469) (lf 107764152664132) (lf 17248821469) (lf 17248821469)) (lf 70927023808577)))) (node (node (node (node (lf 155655) (lf 141304224751809) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 1008913530458210348) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 8265105201110486532124) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676963) (lf 87970057289736) (lf 15906676963) (lf 15906676963))) (node (node (lf 113261375897744) (lf 3424567) (lf 113261375897744) (lf 113261375897744)) (node (lf 106114751766673) (lf 1026937276360065108) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906611405) (lf 9371954888128416448552) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 122058407919676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 120409073901723) (lf 3309929) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 774711504548495400) (lf 1531963) (lf 1531963)) (node (lf 15101255833) (lf 1080990366889197626) (lf 15101255833) (lf 15101255833)) (node (lf 8389566549) (lf 8781650066171335786528) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756950164884652056) (lf 878304192119652376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 136355549151352) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701915) (lf 16577151002) (lf 69825498701915) (lf 69825498701915)) (lf 139105067180253))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 1144021519413788718) (lf 15906349229) (lf 15906349229)) (node (lf 56630687899719) (lf 7822176178857304195102) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 882780299124572168) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3557007385) (lf 3522881) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 131956428505155) (lf 1532083) (lf 1532083)) (node (lf 1513262256791076936) (lf 8265006130714777223212) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058031) (lf 140750776959046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384602653) (lf 3539315) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 1144008873016803372) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867253227672) (lf 9371909869724328706120) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 991351) (lf 8117459208518689669180) (lf 991351) (lf 991351))) (node (node (lf 106113677893777) (lf 878304192388087836) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 7895918118056491204636) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579551) (lf 1466448) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513899808129212))) (node (node (node (lf 13356032135) (lf 3162395) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 963877535123947578) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120453641) (lf 8486511167091189219358) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621351947657871400) (lf 103364428267546) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 10671546515) (lf 3178833) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 138554572824700) (lf 1564851) (lf 1564851)) (node (lf 5704933445) (lf 9371954890327439704108) (lf 5704933445) (lf 5704933445)) (node (lf 140753663541484) (lf 720660608143589402) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 52229017165847) (lf 3359103) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570810909) (lf 963880281084444744) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070931) (lf 1080990368634028116) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 8781641078763290329156) (lf 8523849851) (lf 8523849851))) (node (node (lf 15369314437) (lf 878300893987373086) (lf 15369314437) (lf 15369314437)) (node (lf 96718788228420168508112928) (lf 7084324429206577840156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332555735073) (lf 17181892736) (lf 53332555735073) (lf 53332555735073)) (lf 140204578824415))) (node (node (node (lf 110512261243017) (lf 3440941) (lf 110512261243017) (lf 110512261243017)) (node (lf 11215908654132681343016) (lf 1135014321366990912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 876635) (lf 9371720700947792756776) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 129753110380576) (lf 2056427) (lf 2056427))) (node (node (lf 10805780617) (lf 3195229) (lf 10805780617) (lf 10805780617)) (node (lf 4362543129) (lf 1035913685866692636) (lf 4362543129) (lf 4362543129)) (node (lf 12618104422856248672278) (lf 8265042163909842763828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023651) (lf 7305757417884556427296) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 109964250185800) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 1135024763506229334) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218715) (lf 1117024664419237990) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 1062971565098647632) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745419399) (lf 878307491728326696) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 1080969474154692636) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 1112511166905303108) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889394241)))) (node (node (node (node (lf 1106053) (lf 141303956250849) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 1116999921515298860) (lf 128655344124076) (lf 128655344124076)) (node (lf 97926681115941660810297348) (lf 9371954881531346681884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933))) (node (node (lf 11879587985) (lf 3391803) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607913) (lf 1135023667417153620) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376005711) (lf 1080990365681238056) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 108864805060676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983952629915) (lf 3244397) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819341499) (lf 963862688898400296) (lf 12819341499) (lf 12819341499)) (node (lf 15101239497) (lf 1080973874617188416) (lf 15101239497) (lf 15101239497)) (node (lf 7852433461) (lf 882802289357127728) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357631633) (lf 963877532842246168) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341883) (lf 1144050654458658936) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 16577331248) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719069))) (node (node (node (lf 2617319431) (lf 3227913) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 954870335466537012) (lf 15906349229) (lf 15906349229)) (node (lf 127007486189767) (lf 7895981169550786134046) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 9445615746041636225032) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836931263069306884) (lf 3227973) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11363716799950966136882) (lf 1144037463741677664) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 184724396580936) (lf 9298059827641410191404) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485231) (lf 15972810832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506840682651) (lf 3424633) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 900822189719748666) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 1080989268317077576) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 891820483728162884) (lf 2040055) (lf 2040055))) (node (node (lf 123705863905425) (lf 963877533110681628) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356162593) (lf 6346436651858344083484) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161194654) (lf 14765416540) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023726687))) (node (node (node (lf 9740205152082650513412) (lf 3326235) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433767) (lf 131954483085370) (lf 1433767) (lf 1433767)) (node (lf 4899512329) (lf 9298185920734395400222) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 120956614574106) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3293521) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 1144052856904466556) (lf 1564823) (lf 1564823)) (node (lf 12544308438262509879364) (lf 1144046258291195948) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663541424) (lf 8117450182627737239578) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10551960982613777399830) (lf 3506559) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95509714830349899516968988) (lf 1117002668415320136) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846119067) (lf 1080987070233313366) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 990900775847329862) (lf 8523833403) (lf 8523833403))) (node (node (lf 98967590600836) (lf 954870333990141982) (lf 98967590600836) (lf 98967590600836)) (node (lf 106115691323553) (lf 9371720694350722990108) (lf 106115691323553) (lf 106115691323553)) (node (lf 12987084341976450596896) (lf 98417028759584) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445881521099733975230))) (node (node (node (lf 7379454317793297612932) (lf 3457327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381414440) (lf 1008916274136809483) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1679555) (lf 9297996775047603634216) (lf 1679555) (lf 1679555)) (node (lf 68726792429613) (lf 107763951239216) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269787) (lf 3162463) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1144000076923781148) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 9298167918430513791028) (lf 14430134471) (lf 14430134471)) (node (lf 2056403) (lf 8117450185926272122912) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 125357412974692) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 131956428898400) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890928797) (lf 1144050660901109880) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 8781650099156684619868) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1384489) (lf 1008913530189774888) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 8412616103305648078876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 135802974240838) (lf 15504023779) (lf 15504023779)) (lf 141304359002361)))) (node (node (node (node (lf 1597575) (lf 9482770506747171700960) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 878307492130979886) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377247941) (lf 9371972895929856196636) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927779) (lf 129751499767816) (lf 7449927779) (lf 7449927779))) (node (node (lf 188435) (lf 3522875) (lf 188435) (lf 188435)) (node (lf 8855301943827497320616) (lf 1035945575126450262) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7449862223) (lf 1144046258022760488) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 2214830107) (lf 3162479) (lf 2214830107) (lf 2214830107)) (node (lf 138001394393243) (lf 1134999474738790440) (lf 138001394393243) (lf 138001394393243)) (node (lf 14295834777) (lf 9298167925027583557696) (lf 14295834777) (lf 14295834777)) (node (lf 16712114357) (lf 990888681219424304) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910169) (lf 131954482806808) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 7379508360984463310872) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 13153894451) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224522429))) (node (node (node (lf 1122439) (lf 3277077) (lf 1122439) (lf 1122439)) (node (lf 11142328850567662002214) (lf 1035935128759353396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486430125394151096454) (lf 9150359766565317345310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016393) (lf 9445624753240890982408) (lf 8121016393) (lf 8121016393))) (node (node (lf 2080579607) (lf 3162439) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 1135032463510175844) (lf 516153) (lf 516153)) (node (lf 14698586323) (lf 9150539918246993887276) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017742) (lf 130856648556636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120957017759898) (lf 3539321) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860061) (lf 131953878761530) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869851) (lf 9150620998433449492552) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 9445624786226239815748) (lf 2039929) (lf 2039929))) (node (node (lf 8264866511433774596240) (lf 1035935127148740636) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567457) (lf 7822176177757792567324) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843297) (lf 16577708126) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966))) (node (node (node (lf 84122371432583) (lf 3490079) (lf 84122371432583) (lf 84122371432583)) (node (lf 1958063) (lf 900827140743299136) (lf 1958063) (lf 1958063)) (node (lf 13490512009) (lf 9298194927933650157598) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 140747824168986) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910025) (lf 3424597) (lf 1677910025) (lf 1677910025)) (node (lf 2023575) (lf 756690508969213980) (lf 2023575) (lf 2023575)) (node (lf 14832804037) (lf 9150422825756193669166) (lf 14832804037) (lf 14832804037)) (node (lf 1007699) (lf 8191345245313766752282) (lf 1007699) (lf 1007699))) (node (node (lf 122606352326811) (lf 107212585435160) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 131955623592020) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 1080989269927690336) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8781641079862801956934) (lf 16980598971) (lf 16980598971))) (node (node (lf 125356406571140) (lf 1035935127282958366) (lf 125356406571140) (lf 125356406571140)) (node (lf 106115557171361) (lf 9150368772665060474908) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212065) (lf 1112496872717058108) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841401))) (node (node (node (lf 10671497351) (lf 3375413) (lf 10671497351) (lf 10671497351)) (node (lf 106114751783081) (lf 131954817695755) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794255) (lf 8486403086197690269736) (lf 1794255) (lf 1794255)) (node (lf 1639378441399468076) (lf 122057602613296) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 85232590957989897477251082) (lf 3375457) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 900806796556959774) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 1080973874214535226) (lf 14430036119) (lf 14430036119)) (node (lf 1728691) (lf 8191246169420499304480) (lf 1728691) (lf 1728691))) (node (node (lf 35736342749209) (lf 16107724944) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697964) (lf 131956697333860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811344076) (lf 9127780360) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 3825541129) (lf 131954482937896) (lf 3825541129) (lf 3825541129)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 122057803939920) (lf 1876069) (lf 1876069)) (lf 141304358969585))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 878304193461829676) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 9150539909450900865052) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 140749501890640) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115996806) (lf 3522869) (lf 95668115996806) (lf 95668115996806)) (node (lf 132503030849681) (lf 1144024269602144328) (lf 132503030849681) (lf 132503030849681)) (node (lf 1053962173398220994) (lf 1080987067146305576) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057823917) (lf 108864268189756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102814874558611) (lf 3195235) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 1116979578671136798) (lf 16711622825) (lf 16711622825)) (node (lf 14430150809) (lf 9150539925943575281722) (lf 14430150809) (lf 14430150809)) (node (lf 8121131093) (lf 1153009474127659040) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293661) (lf 878294296514854936) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1117019161089736806) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 135798813491208) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237))) (node (node (node (lf 4630585349) (lf 9482761497348356702400) (lf 4630585349) (lf 4630585349)) (node (lf 15906250925) (lf 131954482987054) (lf 15906250925) (lf 15906250925)) (node (lf 8412670170696942895236) (lf 1144046257217454108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 8117288043145546956808) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 1026943873429831776) (lf 483379) (lf 483379)) (node (lf 1827023) (lf 1080966176693501996) (lf 1827023) (lf 1827023)) (node (lf 13503584176538181550126) (lf 122059079008326) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 51131384569883) (lf 3391859) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 131952939237420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753881) (lf 1080980472223924296) (lf 16711753881) (lf 16711753881)) (node (lf 16443547829) (lf 8117450201319434911804) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223381137) (lf 878294296783290396) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 1080989265095852056) (lf 12819325087) (lf 12819325087)) (node (lf 123710025097375) (lf 13289021510) (lf 123710025097375) (lf 123710025097375)) (lf 9445872513900345131228))) (node (node (node (lf 1368199) (lf 3424537) (lf 1368199) (lf 1368199)) (node (lf 1450159) (lf 878307492936286266) (lf 1450159) (lf 1450159)) (node (lf 4899528773) (lf 8486457123895660675102) (lf 4899528773) (lf 4899528773)) (node (lf 6778593321) (lf 8781641045777941495816) (lf 6778593321) (lf 6778593321))) (node (node (lf 10671562903) (lf 3195211) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 1135033563021803622) (lf 1515687) (lf 1515687)) (node (lf 8043744303020015894674) (lf 1080987067414741036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 1035933477075992640) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853203) (lf 9372081006510169096264) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 1153029265336959044) (lf 17249018041) (lf 17249018041))) (node (node (lf 12148121769) (lf 1144021518205829148) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288241696) (lf 9297915703657241051164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332689952801) (lf 15973376110) (lf 53332689952801) (lf 53332689952801)) (lf 141304358887647))) (node (node (node (lf 92919001391241) (lf 3326241) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416622125) (lf 1035935129564659776) (lf 35737416622125) (lf 35737416622125)) (node (lf 876623) (lf 7822194198753371848744) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 10738073632) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780631) (lf 3490135) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 954848892573876252) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8191147090228696973344) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 107214464483380) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 1035945571703898198) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492374438441861148) (lf 1080990369707769956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 1062970465587003472) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11745435815) (lf 878296496611885096) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 7379562406379015110684) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 135802840023108) (lf 15101304993) (lf 15101304993)) (lf 70927023611969)))) (node (node (node (node (lf 286727) (lf 141304224686305) (lf 286727) (lf 286727)) (node (lf 12550791341) (lf 1026927928967725100) (lf 12550791341) (lf 12550791341)) (node (lf 11953940565910847266882) (lf 1080981568782778396) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15369789637) (lf 96766150443016) (lf 15369789637) (lf 15369789637))) (node (node (lf 113261375897734) (lf 3506487) (lf 113261375897734) (lf 113261375897734)) (node (lf 132504104607917) (lf 1035944475614822484) (lf 132504104607917) (lf 132504104607917)) (node (lf 129757137707204) (lf 8486529186987256873000) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104127590573) (lf 129754989428796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120409073868947) (lf 3342697) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751533025091634) (lf 837761899331797032) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711868617) (lf 1117024661466447930) (lf 16711868617) (lf 16711868617)) (node (lf 8389566517) (lf 9445732852826087604256) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756967207516225564) (lf 878307490654584856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 138554572406908) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 12013797408) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 878304193998700596) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768226848834) (lf 8486258965512056012830) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720846502) (lf 8117450172732132589576) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5704491033) (lf 3547567) (lf 5704491033) (lf 5704491033)) (node (lf 1466515) (lf 131956429316192) (lf 1466515) (lf 1466515)) (node (lf 1513262256791076936) (lf 8486367059599694495788) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735759) (lf 14764703824) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 131953073455150) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117010369560772760) (lf 1080987069293789256) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1040503) (lf 8191246184813662093372) (lf 1040503) (lf 1040503))) (node (node (lf 123705863938193) (lf 878307490923020316) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 8264852999531353325596) (lf 17114325151) (lf 17114325151)) (node (lf 140202699514015) (lf 974928) (lf 140202699514015) (lf 140202699514015)) (lf 9335178535360133824700))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1008913531397734458) (lf 12819243183) (lf 12819243183)) (node (lf 4899528713) (lf 1080987066475216926) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843396739112) (lf 107762474844186) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 14429642899) (lf 3211601) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 139654084452478) (lf 1466535) (lf 1466535)) (node (lf 6241820741) (lf 1080989266438029356) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011731837104) (lf 8117360110635189665818) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 52231030448159) (lf 3383707) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570745373) (lf 1008916277358231624) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846151899) (lf 1117024663211278420) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 9445723865418042146884) (lf 8389615707) (lf 8389615707))) (node (node (lf 12148121733) (lf 878304192522305566) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421873) (lf 1080958479038251036) (lf 106115691421873) (lf 106115691421873)) (node (lf 70925010313249) (lf 882803943590625306) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3457325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369121227842879528) (lf 1144021520621748288) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 876555) (lf 1080962877890134056) (lf 876555) (lf 876555)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3277149) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 131951865495580) (lf 8120705081) (lf 8120705081)) (node (lf 12618104419007622332438) (lf 1080973873811882036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 8781496943784004911136) (lf 2023635) (lf 2023635))) (node (node (lf 14966579351) (lf 116561319952468) (lf 14966579351) (lf 14966579351)) (node (lf 106115557073053) (lf 1144031962760986710) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053766869) (lf 1135039062928752742) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889558125) (lf 1071978764487606352) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15503581351) (lf 900827139132686376) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 9298023790048298139676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1071964470836232243) (lf 1859683) (lf 1859683)) (lf 70926620958785)))) (node (node (node (node (lf 1204357) (lf 141303956250817) (lf 1204357) (lf 1204357)) (node (lf 15704998060) (lf 1135014320024813612) (lf 15704998060) (lf 15704998060)) (node (lf 11953940565910645915652) (lf 1080989265364287516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 9127460872) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773257) (lf 3440955) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030800529) (lf 1144030866671910996) (lf 132503030800529) (lf 132503030800529)) (node (lf 7449747535) (lf 9150620980841263448104) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 13153992772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983818403986) (lf 3260781) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559963) (lf 1008898685172187176) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950549) (lf 9371846814931498893376) (lf 16711950549) (lf 16711950549)) (node (lf 16980582645) (lf 8117450194722365145136) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910173) (lf 1008913529116033048) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 7822122132363240767512) (lf 4228243487) (lf 4228243487)) (node (lf 69825364451359) (lf 12616958003) (lf 69825364451359) (lf 69825364451359)) (lf 141304224719037))) (node (node (node (lf 4764803079) (lf 3293449) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 963877534721294388) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 8264916051025648255006) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016421) (lf 891787498379329544) (lf 8121016421) (lf 8121016421))) (node (node (lf 10182981046451145162756) (lf 3260741) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12685090997) (lf 1035953271707844708) (lf 12685090997) (lf 12685090997)) (node (lf 5839167571) (lf 9371846803936382615596) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452495) (lf 17180917840) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 121508719730843) (lf 3449251) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 963872584503050298) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376104027) (lf 9150611991234194735176) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 8117459212916736180292) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454617) (lf 1008892084880957468) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583841) (lf 6420223628153316507676) (lf 70922862583841) (lf 70922862583841)) (node (lf 9371954918371161129118) (lf 14764925020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 69827243663455))) (node (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 1116999922454822970) (lf 16040452263) (lf 16040452263)) (node (lf 5436416009) (lf 9371972897029367824414) (lf 5436416009) (lf 5436416009)) (node (lf 7315742819) (lf 122056126218266) (lf 7315742819) (lf 7315742819))) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 702645114417414168) (lf 2023615) (lf 2023615)) (node (lf 14832804051) (lf 9298276000423524368428) (lf 14832804051) (lf 14832804051)) (node (lf 140753663525040) (lf 8191246166121964421146) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 88521357615255) (lf 3539327) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 1135017066924834888) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 1080990368768245846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 999907975236288582) (lf 17114833147) (lf 17114833147))) (node (node (lf 125356406571176) (lf 963877533244899358) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197744817) (lf 7379481341585722294300) (lf 141300197744817) (lf 141300197744817)) (node (lf 12987084341976316379168) (lf 1112511164489383968) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9445881518900173848766))) (node (node (node (lf 7379454317793767399558) (lf 3211569) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751783085) (lf 1008916280780783688) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794253) (lf 1080969474959999016) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517284) (lf 108863462883376) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 32437673631771) (lf 3211615) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 756691608480841758) (lf 12953526453) (lf 12953526453)) (node (lf 14430134423) (lf 1144046258828066868) (lf 14430134423) (lf 14430134423)) (node (lf 2056371) (lf 8191237162221244547104) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470681) (lf 126456924602470) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 1117015862554853472) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218701) (lf 1144052859924365436) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366109) (lf 9445732885811436437596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3288670247) (lf 1026927928699289640) (lf 3288670247) (lf 3288670247)) (node (lf 9445602264933327044768) (lf 8486403079600620503068) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772459235) (lf 1112519963132674118) (lf 15772459235) (lf 15772459235)) (lf 141304359002353)))) (node (node (node (node (lf 1597587) (lf 9482770506747171700928) (lf 1597587) (lf 1597587)) (node (lf 1351139265865973805) (lf 900827139535339566) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 117111747289221) (lf 1080990364875931676) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024071) (lf 130851011411976) (lf 6913024071) (lf 6913024071))) (node (node (lf 221203) (lf 3195197) (lf 221203) (lf 221203)) (node (lf 8855234388183685070992) (lf 131955758227542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14966972615) (lf 9298275998224501112872) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 130855037943876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537319477275) (lf 3285391) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 837764098355052588) (lf 12819325083) (lf 12819325083)) (node (lf 16711852185) (lf 1080989267780206656) (lf 16711852185) (lf 16711852185)) (node (lf 16980549861) (lf 999895880608383024) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 1116999920173121560) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9150395792063801491480) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664121374) (lf 13154803780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527069))) (node (node (node (lf 10134560903) (lf 3326229) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 131954483036212) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486466154191170060422) (lf 9371720695450234617886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121016361) (lf 990866690986868744) (lf 8121016361) (lf 8121016361))) (node (node (lf 5838675991) (lf 3211591) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 1144039662764933220) (lf 516119) (lf 516119)) (node (lf 14295916691) (lf 9371900847131911159852) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 140752253354076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 990895282853224602) (lf 3187075) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977645) (lf 1116994971833925690) (lf 35738221977645) (lf 35738221977645)) (node (lf 6376087635) (lf 9371981927318366765128) (lf 6376087635) (lf 6376087635)) (node (lf 8658034745) (lf 990899676335702084) (lf 8658034745) (lf 8658034745))) (node (node (lf 8265006124671624773784) (lf 131951864864796) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35737953509409) (lf 8412471988117571960860) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690051153) (lf 15838576691) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634616894))) (node (node (node (lf 92919001325703) (lf 3522847) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452263) (lf 954870336271843392) (lf 16040452263) (lf 16040452263)) (node (lf 13490495625) (lf 1117024659587399710) (lf 13490495625) (lf 13490495625)) (node (lf 15906726115) (lf 96767761055776) (lf 15906726115) (lf 15906726115))) (node (node (lf 2214797321) (lf 3490133) (lf 2214797321) (lf 2214797321)) (node (lf 9076653869361316282518) (lf 774704907478728732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443482325) (lf 9371846805035894243374) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 9445723842328297963546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 107212853870620) (lf 10805829783) (lf 10805829783)) (node (lf 103916399665325) (lf 1135023663994601556) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057693) (lf 1080990369439334496) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 8707863110767084290118) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 131954482855966) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 7084360458003596869660) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821471) (lf 891820483057057843) (lf 17248821471) (lf 17248821471)) (lf 70927023841377))) (node (node (node (lf 11745239175) (lf 3391797) (lf 11745239175) (lf 11745239175)) (node (lf 97318524493969) (lf 131954817695811) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925327) (lf 1080973873006575656) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 129754184122416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85232590957988797898440714) (lf 3440993) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 963857191340261406) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 9298059835337991585850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 8781541979780278698016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528793625) (lf 136352529252472) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 1117018061578109028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265136760400524181660) (lf 16577003528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658288700)) (node (node (lf 10920724719606218145800) (lf 1116999921246863400) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 9371846795140289593372) (lf 680003) (lf 680003)) (node (lf 7315693667) (lf 135804584968272) (lf 7315693667) (lf 7315693667)) (lf 141304358969569))))) (node (node (node (node (node (lf 548869) (lf 141304224751857) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 878307491996762156) (lf 11879653513) (lf 11879653513)) (node (lf 1859779) (lf 9298113862040845713436) (lf 1859779) (lf 1859779)) (node (lf 13134604257418382426180) (lf 1112511168515915868) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 113260302041222) (lf 3359031) (lf 113260302041222) (lf 113260302041222)) (node (lf 106114751766697) (lf 963886881576763476) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738501) (lf 9150593959243499175976) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 12617121852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 1134993977180651550) (lf 16711622809) (lf 16711622809)) (node (lf 15101255881) (lf 1080987068354265146) (lf 15101255881) (lf 15101255881)) (node (lf 8121131061) (lf 8191345248612301635616) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293657) (lf 878297595049787416) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1135033559599251558) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 1071955126732570632) (lf 1826911) (lf 1826911)) (lf 141304224768221))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 1548461) (lf 1116999921649516590) (lf 1548461) (lf 1548461)) (node (lf 8412670172895966150788) (lf 9298275991627431346204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7231970428395444469768) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 945853788618670227) (lf 3440961) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417811) (lf 1035951072684589152) (lf 417811) (lf 417811)) (node (lf 1958095) (lf 9150422824656682041388) (lf 1958095) (lf 1958095)) (node (lf 140203907735787) (lf 129755660517446) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 1116987275252531244) (lf 1548349) (lf 1548349)) (node (lf 1117015867253227720) (lf 9298113886230101524552) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443416757) (lf 8781532987974186729532) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677893785) (lf 878297595318222876) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 1144046256949018648) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 13288529990) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131196))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 900827140340645946) (lf 16040468655) (lf 16040468655)) (node (lf 40136939708425) (lf 1080980469405351966) (lf 40136939708425) (lf 40136939708425)) (node (lf 8120770601) (lf 87971265249306) (lf 8120770601) (lf 8120770601))) (node (node (lf 10268893319) (lf 3244363) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 1144040762276560998) (lf 1515671) (lf 1515671)) (node (lf 1744981) (lf 9150593961442522431532) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 140753327095916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 34636831121435) (lf 3441021) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311901) (lf 131954281414720) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846135515) (lf 1080987070099095636) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 8191345268403510935620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15369347241) (lf 878294296917508126) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288176160) (lf 9371702679952213475356) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010329633) (lf 16577839214) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887615))) (node (node (node (lf 110511187435657) (lf 3457321) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416622121) (lf 131954483134528) (lf 35737416622121) (lf 35737416622121)) (node (lf 647179) (lf 1080958479843557416) (lf 647179) (lf 647179)) (node (lf 1958123) (lf 120957017227296) (lf 1958123) (lf 1958123))) (node (node (lf 10268893321) (lf 3539287) (lf 10268893321) (lf 10268893321)) (node (lf 8120639541) (lf 1008892088102420508) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 8412580087702768582708) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 8781442900588476366880) (lf 2007219) (lf 2007219))) (node (node (lf 10671579287) (lf 107214867136570) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138605) (lf 131955757809750) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492372788973043740) (lf 9150621013826612281444) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 1071977664975962192) (lf 2072701) (lf 2072701))) (node (node (lf 11342766215) (lf 878297596123529256) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 7822284264148849655836) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474209) (lf 990899676335603763) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590881)))) (node (node (node (node (lf 548871) (lf 141304224686273) (lf 548871) (lf 548871)) (node (lf 12483674284) (lf 1035935128222482476) (lf 12483674284) (lf 12483674284)) (node (lf 11953868501719538221060) (lf 9371909845535072895004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081079493) (lf 103363220307976) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10805715081) (lf 3522871) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 131955624009812) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695823) (lf 1080989266169593896) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 130854501072956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 864783497096069160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430052505) (lf 1135039059975962682) (lf 14430052505) (lf 14430052505)) (node (lf 7852564565) (lf 7231970450385677025328) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756967207516225560) (lf 900827138058944536) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 139654084034686) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 16577200160) (lf 53332690001951) (lf 53332690001951)) (lf 139105067049149))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 878307492533633076) (lf 15906250925) (lf 15906250925)) (node (lf 98530627489893313900199942) (lf 1080956280149180446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 8707745983091911983112) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5704687641) (lf 3178821) (lf 5704687641) (lf 5704687641)) (node (lf 1482805) (lf 1117015865977405536) (lf 1482805) (lf 1482805)) (node (lf 184723389923400) (lf 7896107278036934131756) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203907735727) (lf 14898937936) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164998020239958042) (lf 3375481) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311931) (lf 900818891184865332) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867253129368) (lf 9371954905720602493000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 974951) (lf 8707755018878469062716) (lf 974951) (lf 974951))) (node (node (lf 123708011454621) (lf 900827138327379996) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 8412426952121298173980) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 2023504) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872510601273245884))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458762415) (lf 1026927929907249210) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436416069) (lf 1080989265498505246) (lf 5436416069) (lf 5436416069)) (node (lf 1621361843262521384) (lf 108861986488346) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 10671546503) (lf 3244369) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 1135043458626453624) (lf 1466519) (lf 1466519)) (node (lf 7852499029) (lf 1117024660526923820) (lf 7852499029) (lf 7852499029)) (node (lf 132507124990128) (lf 7231970438291049119770) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 86441664369572614550798358) (lf 3408255) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 1035937875122503752) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 14967070875) (lf 1135039061720793172) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 8781650085962545086532) (lf 8389615675) (lf 8389615675))) (node (node (lf 15369412781) (lf 878307491057238046) (lf 15369412781) (lf 15369412781)) (node (lf 106115691421857) (lf 9150359765465805717532) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010214945) (lf 98416626106394) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106334))) (node (node (node (lf 7379382255801213173892) (lf 3408175) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369129474381430828) (lf 954873085252239432) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12175328519692063621130) (lf 7822257249148155150376) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792478821) (lf 140748226822176) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12416393353) (lf 3293533) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 1116978479159509020) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248573974) (lf 9371846808334429126708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023603) (lf 7305793446681575456800) (lf 2023603) (lf 2023603))) (node (node (lf 14966841503) (lf 117660831580246) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472877) (lf 1026943870007279712) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103053766813) (lf 1144046262183510118) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492573) (lf 1153043558988234832) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15503515783) (lf 954870334661230632) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 7822320292945868685340) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1112519962998456388) (lf 6913040483) (lf 6913040483)) (lf 14167680482238421270592)))) (node (node (node (node (lf 1597573) (lf 141303956119745) (lf 1597573) (lf 1597573)) (node (lf 15704998062) (lf 878300895061114926) (lf 15704998062) (lf 15704998062)) (node (lf 125907840344261) (lf 9150611967044938924060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260036) (lf 120955406614536) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 96767761850504) (lf 3473723) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607889) (lf 1008923977362178134) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989319) (lf 1117024660258488360) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 120959433146436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107355) (lf 131952670801960) (lf 12685107355) (lf 12685107355)) (node (lf 15101239449) (lf 1080980471687053376) (lf 15101239449) (lf 15101239449)) (node (lf 16712114405) (lf 8707746005082144538672) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954589) (lf 1026927927625547800) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 1080949682676662296) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 12617932860) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533))) (node (node (node (lf 4764917767) (lf 3326217) (lf 4764917767) (lf 4764917767)) (node (lf 61027123601455) (lf 1008913530995081268) (lf 61027123601455) (lf 61027123601455)) (node (lf 8486466157489772093634) (lf 8486276979910565527582) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6913040457) (lf 8117459179931387346952) (lf 6913040457) (lf 6913040457))) (node (node (lf 10182981059645553131524) (lf 3293509) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 16443220149) (lf 131956697751652) (lf 16443220149) (lf 16443220149)) (node (lf 6107603027) (lf 7896161321232462676012) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719763613) (lf 3473785) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 1008908580776837178) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869907) (lf 9371972920119112007752) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 8191246189211708604484) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454609) (lf 1008913529384468508) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221944865) (lf 6862945485923151052828) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918370892693662) (lf 16577691740) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 69826438225983))) (node (node (node (lf 9740205152083657170950) (lf 3408159) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564847) (lf 1135014320964337722) (lf 1564847) (lf 1564847)) (node (lf 13490512069) (lf 1080990365010149406) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 129752707727386) (lf 7449960547) (lf 7449960547))) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 864774701003046936) (lf 1368215) (lf 1368215)) (node (lf 14295916741) (lf 9372062976718496792620) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 8781541976481743814682) (lf 1007733) (lf 1007733))) (node (node (lf 10805829787) (lf 3211649) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187757) (lf 1144024266179592264) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810525) (lf 9150621006130030886998) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1071965570347958342) (lf 16980599019) (lf 16980599019))) (node (node (lf 125355869667460) (lf 1008913529518686238) (lf 125355869667460) (lf 125355869667460)) (node (lf 141300197744801) (lf 7895990175650529263644) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321437) (lf 999895880608145456) (lf 15101321437) (lf 15101321437)) (lf 9408965512754617893054))) (node (node (node (lf 7379454317793767399556) (lf 3309873) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526737) (lf 1026930679290298440) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925325) (lf 7822320299542938452008) (lf 1925325) (lf 1925325)) (node (lf 1639370194860933164) (lf 11811815472) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 85231410240267290920763402) (lf 3318163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 774706006990356510) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 8265006138411358617658) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 8781532972581023940640) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749213) (lf 16107307019) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 1135030261064368224) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218653) (lf 9127223304) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 9445795937305731367006) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3825606697) (lf 1035935127954047016) (lf 3825606697) (lf 3825606697)) (node (lf 9445602263833815416992) (lf 1080973872201269276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772475619) (lf 120958292295760) (lf 15772475619) (lf 15772475619)) (lf 141304359002337)))) (node (node (node (node (lf 106662426886276) (lf 9482770506747171569856) (lf 106662426886276) (lf 106662426886276)) (node (lf 164933992415277) (lf 954870335063883822) (lf 164933992415277) (lf 164933992415277)) (node (lf 8412670172896167502018) (lf 9150620974244193681436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 140746616209416) (lf 7449927751) (lf 7449927751))) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1117010368419266646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714439) (lf 9372062974519473537064) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538450182222) (lf 140750642741316) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51129505521691) (lf 3309935) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845889723) (lf 900814493138354220) (lf 16845889723) (lf 16845889723)) (node (lf 16711950537) (lf 1117024661869101120) (lf 16711950537) (lf 16711950537)) (node (lf 16980549845) (lf 8191345257408394657840) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910161) (lf 1135014318682636312) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 9371846792941266337816) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424395685918) (lf 13154312260) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3227927) (lf 11208302727) (lf 11208302727)) (node (lf 1360147564766552102) (lf 1116999922052169780) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8486466157489704943750) (lf 8486367051903113101342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912811049) (lf 999873890375827464) (lf 6912811049) (lf 6912811049))) (node (node (lf 5838725143) (lf 3227975) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 131956831207435) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698602707) (lf 8265105209906579554348) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 129757271130206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 990895282853224602) (lf 3219847) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 1135009370343440442) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255168603) (lf 1117024662405972040) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515448) (lf 999906875724660804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8265006124671624773776) (lf 131954482839580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862469153) (lf 8486258964412544385052) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329693) (lf 15839158380) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967))) (node (node (node (lf 84122371432581) (lf 3178785) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583343) (lf 963877535526600768) (lf 16040583343) (lf 16040583343)) (node (lf 110514207752328) (lf 1135039058096914462) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846266603) (lf 103364830920736) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410057) (lf 3359063) (lf 3825410057) (lf 3825410057)) (node (lf 1515577) (lf 837755302262030364) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 1080980470479093806) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 7231916398394055458848) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326807) (lf 107212988088350) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665309) (lf 1144030863249358932) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718556701) (lf 1117024664016584800) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 8781650087062056714310) (lf 17114816731) (lf 17114816731))) (node (node (lf 3154452519) (lf 1116999920575774750) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 1080962877084827676) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 891820490371940420) (lf 15101321377) (lf 15101321377)) (lf 70927023841345))) (node (node (node (lf 11745353873) (lf 3424565) (lf 11745353873) (lf 11745353873)) (node (lf 132503030849705) (lf 131954818703432) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794243) (lf 9150485872852442087464) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 130853695766576) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85232590957989897410068490) (lf 3490145) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 1008893187614048286) (lf 12953526425) (lf 12953526425)) (node (lf 15101255893) (lf 9371846811632964010042) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 990879885126402080) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293663) (lf 138551552508028) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 1135032460087623780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976811344028) (lf 882803942382665736) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672121417788)) (node (node (lf 11879653543) (lf 1135014319756378152) (lf 11879653543) (lf 11879653543)) (node (lf 811075) (lf 8412670146501176623132) (lf 811075) (lf 811075)) (node (lf 6778806341) (lf 135805524607056) (lf 6778806341) (lf 6778806341)) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p37208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427e3338484a13b17742da509b8a8616d284ac261091e398c1db9095127e21d413782352133022c04690978076025a84ac4651222424e33c8ea6a123150c3e285d90b693cc610c9091211e3cc2848c21904363d84847c25b0cce0842846c71f0f4d422e0958564a113115425950878076023c043508588ca3a9c33c8915123a227c488893f10ea124c24a848f1d523a1475283b904de08d40468019210604648428ea3024a41f4727508582321ebc0908e4ea1070d44840c30b20ff199c10b507d8a9e04427aec4651eba3cb410d8678a0f712cc139907790ee234a83ac7390e6a16e2830c7390e6a16ba77cc2cd0df218b2485c90b08210c7e77c831f20c2011c239847120e93be618f84871df2124c75b431fa0c2124c18f85cf20ee3a6283cc251011141de2dd847508e213dc2d881631cc10c7e18f8e9ea0b7058c82f4ef9a0c20c7c24985570b9241dc77c905aa0ef11cc23880471d8641d622b8fd4a0c30c7c24890610b923aaa830c49120ee3a4a77bc31702250c7e18f8ef720c2124424a85bb08ea11c483b85cb1cc641d47545077890e124475150619dee12447494851923a214277bc31f092a16ec23a84711dee121c74e87c509ee16ba77bc31f09ee0c7c2dd847508e611c42d885af0f8a418424a8ef6a0eb058c839c7c50b6941c601580728f131e243ca86fca0df010422c8fc4a0cb24f44259032a0c3115c0238438a0b3089c0eb431f8922124c24a905920c20c7c0238ea4887708b414c431f863e3a9220ec25104210c7e2dd847308e2115c21c843b0e7213cc27d831f083a140c26f8ec10c4a18a483586fd0f7e0f5c41186ab20c941b633c891711dd41967c5815720c90f5e1eb83e905b941ae2399069855a007a832c4730dea029c00f431f8b763b04239847108ae10e427d84f30e7210ec3128629063e0ab4831c02d003d0c7e23b847120c641943a2874105ba1bf418f906784b21afa18fc47708ea201c18f8764a0cb14c407682dd07ae208c355904f1f15418e3df87c70dfa0b743a080ed0a61418624990610b9639a2830c4871d6d417e12d808ca0bb2094357881ea0ab096c0444ef9892216ec23a84710b92172c79d90551df1416e7a885c91e8d21de47b8876a0b3124c74c505782ae044277bcf4b0b96058c77b505589ee414e0b185b0a0a3235447884ad08c6158a7d9c48b1f65413e0ae816105b941362e584b2922f23dc48b45b7805a10922d9c5b708f616ca356c47d090616c2353c6ad0d4e12127f8c735074e3fc23e9c7350fa5412e015845d08494126182820aa08f0aa417c82b8a08b176c2c0504391622332807c3a107dd20ce49688329297403c4a55041927e244281fc3a110060fd2187c2a501ea0c3a81ec2a5061d25364a6894aa0773fcc1e147478e660c143a3503985a60fd281bc1af07e540d60d583f2a067027407c48b1927e22c2818cfd1082140be479893d119522ae45588ad129121fe49a887e91232534448502d83d218ba276c0bf096a13b2815c7350b461f4c16984fca0531ccc3a3502781d601ba7f6c7331fd9409627b85b0a04703ac0de502189aa1bf280fc71d0d021e9280ec39f07e9406e39983051fd9406617e83a105260fba46fd00f11bd3f1e15f8fc710b122160968e52905720ac44250178e6a1d543e748d9928a236280ace631cc2110c732501385520dac17a87210571404639b8ff4a01f253449748679242219a806c8a7126724d4499500b8e3a1ea2804c0e1105224e2803c7550f4d24de4338921126d401615482f50571400e43e8930a0030a3c36a4fff8246391a7fec93f10c13fee39087a89ff320ac4554fef9fde0382422c93510893fde39987171fea0b143a349238e661c6c17d8746905b20b449186dc9feb17cc3174ff3914a21f64a2887c9fe31d843e94887905a221c15f4fef908a24d44534fed8e2a1d1a7f5c6f505b93fa63aa86fc9fcf110c6c0484781aa0b72414c829108d3f9615587350ec21bf27f1c38f1fc31d3c186c2a506193f7e4a688de9fbb1d543e84fa18cc2084241dc91d10751ebe2a481108f571ebc37087aa87ef0e241e482bf1f42228a1f9c3f705860fca7edcd1f1ae21f7c6b94fd98e46185a7ebc80507421f4a1f3c30304150f561f383d505b93f5627b84389fa73ee4301890b916e192c413c82712153f464898fcf925a22ca7e6c2fd04163f2e16883ee89df1cc42774fc9847a0afc438c8711f8f24d44454fc5880610ea439c92110e53f0e0f486309f8307b42f9862c9f7f021c044807100de03441d483031f1d3eb62268fac9f7b091c35e4fbb83f209b27dcc3f90c0600942084fb78c0619da7dac91d11d93ece33084849f63152c37e4faf862a05640874fad806a014a7d5c24501113ea617f83f49f4f1b744708fa5928a249245dc93d11753e8e15982bf10f63e864a688869f3f14d42ce4f9d81ba062a7c8c3ad0eaa3e427cdc0e305b93e6649e884a9f2f1564385877c91ff240447f4f95870e0a94195830c9f2712d42754f918e6a169c3fb87d29f1f1cdc0f482dc9f1b0e9c3b083249f17129c0464f898396007a7c3c38b02fe0f227c2c7350d6e3e0e0f686329f0335ac31c8c969eff18dc69f4ce785ce0bb46734f7d89fa032429841a5834a050a6abc72f0e62355a66dc3870712336a7bdc049087d3de6170832907852e7617082eb1739) (ReplayFast.packedGroup 6 0x3adc0928e5499431d7c3e94c9d8eee19e2644cc9d19121f8465050838bf60762833c25705b940ce3e39066864b0aac1d283249ee33dc408e812b1ca53fd612d8f8a9ee3399c0928e469da31ddc5a446658de2199431786c09c0b17342b248b385560c9244fc3b704dd12a633586fc88c312a42488e8708c212a424b8491113e058c757489f8952118476884970922227c4598911825a3ab2459c8b31d5e3ac4247854321223ad4438848f08ca1dc433c8919122221e6450887892230464438826f046a023400c811102423942459c3b9091e3abc7028ead1d6a0494849854f1ca1227e25484911d6212a445989111da221c42328ff5113d244624884971d5e1244768848f21223ac443884651ee2227e33c8911122a24fc48e8875113e420a7b8c4910ee23ad2459c48f08c2421c25484911c2a12a424884971d5e12a4768849110e23dc41dc83af1fea3ac423084a90922123c23284630cf224444898915127e24b448e8831121222cc4768ead0ace131c75a85e10f8a424c23f84750a9a40cc3d6871d03f211347dc8fad1d2a00842135033903e1cec0fc844d1f723eb43278e95004242127fac4911fea1ddc7584ff589223ab27b8c49709223abc1dc84911c0b123c8488eb49b5b12e437e492583f23eb2230c4a909221184743485b924a1b72425c0af03111186254849709223abc25484911d6212a424884611cca119410d885b028a05ac75687770cf2243c49e884b2065216e254849109323acc130848f04b64262233c90110b51186254846109223ac424884990b76434c2ec8e65076e098424784650436119c0a2816b1d6a1dc433c8911127e2184797811d1ca1119e1f99099024e096c7b886d10ee22fac2bb8d2088c312a4230846690e308648474467a1a612442a18e651d620edc2488465043621c40a2816b1d6a1dc433c890f1222245449e893f123a212c43a889f04e609bc6d68e51023a077c24c846708c60d441a982a505c60e3c07c809f047d21c610d83b704c21264248848f08ca42642da823510e21dc433c8911127e429a438cf711c0a1abc7fa4461895212442308eb0847f0afc438823ea187430c37e508384de08d4841446189521184869c49709223aba230c4a90436119486986791da2244449f88750922123c23090910f0e05bc0b58e65076e09bc6d58235064a41fa819ce51023a40ca768c49909223aca230c4a9093212442308ed0a1ab17ec33b50d38952434c3b38499092e12447578ed184c2123c7688eb2a1a7125c2488eaf08c3121c10d84990922123c233846508c611847328eb31d2a42440a2816b1ca2047422286031f6e243c489893d125a212c45980f9000a1042868c563219f429446650cd922224fc46645b7880216da768d09102de3b427fac25b0cce085c84c86bf02d63e32254c4a91d0920e62438ff480b324fc41c405780b2000402b50cb85a60fb2818cfb70c0640c27fac4011fea15ea864c3ad0fa53fd627084d91fe9431e0118e1291fb24cc47e50c5909624f445748e3926a238a861c4070cd21212860c66b0cd21bf285fc84b127a217a7b0c25b1ec142763e2909ca08b150c8224865914221927fac66309093b462a185d90f8a15ec2d787390972140c26e881f07da0b041628663090a101c317825b0d81198e33286630df912a676884a91fe9428e22a90a2a127058c8394ff59d4e1ddc7514f2f876e0632254ced10952424c75084951e5e1dc47534f2f891e058c2a18eab20e63aa2254c4a921253cb6200802b08ba108a254cea11d4e3b443b8849509521d9c24785431d563aa42ec90911fea1602254d0931e5a3a8479784a8a17b0c2c10b44a99da211d43b390bd15da398c130848f076e2b841f98819100615fc57385af0952140457150bd892a123c7548ff521413cb68498ea11e5a3a9a85dc235028a0232796c49504c23cbc04b803b090e3cb47545093a1263a8285ccf5f1eae126c7aa4f5f892a124c7af4ff582d604e2796cf2d217205140b58ff508ca3edc74950b9891e417a85bc01d090942d62a78112a0e7178483950b38eb6085a858c9a3033e26b2857c4070df9227649f889ca15b0bfc1f650ab8b7e159284ac2fd07dd41961eb81c09feb42547274fbb8906085a7aec2351f753cc626385669e5f049c7314ed19da23a82796c21b1d4d3bae26d857c9da33fd40a28493092a3b440b181571ebe3cb47ae8ed5121e24f4425846708c6419409080fa9daf096c83f4ed19fea051424a8f3109263b5c7968f2f1dd605ac76884650cf2243c49e884b2153046c819c46708c640ca76bced72127124c7524863923a218a76bc4951e623fd40a2816b1dae424c73150a790ea09ba849cff5028a12547989093023a393a849ce4f08ca424c84ac46708c6425448750a5927e23aa84ac93d109603ec832c25b21013d8633386be9dfb03740c44ed7892a119c23284631ec23bf476b8679023a419448750858bf6109a7face85091e42548438e13092642147fa8ea4a143096c0455085892a3cc48428eaa9feb12542498f31210a425485085e1092a123c75487c50b6a16cc23f84750906153c39c8ff51d4d428e0fc80529feb123c23284630cf2244c48a8ea31c9e24b448e8125116623b42b38565098e12a412d808d0d82004c0228ff51f72109c74950a1891e3aa475590911d49425624a8f312129)) (q (ReplayFast.packedGroup 6 0x47162a18fb2a387126c44551c193da190c54051bf84ba097c16e51bd8cc208a48c451bba2ea46228dcc30b01ed419e1299066a29317048a451b791361b728dac1492367150407c51b18bc615ea8d7c25f213146b6021804505b946ae01684750aa6154488d8426a1cb05a487251a98942100c7d950bfa17e062a8c1c4032305469e02582dca34b13c426251a381ba2b528d0c833233f0374028519d82c61294843519b811e129c77c904f210d46660479197807641562539054a32b126430f842ca327197c32e86fca313122c8c4519183a6075c30882b8a31f197c32e914ca31b19045e1518b8802122424251898d261a5c3cb86d2a30f154c1918114a30b089434950db8912436a8c1c65b2219436e30990daa30308a40eb517f8a8e1524459517d8cc20894108517b81da070a8bcc157011945de2a886fca2eb096c88e50dd8f3a1e2c85c90dd0df945ce1148692a2e300b43099104a27b08a489e516f891211643099110a2db1334207516b85ee1c9c15c5169805a184c2135167904a208c8b2c7550fad458e0448193011945861d387610fad40ce24c9032a2bf17cc316515d846a09b28adc08700860b728acc85108dd455e0fc845300a644542075155840e454e075806ca2a312942da514f848a447289ec02d0c26198489e81db03ae0bdc15c514d89ae137c37e514b8a7603f28a4c5350ac53e6e0748f9aa28f11048135145917622ba8a1c8bb0861450611a911ca27f0e8c459513d8912183c34b871f084d44ee38f87a8a27321e41365137897a029a89ac7c50b5d44ce04e812301f11d8e3b18324819f0b7406580cf003d44c639184e2a25f22c47dc512da22a1042895c09d01f144a64748562a24f177c2d851258942011c11a808ca247226c4aa51218cf211ac2b2511b8c1a185437e49358a9e24d2877c4cd082943b648f86a080233e6429d801101f1434e4448950a1273e6429d80fd0023004444550918a7641ce04e80fca067187c2184fd5808e417a7e9c49f08713efe0498251094e022a7c9c8ab0ef93dfe250804701193df62ed8543094616d27bcc4a1008e021a7b0c0410806442a485c3f912153d7e01d8fbe8ccb1ba43324ed98e723df24acc49121dd251624890ec9287114c7e9493f8442446a49ec4a7206524d62519072925b129c84944ed8e6213b2495c49d1fa9103e1fc840e88270fe4209441587f21052206c3f9081910461fc841089d71cc427549298e623e4a39fc72b0e7d1ef639687bc8f731cb43dc47bb8e5a1eea188c2a5062103fe03c80fe81ef01e407b40fd80f203f207dc07901f510b61fd842c88630fec21849278c6a3dfa07cc07901f10ace15182b2885f0fec2174921870e3de246dc8db1db1246e2538f609203129486948db89223d7a456c4a32121226e456889a90bb22b442e4849915a2122462c9351189222649a8888914324d446d48539142214a41ec8a1107917c649f85f0911b24fc44648e59202239246ec90111b92156480885490db2484436485b928a216a482c9451285224e4a2889291ef23dc4ac40c1925a030245fc92d117d222e49e888a91e724f448d48c9927a23ca36ec92b0db9231e49486dc918b249c36e45f1920a17c2237c8c908dd230e463846e911b2314237488b918611ba15fc88d057d222644582be907f222415f40c1907e030287ac3f908a6180c01290f4a22300ac211504b8802412a816c73720593f7639a8fdca033200c80c4fd78e6a3f5a7e0c7371f813f0e39b8fc29f73114c7dc443f880610fa21bc403086d3dee2018f7a8f9f1cd43e74b9d85da2e723ebc7350fad1f4639a87d0898b10142624421880210823eac7350fa9029e15680a685730aa415c462f8e6e18ba7c1c7371f0518ce39b86328c571cdc315462d8e6e18b2318c7370c6110f6201843c8873100c21c45f9880e17e220fc401083d109e2008426884b100421244238802108a27ec73909f9439e20091109df3129c87346ef8dde3be288fc807203544761148fa09aaf1cac6ab511b812609140ab808b08fa084288cc0931f57011c2508faaa22f08841085115916220c2889c22103ad4446016848709c21854213510f8bca3baa886c49f090942e62a390b8a21700a400f4eeb890e3baa812c49d20494426238847b0af9441e12481f08f5f024c0ab87af037e006405083d307ca021412482dc923f23dc48f5105890e100426d8426a2070884122820f042211f4335832501151a8e3d986a2a0a712942a185db20a541e62539078a20300ac243840109b6117421050ff8eb6085287dc03d21f543f6014820703ad43ee01f82dca1f3194c35150f788ba383a87ac41121e73f4433b4837914220da878c1330f5d43be22484aea1db112c25740778b8612c203ac075002601da875c401090e136c0168420883b199c20e50e98eee15927d2c2bf0dba3e9444450e7808a097404450e582ce0b7285cc5450df93b6685c849709323db2447c2bf115a223a426c93f10993b2e76c812502563b2a76cceff023a3b62871c669042d3ff616e804504a60232475c56503223ff447550d38a9e05ac86950e19cbe392c08f8e88a1bf07e402b4b49877e1dbc5a450dd880a121286dc401005a108a794cf250ede3ca286cc2171f1b0aac7c6491d94c229b43f08a6891db23b448e88b4a1af1abc83f50d38222429e00c8086a10b) (q (ReplayFast.packedGroup 6 0x704021804507ad4c267e0841ea60f058c7bc53058806115c49553038a8647ee24591faa60302fc49452ff8e961ee28d3c2e70e7d012602491a6a5fb019418192f925f70b5c10552f980ca0c0c07852098a8612742d7509585224252028d20900a14bde76c8526a5eb00cc44352f391a212b2978c28104214436201910c847f00cc11f52ef8bde3e92976c047094210e2975c2ff07e14ba657792e795d2190c56d50b7a16e0452972c45109594b8e2438426a5c30a2c1f94efd828a3bf296ec44f095d4b6e243841ea5ab2d345ac840b16dd4b363d187a10c2d4afe382873ea47715c438f87a4a45b169c1d687d4a4531cac17980bb1111442e88d8627805a109a12ac22f247506fe09b837e81c74b343cd879325c24b6c7cd922d2452120c23d80e30ff2203c95186bb0d7e42e431385f30c4a09541f3845f252d038e91492cd0f361e4c885856f0ada4b6c7cd922d0a8a15242a1847b037e038c12d92bf25ba023485c8625018e4b52885c5490ec63b5a071c0e300b6029c88552e18a92120c23d82470d8e41fc7c686bea5ab13f422f8526a25b009489692d4a59b48b424192cd07c6417496fc22704214b3691685490a8e4b3476b52db89b64b6a96ec549090611ec83f8f8d0d81030e06380c3003d4b6e7cd85450a8e11d401684272236096c95f52d988ae43aa96bd04309594b56228802500a148b6399874124520c1c2a4848308f6039428e8f9b21724b4c8df90e31f1a1afc40392d30a92151c241847b08ea11fc916857ea5a704dc968c79b0afd3e6e1558ed684b308a430b425584aa09647cd510b88fe442a967c85111a14b367c69257103d4b2e301844f08214b26361923aa58f08a410a52c58e721ccc2955115a22a3eb2961c0cd003d4b06413864ca45311ec23f8475090615242a39229026e48b612d9163245a004c023803b008a41fc7c688b30d820b0c808862f04164af60ec86e3057148a6914822725794afe241847b0e6e1cd436052bd84b6120c10852bb920a253a95cc4dd21714ade2c68928a56b253447d52b387520e9483f52b184421072715c34b19fa38ac2228e3499fb114c2268f328697113c22484551c510cce1a5833319f94abe82184aea55b009c207529b895e009c9375297a5364a5a955c82b12914aa631e8c1c9a1718f468552a791222502952c491095d4a8e241847b25431cdc39a86baa53f086410a5157804a455a91fc451247d4a766118bdf066a2f8294dd29b192e19146b4529b8c8e19046475299a1f601ca94bcc7d1a66190c69f5295802a004c06a529389fa10d429852298a8e152412d9229037a495c76b528f88064a3a948c653092a222a2cfc14509ca167a947c04712553f560b18fd4a4ef49dc221928d919a22c48b6528b8a6a124c44645858a0610e22bfc57f08ea1612944c4830216085a943c31d06461f42942c06f00e207948e345699f6a15a2941c54f02b616c27afc02b08b23d7a940d091016e0cd42b351338a7644ca93fc661042949f6476856691e3214c478527b881e49e64768562a4ef110c900527588ee49ce18b8214a4e300d4217526fa086103a936c317022949ae22d80730a2210e234cc92303a51a4634884770d3149a6355926783da18b2932c0bb02fa0382931c7570eb21212930c3970f75497e12f8161011549760a580d90315496e200848709091fde3aa87f70f4949663a9903ca4af0e6c45952558e16157c3be5253835e0da41f85251808e1284044524f8e961eea926c7f507561abc7ee524b8eb622cc1d1911ca4931f7c69dc38d078934d635487d49a630e2c1e24c7f86ee411a63dc103064931e66988c7f18f618d463c4d319a6a190c31e8d309a6b34ec31c8d34a48f124c255902f0b3149161c592438fd20bb439f9241a01a0f1291fcfb921ea3f3c232923d919e12ba91dc65b0d2948e63aa87d2a15714d485552378a8648d62518484921b214c4865233894e1af2918c495095d230e1fd88c2a45f16f4255522d848a199c2538fbf090a055c914522b806a489c81952298ec641fa881c93f2205489e45d88cb128948961d687d6a447172425551fb8bc647ea910c7670af5487e32887670d294876445890f0cf1486e23e92198d5a16bc1d687d0a42f024c0b181c08f5f04cc3d752158a8647ca909c1330a9215f2908c4830af9483e2ec9134a33f008c8cf520d89aa13748c9520b8b7615ea904d1ff0959481e07680e505b944d62519134a40b12940b18086a407222c46552018b9612b2461d0330ca6230a8ffc83711a947f63e285b2a3db47b421851fb8f2e15ea8fcc613045e109c8c78692a3ef22fc46751f5a19e15a28f9c4a50b6147c629d888ca3df058c7df515182c645428d0c023006a25648d088cea3db18e47d6503187f240c28f5c75b11653f261c78fc8a3d320dc02951e782da021a8e7c54d239d4796447893a918722fc46151e389f610e28f0c45b1ebf12840208fc51ebe10e28efc0410806116c49551dd899a45b44769148a3b7166c46488e8a3b322d445c883b106e475e05a800b00a146d604e91b4a3ab1d841d387d0a2db009c8b64fc78aa615448ea41539f8e054a8eac6090c1e1bf28e9c035004611348cf91d1905e22ec81951cf8cd612128e6c4db08ae10828e5c5d70af547267cc91b48cef194c33b51c781de039c16e51298a7646d42e08f992251) (ReplayFast.packedGroup 6 0x3bc1cf83eca897096c83f9099020e4acc0b84ccd8052423c367933303ae3334100820904364d7c74353338be6457c30b8725266551261d2810702e1511e22794469c6b11142298e34a88f1114750544588a63852a21d2b90afa1e8485c52b98b024ae42bf5441807600a4834543f83a2007aa1ec01503ad50ee15481daa3cf010c8f354398e6a1ce40b185b8a86f117c53f54358806117c4b5543388ea120c34a54318e6e1ce4023843ea85f055c0895279899a49e48b6542d812609340b08084a18b45b486291329ee712542498f72a85708c43d18690a30b19848c254298b4e16ac2954f0d8b7a172478654278e6e10faa12c23126ed4fa623893e8a84712542555421893249c2a0fc491283b00d48f6541ba7c64e9aa0cc493282f1504445541581ba467c00580b2a7ef08149fb54138a82052407d54118cc20914109540f855a0aac08a540d8b8a173c7ba540b888612baa04c20900d9501e3929046a2ef154c8bb513f842a44fc108524b83b6492c34b53238b8a4c8aa02c40f2807410c259540188ea120c34b53ff919a4c929fec4a502c6022a9fdc01703a54fe6252808ca7ef0ad40ea53f588e211f434b515ba09e456a9f9c2fd1f1d4fc606584c4a7df1ce406882dca6fb0bd49be43d587aa0a6a822c48b0f4604dc82246a389361a8a9f6c7b3171d22ae3ef88aaa12701e4849401180f200427f7c17b1fdd4e4e3f49392a25b1144896526b808249aa922c701248948ae22a922aa253047c89453998e124e620b2c5e102c933f622a8cfc81c7179c07151038126440a929c2f524a517c61ff85f0a1df009c87753bf84564efa975c39f25d51c1e1738706a66700a4999538f871a4e3a9bfc39326fd49ce1139272a5a7179c969524b86c2492a92cc39324b1497e253925ea34b152c8d2493582b624d2848c123212143ce8798410a6f30da49bc52c78cc24b1a9f5c6690bf131fe3908c7ea7d311f434a53e7a7c612ba9bbc48b26ed4f962229032a7c7410c20853e1893a100c8e253df8a9204cc2c053dd877e09ba9edc7a327854f66227841127af410c91853d58cc21a529e9c44f24614f4629a859aa79f40bc2ce514b8e4a185a495c40312550a9e15382a522954f362e484b0a797172c2b153c981ba02ca9e3d28d24014f16248844b2621472e2a191caa787152409a8582a3bb04a48ee4faf82623eba9e0c15b2781090e11183130486083a9e0c54f026204429dfc6610626084a9ded1c700e5409e01d808f204d4eee30f8b82a59f4e9c9679050a77311ec04353b7a24616722b5c56b090948be249922ea76b13dc82953b38a6a15928f4c82d12821df2857c405215d46d60fc91e91f71414608d91b4907b172c2288025099a03740949051106e20f48eb53b188aa2d429d7c04726094eb61fd8535092e222a9d5c5a70fa54ea622688c2a21f1524099910ea74f171425952f38ac6124c7da92f2a74b024c9835169891245a28e6c02b08b210823b1c4872399042e0858762a3d347a445c51c38a6a470a9d1c44d2065199633288b2a5d7066c97553a1893a128c315512387261d4c18691230f754e7e201804b003d1ae627c85b08837106c30b848b09c51ace35986b9090922ae3a588ab24914e5e3a7877ca1c31c249cb4f719ee243829cec58f26014e6e3939046a7330d2415953978ce61d3c19c877aa72b0bcc95f4fef81760bac7f78d30a7270bb4380832f0e9e0f14455c8ab0ef51c1e38382b2a34f1c1c8d3539187561f529c7c7df271b1d2c3de538b8e7e1df49c4c90512614e1e0ee8888a4871c0492153858f12207a9c1d32f0d254e063cd8580a6ff1d4c3de42558d8a09529bec39f07e10bee17d82b8a6f708cc34b53798e4e40129bbc7a30d294dd64b8801ea01f0c043ff900ea50b0ea494253738f6213942d741658f9205942da53718e2e1d1a9b7c64116e94db61b683f2a6d70ee43b987eea6d307040a29132a6cf00a415a820903a54d962a4926ca6c710fc2808fc4a6c31e8437e4ef78a9204d477b535f85ba419c189820e813f027c05d80f8a5eb00c497a535d808e007a9adc4fb0c520b729acc6fd0cc6101c91b53578b9612c29aac4810d814d4e46a88651f3b04a47ce533987724ce28ffc035089647fa9a8c4a1008e3de421c814509ca166a8ffd1ff12894c560a29314a69f233c41980dd00ad4d3633386c0a65b011c469932d123e11ac34f534b89ee4822867d0cf0ac94d26240801ea407480c25553478e36411a9a2c01303ad4d0e0208fc4a6832dd43238b14a67f17cc315533d894e1b0299dc0d70b7607028ffd1ff00a5474601a844d23a23eb299cc77306a10556050815502214cde0958f2ea66b0864108509d89464272999c20103a54cc6119866124e54cbe308860b0df94cb625088d31196247c464859d0b320514272808d087e08d430c86a4a65706b40cb8f78a65302340d08088a64f058c27b808d087e16cc11a86190f621a92992c5bd2647124c258431f895e0c7c259532187c60f7c369531f80561092911c49522da410c911488f854a0e44447531d894e011c3128fc4a3db009446688cb119e22c445d883323da104298dc495096142de2a9831b216d4c6622792af25954c5e1db8272a62b14ec08f80f8a1d304ac2e0853521d14c4e0128451081d4c4601a8430a61f1d9c33a530d881e23b42b0530b810e)))) (q (q (ReplayFast.packedGroup 6 0x3aa4956c49123db00d47db512b818244ac84051af80f25062895c0051c3a426624a91ae8183001404b88790182382c12d84a724a20224731802f128a12448f640c184b6001404b84a710f249440449099005e423c83f8219044e118425788cf1066467c46a8865119a22c444e830b028a03047075081800a386c73e8e6b10f242047629231119e20cc879c0dd21bd0ad611382b503b542062538e7d000a386c04b887904b6423c0449251044e00bc75384611f6f47b44a24005800a36bc002943110f20fe46c78dc31b521244a0588cd11a6232c458891f199a371c32990811b76505c6c58fb728a608d43518dcb278e4ab46db84c725a13ede2488d93281623348208d9904363eda840cdc31b8e194ca188da90922129484090750a66153c44580791b1542062528dc7286236a42488dc31b1e1cd439c816b1b1601e4a2c92911b6e14cc2eb85ae999b129c39a873704b64d32002c005199a39da08ec34f0239360e04c9080999b0014a3d803b10f23334250845b23be3f147578d831d66126c759861921e533360028ea128f621e48958eaf199a482e9058eb2a1db187c876520b892e51f2666c0290076096c7c581450c06129c7578dab1cca009c8ee84111d5a22dc45788b5122e3e6443190511ca2423c83f854902ce514c10c8323199a3a1c33d8473215e049c797876709ba482a895c0051d4251ec43c912b28fe3acaa40c37303b151fe24c947d8c3e43ce01390ed8c06194c20890f3121622dc13190eca2570014732947b007621e43018027082222bc7cc825b211e3e2c10c814502d643cc728846b225551ee0028eb0a8f314ec9485477873e0db41f654698142007a8a1c2a903b1231e2e58f1e913f185c3d686030eee2aea3a6c027099a50121d9c4af06a741dc13643339716063631e8b82823b01b48e382a90dce1be430b81d881b300ec7fa4005800a21e406c8ec52462232c45d88d3123e21dc46688b1113a21341998ea7092236f46e086cf0c3e4f948ca8001001600dc01c8411081e17fc30284b5023a08d412986a10d4a18c432c88c711ca4adc0c6411d9d4e3b1430f86cf1cfa39ac6de8dc1023a426423e84a50422085c75f8219044e45842e28e8d076e4c5c0c6826f03ee18c411b883f058a0b4442d83ed0f6a348a08ec5fb1d4e3b1430f80291cd600ec08e8ebf0b8a0634318862b05ae101c871801f020e0b440b8418d9a722e0c6ae80690a3e324c3218f80823b05140148dbd1b8236fc0b6816f02d60d3c72b81d703b2086411382af1d1a0edc98b811d04de0d4c0fb80f9046e1d347d240d984b603620a6c3b3029a0634056818e869f082410082dc81b3001473583331d4e00ec43c8e7d12b2235443288cd116222747c58145211e41fc10c822706163a34060c3b7069d026e04d803701b213a4060484b818a0b721a7d2ad024e212c1a7440d8436227a002c005066639d42488879081a08d412d94691cfd1036301803b28ee39fc2538f8b211e199c4ac914320fe086411388cd0c3239c482088b10d7a1b0433d840d0daa1fd43df8777098e200463d857f1cf151de30f91438922256498c88cb0002450aa3ac61f1a7151be0b58e68800b0ccc00294731cc551a6329861f0d42247ca345449811211e423e84a5003e085c04280cb81965122a34c8d328150016199800528e6180c12d94691d5100160029099091e46baa33c14928cd0016199887928de17140029473892246be0139318800b0514014803b08123694752816b1c9e001410c821b235e3a12002c005119a12bc91884611d5251c6113908e800b410442688b11f6e4b2c2358651000a42f685e80fea8df21e42599463919a22c4a3153338bf6009c20851af8422423c9b384812666007a199c3331cd6128401d887908b6477c21c8fc51d7e139430c84930b8a4e9c46588c922b2395c8d78ec5265a1ecc76386cf1a5a178c8ee8eb8a35f128401d845b1f8a18a421c84fb0806510401491af00e608247c790e528c951b62d5881ea8d709bc892c14522494cce01d816f02da0b74833820103e24ccca1e5469804e4f62a33c11d1e5d519612f8f7e86670ccc45b9463804e4b2a199c91710f2360c201802908b6128401d8fc5087213cc27d84090d9e007c3018d331f824ccc0e785f31efe0864113825919da029c08381010cee3a3c38e833317ed36166c28f7f073e0eb440f4d8587560e7440f4d83880600a422d84a1007610e427d91df199921e643c94632862360c6c284471be5360e22884431b0550c62509430a8c721e439b8739088200ec21e9461889e11146f94c9d84363272853c4a502d6429c08b512b823644aa840d08101fd21e643c844f1b55517e2dc850b0b694876329921ca8bb0efc2e3818ca5a304d42f192d0a8b7439403f81f0a8b301e429d935728af4a444655455a6ae00444655453862e089c10751af81de471c87291aea2b305242a0859aa1d301e42a0915920a141b6874877720d95146449883ea89f04a42669148a89b178c95c541780f2505a43cc8790942511a43cc44f10f25112a25c6170e4a074a43cd447089e1024758860310f149ae18b8170999b512c00f48798882477c7578047087213ec7588e771cca3f1430c80291ec2333410c82271d0e0edca2586cf1d66126c3298677121e246447988790d4209cc11a81f30c8e4264039926b1a3e) (ReplayFast.packedGroup 6 0x4b76a0b92ad915e3ee291ec0a91d6239dc00291b5222a385290ed273062e04c42418112a1f31264829854309ca16d4a1087b11182247c87c520ba7823a1c7e8c65322da3f4464e51ed815200147588e77236a250e70a8943222b3a840128fb903f244524a1c4a703f2250c12d86191efe199c847907f044e1b040ab8f8ca36b00ec8ce808f204e3abc22d8ea120aa482a8ccc6530d4144be2de88eda2da23b482f50bda14a417a832c4e5028a4f4282fc53b099a048c2b1505b8bd24192332cf8d0cc93f5639c87350b65242610d91d8918b004c82a474d8c3e2b02054c44f015239f4002874d25a2123c24a8491092639fc73a8fd51cf51d3605480051c1a1d3473c919d291a39ea45fc61f0c951d3600280a91cfa38348ce8e7b092612bc8cc8e7f0ca6467473d8d911b260fe446594171c9204cca4844658b9212ca08ec25b1efd02a608e8025000a02a43a68465005e46d2232c005023a02a43a68025117e123c24a8491092611947608ea909ee5222232c49308ca44bc41888cd121212cc46285c9004a3ee430181f9247e22dc45a864f00a6015c10d891710760bcc00586750eea15742ac873f126221f415980b6918b10bc75b48bf823a001405492d10e9921ae3bb81250ac91d3675c874d008e4ab4753474d8e9a123c24a849109263b147538ebf09ee058c2ef85b3087e1adc046474da91a3afc25281630bbe02348f68ea709ee16cc21f92dd0d6e234c762891f264d02a608e800501524b4424a849109261d3476093b51d511d36438923e81531d3475f80a9008e3a9c24991ec81f33e3483f40a9804a1d3475f8493095e233445884110bf64c4c38788cf1066234c43b884d119636f46e08dbf1b860fe426580a91d8a22fc11a80f910d6505c72b81330a920554a1790f1041a0054a1e906705ee076a435c6570cb2216c46281f910d6015c029826d04e2037c06d8033043e0ec441f40f9828a055c72b8541013a03e405690de917f124c1fc88bf1efe507c75348bf919a2134465814502ae395ca0b8541013a194485e40a98e9a3afc24984af119a22c498988cf1066213425381f900ae02b4054905f028a055c8d98e568e9b414c27284f71d4e124493888bf247910be252905a823b0474002842f1c2e45b47e788cf245e1d3425792311c3216ec2e484911c3a058c70f8e130f8a13dc2d94d558ff23f7244fc15721e11bee10d921c885f001408e8e1b004e10bca458e18885f1794252816320a6150c2da84e509ee1ec470984912816234c465891f117610bc017808d046a096c87c8e1c87070e0c106837c84d74e6c15c87210afd03a601480e92811047608e80051aaa00a4813845b04d6118400280eb113e526437d489f88121b9c37a86f92882365c44f8db28df700ec047802900da0824100904f210e021423c94630df551f61ce83ee8df706ec0e08141073a51a416e426b8076001404780eb005201b4104902708b63554204826b09265264a3e86fb0dce1be4a208db309c6185c30184cd1515526620487390dbe1bac37687331b6e185c271852b099a180c2f486d51a9151f601d808f005201b41048201209e421c23e947d28c716eca3184aaa8fb06ec0e090ed86b20db410a426ba33a3a94248947c82bb1ccc297411d800a3554014902708b60474230802702ba086c014902708b600ec047949904d60aac6d290ed1dae3712a4ccda921da41546e3426b8076023c075802900da082410081f30bca413c04281c1046a0ebc135887511624b2aa3ed19d1b763a946dc8027233643b4760415d8076023c075802900da0824813845b1d0a36646cb919b28fa3a3a08ec03b000a023c075802900da08042f2919d081204dc0dd81c302c205740ab83e30daa5264301811d0b862ab46ad94411f12524437680a6823b00a46e58dc9023952660148dbb1b720472a46c5bd092652326aac005233a3afc2498dbf1b86023c01d802901d6409c6aa806d08b63ae410082091d4e16f4827919b095602147628fc30d9e234c46582350c3e247c45d8c57292f1a942cb842c9aab00a48ce8ebf1b7e370c047803b0bca03ac813806d08b608041048ea7209e466c843808503823b147e186cf08f20e7430f834f18ae35742c7801f019a3552a48c029011e00ec2f280eb037601b40b0815d069d47663bb867a9207194c818485d87723c1204fd16d116a3ed441d88af1f321334091809d0a76431484880b50ac6159c04f83910ede05442e9885d120543ce3298499111521e632984991119030601280dd22da133409491d8800b030443c80051cca524445c88371cee43cc70a5495968e2e3ca49c3a10fa91fc62e687f0a92300140608e151f723ac2a47c495278d523694684aaa6b31e1c3c993588ad345b426681290ad222d2a45c49326311fc61df876f0fe14c5e10d9316a913180c0fc843f0c32242a89ac4f122694f5e9eb916ca8f301e4a3c5487877e1ecc3f75485808e44ae27b843ea243086c3bb86798ca619e2840c21b0eee04ac89040c1800a03047068025210244aca3d8e7ea25703040028e0d2102025c12d92511cea00942489318818303048958e6d000a382ca3f9080a9071edc7d252d1804a4c62895c8792256420406092d128ff0094a3dc49526314d3625a8fa4a5a34b4402384a1269a4e9c760941989ee10fc0fc861912854d3689788cca5a3)) (q (ReplayFast.packedGroup 6 0x223429988d510ca234c48f804709422e8c27b843f0c323f4434f82350f623dfc2d781450b76175c7ce8e969747194c24a8455246223344678833233e003c004888d01ba015c0fd88d510ca234c48f8d9b1b3e3a642e2818f0c3218f47e2843f0a1a143c2838ba2831f171406e84950ca63f4434f83970b2a1ecc97a818b031e228c09383c2a9b751fc48153e582523a5a481c6491d42024470a86531d2a008c2298fb90c06240c45b88af116a22e448b883b106e5294a6d94f91d0e3e6448f950127ca3abaa80c047094213dc2a185d7204a10fc2d7814502d618643d88e5121521a7a9f2d05127c9536e0118127069250529f2d4c51ca14b2e87282dd049a023290ccfc3267e075a8fac75b0f51474ea6d88c0a28b4a2c466922ea20b45149d146498122192473291d31c2909ae17c826aa1a700b4882503388fa175c27892188c9312640489033088648ac7058d771af6009c30f914f1c36194c30192cb121622dc4578fcf122e247c41388bb119e529434f86a10c924f949d387db072e1d2c3de81df05e200dc86951f38a9e05ac8f95033812254049158e11089247d470d8449005a35e46be903328464e9c2dd85cf0b96386470f8e17094a150c24384db1dd6496c97191cb0f361d5c09c911b014a4692819c6530c3e12641fd88cd11a6232c426891f11761a7c81991950f62002427288790a66164c70c84a50b5e16e42eb814502d6385c8998e08a3eb35e46be822f0c2645a424484c709b6463c70b86970252172c8fa5501812248ac7055221890e439c01692e30bf6183433a90b9244147d6a11876723e94d862459360a61f17ec98753a3806a4e8a874d0e91ca153fe046827d010d16760a490510a821672a7ec6612315471625291c4a9f7472c8d2878ea98b091411194c4a9f3030475653a9806a12649d454f7806a4f948a28fb8a9eb0c5c0a154f38f662e9a048c207296a0242a24d19329950246014803b01220914a245027805611748135411880200ac83448f9844a5042429c85311f153c62e784b0a54b4a948fb9032917f112445f54ef8de61e9aa76d0cd0ced53ae3d885aea3cf12948f34d8b9b16362416e54e980525322a73ce630b963a8a2cec84d11ea1672a72c5cb0b7a39a2a71c49509263b0221dc245087506e60ab81b8a9c317946b154df8f46122c9e1851326c153762f187971041536e48f869ea6c31e8c871478f8f1e4d82a06c5cb281953662e68f62a9af088c1084feb8dd23faa99dc57f0af6152409c4fbd9a7e34e431e8c7c980318647de4bbb9776300431e8c0483ff08140ff82dca18b45b445a8fb510761334862809d20be051499d80b4a1ff43fc89f54d5853606dc14e54d3844a1a52a68c7732155533e2418582a99b0a2413f8210a30b17ec8c25403a8061042a65c7a309161a5a127c3a10d7d092e125824ea9930aa40e954c7894a05ac0434fbd8cce3ef2127c24f05b94d9609a9364a98b0c5c107409f8552027aa61c24720fd441e02381ff0c52441aa60c2451efd52fe4a687bc9c6b113c71a4e3b88a6111471d41b9826206e2a5ac093048a52d29fbc22d27ed52f604993fd049a177c0b18fd5240a0114252920722b60f9490b54bb9fa2247c4699230a9731944a5bc245222d52d688183df087552ce049824527f952c62e184aaa95f056c81254ad8ede19e2a55c92303b152a67da8566a94f2fac3f48c20853307fc1208298a94b194c33a54a38a6a1582a2bd457246152862f28942a93f088410a42a187be0a82a4ec7330e6a208a9adc49f104a20843a287c7009210e49ad8fc4a2ef45dc08b549b82b64872a4cc4c724df49bc25742a1845a0a82a48d22503794fc606893f0a193100c88686bf246e151c864548d8af6408626e9020a913011c21c4e058ede3812871c549026a1602254c21721c612a29d9c5c12765518e0f29048a843011c201808f01d251048cd54198076023c074919aa76b0f5c8b3530787c604c40de52dd870e3e9295ac1330a9250ba91ec497282d482e0fc91d0a3fb116c24751eda1ca3dfa8dac407003d46662ee91fc9eaf11147ab488b8cb214fc445511583da18c2879c16b064940c63de92b50ba13f4624a9198928704dc2bf46fb8cd60842054c1572439027e17a82dc800b027c05486fb0009231625090868df71104a22848f8052409a04fc0a9000a3ac473b9031002a1bec04f88c51d6600a470a92dd1ca243c47568fd12841027e00280a91d6239dc81886fb091e08d4010801502e63abc252919d0bbe38544a18eb32832027c7504943815200148188e771d62231612d848e8df7058c0ab8eaf1ca21bec75992dd0052385237dc48f00fe2312247c013091e250c042448f802643e4757802107f205140ab8e5100f215044a1925101123a8424784a71d6643cc457840f098e431437d8eac9287023c70a89431d664ed488a4943811e250a87cc4a502c60232818c0a9000a3ac473b91b51c2a47b47598653247a43e496e8e5102ae40c237dc47b08e21794884857b026e1d9c37d8e86a1f300940b98eaf094a058c2ef9307240a4ff47508019046a027e87c8ead2416027c728523d81523ac473b91ed1d66194c00291b51c2a48f49da807f28323abc96e8e5120630094818821b2843487474352dd8936194c1fc92dca83312840239418a76b194c1fc8f7f02c6055c7578e510936) (q (ReplayFast.packedGroup 6 0x374e13b8dd2a64f1274993532d89364cb28ebc02323ad47e624491f891871264461553b8eba1212a9cc15701263de2a9bc455245d42762a7816b213954d62c78e8aa2f73be492f915aa17f41442e2811b01ba42fa1f4c3e922f554ce329849b0d4154c612d816b27f154be22e90daaa5b115c86d5527894e549a028c49108960142a95c3bf1d2154a618592c6aa4f4154333825b00361214045810b20fd549606e90df88a6437aa0ec4472839431601390c4aa47089c10a55218c3e194c24c86a0a90352040eb551f8d5e0eac3e8551d802a0064038551baa2e3f6aa8ccfdb2a32545e3f19516aa331f6c69055178fd235d29f7c3a927dd545613d82fd28f923461ed81c28d631ac40f694da8ac716f429a85631f6a2344992551389fa14aaa88c4a30d821af43e286d4aa1f024c32450f182b643c2a86c5cb26ae2334852904121014fe601d93f8aa172054814550982f634c2a83d3e90d7d54166128c210fc23042063c0c5018e021a725ce890246392aa81c65d0bf1161628c85849f6f00d424884511f6d48de2008487246d540604483a9010d53fe3a9830ca9e700a40eb82f7069e43eca3454e98982033405354e78bc64e029e2c2771bc5489e91393c4a9870e841cd8764a9130aac6bf5459808e12847e253e3a7c64b92831c54f05560ab483149438f46250a9aec2ad08064d72a2ac1331edd505632d848b246d36fe93d8dbea82302440024863859a0b044319411045e082aa08c2a90c2607629e3c37b1b7d418e0ad81169b2f0aac15681570262043a6c6c65124b509de13b927b04c200146ce8dbf1f364b6c04b9063282208d46c68227278e365c46988770819418e83182610d9e2c92831c261059a0b041548219005a418aa08c27704c249ec0028d9d25b63e6c6e2827704c2025c6bc9251245636929e3c27704c249ec0028d9d08020ab4a20802d1af2007c4a280471b49425e25390971f154c3e83b93dca12f425c045527b85564b1a231c5cb004e4f1c266846324f54c16155927ea5eb124493b520984c200128d0c3b71359418e10581d29fcf008c6e4c1f923fd362623585669b0f172c98d4d81846a083a6bfc221041d318622591a0974b232c98d42cf845e0b3a431c2a90c26076a1bdc2ab11f10b3e10394e884ef36346c8827708020ab4167804720c50b3e167845518c23602167cda523424c1213bc2771b220244167837b1b4a46846bc437b86f635fc2258dde86f711447f342cf859e02446ce8db3107a35e2167cdb91b3a024402384a1059e0b0407886f90dce453c6df81531af2371406e84f70bae185c904843f0c061aa45d242779b2209dc43182cb059e161c0b8837b1b11318615594c286f705241558db306f6161c37a82cb1ef2063c7bf825105021f5c6e281531b7e3184a6e8dc898c31ecc6304d818122361c3248d8090c702446bc85c510c621847ce81491b11218e16682cb05820b3c42690511b1509de2e28d9110c636cc97a922f119a233c46a90a500b220cc43293050252008c06e919f1f3a50549d98191006a05141a087671b4a09dc6cb5305812235e21bdcda50c92530c6e2427785560aa47bc8f7f04ee0a041bd486381220aac15685491ede045c08c814510c64bd604884551af1218e2e28d7901ba062c43188d1274d429e2a790a6a5b700eca0852cb8e1a4e5a92ec0f302753dbe2a4940e936b047ca2a49038012003c94848d98e7614aa42fc79b1d0d063e7b78f7882a71924048818f1c26063c42f89030c9223642c3849524ba3a8ca73812926ae233485281531c9e04eca2c853b136a38142ee8eaa82a704a406e849526ae2354432818b03220e2c46788331b46369c0798455233e015c019803103f6054a92ec4a501ba36946d484010d36121c2a184db2396496c931925d2066442a92ec48709b6472c3b385430bae15f425284950ca61e6c09c845502d612bc2da88cd11a6233c3d89041123e20cc34f86750c72015a46cc18f0c92240c42f8ea52646233446788330ca623647518455233e0024007928a91b33a9499188cd109a4144727904101ba194c336869b090e136c2a488d902324b6c2be85830bc6148480b8eab0d9653ca46cc5572646233446a8865119e20cc02c88cb0b8a008c06e8da31b4e10240c8818b24ba0e2c22a919f00ae50548eb8009001e00cc0fd8713252220fc29e88d8831f240c0239305031e217c4818457012238642e292d91c2e14d498d804709423f1430c948909ca125446988cb123e23247e891250b353dbe1428f7e831f011c48193051206217c06e80470942098422b8fc50c324b647b7931b2596234c46588cf11aa04a448f883310ca3adc6da8db108aa467c02b8009001e07ec0c79290a5b7121c2c1930f25b54b2e98d88d311aa219448f818b224a3f427b7c5cb0b8a3ada46cc8d909a5217e0488e150c923a8406e8903008e4bd49828ead0252240c7578dab008e1284a18869b08ae52247e284fb0c323dbc75a885f028a05247bc8f7f29fe394412482851f824b2c3a2929690bf1284a4484e50b82126c42f54f98b0213fc2c154db8bee18b297ad2d91205426639286fc90bf062c9e888c910bd3dbe29a849b0ca61ecc702869f11e623a25d1cf690b823dba481c09112062e8c84c8e109747536c3248e9329b6240c1308653092a115491888cd119e20cc8cf800f0012) (ReplayFast.packedGroup 6 0xe649c6492786764e5a47ecc2b18de0e4407a833b0e9e330c9cb46df91fa1742135c2f9183e501c17c818d00c20b441f681a703624ba2030c2f9183e09ac36f8c951836063449383e700c2017403581c917e643f432089c1003d43f64dc801e97e726bc00f49278dbe306c135818d280e249c5f992e900ce43f28c6c47926a943f60d88096a10b1c9415c4fbb95ca1c145774085807602127bbc7050e16309a60dc1a70271302617892be977b07141074bb998122ff42058c1a9647249c5f9468397721a0a493c9270c8a4632493cc170c8e2ef236fc6df073e06345d8939b124e11dc2418113034e31fc1f991b102852c7e58f8b270c822c8a77acb7f172219045aa4ef38b8216f47704d658a9215ea63ccef30b8a3cf24a5c94b26fd2fce63c8bf2991f3c1c7808ef5089e323a493cf771762085a135c6df073e3ddc5d881191f7609aa408c9271ac909ae135818d036a0fcc4088f7717624e6c08c8f711ad2085a135c1190dbe0e7c7bb8bb104d63eee7dd81129f7b3adc75e8e971d5a2bf42e1850f25a9302e08c8c0b2ab1324e0968e8696db39c40928e48961311c423a85b495fb324c5b68b090b1a2bf27c0d0851d152db62c7859116d91b7e17c86de9eef0be41ce86df813e1b7c15c4f5183363d261cf817083d70e740f5809e992b0be464a424184824d2410b4e4b98461f6c6124d6b8fce308a135c11904d60cde19b8e4a9ad311dca674d678b2e4c025fccbfd0fb62fe2649cb7916c2165c57f4c9199223ca47464c918ee61dc47a44c8f97de2fec2ac8bf0831b0be40c68c1f8e360ae25fac4010c2d06365d8818d05020a2c1074bbf983e3ef431d86471925073661092a9178106365d8818d039a0a341074bb9977218ec3238bbe97732ee431e8bf4991b1004639c6810c2d0a7639a83a1013d07360c68c73053a07340e78b7a926f0bc40fe89370e7d2df6201862e831b2df463982831916063458b4c8b873a1cdc0f6809e983f3ef46b5863f192d1a0e5fc8bc30c7e307a20bc683082e12325bec1cd208e1c945be4c7383920a441498b7b039b2ec40e6827b050e083a493c9271f0234e25c9c2f901e12d4e82580f09623019c0784885991e2b220e6c1cd05f202440784337824222120e6cbb1039a11dca4f41cd834e06c41f5819b07a606d42fd8bb127360be431381cd051a0a0c9a2943d021e0ae4809826b0dbe1b8404f81f121fa2d4c588850f08be18a43e885b31726190c19b8e911d0e3a2c64485c318671f6c6454337866e2edc5e2833917650cde2d9908518660d3419b8c7297272e446468b3d16ea2e4c19d87dd1d2132362d98bab179e2f8c19c8e8a96a719143208b1896232d4c3218b1098f32ee43218bf89827323463c41cd834e066c0d883d30bf62ec417c8c130e6e027c0f681ef053a0734648847908f6007c0898c9585721b940534c91836217ec60983d30e6e027c0f6829d045e07340f7819b252e4e6c31381a707d606d417c8c910572404c13586e50dc21b8c3e8862b273e10d405392831ace32545d595051ea23ddcaa88f749acf3a447468e871d16180c2e18f291ac132560968eb90c063a5a648c62922a6117a646cc8d0c6e19143208c94991b323431d863f1921323664686471acd35966998d650c7635a27c0c6411ad536662408216991f190c4fd4c13991e3e046b44c0f8abe15745444c0b8abe15745ac4bb185f20e6caa983ed044255325d6cd8f1b6e04ac6cc4bab97562eb4605859718252eb62c8858f181d2eae5d68bab0b1a2ec2aaec04504920212aa9c19b03620be41cd82b90dbe027caa9820d2aad556eaac8ae70ab22b92aaccaf116ba156c5bb5557808a0212aa9c39b05f20ae436f809f0e4a554c00c943d03ca06c40cd8084aaab3a6c10d8e82aaa7066c0d382f905721b7c3709257055204442419067042155463bb812d099a301aaa7c50f1f8a13f2aa6c2f9057203c439290fc83cf079c00f486f912621baaa5c76f21554abe26692aea8172334a055549a2821a92a0fd41f274d551e3308229258e1a4c34a86110c1643fc3ad90af0dfa15442424e279d0e3a14aa395490122389aaa4d22b25623c9aaa3ce8728e63a12aa2c06b060609fc10555438eba1f3aaa0c72703b5431609190c4a6271e5c2bf52af88a24abc989521188ee4842a8cc661042552a629d8079275133ce67983291a35155637b86f10aa92456a548914aa2f0314a7fc5a702e1323ea7f8c8f0c6a324aa7fc6430c7a3592844c5cb21114a460ab9086974b4a445d254ed912253faa57c5df0a9e52ba429d13310a64f4291bd4ed2635014601a8050a0bf198c91b40c188a60302478d07311e2417a9f7c4dd23954596330913e80eb01d4038803f238d097e12f8f8a99971d3c3bd8cc3a54e40f23c1c1e527dd1dfe3bf86d70f050bde15482f705b932fe1d59164986b0e447f043cb8fe6405a1e3c3cb05760f1a254c323095130ce6198cbf186a165c6654c33998630cc2c68c3c9987163c2c88cc29fb754647ed95171a454b0696088c0aa7f011c92890f9012d54f60158459008201ca85fc149217d0fa62f483e8aa331ec4a8c4863805a218a965c335259554261759508a3c34d748f0429984420a6291ec3fb247951de0ca94768137052c04d4f0d8b963c329c9c3872725542e180950aa9ff0e4ca7f4f5fa5b63d7aa1cc4a52871))))) (q (q (q (ReplayFast.packedGroup 6 0x30946118be1181a1d2c7cb858d1d992ba61018ae915e52c061d087ff07e9196e204806100ba0be40e485250a3a148c288818d01e207ac02d83e106d20dac2bf87252a161ccc1b3835505522ca4976860b27d250cc49183d10ffe027c2d7865b00fe46fc08988db04062eac6478ea51d6e49dc757465b83e218ac32d950687c30f844914af3a7ca3982574c1d10e660aa42008421235650fc4918477014a1ffc3b2911a84073ffc729811b1ccd07ae0e881c90e660d9c1aa807103d6083a0c6cb9300c105e63af8fb080c7393402fc1231d2d0176031851d00c601841b382f900ba0f7c1e680f1031a081c28d930080bb018c842806106ce0da41aa836b064e0be402f817900ba03c428b851b0a0a05cc0cd83e304052166740876f1cf91b6e05f858f0db5080e1018ae916ee2cfc5838b6b10af163c07a8391017e1b6e0a7885910ae238c44984eb0db60c3a574c55d16de4dbc5a6420395d22b745788aef15ce19cc3f38ec680bb05e4030836906ce018c02f872725d242141aa836b064e0be4154818d053a03ac28b851b1a02017425e80a709c603cc888847502260e7c87283f50fb2080c5748add15e22bbc381867315e5080e6e18ef5163e19cc2ae8b6e80bb0174014929726ea25742ae897e831b00a495d417980c20d9c974835505f20aa46db943c80c74ba417c8bef180a2d4c0c68e970c062c44030836900be0be460280f125d206345a98e971cce018c58c835506d605e496a850b16022c8460b8c19182a206475e87db17720a7481f820316452c860bc92d502362d8c7298113216a154c7eb8eb70b2e2d72580cc51175e314c08d8e53189e044c85a88190aa63f5c75e87db18a905e6580817915d12c46030836700be0be460280f125d206346db806305520e7c588418d80be01841b4836706d62c8403182f9180a017c030836916a62fbc1b58b7f180e09840c68b5516822bc20c6c6730ede3b6c0c68d490abe305276dc3d11cde04a45744c0785f20184031805f17de30140788b5316fe301c339876f1db60f441e68e809db7018402f82f9180a03c45a98063299e39cc0c684cd1a91301e1b4836706d63b6c7398e5d099a04a46034fff82523ffa602c05f00c20da41b581b5163630127dec1231c91301603083e3079e066c0da805f00c64ba41b3835505f20aa46db85b7041e548c8df847d090619ac3e885b51f792fbe02f92e9210a01845f781b506d20dac58d8eb897df017c03192e9210a01841b482f901e22d4c58c8bee97ff206436a4bef9cd63ae474d84cd02522ffc6028beeaaaf322c1075553a7124e5a766c3931d99554649392550e9632a2594d411012d017e03082f903624be4078805f20b12c865948add0abe2c82aa6c39f073a0212a67c3671db530163208c04a87b419c1074edb840e3402661c74f061e4a9c4934b9387c6248a58cc73300c20d9c1548d0112460f441a74b11869e3402031c52500c6024403083df1725018e17c806315fb06c458840638a1e1484974806106d20dac58d8063053a2c640cd83cf0b662bf4703809e963301841b5835506ce148428783691636018c14e92e905f203c4035943d1b6e027c1cf83d10b662bf40878cc31db5018e031806106d24ba4290836b03360f8c0758355299e11ec0898b1903ca555aa82c49d08bd533e0cd826a9e2f0134078406380c6018417c80f100d64162031c2f900c603c25c0c0051e2d2dfe1b4836b16352d7e23f801e96bb2e045af840b16ad2d565ae8b7f08162d52a4fc39f01220fd2974c06125d24d561b583690a2e35a41b3934586aa0852980c09f0e6e304a974c06106d20dac1aa92e70b0211dca9152e78906548a95dc20103ad4a5e014805d003d4216030903186aa4b1a766d2bb0f79388602d808c9a0b53a405384bd0a4d3406014934500e1332e5de8bb098170a0c8be4b1999862c6458dcc0b2ab52c667108edd1d9a07e458d8b190fce2c52661cbb1177a4b9c624c1231d792ef65de8c1f01ea2b9c3f38af0983f2cfc3f38b36977b2bfc3f38b0697632bbc59e80f516092d6657387e715dd2bce5788adf15e60e4c6654b4182523982586c47309021a5a47ec489084d09ae0228086831b06d440c83f480c32ec4030818d03ca2ef20c6d01305f2307c17c818d00c20b441f681b1176223f45ac8b3f05f2063403082d107da06c45d88b3d04d60be40c6806105a20fb40d88bb116822c32615c74b0b220e648184b4185f2063403082d107da06c40da8bb1166e2ec40c682f900c20b441f783ed02e606c40cd855f15f21f64604893911fe17442c882f9031a018416883ef07da06c45d88b4110062cea5acc8fd05f2063403082d107da09ac1f787d9033606c45ac855f0e160cec3a78927128e25044998891061e30ac0c682f900c20b441f6819b03622c12187c391061d30ae60492bf057640f407a8af496b30be40c6806105a20fb40d88b1b031a0be403082d107da06c415c872516fe190c5c848fd85f2063403082d107da06c49cd8b5d05f2063403082d107da06d49cd81b116b209ac17c818d00c20b441f787d907da066c5d8939b0aba23f46248d05072203d419d874f207a226c4a482b90dfe249a47ec26b0aba0be40c6806105a20fbc3ec83ed03362ec49cd870111fa0bc43218c2b124e32564a38c6f92661cfa615d39b05f242146804c1b8b22) (ReplayFast.packedGroup 6 0x63402d805d00c20da41aa836b070a00ec01f81c90fb21c94193801d08e611fca738b19022a080c58889b11382270c4d589a51eee30242ac9552807f00ec030805d03a207240c6805b0e4a0d9c1b4835506d6007c01f86eb0dda029c084851b0836438c39b8db71b1e04a434141098dd61ce4293845d24fe185a04fcb1b082d00fe030836906d6063417c805d03a200ec00f85f508b6143c033838507a2027c193835500b6072439282a91df24cfc1f0826b010604248f980a7007e130c2d788030399042628d857f08ba019c3ec8f51014a042458d8333082f2b9456d8af11f762bbc56f939727123022199caf32822464c242841706662c5a135c2f900c20dac1aa836900ba016c0c6838507a217d422d8067013e3be499f81d103920aa4135847b022600fc56d8aef0c7a2baa2fac06106aa0da41b3805d00b6063401d81d103921c941548ae90bea0852574cd05014a01c437e8553022601fc1074add9dca3bcc771438595ba0be45744075804e500a01fc2030afe146c0388075007e0e1256ec2f915ba018258cc405080211cc2c084e2962326dca1f4add86aa0d9c56e4b0b982235ac6104af783a21c94154943f26922d7c0f54ae9812255341fa43e18552027c87d81f083d71d94857418d80ba07241f0806106aa4b9c17c806106d20d9c0da818d01e207ac10183550a420454a8e8add8ea6083a1f0d35500c10e166c5811b1b1d098e6b4937683d7016c030836905f206d40c682630cb607aa131c06106d2098c5da83850a422f521c2c06106d2016c3238bda84c70f840c6805b00c20da41aa836b05f2098c56d8aef0c8e14845714263836a0c9c2908ae907ea0e141d08af71616098c5e18bb7178e2b74891869b0da52c2e7408add184e2f8c5e18fe303be225c439823895bb2b745e287db178d2b7656e864717f12bde6108bc11c96098c7404ae98a420a5c4934add8c8e2fea493cc211782191c5fb43e1831a145c02d806106ce0da41aa836b064e0be41f08add124e0a5c5e64927836a2ecc5e48bd1179e0fd41d08bd30fb653b44978ae88ea70e7414083f48cb70e7414183f487c3016c030836706d60f846348cd50c8e148465943e180b601841b38b1107c2333c32d850b1981196e02d806106ce0be40c68355194e1d3c3a981b5064e249c1cf865b07e9249e66b8c3b061e22544718d668ea706d481f865b852e2c9a1f0cb11036a01841b3835505f20f846528c630cb632a481f82971639196e030851706d60c9c3ed874b16310f86588870b0abe01841b38355064e0be43a7865b18ce249c63587db0ea649544a08891129a0f82493c1b5207e0a5c585465b8e9e0a94395870b0abe01841b3832705e2196c1c8830f112a226c4a489270fb6191c57b829d0a16077444480bf0a4232ba57bc06106ce148465a465b831a145c030836706d60c9c17c865b163e2c8232dc18d036a01841b382f90742196c1fa8c39052e2bda590c1b519a630f41cf83f5052e2caa58fc74f0fb62c6658c92549623145c02d806106ce0d541b5832718ca32ec65182f10e9e2c8465e87db163e2c44091925896232c4444a4b218a2e01841aa836719460a9402d8cbb0e56063419382f9053a142c32d81dd196e30c41c8830f017e514258fc51700c20d541b38ca300b632ec380836b124e2c664a38b1192662ba23a9cc63198630a232dc1b5293e03c20c6c65b031a201440c87d90a2e016c030835506d60c9c58c8b11125e22444a687530abe35d458f8d0e8ea73544681875324b24dfc18780f30b0e3d446234b199ae2157c6a64b118cb60634402881900c20f443ec851706aa0dac19382f905522c4458c8c8b1642157c6a585210c763492590c8191ada148431d8d4096332c842af8c9919c235d46878f8f163235b2590cc8319be35446818f8f1a962c6634e9122962301841b585170fb22ba617885210e7e1c1438086471a4d196e402881900c20f443ec805b06d20d541b5832705f20aa45f08c211846309438094ed125e196c5ec91230d3a30747c78b111781196e03083691032016c610805d19164aa40e48bc0831b01841b383552aae063432d881900b601841b481cc83d7322c0e6418d80c21f6419381eb15d22c64385818d0e9e4e5c4a38941126622444a6830f100a20643ec805b00c20c9c5908c5d07c235ca590c7d916210e3e1c7830c831b2ba458c870b03d6063440c806107a21f640da805b06aa0be459087371916027c0ee80f1009a2d0449b8d0c9683098c66c4b219a16343258cc81900c20d541b58d0f10321f6458c8891129a2c7c030836b100a20646ba4b1f80c20dac1938753061e49649bf80f30b0e3d4462f4b1995d207ac40c80610fb2016c1b5892f181235c2588c2f10e7d2ba640c80610a2e0dac6a788190a2e01841aa8d0303d6206428b805b1a9a01843ec832705e21c0464a939683d7196c40c851703d6320a32dc1c900b907ae030835506d60c9c0f543e1a4b24dfc07985871ea107ae40288190fb2177463881eb01e603d47a88c2e83d7326c92c87531136252492a8c98831b201440c80610fb206d428b836706d20d541b583270bc62f3465c820301e632946688cd3031a4a9c92c418d8e16554202dc2f9031a018402e85250a3a148c28880f103d6016c1f08b010e4a542c1b4836b0afe0d54193865b12461f645748c031822)) (q (ReplayFast.packedGroup 6 0x2ff49ce88e1112621f4472858f0b661cc415187171a6e31740d38cdd072a0ac49cc82bf196a077c2fa8c8085630ac46298e8a874b1d043a187171a6e1c6c67787191a521c546a283a515be34541cf819b07ea2c6c1718b5696374e640588cb516362ff256fc7191a520e9438a8d450e3633bc4a4c2e115bd0e9606285111a5612d438a8d450a4634bc2ac87430e2e34dc38d8cef0dfe1b9c399887b110620ac44888dd129202c42698bfd074a318c66e8be3109634f431c8c80874b1d0438d8cef0e2a35141cf83a51a2a33fc62a92ca98c71d0438b8d370e3633bc38a8d4518c634541a08c550c061dfa631d2eb064e314e1ac8c5298bf02ec05f8b9f0a2234aa62ec92319de1ccc1ce830115d61b9c37187190e2e34a462e8c8104f607941fa9207015e2e7a62ecd370c72350c9348d3c98ab0c1c2918fed1a5e1fac6a2457f82060e942bf4c539fc633fa628c1a72159313e17e828707d931260b9925c988f0e241e14c2f85ea0d9c1f64aef817e163c3f68aef05da229c49988e3185d2d5e640829116ad30f69b8869098771c5ca854c3188ba41c2617c4eb0db21cfa02dc05b10824992614c71915d513be39882bf11ca13ba0a7c0f5029d309e8d6808c984326dc0568a8897f703d45fd4c1f930626a460cc0af13611a9e05880ad131116a614b88030b521a9c36886af212d16ae2d58e608b531a9c1ab90d70b51305e51f8689933a16b605589c08b57046c72645a9833e0e8414b880307ea0c0460386a706de0db4a4987d1245a16b42d485ab0dc22c6429545ad8eba1d7c14b8803292616b434446d184561b4202dc72f00b530563708aea98130a5c4018c050d4d016e0f1805a980f06c47d44c0584661b52601c933234d2fee05d814e8d4f0a5c1d08803206a4b840cf86a721ae1b4a344c4850d121b425fcc29710061b52353c7611fe23e343e8907d0a9e007435386890da92fbe17a836707dd2f8e39b81ed05b92f8635d81ed0d7d2f7e24486130d252f6e6898d41065e33ea5eace4d08ae393a5e9d1cf21852f462448420979f46d43174bcd818a3d425e4c1c70421057639c815c978f4ac48ba8004978b091ca6b46658cce41fca6b8664909707944254bc384661a425dec23328912ee62a392630b052ede589932e976b357c6b087e91a312ece26d94a09763179c9c0462588b618949a14baf8d52207a468d15b240e23425d5c7b309362e5e30f91d327452e4e95c944309aa1e3a5c8c66104564dda21bc7390e6e10da5bfd49929412de63f385592595098e3d1826296ef0bd417e81d896eb12041cd839d042d2dbe5ac869496d74f645b4c00116652d8e1af821496c32d641198b0c96bf08343b24b5d8f0a1e448574b598f1a1e7c8574b5584a63e825a9c09d0a7613348b688af116a3e6441d8fb525012d2e330927315f52d06931908c967f0b44161820a967b0324aa7414f872240f40a7846788ce226259bc38924852236852888d243e159259ac5bd0a6a4bca599c44925492cae12d953e964f43fc34a4b21811e3d7a58fc7ff0fa12c763a7830e96370db41f84b1598062f7c0578b96962719ac18c952296233f047d04b07897e4cba582c72105712bfe85290aa95f7198424492c70c2600b49254af9aa0205c2025c04b0c523f12255d0d109551eee94280868ea34b5c7dc4657929a1d4441686570f7515d62ac817d0fba30aa2b5c5750ad52bd61798af18e024e2a577c2ed02ef05dc69848df8e0a359c46f873e95c71fb45714aeb860240a2574ce21012d2b960c2855d1f264922571c2ed030a490495f40cf8752033a425c3a910952b7e3868341056526ae05e80e090af0da49be46f986e61bb60d681428dd7165c1cc8d67271a23944a946db8e360bea069c0d3258517d6143936c8aff0d948f544c3aa86405c34a441b88aa48c220bc49527990f8634d87d90f66405c6a18d6f0c7618fc6b9874719350e168fb842c86f71d9c79843339b2209ae122948881e303c410c930504d63e6c367426b86f603c410c86f90dce0aac154826b0c2e0ccc0ea426b81e20864155838481e309ac07893c6853b12942ed8163213503c61358091053a03c43298d9d21ea35e2078cf9b07c209ac048829d1af203c46d243e18dde0f4622b945881e3194c9d188bd208243540784385805a5324199c27f041d03c601680f1051250ea14ecf9b1b8909ae7cd927b0d9d06364c081098fc625f2078c02d2285027e31d8ab880c3504496d8de280bb16ac1d680d10fa61bcc27e405b872a02ec443403f85f200fc02d81b101e1016e01f82f901e201840cd92e9031a016c02e81090a0a07241f1836906aa0dac193809f04d6332c1b5836916364874729426b96360a72084c05d039201841f1819b02e64ba40c6805b06d20d541b5832704d62c6c04f8109053b312490e8edc82130a745bb8b9116d62cfc5838bbd02110a761998b75162a2cdc57f8b610e560bc43ed8bbd054a0e443a780bf16f240f414e938711290cce3f38b3d16d22ec40848b04813f027c5ac8af084d701740e4806107c6066c0b992e9031a016c1b4835506d60c9c28d826b06662bbc3238ada86670ccc59b8b3d167e2cd457c8c1f0aba163c6248edd216a3dd2199c33315ea191c582433381ea0e4419986db26810cce589864716d109ae5998b4b169a2bec42b8ae282130e4436d403f81d6) (q (ReplayFast.packedGroup 6 0xfae08c80150ad619fc38e81150eb649cc3d441cd80a200a43098507002a004c22f843f08f6147c2b5834b0bd6072c38e8681039a065c1f5813123ea045a1f5c68d0ad6319c0a0434b80a200a400986130d1a4c14636845f093a44aa028c56b0396005c009860b0cfe1a2c340805106960fac2b682c1059a3fb45df93a1202212142d084388adb15b43c68681039601441a5878b002a4cbc6368bbf0a2a46922b6c681039615ac028834b07d61e2c0148017002a182c309868b0e3a1ea437a92630eb612742d291771c560cdc0a08bf687d71e642f088090286249c1f0cb1b024e23821a5c3e1069600a43098e1508a63a521f0c34b00a216ec2b580210c261d9c74a8ead1d5e133429a930c86970d2c02885bb00520084309876707c238647088535099a113c98643e1869601442dd856b03a2184c3b3845507c23a6429a922f119a42942b08565016202b45798b2f03662e6a1f0c455069601442dd80210bf610447e788cf284654dc3ac8ec0869701442dd856b0052008430985fb1d6e3a5c70b8493089e4f8a0bcc4cd0a6a16f4986405187c200a4309866d1b7e1c4c2b6834b02f20fac01085fb00a238442088fcf119e48bc70c40518cda0f846df87130ada05e41f581d10042184c345868d0d0211543ac8e991d2614d42de8493245e0fec0288a7319d62334055888c8f171cdc640456d8cfe1a2c340910d254615b23acc4550cda36fc01085fb08223f3c467922f128a05e46dd856d1d4905e60bc867f0d0231b464a471387c20fac01080130c261a042fd871308aa1d6474e84111f9e233c9178ec112562514754475988aa48ac9ec8d2d0b7a3a644958e928e270f8401480210c2617ec70e93d91c210fae1f0856b02f2074401481cb0042004c30586130d1a1c7434085fb0eb231ac49583eb1c5a4f6472243eb88aa1c4c9338d2d08aa3dcc63e81f927ce3d1c78a878b18f20a6c1f58f4c8e272efc21e8d2d074a140c6458d250e2633b2635c5fb06964cfc6358f5b27b23cd2635cd390c3e3aea3acc66d1b7e05e4305867f0d0231ac39b856d0c5e07b488e43e182f219fc34083e10eb231ae25386ba8eb30f84641856b0052008430985fb0c321cdc6fb8f3d1c7a31b422984111ec622bc45d856d1ea6125c988456d8cfe1a2c635910d0eb24cba1f0cc830ad600a4010860b0c26323c7b3856d0ad6004c4958f631bf237dc38e8681087a0f842798f690f0a4cba647c5fb1e7a38f47b38f531c56323a64ac4a30d75323e8828410990715ac01480170c2619fc345871d1906138c25d84b9090a323c64a84a51e7d325664a84a31d5d32562fd90ef115e22ec97684a51c7e3db49d18f54991f323c3098c830d0217ec29a84c70ece34b42df8eb50f323a1c0968e9524fa43ba647c71d0c2615ac64184e3097200a49768e2a991733b46588c7d1a86344c17182690fca0cf41c6903b0565320e014868119061334a228d249907184c74a4c6d8e6e005c305867f0d164e8424292630a964cba583c54d265d1e2e2e18d2c8adb499c88e456b98da005c33f868b0d1a1e2c242856b260a15b4305871d160e42e4638c7330a4d1e2e3408c6d0f16072c305868d094e128499f930518e24084640c733177d31c625384a1267e184c3408c6d005238ac252847b0f161e5c0e580150e3a2efc399932f098a14246968c711d5651d47644c7198e23a94a3a8ec098e30f842e18eb298db00a400b860b0c2619fc345868d0e3a4c141e58485217250c422f4c63a7da3ce23e6c7e11ab91ad66d78da127b2371a1e5c4a108bd05e63469305079600a40e580170c16184c33f868b0d1a1c7434081790d6a1f3423d8c631fe249fa5ccc0290c263a7c7088b991ce531a60148ebd1c2e2e6473c4c638e6a1e64aa347cda21a117a35ac7550e6a00546369017244a1f5c8b087990f2e45dc6318141066e07320bcc73502f2541424243cb8d1a4c1434586b50eaa1cd40e5860b0cfe1c7434083cb265d1ad63aa860b0cfe1a2c346871d0d6a1f343e2930518d11ad633f868b0396182c38e86810d6a2efc636c7f31fda0b0c7ee46b58e6a005c37793a102f212121e5c7550d6a0f2c80b87d718c62efa35ac01718d631b43cc87970fe62efc35a84850aa2050419b892698db1d5463482d1058618bc7f68bbe98d7004c24f8439097e460a634d239002e1cd43e8817924692e6634081f9039631f434681d118da2e6464180b11782319e1b2927e9733146428d8513192e2e6464280ab0fda2f041b88c74960f1ce43ac8b0698cb457c0ec46d78dae1ef2631c2d10f8e18b2425c3031095317e3aa87150fe61e9a62ec58d129a3f7c9c682bd256d31567de8e7898a70bf4149903e988f1f6c3a5925498870dac40782f5050651f25fecff3188d2e7e1ce8281036242b25abc22726cd2c6e470812d1ccd1eb63ad87ac95bf1c5c30b48e794521fa451348e58e02490c39f82bd2011238672f81291d1100f601e946891270e7c1ce808a911f1c043f3873e8e870e7413d83f48beb0da480243a590162baa1cac2e3111d0ac6158950b1a850afe95582b285631c6c67782b1173e1c640578d2885631d0438d8cef0e3234a438a8d450a4614446978d2b074a310c9ce88e71ff20ac468a82e107160d0462a817f07890ac638c8d290e3633bc1d28c430e2a35143a085231a5e14446958c5f0162) (ReplayFast.packedGroup 6 0x32c43a386ff199607143438c690cda136400b801b003a18dc2f78607120e20ac6618ca90a3e25fc3f593749987330c4a48a30999718646588233045e1b4c66781c518d229a453186371995333ea8a90192319332e117848108f21d1c38c8ccb201e54543604ccb945e296c52e80af0a4a2632661cabb0c6e2a0a64bc63512f9027e64b809f14ed325e31b8c96998329bc31b8a8a997b32f45454cb198d232c431c863d0c7e2ae453b89230a3228e45458525197b02bc4cb4cb193ea18dc31a89ed13fa146449189e913de14946584c69845e31a43694cbb815e2672658c0af130932be31e863f150131a6634911c992b15644db4c69992a1a149fd8cb10d0208bc26c86af18d20bd4818947c98d3319c31e8acf18d22b4264acc9526e21a0430c84d9090211e465786c1197626044bf87db12f932ee26c8401080632a46528e2b0c7608245678ad10fbe1f745348aaf036e1d0a657c6af223932a6200840300d2117a652ca8115061f6c5424c95845e1b4a605c4010806378430f8dee9733239c50d422f992a32a46578c95194a1a043428403080e08bc3158b9909b232c46058cbb18cd32e665c8a129977320465a863d1971319e63389fe99732b3c1a28a68924b24944b04cb78802100c749861f1d3932d620084031e46187c7934caf992a329434086850806101c117862b195e45f2659c45f0a4201b2658c0170d3132be26c801704fe0a0c34c8bd4994b32542018407045e18ac5cc84d90902329455a8caf161a43fc1088215250e09fc1418ac713ee29943f287e30c8a2a9c561851f14f132be14682890d0e29944fb8bd5158a19143f58a790a3e2a9a654c27f22f932962408473194a329e1128696994b325426c84810d0e0844142827f0506493465289f514c62af431e863f0fca2ae453b851f1549329620080170036100c31b86350c7227b44fe8ca388be3266292806c992f18d45404c9584c20ccc239822f0e9a2e6423c95468e9b100c203862b080237843a68dee82f3005c0bc4c8fa6e2074a645cac91582095631e89fa845f0954362892319060c1411793fa990712042398fed20521c5c3474c0185821b9c814425588f21b146008b9904c20ccc23c84810d8a4a84239840708062b04816862f110a2f8455b8255090211cc203847921ba1d548054b9989b2120420084791732320c6f786c52541320e20084031bc21cd439987370c3e2b0c56387e314ca0f7c3244bd597aa2b12640ca13141e18f44f24c79a38e01b2636c9ed18d72a045dbc63d14f12e66118848108e62e640788b590d2e10145db4c698fbe29a2633c9eb0fd227f25eacac30fd229925e9cac50c7e27fa5e3c45f1c562e6e52d8a810fd22a0a5ccc261066615b25b7cacd15921f8c5334b53890211fc18094c307e12cbe5658ac90fd2299a58acb1515592c6e4bf81ad15612c5656587e7159125162408225042924ae56687df159513662008e9f09b2387c4958fb71d6924ae2018eaa89b3100c75584d908e6100423c8eb504ee24ac74f8dcb012250445e386d32a8d24ae26c8e6f09b2100474f892b128a3af2495ceb508023a7c22184912816100474f80271b96136413b8473080e007442688b1081e131ca7d892b1d86414472d4a7385fa1d0a50ac017003600749ba49459cde4bd475a492b88e6101c202878f2785249e26689b0839b11fc0e649258c7a25f2470c017003611e403f87ba911b11fc23c945e8b4316844eb8187139d1e3685d8f2e8f1740b435e4759a05a27aa389c36504291ad65b181d28d1728bc19a8a448ccb18e453c45a58b4a0cac1978a148b4b281c19c8a6a866316945038331145d16961958329140516860be817b14c115ae240821489c3009c9f344d9880613642708eb51d56023c7db8e1e89c3100474f44d9880213647a2856b286a138474080170036455226cc4e11d02005c00d915509b115b6240847304622dba2b5c401080615ac71d8f3b089638ca2b5c0170036451a2b4c40108061542270c401080613842a8ce2b2869138600d826112f603c436980e91b96466a26cc401080638eca1a4435824210d224ec833124910d60138b5288671c7430b43cb8c3e26ea1a5c9ad148a0cec5354309858e40e2156ce5102463ab2150c5430802138426c8bd284971b94a7741d1848e19920e6c01d02220d8c08b4179a6e21a6202fc2ad014a4cba028d16d1d3900863458613005201441e580210f321a34340845f260a50c4aa3402180be184c0108e9f0c263a541a587670d021a34345861303a215ac02884411d323a5c24985350b8648bc6788aa915562334852888d01621582010c34b00a211042b580210ece17ec2088fcf119e05e40e68eaf1d5a14d42df82a0839b119475b81cb892652c20bccec31d6a05e475e405f80be014422080210ad6072c01481d10d021c74346868b0cfe184c1a59305039a117c2f585210a3e182c21a80170866498c3d4824b090a14cc2dd876718d20a86266930c84971cdca6a82a107be499c0d08309252a092a02fc6130ad60144014845f085219fc00b868b0d021c74346834b260a073421984850e6e498c997855100be1ea428985210bd611040e881cb17320a840d68b1480bf017c5ea43eb9b6e15a46c741cd80a215ac01480210026005430985fb08be144c283843f08f6127c26281cd07d60cdc3c686b5265d)))) (q (q (ReplayFast.packedGroup 6 0x8bc24087ab0e2a1e943ad837904292fd62038bf48fef0e0411784d9135a317c3fb89c118321fac3f289c3138a1c543aa87a4983330644d487f713821b6c39982a90e362c4c8574c19936e1fdc4e08c5f0802101471689831c66270c38a84e3183138ce15787f71382317c1c089ad045e13642038401080a1d9c3ef8c91138a0df47f28719183138b63fb852313811fde62f8381135a08bc26c8017003600743f487ed0fc6270c4db89c5137e1fdc3aa901f0e3e1c8487e89b1135202bc4c185210c8226ba62fc381135a136400d84791c5a317c4e087ed0fc626dc4e289bf249a3e440464c5f870226b4716822f09b2101c20287331c6626dc3f289bf138a03c43c78c5e9c670e044d68e2d0e66101c20084050ae2148c4d889830bca4f143c786db015e26a2716c4d908fe11cc2c089c30b061fa428a89c09c432b2456687db159537be3f08ac89b9711fc38c8b18873b1204677424f890211e41ce824e9adb0a346b64d91890208426c5c9c313821f9c4db4d4b8b4e3fc22d5c40100c617942d543818702352c6b7c28d090235b6141821099bf101c2018cde9a9708bc36a83808bdf24944ba438192f6101c20183811a960a2c66e862f045e35b456084811ade54542f790949adf32c412a8ab70e2e2baa6b6c28b0da9352e1178d4b1ad70a5c36a4d4b89024bc41c0822f08022844aaa8e728703120487683809a9327fc5418645157535165088ab70ce62b2a1c0cd45045e11fc23984011a92352c1c0829707b20a4415b888515d63fb438c858315e522164428ab6856f101c20080170c2e0adc0e943819a92351424083811a9e35a43a982109ad3101c20182c505fa18bc6454d4f845e1b521c0c92306023fb41c0839b07e9353626c8481042208543a986af06b60c046a04d4b9a960a5c4df4d4b845e1b544df4d49845e352480089be9a93351400e847f06ae045420085aa9a8b136423f8473080200741ef81ab033e06dc0888d4506de160403189bf136e270c60487dd1389351611784d91a8a26fc4db86cd0902084410a86af06b627143ee89c29a8b007423f81110802018c239847f090216041ad82148aa3454c2a84d419a82351455987db156135163f087e715a535065678ad10fba2aba5fdc9d7136e29345fd89949a7b1c7c2714d37880e100c3558f829a5703d47674d299a522b4c3f28ab09a531fac3ef8ab29a4f1fac3f68ace9907320c56787ed15613496240847304661a5268ac513151d343e7f282149a1b2b443ef8ace9a170eb47ee4d0589b2320c3f487df245a2b42681c4d914d629a43ed87e714da48b45304d019a023c3c1df8ee89a030ee41dd8ede99ff0fbc677c35b06de0852675c9fb05fa299a670c7e714c1320e3f487eb155d2d864ce87e913191d36240947d0bde0fba303c765265e2d822f7c39b042d08be2f786070e9a320c3438681045e310a66aca79205a27b2621c407002e100c561902d03ad08be3038c830d021a1c07885ef045e12042398407002e11e466a864318861cd43aa90dd16b23fec0ed4cdf8d5218aa621c6810d0e03c426c8cd70fc61d6466f8c43231a1b4a621c0171886076a66fc40708061cdc3178b5919bb0b147e54cd7880e100c563902d14011d6620384030eb2299266ac68101e213642038403156a1cdc315862f0d522d6416282d1157a0fbc3f18a6299071d3430385ef045e136420384010806320c0f98cd50c5618bc3548cd719b2329422f8cdd0c862aec3ed8abc99bb0b4416284d9002e006c5678ad10fbe1f745348aaf07ea06dc8a94cd98c8a191c55c4cd78902100c203822f0bde181c3a68c8319aa18ac3558685042133560f984d90802005c00d840315862f5456286470fb61f9c53c8ac7154e0e84290845f0a2626640368a8d036e0fd405782f51475320e3a686070bde08bc26c8c8315862f5456289f70fb61f9c17e8ac7154e40fc0db89749907101c2018c830c5533462038403156a40b44fa4c83880e100c81686a913fa27fc3ed8a008e9b101c00b840312461d348168ff703b131a65498525161b02bc4cf482b952a02c4521474d8c0e005c3a686870d02406c0eb474d924617bc51d84d9158a20ac56387dd0e9920ae2f78ac50c0e1204239882b14ca30ec34b8c0912e920ae4918a3b09b21fac3a6caa70a4614544cc80af1519181e26c874d0bde08bc2038403158240b431782cd058a0b4464188850c0e299c1fa83ef16b22c540db897a8bdf17bc4158c69161a17bc3a6882b18d209543368ab719aa36fc6684cd5890211cc0e386948e9b120423c92a10e993346239847916b2551a12ac255159131a6641830114cd20ae2f784d918d2248c41593fb19622adc4fd868d0c7e2b2c53f87eb0a3e2ab2658c63913f531a62f78607161b18d456446078c0e2b22415c3051905181e1d7866d09b2101439d87e3165e2adc56687350eaa36fc99745ef89b2005c0788c69196217bc58681db20361c844158cc30c0e18d43f18abd19971cd43aa90ae8c0f31a465885ef161a406c3034cc394d2241e31a8a62905731a42f78cb1161a005c0ed8619045e0dac66786d28bdf32c46348619045e136434382330bde18d455d87e90da6333c53145ef996231a42f78607813e32a44be45ef999632c40e282330d0e31a426c8401080617bc55d8a390fd60d045528f231d0e147c2248a768bdf) (ReplayFast.packedGroup 6 0x389c36a4881880e1004202878f259a1cdc55e8635158d15ce00e81fd023211fc1b0811511010bee26c8d01070224740fe83610ae60e9c17d82078802101469e8206874f0e9c0fe457383fa08bc3d583a78ae615c4103436183fa0e0411784d9074e24745e28d010eb60d8491d8867040d2f1626c8381074e24740fe822f14d229b43ed8a6b0eb60d8491d8a07145d247671d891c874f0e0426c8407080a3f947f883a7178a320c5348ce114d52f160fe8119045e11fc2398401003a1c7c2be87ab00c64f0457943a7880a101c7f281fd023210046868f8d074e1e8403143a783fa04646868f8d09021d841d387d1178a0e0411784d90daa2cba6a7ca45023211fc239840101ea0c3c76988990b06215409781751a57145c4c64d0d88fe007408a8d4b0221340668687e90fc62b4a62fc38109b20aa43908ccb14da1f84530801d03fa046423f822f06c2306608a85aa97931cd43aa80f1215d2b7e26c838103fa2f1c56f8a6d0fc229842b88a06978f03c45334adf8eaa1cd4857871f140f02c452e486789b2101c20084050fda1f8c433871f09c615c471d8aad0e6a1d54078902090cf219c44148e783fa046423f801d110204549e08ff0910707f42008063045e1eac0fe811908fe007493648818802018a433c1fd023211fc239857d10ce046423f8401003a20ac7c881111f1a22044418a2d01622922441c32d1a5522064e580b113a5219e23f8473023215f42038401080a00743d0882b0e6a3e447f2878f022203c46e689dd01ea294a2b9c4d903fa0e0453482890ae22a442b98673815a26722b9c7210552101c2008405208e36843c743618e421d6c1b087a685f712041ba8214851338ec55787350eaa3b3c07890af0e3e1c84103ca91016228fa0fec6730ae60bec1c0822f09b212042038401040e185c370871d165e0a2451f8acf1a1a0b844a48cdf2a3e22045ea88e710ce07f45e48c6683fb078c200840304ce07f465787f7809a117a144c22f080213642b98381040e101c30b871d165e0bec3f48bc7200225fa103c6730ae60bec10387f70702136420380170806076481682890fd2392c3f68407080640b42bb8e5b096d0a26339801703b607642b982fb040e1fdc26c848108e6100444185770af20de471d8aaf0eaa3b3ca8f82891a02484c86c4883802e19cc0ec857303b60e0411784d918be2cba339c57305f6081c3fb8381045e136476e8b2f0ce6319c44187e91a1a337c5ea88dd0c722ae246ec4070802452a441c4d90ae60e0411787f7040e0bec76e867319062cbc2008e3f06e6220c4bf4673845e100426c85730fee081c17d8edd1d3607240e28bc70fd22ae43398a12910706b41478d008ae708bc00b857329561c46203840115bd15ce17d84d90902101c20281f30e2238cc4958573038a1c6c687457389b21c4417d81f31c664dc410385570fee323c6a787eb0ae51c4638882fb040e136423f84730802447c4918747191e1c64144857b0bca3402388c7110fee08bc2038401002e2b7ca4047119832323c116822f0daa4dc417d84d90fee281c60c8c8f1a9e1fac10385570ae728f45568ab70e2225242b9850911062a3c54e88dd096a134a647c017191e076a60cc7f70902306276ec4d90aee0ddc39090071c753b6e5568ecf8fda2b22766c64313e5396e31a8aa69c7738ec55987e3155d38ee3f687e515a138ce80d89fa96372b343f28aac940f1ccc1038407080a1db6600878e8e2702bc291899a896f2a943f68ab885f72c6c3fb84b7002e0bec1c08a63045e100474d871303b608b436a471386ee0dcc5358673140d0bee1c084b714c608bc200876d14d63a6c3398a0705f629a438981c50c8627aa389ca63080e005c20181d9205a1c4a17dc76d096e081c23f8473002e38cc2bd871905f61d1c0ec4e338702081c3fb857314ba248c2918a2f015e26323b6c4b7040e1fdc1c0857714c2299c1c08a63002e1db4534901b29551db61c084d90fc229b466f87138c6a299225bc207045e101c200871308660e0411784d9080e100425b8adf165d12de1c0822f09b229ac2008e9b0eda1dc42ab847f08e6101c30b8fd90e4a1c5c52e857b145e29a42dd87db0e0e29b44418cdf11ba175c53284d31d163a1c31d84b7096a491a389c22f0e2608b436a8b1a8e271fdc1c084810d6a1c4c60cc35f2a451c4e53584d90902005c0e9937114d22cbc3ed8a6d1c662f2235ac4810e25081e3fb86b509020e041038c1914d5081e71d84d9045e1d9c1c08b2f14d21f6c5368cdf14ca18f463382070da938ee200822f080e2b7c26c822f08022c6c6488923002e52040ed8c5f85121b5258dc38114cd1ad63fb840109b208bc58d8c91044e1ad25b1c42b15811ad620084d9045e324424080170d6a100426c822f1922120400b8c5f26e22d8c0ed4c5f89b21fa43b3838109022cbc71d8d0c9637120458d87f7183308bc3d5871386f21c4a58dcc190fee0e0426c8b2f178e2c6c62f84011ce60efc7304e4b957618d45ea4bc789b22b3c3f18ad307022cbc2408e3a840f10042018207178d38fe11784070802005ca2581d69c770844719c4812a3e1d8410a4d27803611e404380890d5e48b258dcd271635317e147897e983330646a78c5e9c5b1c642714d4f845e101c2008adf002e248c0ec8acb0512353a62fc01702f2248c0ed4c198fee)) (q (ReplayFast.packedGroup 6 0x18bc4bf82d1058a0a5c11cc1b707e906ce3d88239036608ee154838e836713640d9823b0a2a2a3c3898a3c89df02bc4cd423b95961f7455641b3847606cc2928519133e248c54980af148106ce0bc823b03662a0a11dc17901e208e43d884d90fba08ec552838f0a4605e451c8515197908ee26c87dd0476149428f8519132a248c54480af146d08ee26c87dd047208ec27785a318522a222d1c515080e100c32289ef205a18dc54644ef94ea1454537423b89b21f740fe840b047629d21c7c733090211fc38d90af0eca0d5436d423b83fa102c2918923131e02bc51842398f6201740fe84d90ed214545338a5d02f2147c531840b14b501760fe84d9075e01743d887df0ed23404495851f0a2a05e45418a9308162aea02ec05d04722b3c26c83af04762e6c1c7864718cd0e3e56784d91736101c201902d051318ec5ea423b80ba08e456784d9075e2cbc5698cdf17aa18f46338ca912fd08e602e823902f22b2a11cc05d124629040d98a830a3231a20d9cabb03fa11042058a930e321d1c6a4405d89b21fac0d9805d047208ec69482892a3e1b843a3838e847708e40d9805d03fa14542d1823b0a3e34dc233850907561abca8f922d0faa1b843a487610b0e148c3a385a7033a0e2c33289ef151a264454384ef1491199620589f5156a265c54c8a4f09df0ba40f080bd08560a9427745a793da29bc53b898f14e2291c53c82e903c21c2c05e8731096a0a941c392ee8477168c0fe82070475168e2918179151e266c0578279924628f211cc1b300ba13640fe823904f214542d185a71256147c0bc84668b4f07f42408479080648b428f85a71fee05e435e45a78b4e29fc4f68a770d5219922d3c2070d52169c20589f50c7e2ad22d3ccc11519168e0fe93710a3e119c35386e10e8d119e5428abd08162a5213cc4d90fd607f413c84d9051234a41c7c38f154a05e60d48178871f27cc66f8639154d09e69b889230e8e2a9451b87191512102c53a8525015e265211dc51f14fd08e600d8479011906a63428710833b276420589d282a3101c2018cd480bb13643f483af003611e44e08b2f1a0201740a88a550ec2547c046419789024cd20a8c05d09b20ebc3f4848106161d3c197819716c2054417482e118ce28fc0e2821482a3136411d8c83054a0c2c1d78d01033a277c1c58b2f03524e442d18a9f017e08e45098279061a22544448151077e1b44738423989024a7a0d4c23b190606a44ef838b075e2cbc203847908062e644be8467142609941c7889710e608e40ee81e30c662f5211dcc830352277c1c58d01075e2cbc23c869b0d521abc5ea8b9903c625f42338a1304ca0e3c437823a88cf0a3c5744197865e1d3c15283af09b21fa46418d01033a01744ef838b165e0bac0bd80bb032e222411ec1510d521abc5ea81e3173105460ee84d9080e100c3198bd503c62e649c8858702a2119c186419d89b22cbc20384030e5e1cc45ea8a9f0d5218cc2d182d10fa9065e26c87e900ba277c197838b112a3f8202ec4d91a02320c1d78b2f0fd2100c1d681971a0a352c2d3805d1a6a1a6c3578a55153e2f546ab8b9919b60a943a7832f03c61db426c83af165e320c68085a7075a34d45ea81e3033a0314079903d1a4e225c97c887318ce099c11e476d933a0bac05e8889112a3f8a0cec3ad033a545a353c3ad27550d862058aa4840f2adc2058a8e8367081c491811909b21fa41d78c831a0234341b08381152202b45b08c83040606cc4be43818802101439384e286c3046426c8c83075e11fc23984010806160c2f285170a2626745cd81812029081e08c84d90fd60d8410382fb0a4628dc0588a8886c31fa41d78c83147e02ac0588b610a2e2a4217dc6a7146602ac4c8422f951e02c451e42078a2a372a0fec4d9070207f4103836105f608bc3b4876d0a2a20aa3b6c4d9045e1db40fe82fb0fbe290443380ab133d219e10384d906c208bc1c085230ed11db60fe820705f60e0451780ab0162263428e8a5c8ed334a45368a6b0fba29822d5cb1b14cd08be44182070e66101c202876d040e1c540fe8119045e11fc200801d0f4e1d6c08a85739d0604847264361840e248c1c085ab06c228bc535820703fa046411784d9080e1004202857319220df47f28719140d16ae1038715074f30046654361840e07f408c822f08fe11cc20083610a3a160c1d381fd05f6081c1b0851d148202c4549436186c207f408c82070ae608bc20083a7874e3a6a2b9c47f08e6160428a8582874f07f41a384011e52239c579436183fa0bec4cf80ab14810bee491820685132b2c3f58aac840f07f426c83610ae6081c641801d023211fc60c42078ae607f41b085ab14aa0bec00e811908fe045426c840105123e444ef80f51b9a332c1d38721040d16ae2b982fb0b56219c1548721199516ae2b984d9003a07f408c847f06c204542d58c828ae70bec00e81fd023211fc1b08115070208bc26c8407080229a42b98b2f14d60d2c74d8cdf0ed21dbc3f38bd514c2353c4e783ad0b4e1f4c3708617198515ce1c08a6905f62f1c665871d14c6190c31a875885f700740fe811908fe0d8408a840100c60e0417d8573145e29a426c8a6d0fb62b7c535457389b20e0417d8a6914da1f6c62f8a6a85f713640fe8361045e10042018d0105f61f8c52c8acd065a03c474d85731102) (q (ReplayFast.packedGroup 6 0xccc2b68515040e1c440da4207825e056c180819b003611e43a9808d182a1a9a0dac97312d6102c4b6419b82b630a40cd81b514fe04bc0ad8301017e2b3458083a107e211fc239857b040e08b4647871708fe101c202801d1fca17d4120c115040626fa103c20703f908be1b08a88836b149428c819b04f2066c2778a8e8337056c09780bf033606d411782b10a4a14644d080af152908be180903f18a60a5c4b582970802005c00d8403194507ae036845e836b056c18081b5017e248c521419b82b60c04220819b036a05e4078873302b604bc05f81fd090211fc2338a430e32181c0f541b582b604bc32d8481074240fca6b83f08337056c09780bf15d60abc220817903fa005c38c846718a607620adc0bf00ba29b40ad8a6702f2337c5318a650c6e01740ad8a67045e26340cd8a2f14b614640da415b80ba29a426c80bf14da066c5178b2f0fce2984120815b173509062908513036a263211ec4031d45066e491805d09b202fc5368b2f14d2337c5ea8cc3039218f4633415b99be0a22097c12f12460174097815b14ce066c117c17914c607f428e8a5d0816149452d419b945e299c4c6819b036b02bc52e419b82f2298c38c85190e8e296c32289ea82b704bc0ad81af0a2a06d4491815f82be26244d480ad1465057e17d89b1015e260a0adc12f017e11fc20284790806056c16982cb07420e7c1cd85a7079e2acc52c89e30b6a1c6c27e8a4315460cd4a9a415b82b604bc18083ef02be066c0ad8c04833704bc0ad819a83c710042028e2c8337120410a81b3191d057e0ad812f06020fbc0af8481268a323c097415f82b604bc18083ef06da2fbc6e5822f137d056e0ad80bf1ade2b341e9812f0602005c00d801d03362c7c3ea815f04823faa0afc47f08f2057c35c419b8902107413a821702b7136405f8d6f159a0f7c0fe847f0802005c00d801d08063e347f891d5048e43c40ad841d22fa04441458287034e01b4a1b819b0ee61dc472184471eb1066e7468e870ede110c2288e36829f11fc239857b028104be26c81a3025e078c0cd87e7017e053c50a41e3852e06dc58a412f834613640cd87e7017e01742038401165e29b4530812f1a061a9c35486c50dc22f5430b8906825f01740cd84d90fce298409780bf00ba08f453641a389b2066c3f380bf00ba068c5368a6103c608f62ef8ff083c713640cd87e700ba068c53081e3034225a20f1c05d034613640cd87e714c204be0b9812f035a25a2097c05d139e29143a784d90fce29844d6834b061e03d444a889910aa04bc2af8a5d1a560e4415280bf00ba29b426c8b2f017608f491441a389b2066c3f38173017e11fc00b801b003a0da408c814f1a822c549ba83a11812067c6038a0b13ae04444ca834d05c62934152874f07222c745fd88950b0e48a4a498d350d5e2a9c0f18a20829f13643f38369023205cc23f801d034606dc0da811112f6257c4c0895b029e0b8c4b3414f81760e844bd82a50e9e0cec1c8830f029e22542c39229292634d4357897503c6258a1b4c369035e06dc4ae4369802e006c00e89b703564dd2171c3691f1906ce1cd82f506aa0fba0cdc0bf00ba12045348ad10742066c17a81b317de4d141f741b380ba29a426c86d105c62c520cdc05d14d2066c2d686d1138228fc02e8a6909b22c540da8712833701745348a3f05c6066c0d9899c8b5b06ac4be45a38e461a5a0cdc4d9162a2abc02e8a69017e2b441d0847f08e6007417f819b034e0fbc4ef8111138216042ae836914aa03d4729436989021d841ab951f042106ce4be81ab0b5902fe02e84d90f6206cc6a08e2106d21f6c53485a3017e0b8e0db897c817f13643ed86d1017e0e6c51f83f307ea0d6417f8688817f13643ed8a3f0e961cb4240847f003a29541c986d107e615ac1b689c1022a02fc4fe82fd0cb6085a05fc33505460b8c3b68a2703be1da41fa839f13be0c3c07a88951c8e22240ba80b1017e26745488505153d1db632d876985fe1c4e055899c8b4706cc02e84d906d21f6c53487b11c42350424082f50b46196c30382168da30a5c4be460785ea0e6c1aa83f08b470bd426c87db090205cc0d181b5035e277c4ce89c10176168c52a839b06aa35b41f745a38e960cec18780f5029e22642cb8855153e04bc2af84ff15210da626c81b30f62350402e8a6b0b462a4c3688521133e0da40d7838f815a270a1b4c4d903661ec47108d4100ba29ac1c7871306d2181c81b471389b206cc3d88e2100ba29ac1c782f50cb6350436885a308fe11cc00d84790b0617ac28385b9073e0fd414b80888da3168c549805d14d60e3c17a84d903661ec471080f11a8207f400d801d194a102c55d87250b4e494c36881b5007e0fc416d835515ed1b464e18665952602b44cf45a38366017453584d90f6238842d18607852e25fa2d1c7b109b206cc71080f100ba29ac1c787270b4e350417a85a307e9169e240847f05aa0e6c0f545a3836e25fa1c7c1b3159e13643d884070806168c8168ac51a820e3c54985130c7632922d1c38f152606cc26c87b11a8207f400b801b0806144c652851700e638d21c7ca410b460e3c56281b3159e18f44ff45a380ba29ac26c81b30f6238840788d41090211fc20282fd0526168c36a83f507e60b541cd86068b4706d4586438f8366017453584d90f6238846a084070806) (ReplayFast.packedGroup 6 0x400c95f4889880e101415490988d171b4434548738e661cd440e430f93360c3c51e484995922b0431a8ab68db3101c5be406b92f601ac4bf44eb817a21044248fdf127613ac36c844690ab0b1c97d484b880a100c06884fc8f77101c20086ff0e021c2430b8ab8888f0bcc39f424785e60bac534406f8e1a1c0451f406b825e1f6400b801b003a111c3d8885500de01ac0b985e9103e1464286937512da25bc2c682468b4704bc3ec8a6114ba091e2ac865b11f61742035c06f00d6215422387b1025e11fc2398017003611e400e8247103e4dd443385190a1a15ec4b6896f0b5e15642c68f06848f111c42a8969071a01bc035895b025e1f643a9848108e6204c289897d12da4e5449780af129a259492781c503921a6c34b86ce80df111c2038403205a03c403740898f760222037c7b10902100400b801b08f2100c4ba896b0ad201bc2d1887310961b044b1869d048e220e79c84491e8521ce4ba87b10802101400d84790806257c4468b3d12de10ac2cb8f37089e3d522d1c7330b4521560978407080640b440a887310a9220604f8cd114f219045614879938226ec31d89ae90e704bc40c881505fa111c3a587d9080e100c81680f10ea6100400b801b003a117c035804d12ea25f49ba895b05e6223c4978939129a20a42d4886f12be258c1cf878312de16344d5937f02e6060c4b383ed06b22572437c69d24c101ae200840300d5219e00b801b003a219a035c06b08bd21564ba896b0b4718ec4be4447888e260423c801b010e0224078873511c215a2223c75310aa11e400d8089010e04bc22389810ff6200435787af0a561b3c2d192c690cf25a49ba818712b5218e4318a5f153e4e4c5254863935626344c593931339215e534830d14a9168e2408473080e10147f2820d0b452156097880313010c363a78387065e0c323d7c05d080a100c06884fd0bba51b202ec05d025e29aa05fc12f017e2b4a3b6c48108e6101c2008717038e1a5430b47698dc21f423a9c75312f61204a6647538ea625f43a1c569002e006c3a1475392fe04bc4bd873b080e100c363862b0bdd1d0e64c80708e27163c55146d186820cbc51646c5865e294235cc387065e0f0a353c9e9068227aa344ce670eee397a1a5c54506950cee241921a859f0b3c19d45a78742169a32dc7dd18b9189609b8bb08b5b0ebca8d45a98fba306a2b6c49f0c4915ae1198b4a8abf065442b44ef84522bea231c3011601111e0f29544859f0b3c43143a58e2a0e92025c49f009510761d08d54825f1d9c09743f1855253ca1e9c49f21910e46a4e935a80f701eca2d4361808e4c9a1a5c6f320650cee01691f885c704a423142b180464f22157c49529e10a0e227948e82a705cc0a942758936222a123c44f1ead08b61fd8878840f51543d7415b825e017453580bf15a60984199815b159507ae2038403205905d6097897e82b70e8439a84010036100c14b828305261aa40f8815b1c56117c541415b802e006c63c412f82b613641038175162a04bc14b822c825f07ac26c820702ea2c546a0815b025e12041f982471a9a475410a424789b2081c0ba822d802e006c00e897d0fce4dd20f5c15b09b2081c0ba8b15025e11fc239801d051a4db41f98d8b0b020d5c08a820282eb08b4290817502b604bc05f81eb13420abc1f982470c0e0d6452180ab1389091e05f812f02b609d40f589a102ea0abc2b583f3028a4db41ab81cd138a03d452c41eb84ea0514116817502b604bc0f583f3048e4db42d48357039a256c4b380f512b9091e097815b02ea091c6c841eb98a6100400b801b080607aa13ac22d02ea056c0978401002e006c20182750562314c0f58d0d07e6091c1ac8d98856309d4116817502b604bc05f81fd13c60abc1f9800502d6537c2f5427582ea056c09780bf03fa09d44f1839f055e0c240b88005056227142eb8202856302fc0ad812f07ea0bf450082c5040e2b44240847308064db434b90110c7a2b1a157c297130109d60ba815b025e0b8c1238d9883d70a5c0f54175845a056c09780bf00362b341d0850704ea1cac54e82af04c20ac451e860724a6294c4df8d0d054a14844cd82f3017a03d44ee922d0d3641e41288291144a27ec0ef8fc881eb05d407a8e46856308b4158852113350ac6158822c861f02bc54742b1815e3452157c15b017e081c56683a1025e35a41fa427582b602fc1038acd074204bc13a83f5058a0bf4203840304aa18bc5614275840e25f413a815b051312041434275840e056c13a828112f909d6103815b017e2b341d0812f07ea100c2038f8515860bf412a422d840e08b413a8ac8850f0a2c1084275845a29fc13a864713f509d60ad812f017e2b341d0805d14fe0a1c13a83f109021d0ca6b428782b602fc56683a1025e01741fa82758c8e33aa116c20702b604bc05f84d9080e100c1168c53205a2b44652863b158d08b6103822d19be09d44fe89ed04f318ec4fb427599be31ac66f86470c7e2b0a123c4812a3e1d8410a85a91a4d08b610380bf09b22b4465286471401081e0ad812f017e07f4180819b0a2a081c0bc851f08ce40fc14b81b4840f066c28a815b06021ccc09780bf03fa081c5a983f105960e8485787170a3e119a103c19b0a3e066c28a815b017e081c11d8a951486148c05789a0840f04bc0ad819b06022c0439981fd04c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c1338a1d1a6e2eda1e1c3c3068a0d0450481cf146106363368fd8821301ac078880d0e3a1a0426c8ccb150a1f8c52d8297036e2ca2038c1b5152101ae4bd850f00e2119c084896d12f603c4035871f19962764287818d09b1119e28a878a836b2a042058ab88213131c28781fd0d3201c42338523021206d2233c69900e21e4c28487950212131c4ec850f03fa13644b9846708161f8c54047958a1e01c4035840508061d54815410993b2143c26c810912f601ac38e897e8f271a64263897b0a1e01c43c5852c8d3301c428f852100d61e4c34c871d12e51a664ec897b0a1e1364035840708021a643f18c7315711a664bd80f100d6332c34c8abc8f27101c20080170036100c22f806d205a325c4ba475994d2330c53186430eb11a664bd806b0aa3101c646450f80e201ac406897a83870aa439086fc80e301c44b48017003600749ba81c300d6266c3f688e08387070c035850f0af225b4203840509b21e4c3c3855112ca0b8434c832912ce0aac2bf8fe50dfa257c4c087390e6625bc46f897c8d3301ac0e187870f261e6c34c450f838601ac23f847312ba15f438f850f09b21e6c3c3855112ca0cfc34cc961120d0cf619e8a048aa301ac0e187870f261e6c203840505521bf41648b0485272a445468635151509ee3d68214838725ec34c84d90526070c03584070806201c3fa89d90aa240b43ca827a905724943a6d1a70e7e1c14519427b80e201ac23f8405003611e413d857f038216d44928b3d12fa26044af896d0e9a25ba13dc017003600749ba897d1302259c13d89651296469a3cac1c912fa25cc31a89748e9b0bb446f45518526005c200801b0806154234cc0710d3225a43a689708d6b3b6c533469980d61c54287c99b12e10a4e0e1806b0d6a050a0e1c07100d6143c0e1869905261c7c3ca872107c2307a149c69900e2143c43381c31ba601ac23f8479199625c44ae8981052609ec8308dd48527101c202878905261bf234cc97109b201c428781c310ce01ac4ec87ed13ba23843f280710d32374c03589d3199627c441589c493e312042398407080a11e415486db19961bf485b82031389277626c806b0e3e266a4ecc07112d1274e038806b1d9e2f2448e46998e661cd448e450f8a1e1a644b0c0f112f51a6600e801700364dd44b0899b09b201c44b4895d064e01ac20384050f12332c399898112fa0e34571869912d9266e038896900d61f944bd897f979226024b0c07112d201ac3ca871509b21d363f6897c8a1f01c4035847f003a143ca07918712d225743a68965067e241c38f80b112d9241e00e801700364dd4035847f080e101423c8ccb0dfa2604830827b1d151d3600e801700364dd4035847f080e101423c939b0e4225b466586fd0ab62604830827b1c0d1b7e0028e948a1f0cdc4ae439d94be1634536428d8a1e2802127c337136101c60359013073a01ac127896d0e3e0a3400b801b003a1a642b8937500e22584161874c80e3007400b801b00d6093c4b6871f00e21a642b893750aae25940b987d90ff2260413d86df120d25861ce806b049e25b438f828d09b20fbc1608301199625f43f08980873b0e74035469988021014271407180d6093c4b6871f12c22574146848119de101c20283f3052617bc37e82c100e117be16482d507d90a3603585ef05190a4e23f801d0eb61e1c08a8f70851b0984035833312fe1c7c6658981133625ec149828d09b2005c3f0869912f9266e4cd8970938f37bc55649af8e2a332a4cdc06b080210144bf85711a7925fe127896c92d71c7c665496180d6093c4b689258e3e222a483c06b09b2469c405897c91171004202857909c51d0e20384051916221439b841d0e3a3fa220ec40708061aec315424f849e01ac3a1841d111625ea470c71512f9222e03587550e6a07cc203840501e21aa437e89750e2a24923a1c98112f601ac20384010e861d4e38e8c728e87131c3a1875312e207f412781f30802005c00d8403196606d23c5c1fd02f2147c0da475389b201ac3f083a512f91d0e03585ef901e25ea13dc8e11115093e4b0824f12f601ac149880f0da5093e4b0806b0902101c201824f205a203c6778cce849f258435d824f04f60bf403584810ff233fa13dc481080e11e4201829304f61e2a2b4cacd0d3a2b02287c9070b22271a0bac2d9059a2d72079ccbb147d01c616583ec80d701ac4b0897b00d615a400b801b00da01c4290852502ea03cc40f8cdf0bdd03ce0358017003615a403680710a1e039c07780eb0a4a14844bf81750fb225ec3a98803007e01bc4b5874308fe11e42d782f10e7e24bc4988891120a03cc4cd8a350cb6290a079c47f08f216bc54b8ab30dd6275c1cf8bcd07da03cc1939259188e293408189b6933702c45bc899b149626cc1cd835918a1266e7ef939d0cb6278c52c89c502062f324b5c06b002e006c2b4806d00e2146c4b64963957218f455a495b93e618e4552492b93d627fc4fe87bb05da18d439f89f51262237443e89e90d4e0aca483c5870b1a212c4f848fb945234dc56248e793fa18d44fa48e18b0e1634425896e91331204239868f039e1a5244bc0051ce522361b6888c8e871d0c4be488d890211cc34a82b68d4f1a9c4ff488b8b22257a35dc481002e006c23c801d08062f845e786ba8e8701ac3a14707947a2b2454782e70e0e) (ReplayFast.packedGroup 6 0x1dec33688dc818b00fc078857f096e13643fa80c5159d15fe2bf803e851300fc144857f94d2337c31d8a64851300fc2bf8289030e174c4ce8cdf158600fc03584031c6a019431f89fc8ba700fc07884b709b2174c01f84070802100c34c8fd90d9211142278f188d3300fc1d2c6470749174e01f80f1096e0a240bf84d90fea337c29387af0c76276a25bcc83199625ac38e84b708162a243f68a90851300fc144857f955e337c233c63b154d0f1e38e8cca851303c41448c830fda332c38f871d00e10a2626c87f505120ba417682e113fa2b3c51f83c914aa0cbc1e388a5120a07140e48a1321c22ae21e4c735080e10143b08fe511121c9c038428989b21fd414483c71f0e0f241938389070e119c51489c914320d1c3b08c7b134d119e01f84d90fea0a241e383c907120e1c2338109127223fc7c3806b20ba15fc8b0807f139915fe2c3844f0ba5119e65c8a27041a2952144c289007d0e9666f88808513229c499810919be2b0c03584030c7e111422789fd052a3c62084c4d90fea223c062c63b19be2b1201fc10914ea00fc52d8a7f018a0a2454087ed05da136415287f515060e9423388a71266223a233c0170036007435c83c71f0e291c193834713a21d8463d8bf2874b2a0c52d8a8105da1fb40358481002e006c00e818502fe2fcc4e8888f12763fe435c8a470ec20cae63d836300fe0842152ca5b14ea0a2454087ed09b20bb400b801b003a207c152818502fe061c5f989d1131e31fc2bf8a311056291c8068920854b2a141c68a7515021fb426c82ed01e201ac2038401080a0f244538933257e29bc38f82a5074a1ce45ae87891ce20a5430b832a874b228c4a688a712662a04538858d0dae1cfa152c78b05490a2652d833f150a1f941c6869909b20c9c4038a83074a0d141a08955141228c47fc81c5051227b417483c8867f03c419f40c594fe03c401f810902ba031419fc7fb135e0172062c109007e29fc0ae8a5b14ea2a043f682ed09b21fd4541832d067e223c497893b11223fe43c180c513a234c41938341273628c2062c10914ea00fc52d8a7f02ba2a043f684d90fea2a0c19682ed111e24bc44880c500d60664233478380d605cc0bf89d1018a119e97c89ed04d2099c5048a1d041a0c34523433f95022a0c52d82ed14ea1fb45378559257e24e447f833f02fe27443d78526867f29d420284030ba2161c97b432d8a62296c53a8a810fda13643fa8a83080e10141968341065e28c452387271fc90cb653a8a8114b61fb426c87f51506263c0c3806b248a2cdc233415d81e2296c53a840708022a143f2838d09b21e0c540881f05da0cb419f898f0a62061c38f83c5114e05744998b5d088e1c0c30b8a76867f29d454287e509b201ac23f8407002e101400d8479003a0cfc53789250a0a2fcc2d78a71030a16345778e8b13a21e240cc8dd4867f0bb41c687e5002e006c00e92bf15c624bc49d8bf31ff234ec0bf89d10afe53b4523432d94ea2a143c18a8105da1f94078847f080a11e420182a50f1629bc95f892f1fbe0cb463f8a310652291c2bf85b513a23b646b38a70865b0c9c23f8473002e006c00e8bf30afa0cfc1a1832d1462282452387210d0e1eb23c5c327002e006c00e892527362fcc19f8a30854b101c00b840500360074298871f02ba1bf43ad8a47065a0a923c1c7e509b2201c5418699068a0d041978a091462291c0e289ed04ce083450e46998fca13644038a83074a25547fc894f120a1d2c7cb8a6f0f0649240c386988f070bac34cc51d131d0e969c785a90b0e16344e8884b14e10a260c39347131d00fe084806b007e054414483a10ff2301c53f80f119961c7c38a8530851300fc0848a75150a29fc40784d90fc20e94540415182a201aa143c281050d05461408150807f2a0c097803f100629fa0a8c28900d500fe541812f021200fc4f6839302a229e21c9c393150604bc34c8a8514ea29c42c68a830e9604bc3ec8a8110360bc469b888f143a24bc1cb94be87272a0c542874b025e1f6453a839314f21a64540881b05e234dc4478a1d125e0e5c4a687bd0b52161c42589d08d33205420e4393950604bc0a8ccaf102a29fa01fca83150a1d2c09787d9021229d40f982fd14fe03c440a815115021c041c9803f125e253443785a9143a1e0c4e8403fa34e111c518898f019200fa1c9ca81025e1f64538839312a224cc8d3809f039228c21c9c74b025e1f64035886f0726119e50e807f13a104260848a7e87870ccc13083f487270e642cb938c854b222c5f941098d3227b41528a8105e204243ec8819101a200452d8a83150a0e34380873f12763fe48e08a7708ce0f0a084c699054a2a040978a8302120cae54089ed0c8629da152c9ed00d603c42038017080a006c39988130a461424097898f00e629c454182ef017a1cc438a8ccb0dfa2a143a4875b148e0a941c9878b14b60cac142828f143a28240ef94511f290cae0978a830e6603c420384050e2a1bf43ad8a470daa1a1c5ac8a0904d20cac738478b80d60a5c0db80968d331a645408813223e04bc541469983e6054439d850f025e2a0c084809e8a1f07cc0a8806b0fb22064406880114b62a0c54282ed0e021d2c39f892f127625347fc938f10de287403f89d10b2e29c428584ff131e29bca8480af068a28c40e28a0888cf0424541812f1032)) (q (ReplayFast.packedGroup 6 0x24bc0f080af134226744c686d78fc61364406874283c32a544c88a5d13de2a1c35a872d071a091c05e84d9110e20340f0841d15191b4636b80af13422674368898c8daf2a4435a91a68da31f8c8d342fb86e6148417d8513183d1ae6200840308bd0bee1b9851305f51ad654a8a910fc62972353c71d080e100400b86170f321a348c843c7878e2dba19ec7330e2a42ba198c331148a0cf451643a7945e27a41338a16837b1014201852b037a0344a1484fc842301ac24083a70fea493410883c78d0e40021d3c37300d632a41d3869d078e221234ec0170036007420182cd01e21a665e78c8a874f1c543f983a68c830e2c1c489c880b726345178a1b14ca29844e782a305ca016a31fc99f0682262231dc47f08f21f042d746078e66120423980170036007434a919103a61fec1af8af6857f01ac15f85d5148628ec4c4869d1fde285c03f89ca8bab1c344a492ab0ef50afe517898d0e1a0b9415f877a8ba7005c0eb457f852a075a2a8c01703b112de3998715080e101437e875b16b225141f94373807e0b862019446836b12042398479040642dc1f0406f880e10040da82e106e608243a9806e88cf3b2c743420980d60a3c14a86c9074901be1048373036a005c03780050d0a074a062c06b0bd2207c0d881ab018901be0da88dd036a08241b982e100de00fc240847f08e6101c00b801b08f200742018685259238d4a30862b00e6222457b80eb280e0d7c85b94e7040621e2104c03f06e606d420182e1000a51840358e3500ca11cc203902d01e201bc240847f080a08248d885310bd24cbc3b28319027a0f8443c413d864604f2104c06b090211fc23984070802101439184e30dfa51342f182090eca207c0d583590b4e0fb21e4c2d505962d721e1c2cb0b4d0e9646e93fa870327bc52e8267143d0dce01f832b82ee2b22170c1b500de01ac203840109b202fc38e82e116de08f40db830d06560a4417e823907e60b545ac8616865701bc26c82e116de08f403581b7036a02fc38e84070802185c34693fb0c0e4b1a186c2c105960f0a170c1b500de02fc15bc71d0aa10a264e289c10fc626b211ec9c7159908be35a882309b1070e0d583ec836b00fc04fc4070806336404f888119a240b432089fc833b0674559871313c506760ce89d70b1a27520cec5910b2e2a5a0c2cabb14c62ae44cb89b905da0d1c0c088e482ff101c20281c280df01bc01f817700de2b220bbc4070806191c31d89fb205a2b0207ac805025e01ac0db83a105164db41ab8c070612270c6868a57133e03d4a7f89e0818b14c4038c47f030901be01f80f100de200c097807119be0f1c562863b159d01c60378803025e00fc0388acf0c822aea038c06b00de3024240924d042101be078803f00de200402e896b078e0e94038406f8afe03140378341065e05dc51f83c914a905de01f80c50afe01bc1a0832f068a0a2407884b709b21fd4203840302ee1b44501820d142e099c353902d06e505de01f83a502131cd44448761039e2812037c0c5007e03c42bf84b7033a01bc0bb810902fe28da0c2c723163105fe0bf91a6821315fc01f80c5033a01bc0bb82ed01e212dc084893911fe06d44d481850aba113c2ea41b5807e03c42bf84b7018a0674037817705da04240bfc93110fa25220bbc47f08e603c425b84d90fea16042018aaf138228fc0c2855d05c208f40bb83c513be0e243d78a27153e34dc561842b07063caa037c0c5033a01bc01f80f10afe12dc2038405036a08bc5578a3f05c20adc52a87611fca1c8c186817f047b08f4453430d8afe005c1c48a27041a076a0bfc06b09020f140bf832b13bd0ade17083870e9e0adc9cb8557129221ec43e8891114a40f462483c4856f251c11ec87f129108be062819d00de00fc078857f096e0bb439f81b5018a0674037803f01e215fc25b8735080e10042028931120a1a6439186fd0e921df42ab84e2836b03140ce806f007e03c42bf84b709b21fd42038405047a102c15b8729045e06d46738fe50ab20424aa985d2856f15fc062819d007e03c425b82b7128e21fc4998949146e28fc1768108856f00fc078857f096e03140ce823d19be0c3426c87f500de1dfc9cb866d056e28fc1b9c63b14750ade239847f0af6252443e8931007e01ac201844508a63cac71b91a70a6229540328363056d0c362ac8467155d08f601f8a9119be18ec546419d818a00fc078857f096e08f41b98381045e18fc54882ed0e021cfc497893b11223fe418685d30ec2067231fc03f036a1c14176873f125e24c449d8891120a3fe41868f970ba61d240cec35f18f606740bf8d308ba729242058a4e87031cd420384050e4e3f9437e83810e92155c2e982ed15e1174e1c0855715721c243be863f12810dce11e803f01e215fc25b84d90fea11fc239858106e606d41c08a9086e700fc1d2823d818a00fc078857f096e13643fa873508fe11cc66f88890e921f043b083730b0208f4176870108ce042449889051f2e1df42ae8381136108f655789c114aa06142ae8387047a267412386b8847b2b0c202801b08f22cf454f842b04790dce01f80f10afe12dc39a88890ec21c9406282890ba61b5c82381c906e627f41348a128daf29541c38aaf133a091c0c386b9878a228c31fc89110ad174e39a88890e9200fc07884b705da1c0439f8931120a) (q (ReplayFast.packedGroup 6 0x45603583730a3e054405f805d0e822fd4084847f08e646c42038405003a20846928fe5022a053c0a18193022d045600e847f0229042620084071fb219b43918151017e01743ec806b002e101420183730a3632a422f85130a321404026881f104a1a7439a8cdf1fca1a1485781d30e92138c2ab812f03460424522898b14aa0d1457a41a382a202fc02e87d90b4a1dfc4a38933108a068c11e8aaf14d2061c4ce423d82a202fc02e87d90e02111c39f82ed1319068e4318247133a4e4c4c6412f82a2090205fc151080e100400b80bf03460a1c097828b102a01bc1bb823d1fb21a140e9937900e108f61458287025e20540378377017e005c11e937903b108f6143812f0516205403781a306ee200c11e828d050e04bc145840300d60a5c203862b0d8600121f5c643134908f60d18287025e0a2c40a8803017e01bc28d84010806117c280847f02a211cc2c083eb08f216bc1bb8eb71d5e39a42e5823c87d711fc23c85af009a1f64035801d02e6067c1f1819d02223e044d989c113060bcc27589aa85170dcc1f5822f017e068c1b9806b08c606ac0a88287025e0fac40d83a10806119c145836d189e0fb416290111915119e2408473080e100434a8fd888c702fc0d1815100e20dcc1f5822e886701ac0d5801706da313c0ec43eb8a3202fa143c0bf02a20a1c56783c38a320dca143c151017e1cec037837713fe0a1c1e183c98c862aea1e1c401080a44c2143c0bf08fe068c0a884730b024de439d806f050e0ddc4ff8407080213743218abb0c2e1a149fd428782a22b2a0d1c0bf0a2a144c037419b9fca085a0adc36d028503d62959429109502fe05f806b01ea2fe40358481050e056c0cd80bf0742005c00d801d0806403c1f682c505fa1a620adc0f5017e05440ad8805025e068c565436983ca1af21b3c3691526270c2ad8ab082b702fc07a819b02b61ffc40187d9064e0d9c1174369981e32544d8436791ba1c1a0adc3a102a213640d18b1508c62bac0ad8768834735ac035419b81ea05440cd83e307be04bc36a8aca833701ac0d5847f003a067c088815108e606dc2bd80bf03360cdc6c584d9100626fa0cdc06b035606dc3ff86db03360d5a07ac0bf02a201ac15c80f5034630241b38d25201d0d9e239848102a202fc23f806b057203d40d18c090d1e06ac00e819f022206c40db857b162a13641f181cf066e307a1abca93138602c452041a380d606ac0d88473036e0ae424086950d2e200c61d84d9034619946c542b980d61204239829705161a5207ac0bf08c601bc1bb80bf08c6054407a880319be04bc120c9ff159e18f456240f5817e118c1d08151090211fc239868f0d2a03d42bd847f080e00742018c8b0c5e0b141f6888d06ae090207ac80501ea0fca05fc15100d602fc15c8817103201bc654841d19150ae61b9806b0802100c15c835580ce117a15cc15108fe11cc2bd824f02a211fc239857b05724b1405f881b06ee03c4240836706d242bc3b28355002e0d5c0e9436982a211fc239857b06ce40141e1436780d6054405f847f08e615ec15c881b052e12041b4872505ea0f241b3869716510f2603580bf10360a5c23f840508f2100c1f682d3073e16d4a8943c7858e432a1e1c3e10286307a1b4c15108fe11cc2bd82b9017e206c394806b052e184459442b982a202fc127874102a202fc35c881500d601a411d82b9002e0c041e183ed1a4a2fd40ec42b982a201ac2408473002e0a2c13dc6950e22076a127c0bf075e01ac23f801d07c606ac0cf8111066e093c1b490b1130627142ba89c2845f101c2018849205a2212108c9a304f605f44c141e1880e1004219417980d20a441054151802e08440f08151045e136448e85ab223e05e4a55422f82a20784117949d057219b46df8b5c86eb0aac3ad833c845f0dcc11786b885f70a3c594428d847a0a34144c9630c8618e4561423d954a3b34557422f86e608f4a084151845e0dc403581ab02a209841f985ef05f60f241448b5c85f701ac11781ab02a209845944151845e0dc403581ab066605441f985ef16ba0012117c22f05730dcca0886b884f726dc4ca818114c108be1b9822f047b0ddc34380170d02075a117c27b03c20844117823d09b249ec25b85aa847b1ccc13d847f0f2e1e644058b5d0666503c6e9827708ce4684743422f84f60784108822f047a13643cb879907920a245ae8bad137d0a26160833304c20fb213dc37300d61004201808f08bd07860f083730a3e09ec14481c5101a073c442428983c20dcc28f827b06ea2c1426c81e106e6147c13d821100d60bd41e3427b86e608440f0827b05f60a2400e90130e4211fc5b784d907d60ae4164817f0eb61e1c08ac115066e26fa1f5c1e104f60dcc809821105f60a245b784d9055216ec2208767080e10143cd87890bd20faa144c5210a26404c406851f09b20a2435a855f0fc619ca2afc0ad13410dde654806a85f7078413d83730a42144c809898d135a02b452e427b85f6202440681e10e4215dc1bb848104f60aa424084730d2607243a142fb83c215dc03581ad06ee0dcc108847f002e11e426c85eb0f56147c28385b90abe2dbc3408ca903ad0a8e3218abc83c310041b9840308be0dcc035806905f615dc0d685210422147c28985070d3a07841b8814283c307845178a430dae28fa0f0c2a30da2) (ReplayFast.packedGroup 6 0xfc6f18109090211cc347806f1e81042601f81fd0802101438f84e30f0e42ba037c03f08023bc46f181fd08e6101c6a281091e7a1374a2681c50222209428181eb00dd04462d384328213351401f81fd0aae04a40f1882502b626fa07ac03f03fa100420285150bc6138c05fc723013d02ee3df86ba812b00fc20084031bc229fc2248de480df2d8c54e403f80d600fc037806906e501be35c837280bb09f4a31405ba3ee10c201fc05b00de0b8401f805d0a3e221202ec151017e0174037887300b6101c201882510421d0403a862f0c560b343df90ae80eb2adc6588ac080df01bc1e180bb017e01bc19f873301e2016c0a8805d0fb21d048578749012a03d403a8a95151627bc5498a5d13621c24174811480eb02fc03a809501ea04440a8805d00de03c439983730e8242bc3a4833f0a1a1f641c7870b0212297c55189b305d604561a38ae48223060c0c389ac821303d404a80f100de1ccc0a880bf00ba0dcc20084030e8242bc3a4845f009a143403a8813067e1f640848a6d073a168a084c2eb13562104421865b120a27141a38f9681eb054405f805d00de204c04a8c2100e902560a8848108fe02fc037833f01e21ccc02e83730802100c3a090af0eca204c286845f08e615ec3ec80f5012a04545598ab1152e1bac4eb409582a202fc02e8407080601bc19f881300ea11fc239857b08020dcc22f84790a1a16bc24080f10e661d04857876501ea0254088862b0d8e18bc0ee9269033a042405d87d9152a27bc52e8a870702287c39682e9017a375c1fb411582a202fc02e8407080601bc19f881300ea11fc239857b08020dcc22f84790a1a16bc24080f10e661d04857876501ea0254088862b0d8e1a6c934819d02121d2405d87d9022a1ee45368ad3140228ac2ac82671e3d04564a988ff099a1742088c9db158a2b1c5468575154d02560a883730802100c037850d017e0174409833f08fe11cc2bd845f090203c43998741215e1d9407a801d003601d406b80d50e8a02ec02d8619012a1a5c1b1820d03e20b741908140812b01ac200840302a20dcc22f8109003a006c037850d00ea035c05f805d102611fc239857b067e11e424080f10e661d04857876501ea03540ce8115012a18643a281110d9d045630c8151017e0174037881308fe0cfc23c8373080614342d787450e6603c42408efb0c3e3c2c088d1bf0d8103d602d815100d61204239819301e904260a8848108fe02fc037833f01e21ccc02e83730802100c3a090af0eca204c22f84730af601d402d81730b4203d60818091000a04fc1b1869681770ddc1b940b9957a18dc563407582a202fc02e806f10260cfc02d87d906e614942868519133e26544d089971326264438585590cb61d2c4a086030ef101be02d806b0802100c037837708be019c08880bf00b61d64037837700ea02fc0a8805d103e337c02d80b9030e256c55340b9817201bc02d80bb0a020a4a05dc0bf048e01bc200840308be0134035806701ea054402e881f017608f40848939152e20a44d540bb80b602ea084c151017e01743ec823d11ca24e4193832f068e20a44d59265149626cc4ea876118f503d602d8151021102e6037806b0802100c22f8067017e054402e881f098e03d4295804d00b61f6408a82470b4202e449c939501770a244fe40b991fe20a40a880bf00ba1f64202840301c202e405d84cd09fa275c2c385d0822b01bc03584010806117c033805b022101d6037806b0802100c22f806706ee016c03a8111933a265c321898480eb01bc0a8837700b601d4084c9ff07922b3a03ac06f0a260ddc02d807515162a4432189ee80eb02fc035806f06ee054402e85e300b6005c03a8109015e28fc37c81d6821302b44e0407580de1004201806b08be019c2898075126202b44828151017e0174026837700b61f64266810907d60612084c06b00de0ddc0a880bf00ba178c2f4805b0fb2005c0eb82fb0dda19b4193877e80eb054405f805d0fb24e5411e8a9280b7054405f805d00d61004202840302120dcc08a807501e2082402d845f0bba019c962881f0f8a1f0499786ce80eb04541b98151017e0174084806b104a14846548075039e0c3a03ac48108e61a541d2405b86e6110403580750802100c22f806706ee054405f805d022a042423f84732362120400b805b0c221a1408881d3025e17a4400876506be04f2097c151017e01742408407080a343c40f405b80ea0dcc03584010806117c033804d02a202fc02e8209022a04243ec84050d9e23745948173035a064c40f852b20ba337c27e805b0c8202e45ce812f0e9a03ce0798a90825f054405f805d0fb224e449d88291ff2038431f83c48223054405f805d01e217ec20284030d864cbc9628daf1b8e36a42dd8b69280501d61b9806b0802100c22f806706ee054405f805d04120454220810908fe11cc8d88017022217a403a8b290d0a074c49381b51112363c8ee8dba80eb054405f805d02120dcc220811500d61004201845f00ce04442dd847f08e646c42fd80751d5904460a880bf00ba11fc23991b1103e0d9c0de80f508fe007408882030422399a08ac3730882054405f805d021211fc23991b10bf611e4201874117ea143428f8115067e1b0c2d788db025e0d9c2708eac825f054405f811500ba1d041b98bf500d632a40d487450c0d)))) (q (q (ReplayFast.packedGroup 6 0x1ee10c806f80ca01ac65483a480cb01bc01f81fd00f6019404a8815102603d204ac06f080e100c04a902d03e6220415b809500de01ec540803f03fa143c03d8a81012a07cc0378407080640b44408401038e072451882e714122a0c1a4870100ca2a143a5806b052a00fc0fe87d9018a1cfc498890525fa1dec0c6853080cb01ec037840708060254816806b052a07cc01f81fd0fb2200c3fd88010fea296c4408a81065a2a0c17681c700ca0f9c3808a09039207941a28a31143a0acc1328bfc813f0d7436d407b8802100c01f807b08923a4a04ac07b00de00fc0fe8401002e006c20180b9021238ac04f844900e603ac07786a70222337c04a4111821204443238caf1585044613c89fc812b100401f84031dde07f40378109013e082478887d908fe11cc2038d37267e1a6c36183a511ba3f648d880951e690426037803f03fa1f6420189ed150232bc3218a7914ee34dc66f933f143a2a1434d86c3072e078446e8a831462493c6018950817301bc01f81fd102a0cfc40980b901eb057415240b9807e07f40378813102a0cfc403873300f603c4240847f08e6100400b801b08f2100c715844900e61d04075851d0a2242bc8d885af0eca3cd479b8367033a040c09d407b80de03c401f81fd00d6120423f84730802005c00d84031bca03d47898109022201ec66f80b9100e2054409815d1c5601cc3a0851d215e46c43b28f3d06ce0d8c0d240b980de01ec66f8d37022203d405c866d0d9e1a6c0848401007e3c4c20181fd0fb211fc2398407002e006c08a8e2b013e01cc0f088dd1fb203ac8d88ef11e7a0256094809513fa27a450089ff13ce469c3a5892f129a498204ac6471382289c0ad8094822b01bc03d8cdf1a6e044405c866d080200fc07a8f1313da2a0450e864304ce29dc52d81e117fe0e4a03dc111022a31b405c866d0802101c088811518263f640f08109007e379403780f103fa01ac23f8473002e006c2018e2b00e646c407580ef1e7a3bc409486830276069403d81cc822b044407a806f017219b43678401007e3c4c6f2840301e207f42408017003611e440a833f102605743608e2b00e61d1407391be822303d403780b90cda1b3c0848401007e379407881fd090211fc2038479080607cc81681c71102201c40a833f0d821d045af90ae8173042401f84011bca100c799806f01e207f403584071d361b0c3428b5d1e8618ac30f8a79156a2b14715809f0c8a1c2440a833f102627dc53280b9154e01944cc82eb030e22ac19383410db628ea084c401007e03d478984031e6601bc0fe840702123a6c3618f430c56187c53c8a0f022227dc3238269158620545324111880600fc2008f33080e07f403781091d361b0c3158f430c3e29e467e8e2b1bca03c45ae8ac5141e11cc24086970fb201ac03281111586205419f8a65158e07241a2874b057d0446201803f08023ccc0fe806f02123a6c3618f430c3e101c315806b14f238ac03289991bca03c45ae8ac5141e11cc24086970fb21c042238931120a00fc0fe8b5d158a1f64202932f03921d2451d83490ef5042607a806f0cda423c36740f5807e01bc0fe806b002e0a3c104857e817f1d0485740bb93fa289c04ac26714d101be53f832b022201bc53f803f03fa01ac240847f0802005c00d801d08061ccc3a087450a4614243fe8809215e38ac20e86bb0eca01cc05d80bf03ca01fc1d1884680df01bc01f81fd0212044407a81150e8242bc04a87c30b4e208204ac407080601bc0848111007e07f408a8741215e01c43158a7f017612042028095033602fa04ac407080601bc0848473022203d401f81fd022a1d0485780710c561d142008a7f08fe46c4035812f104204f404a8b9e827b01ac140848108fe1d94127831907d904be037810908e6044407a803f03fa04543a090af0806100453f8e2b08fe46c40358481080e005c202801b003a1ffc7f287c1027a471c29480731096045c10a808f162605040e2812f06ad04f6239811100de042401f81fd022a1d048578407080a3f943ff840301ea01c4315840114fe38ac23f91b100d6005c00d801d03ca01cc5e980eb00fe045c09786db012b349430b8094825f00fc200868b02760df41b38f24822b0cac53f411194fe00fc20084031bbe11246f141098e7231c207aca7f01ea42bc19e871d013d03d6202803f03fa101c3c48b5d14fe01bc035848108fe100400b801b003a100c370875b0eaa1e1c71586170d76107404a8073017602fc03f811721fe023c0e28f71027e307a05fc569144902ee01f84010806220a04ac403080238ac035806500e901be53f803f080610040378ddf012a101c00b801b02ee03d405f8e2b1dde2b24075871900e642bc81680bb15823f6431b8ab681eb100c01f840100de377c04a8407002e006c28a8517013e38ac03987231fb202ec85740bf880600fc200806f02ee377c04a81fd1e662b2438c8503215e18ec79b85c5155901be03584070802100c037851d1c56019405f80710c562efa05fc095007e100403784031c5603ac9e2851d017e42ba037c401080638ac224806e817700fc0fe848108e61e1434a81c70d1d01c601f80bb03f901be07a8017003601cc04a806b011e100401f8de3021207f40358481080e1014037876d0e4601c441284e30b4e0bf414883ed06da4ddc7ec406f8802) (ReplayFast.packedGroup 6 0x18ac16687bf017d019e032807b0176025401f81fd015a2074201806708e61204037868f0a261cdc99f87bf0a42222418740ad80ce01bc01f81fd080e100c361862a80f7019c05d8095007e07f44128cdf103d019e05d809500f6019401f81fd0fb201ac200840315862b14532870105da02b4553845f0e7e01340338939133220a40c392651356276c3d78a9a815b01ec561809514ca0bb405d8ac50e0201bc3368065007e07f43ec806b0a42266407088010a26178c563873f151a1d2c49880ad120a26ec057877b14760d1437c8a0e81c301ec561809514ca0bb405d8ac50e0201bc336803f03fa1f6424084730d1e21cc40e873f1262241407088890e921d84362877a81c301ec0328521133228ec0578513151902ee04a806f00f6031405d8a6501c20aa41558a3b06522942070c07b01760384553806f007e07f43c8847f080211e45ae8ccb0e7241845638a9b0b1a37aa070c07b017600fc0fe880d158102ee037803f03fa05d436c409580de00fc0fe8403012a203c0ba80bb03d6404444240bb807e07f404a880f00f62b0204ac06f007e07f42408473012a200c34a868f0176071c64540bb812a11cc240806f007e07f440188990d2a201439a806500d6101c00b801b003a100c3158bcf0f7e0b5c16682c5215e04bc05d8afd02bd02ee03581ab02210256032806b0802100c1aa806f007e07f42038403012a18ac361841c812b0254037866d00f600fc0fe87d900d62b0c5628ac7133228ec380874b088e02ac49889bb120a06ac3bd8779064e155c0a14095880601bc15c866d00f600fc0fe87d900d6101c17a88990d8620643158ac3158a2b1c4cc8aa70e021d2c223892f1262253448285a90ef6276c193839f033e0fb2037c065007e07f4035847f08e6101c2008403012a045422f8cdf00ce01bc07082b7039e3f648d880bb1032093c088815e8177100404a8065022a03842038fd900de073c15b806b06ee00fc201845f03fa18ac363813d00ce1a6c66f8d370fb202ec1d38381234e24bc057894d133e03d44c340e180ca0ddc2a88095022a1cdc0708d37090242cc0bf40e180f602540328377007e100c08a81fd080e18ac363813d01c204fc08488fa827f02ec04a806506ee00fc201811503fa101c31586c7027a1a6c66f8d370fb21eec09f895112661cfc1768758827f00fc0fe87d901ea28ac50d838d249d03d601f81fd0fb203d43a59260817702540328377007e100c08a81fd080e18ac363813d1a6e02ea070c06f00ca01ac2008403012a045422f8067009a005c00e801b179e0b44162803f03fa101c31586c70d36337c69b83770fb2206407089fd159e26745578ad1144e0bbc3a5926112a2211493289df033e51dc6178c1681c301941bb80e11576190c4ff40e180ca01ac200840308be019c01f81fd06ee1f6438080e10e7e111c178898481c3025401f81fd103201bc08a8d37002e007400d806508062f3c03d806b0802117c203862b0d8e019c02682c505ae1a6c66f80e10546335a070c939105224bc4a6803f03fa1f6420284030e96493c97f926105760af41cc85871442261c07089c909fa16340c1947717ad01be04a81151a6e019403d8377032e01bc62189e50c86283209ec03f080239ca08ac03f08020254035807b022a283c1478e7300f62b0c09e8ac50e02025408a806506ee27dc178872b007e100422081fd0fb211fc2398403027e0ebc40c8803154e2b1c0a789bb0b02157479a8f3d1bce124425788d3119621dc45d826f08621cfc0ef8397006e47920a7c03f03fa200c5638819154e2b14380806b022a283c147806506ee27dc17887d9080e100400b81ab0e7e24bc4a685a913b651dc0888fd916ed04fe03d813d00d6025408a8a0f051e01941bb89f714ca099c511813f0d5e1b3a09fc07b14ca2b145618065007e07f4563881f071a14844cc813f03020d1c921413f80ca14844cc806b007e10044dd81ad00fe276c0bd8e60827b025403d806506ee27dc15b8288822b01941bb8017043201bc0eb4095812a04541d28884822b0ddc03240f387c6209204ac4010806019422f809500ca01ac0338069080e10044428fd9061d02560e7822e80f701ec04a40b98356056a04ac03f080203cc74d407b817201ec30c8065012a0ddc3428c80812b02e408a8094825f1204239871f0e461a3a079c61900f604bc05c8065056e00fc0fe82090cda01bc20084071fb22374035840308be019c09e83770fb224ac31e80f2827b00fc0fe847f08e60194200840300d646c422f80670cda1b3c2408479075e206440186c1049e08d40ad83671e2a3cd479e826f20ee2562097c0b900f6284408ac1c704a9044623f84730af6056a084c9ff04ce29aa07aca0104ce29b2077c03f08023a7203dc07b01731864032828906ee239a03dc07b017211cc10c803f03fa4b2465b40b9817207cc15b8254818b00fc0fe8799080237646ed8b5c81730864032803f03fa1f640358401080601ec04a80f106ee0adc10486c308be27fc4fe8c0b00ce1c044c28447126224143368219007e07f43ec806b080a4fec99787490ef60c9c1a2834d13d626945ba82f50385025601f81fd090211cc2038401080a11e412a86950e3a1e640e4809525421aec5ae87f91fca0cc46ec4095807e07f43cc817500ca01ac6058cb516ba0aac16081790661)) (q (ReplayFast.packedGroup 6 0x18ac7e18233257903fe22484910852387470b861f0b7a14d4917805b119a234c465800b109a247c45d9195223a4b1c11a911506161a943d985971c3e03fc2f48e0902ae312a178c5dd0da9019e0338bce846f08dc3db86a485df467474c42ed89123cb2174d3eb22990b9e33384a701b2096c0a295110d823afc3d88f9e85c310a434d861f0d9e34e47e18c7c8583024470e42bf9d760a861508e9c857b256446588bb11a6247c22484910c3e194c59991950d3e164c48142bb9cf2440473942b98bc64c4a0e8c09303a10ade1d6825e83a33efc92f8ef9094e055c0e842ab8b8617945b942a5a5164ffa151c767214a1582072c0ed01ca3ff2150d1011c390a5614a8e18852f095c0b0806e852b41040c68c9d1c12526c7074293a04e3872148d041214a1ddc64e812d1b110a3e0938e8c851b0fcc36a8bea851714d42de90cf264903be26680ee85131794468428783f24c5a13ec6930d2e1e64369427b8b96025213cc54d017509560a183e107e606745f2424fa8e2383a123c65103190906a388e82847b00a411dcb57045f514c00b906683bf077c74d422d804a506a108c22716ae094c00b935e84130c5c85341d980e641649cd81d883fb129c0af41f1a6e61a7a0f7c549020d07ae2fd81e283cf173c2e28ec283c719840f0c22b2995077e7628649000906760ce8e81077639c20eec543094a02ea0e6c7df171d070e906857a837b1e749f741b59cb23b041fd84910b9612c4466853511aa219446588c9109a543408f94790292504ca2e93b6811300ec04441a98eee422a0d2c72f0e6210b20d1c12b1e5e051406c419d876e54aa0cdc30b062e42447264197846a4f720c6c07923e1025604a8e62807b183485c815e802f005c01e4185802e2ee20c1c0171681033e00b80ce81a7005c0694181802e079a061c017018505fe00b91c482f3005c1f84177802e51020bac0170d65057e00b909e82bb005c834415b802e498a09fc017239d041e00b8fb281ef005c7c440bb802e121200fc017003d025600b813f094e0254705803b017603dc243866704b63fd484f907f25be042a07bc01701760254705813f12b22334426803b0056199c12d8ff520fe007c96f8145061602640838f7101ee391a031c063244104fe09f8e6d0ca6025470580bb09220fec224861f12b22ccc46688d311960024116891f1176548434f9195046a164c73493f902d6391ca3c91011ccd054618982570425053ea5690cd082d04fe73580951c1654bc05d41158fb20ee41f986d318e902ee08a8e610cda124401380ba827b3c3478441159cc239ac08a80950122382a08ad175022904be266926e822b009c221849124de4f9c26685fb237a399a088c6190c72457435e4109802e505207acb13223503be0968b3481c314d42de8564818b198459340bfa9ca399a04ac0952562398c01a8b331cd902f601191fe81774c647354095812a3972056c543241d027e3098690812b008c6e48e6280d714c4035852e80f704c418b942e80eb1adc65f40718cc2085a037c08f010901ae3918dac80cf005c0f7801e80cb005c650953b0fa5018e24384a50541016e248805b12b1017638b84df263d00fe5d78824803b1164976401b8682175200bc403002e1004239847f090200fc0fe806500ce1ccc00e86ff003603c41bb851f100e1fec85787650a3215ec035871103521b0c90c806303a5006e00e86ff00ba19b45fa801a80d700740358abb0e1e2a4a035c01d0e161c24545405d803a1bfc033873300ca00fc0fe8dbf215e017455b8bf50f0a1464565870b151d017600e806700ca1c3c28c8a8e803b019c01f81fd003a0174405880714cd017600e806700ca00fc0fe806b090211fc239801700ba01bc03888170ffe14642bd823b02be06ac0ad827a80e30074535806f00ce1ccc032803f03fa11fc23984070802101420185190a3e1d04286857b14ba29844108a5f096a15647f2873109a63cd46f48de7148a235c857874f105a01c430e862b14c901be0338065007e07f423f8473080211e428f88150ff6298453585190a1a15ec52e839d0b5e15647a3405d80ce1494032401d80ca007417482eb06ee019c03285251309007600e806706ea0194035848100de01a402e406f80ce00fc0fe87f3100e10741d7807500ce1c541ba8733007e07f45fa8785018a1a340bf8330803b019c3998065007e07f4240847f08e6101c2008403003a0aa438d90af00de147c3fd87650a3215ec03d8e9b0d8618ac031c09506be0c6c1b380ef00c60f2c79a40958db6019a03dc06700ca0ddc3368711013e174a037c01d0552019c399871b215e1d241d78065007e07f420384050a3e1434410863b00e23f9403280670a32147c286806f0e62101c201862b08fe11cc2bd803f080201ec7a58f391bda3d3c27384e9012a16f47a14095954e2934311861d25b901ee03280670a32147c286806f0e62101c201862b08fe11cc2bd8525007e1004560861f0c3618846ee8f371e6a01ec526899515120e1c05e934c80f700fc20084030b7a3cca037c407080618ac23f84730af600fc2008aa1150e2a5c54d85591e6a187c7a5401b80ca01ac654801b00e9017602e8216803b0074032837727f601940338377002e06a40ec401d80ce019428c8525061d006e0338733007e07f4203801700360074201841d179e) (q (ReplayFast.packedGroup 6 0x14401e8173119a234c46788d510ee21940da80391c2e016e01d802901b202f400f4039a14a00f42e285350352093c29a803d0b8a42940d48091007251c473840398a6a00f42e290a5035209e40fb812900721dac9d940398892171429a823b214a026c01c805b0c3a188c0a64039a14a0fec0048039251619540a64279a8e2365211dc72d0e62491a0fbc1f7077a21c413941b580a206d48ba8eb8829b14d42e281292796133c264814d1f4906d602892b111962324028803d0b8a10a40b9849122ea386c01d82e70052036403380bd81963b5a028c03d0b8a1124259803d0b8a05cc13b88cd214a014415e8dc71d760b0470e8e7f036a14d40d4802904763a3a028c8d3123e00f40b98491017a17ac0288ebb1d723af430f827880a300f40b9826900a109e63d99548817b00f40b980bd04d3192416040bd807a233442685c5089202f475d8db71d72385c5998229223a4b1c014952f00020e8c74b90512806394c2fd817982f2076a05ec7d9089200f40b984910852014418781df045244749638279046a445430f8b33017a00bc01c831b0052007c0658b03186e315c6208069101a20644098513185a316c61f8c59188a1c2c13489368637025c22f8b4e861f0aac70d8ec505c3117415586cf089210a430f8b33005e0b8469c81f3267e41c428b904a8557436c289916880a300f42e284490556041402890db1666117470e42ab807a17142248173092210a40ef911d046a445413c861f017a2dc403f8c4a84f3477474e40bd919622ec469891f0c3e525a028c3fb119a00249458651005e2354432803d0b8a1124248802d061e007c08290db017a117499b8e1d119622ec469891f0c3e01448ca41058d9e386c22e8d2c817b436c2b590f680a305242cb86a5046a447410b86cf1cae04140948c10807b00f49588050807b00f413c866d112e3f9c13c866d007a014421482ab012900f601e831b017a01442148095094e3e6c2f2802d09b64b8c30685fb0896439c2488959119a234c46588cf2082209c45d883324e2139419481f91b2642e46c692208653015c32780d711b100f605e8051090e439c016910109b635f46bc92e3094e00f218dc0bd00a210a404a831b22e23f9c73e431b9b7e45c418d4321a8e23a2a18dce1b1b86506218cc5bd29450c4e2b5913c84cb09943f7430f9cfa54bc70642fba8e23a4214ac0051d350a4e2ef87cb22a102f61498279017a3f9c73c40bd80a23f9c4ac9227119a0a5431c80bc852b4104a38908f1ce208648ec429384f219b40288429012a0a4c14a82ab800a36746d094191c210a4e6db8db305250a5613c8051085202548138e0d12b22334426889d28e2096c83f88711c1e0c2c3bb812d21220a2c99c8e091c3224d470f427980a210a404a8dbf04f2370c73e94191fce386a149d4191c2d09e68ba8050848f52cc76041c9898e4a6a031c53b10d501460318429012a01440e48ebb12b2232c2f28dc71b8a52f41038ec11cb252e491e41c980a2018c4ac88cd0852025424883fb127e091472c8247222d01460318051000a3a7473f8063085202547f3829280df04c418d811280c70144214809504f21b3c0e484292456018c014803b011e4eec88a862b0c62019c03786f705ae055c0534063800a35e46be8e1b1c22256432982bd119a386482085db00c507260e482798122543c599922b005e386c90282bd1c31072600282791d3648ac15e82ef039109e6813922b039312441fd8e171c1a386c22492310ca60af414a88cc80db197c13c405180a210a404a806d01ff45c49158fb71d3901b63368dbf00da48ac76094bd01673f9c73f406d889619b46df84912456371c75d85bd0a6a48bc466941d214a3a74244861322d2131c8c785611fce1d9c6538e7e80a319b46df8429012a01442ab80b303924674048808f05f63b046dd93bb0c3e1b4c3ec85e70f2e2dc45c380ff1712023c01d80e9005203ac615806d1606080482741c98892124470e91711c32187c708905327a613941c240b380a2112421480950166024404782fb0392187c18786d305563b22187c4911b8e023c01d80e9005219b46df80eb054201b4100929b209e131c843847b23f507262c3848b0aae19b404a8b83169e1b4c3ec85e70f2e2dc45c380ff171216346158b651606034428084fd0a8a46c207fd16110061fec59c8b4527262e12059c48b08920fec2148d7b1aee38748b8861f1c22117c9e985e51666233446988cb000200240058039006e016442688b1104e22ec13a93d9081e465438785ff098e12d427286dd0a52149c4a1921301ae1cec7078e090c9a150409091b301fa0e540594051889210a404a805101fe46747608eb724622334458952f22da0bba07fc4490cda36fc2488d7d1c3a386430f84a502c648c459988d3119600bc48f88bb21f248148ca82352a1e139435286a10f6219442d985b90bc211d42a5854d04521b4c9c14051889219b46df8429012a03fc01480910076023c07482fb00a23aec6db861f27761b4c07590270bd201b474b8b7104024f4c82788cb160622ec2c7919480a310a404a82fb0122023c01d8029089216f402886d316e62e0c5a8851301d6147c5ad806d15b22e2c31a8b7b015e07245984051889248bc46688b10b7a10a417d808f0892409c2f48b710c3e014217dc08f007603a4014933f2432) (ReplayFast.packedGroup 6 0x1221a6cc890fba1f9c64f413d827a2e8c782434b8b8e16fc77f43478b9e3c342e18f0683ab248c3a381d486830d042df85c91e390d0678f85c31e350cfe56e85c5118d0cf6939813a86732e2c5c787db17190cc66b18d610fbe3462024c04923c60b72039c49f00820af401480731fa6034c1a7432d80520fb48569408865706ac04b4287967e0bf414343298fb6358a18dc31b168d0c864888e8686372e2c3f18b8e86232e345c587e9168d0c3e00b814085f733e467483351a410bd6a74801e851b127c146946485e32fac5e0826717b10b9e19c834519ed0b866648cc70fd232aa12fcc891866321a0b4c16904bd0af639c9426856b0ee468c42b3856633cc68442b385660d0419a8cf68567338c1978ce48543011c9b142998452076a143c855050e082a146c3ad07521afa143cf8f06d106a675681a91d5d09e66b18d5f0fc6346209ed40d027909a6229916c83ef07dc917425d808e5164283843e84ab011c9289179012d093e24993cf0959090e272859884772be40434211898e158a102d30f279907de46690a5063107c629a812d095503e612d80f91235077e30886fc836b132c268885a835316fc75a41798056184c2778229258e0c740bc41a59f8e02ea0d1ce87033a2174770419b80d207520cbc019021d05ae266844524fa45b20a6cb13229904ae15a906725bd0456309812a81ff0f7c1228243296a0a64a6b820508fa456a059d2df1f1900f62f29360807302a404a40018072000401e817318c209a2056c7872361000607f80b3007219b400080ad090e00f40b984292202136c04b811481ff00e400080ad081200f463082a0816702b401c8001007a05cc07f8649016503fe07f8001090e00e401e81730852440426d809722d2045631386cf0c3e4cfc5c140ff800200e4059d1711d8902b605680b328e63a6401c82bd1d3902ce0568039007a05cc0ef80b31d3200e474e803d02e619246d08001089203fc708802900764b1c1148661003e46249678e4d0646017a059c039007a05cc056844301661924134941f1d8102ce01c803d02e6077c05984430072000401e81730852117c04b8b510da6178c5a685c51f6e3862059c0b3022a12442218001091600e401e8173029a1e5c2f1816b2536131c99d416b8f2e08cca0081c923f505360b981e70da604ac0ce83f3168e34646898d1d00d2147c63a86431a3d04ae3d18bc2822b17ec5b540b3888600e4000803d092202cc0e48ec11c3a171473f8173259e009c72c941b0a9247ec76486d3077e041474783f3168e344c03481150c86346428f8d1e820b122c9ed40ad8002175c05684490002150c01c803d12b2234c465891f117619b40b98491094a041474e92d104d20012082c61f0ca607c48ca40ad8072000401e817304ee175c2a181df094a122c0de90610176464c1a584d52605026e2f18b7280734ac4000809b090e00e401e817328e2016c04b9526813745d40028039089200f40b982951d3239cc9d388d310ee51c4741828700b6384201cc4a30002150c01c815e80a3128c2a180ad0bb21e6c39c8838807345d40008477090e0a548ba80051ce625644698877000200f40b9842918c23844014803b28e221c47418039076e1034093816b046a04e4a88828d00ce53a40564039915a4fe40cb8e9e806f1514997400da0ce514a000c00118c200f2000c03d02e6112424880390002385c90084a5119a21340068e1d16661924017800b012e531c04393151c1100368ba92b1049e386ca868e0c800300e425280910b0e00f40b9844909220fec0068959119a234c465884d123e22ec0288ebb0c3e2ccc8ca8001001200dc272809b1d72504432994571d2e1a7c29982e129d5026e6da8db12a5e447474b823527ce49bc35086050bfe132c49486591f4d0146014803b003e0264a9880d928e2394c0a28f7123723b5a006c091007200f422484910b96480446690a5001a014473f82e31ce654bc22e809a80a30244a98917528e2392473e80631ce1003601e81730892124490088d3123e23344269041214a172c01c84a5012200ec0148277001a0414a0886cf00a24204094812b08ba2fdc0a1813b02d6153c0469075042104ae74e8e83044e066c6c09520820b10a401e81730892124490088d510ca234c43b85cb094a00ec014952f020a0c9c99b812b076e05140468235222a09c413781f304320b8c0a18e9d03a6187c8c882f517d10416a97803d0892124490088cd109a0b8c74180bd83364b1a028c4491d8a0a541708104801b00f40b984910892480446588bb11aa219446988f7119a410485285cb012200e4028866d2102504413c824108ba04a405e82fb0fe2381429c873d001902f62ee909d02762fc2006c66d034a410423585370a76053405e861d0bfa10c400685f0829b1dd43008674817b1a6c2c3882d0dba216c43d889b129e0acc18880bd0fb217743e287b91a5d02f60b986d504aa2fdc67d835f19d901462e581a30b9605cc13b82e30252090404881732a5e1174028813b17e20bc45fb40519b861174048803b02e605ac84e909704be3b1c36a825d077e344c8e38a73186100e601e81730892124401c8e191d6e53949008091119a39ec852904100a23afc84094111d321174048844906423b0404dc6cf05c234b2028c03d08923adca9782e31d3100e601e8449274e))))) (q (q (q (ReplayFast.packedGroup 6 0x96217dc02508a24f9a0e1c7a306521ccc24587a304625094a1981c284b345d40bd82591d823a641418eb684b300f40bd8e68839f1f6469191612a86073a0bdc17b007a0bec1cf914f080a0ea45c887d9033a0fcc3d9848b22ea348caa187cf202e1a3c37086f104b10ea620287b309161f648ba84c317220fcc0ce8d22873f0bec0bd83a91d0e0eec01e87d90bd6171c8ba839f08090ea60bd82fb007a1f642f59175080a1ecc2e384011ac50e7e3d983f685371f641fb8d63075e405c9c88bb5187a0a6a17fc4f325d90bee0bd803d0fb245d478187b305f6453c5c883f3034610c469142fb8fb217ac09e91751e061ecc1fb8d630faa458480b93911a0e358419793bf1d0d0b06a188df4856b550c3e7875f0175072615a8eec82f705ec2e1803d22ea072424583b505f64c8c46988f705824c8c46a886504c20efc000848b0b861f648ba8ea909420bfc5c883f31d1e2d1ca3380971cb2116c2a492ed1a2602ec28484ff078a550c33f8fda85ff1f641fb84031a321ec43d1936106523964180814907ea0e7c62642fb807a05ec0e49175076a122c74e85c32646234c47b82c1a90e072e3b383a8839300f43ec91750bd60ed499182fb119a1ecc8528e9d289e3aea0bdc17b22ea39fc24985c3000212c40d98e7482f700f40bd82ff075a024416081c90c92072c8ba87b30122124c2e187d9096206cc1f841cb8926170c0e58e848583124c2e1827722ea5094a15865f0cba17ec11682c11afa1ecc2ce9021020a38221d6d17507690bee2e187d905f50bfe7399175007a3a7432484930b86072c74941c9891645d41609185045905ee2e1803d0fb245d42f583ad05fe072420183271cfe1ecc6b183f70faa4584a4987cf202e05ea201c3f3033a34620e4d17503923b9a17fc5c30fb20ed417f83b51d7620f416043b58926170c04a81cb1cd90eb62e187d91cc23a7417fc7b305f7358c1fb87d522c2524c3e79017077605ee1da83ad1a0e1d245da8c4d029205ec81e800117422254288851d11c6354c2768d46839712c40d9c4a1008e1ecc24985c3036507263d984930b86025402384a1096206ce4658243265a232411a86191efe167c21f41a99ac6524c80b8151874e2ed201ec03d1d5e0544245803d22ea06cca718e99035217940e492128367054420e8b9102a300f47578151007a45d474c8eb71d82488c0d4c1570886114475288c51c31054601e8eaf007a45d475b8e991d8239542e48417217a233201ec1a902a2100c205826103961ecc3ec917502664ad48ea8c25007a3a1c1dc8d2303660e6c1f78cf505fe02ac5d341a982a2122c0d480c4839f405c17d81cf0d1d06a65c881518816072c0a884030f663ab474385bf26d6255c8528c9329a105460e5840326621f640d487b322ea198411581510faa358c21682ad184910c68b092c6885b06b45c7441d89160312205c1cb229e39da1f8c45f1c56350c8b09493202e2f6a121c4a1008e170c24d87b311a6232c996891f11921864351843f08d6090a0e5c7d922ea072c12ed1612a864e4410b41cb8396100c2e187b307e2102c3d985c31ac60974208c0011c25097612e931a87e3358c24d804d08a24b946a1825d08bd072e0e587d922ea104424583f10faa4584aa19493202e4e4426181610d1e3dfc0008233039e0bec79143f188220fc420144118396170c201849b0f661f648ba84110faa4e440b08f7f00023cd49e688d311ee4dac9df8f228823100c2e187b31ac6000498d8e9304bb4cb430c825c8397072c20187b30fb245d48a78e0d010a102c7064085811e0212205c08f171d072e20187d922ea453c739802508a2072c46688b1082217ec9118e7909160fc4aa190170d1d0fc62e183f0810b1f549c881610109100e2018405a2ea3aca201d175080a102c2458dc70cda36fc00084031d51102e7478ebb0ee604b2203c441091d04b6096828a880b2e448ba8e9d1d76101470e848f08824a340e5440589264aba201c4a12a8d10063ea9391277d0fde6b194931a310fc63d994e087db45849c895188783405c6b1421d9a3233146b1838d078222a4436821c87d7017457543e7891208c49ea43cba2d22f7c3ab913a8793358c62685971aa50f1668e840b1a2d0f0e13c83c30fda1f946b943c384f2348c3f08d1e83ab1c540ea41138262044a0e9cd131a7e1f8c6a140218042074a133cb17168e099c59643bd89160ea20d7c57b035e160a1d4c66104521a5219acb3b171a0cd459843a78faa1f3c16186e120510d9e1b390da874b142428f8438873b177489a437589e20dd206ac0a3240e03521cccb7317161f845c74397a86247b21cac4a722f508de24d8236845b114411640c5845203121c9c499172d0df6379837c86eb12941ba434b802a0d2a149c54d052502b62a380ac83a344640e8438f82ee506212ec4a104b906f624581bc80bb117402e43878c16540a1b0c5df06c10e1639686568703114c3a8437d8dd212a21bbc6e30de21ea21bac163224d035627a80d486e73a8c0918e4e85f70ee417d43698e6a1d7c37e84bf097614b21a5c4c106950d9e28c91688697034c27e434791664b1a09ec13d068e0d2ca6c8f00857b127c02082bd08b6012c9de43299abe0ca46b0407385860b14014804120d6127c15e845b238e01ca1afc54b160d0d761ad92c686af127c0258355886e) (ReplayFast.packedGroup 6 0x2aac55482a5051619c41138cc480eb00b422b806b08ea5164976811100e901ae22b802d084601ac210407589f64d7425094310bd2044c12a81ed07ae01d43a290490db646fc6324075904a01d44114113808e0bd2088d2ed09f613cca2c935d094217a41f18111014e055c12a9307022603b45f14111a5da13cca2c935d008e50c49cf91b503b218b2030c0611d6101ae30a943126ba01aa030c14d00c204440e781b11d0e3ad47508e15004636bc6d5821b090e00b426d80ad25c6442c2fd854523621d9c33d849d1225073e96c8110836302bc75a4111829a3854030814d022206c475a81f9005a115c976804709423a1c756821b039e007c75994e92242095448c8235227107663c483908363115c016804725da02a417a4111829a06c40ec8ea11d5a11847438023089a07e410d8fad23a220c441a882f1d66410443b88bb094e199c4848111262107660a68e14836338540fc8ea100464744a388eb282a30e44976931d09e61e22079c5e70f3603ca0a6d02700c1044e0ac8315022503d66628c390b22334a035c4a1008e4bb4a2c858509fe14142f9815100d501860398061029a025c70a8e65005a1d8c07a8ead0b822dcc06e81b081eb38540fc8b1708ae16dc0e38b2505fe03d20a6c07300c2440475a81d91d5a39942638129229223a426b85c10a6a36bc6d58459003a516427284ff0c3230440a6827902863acc2b6878883b3018422c8041005647342128471087213cc0ec80f59b5e36ac10d80f51d0d07660308459005601048e6847108721394212906f0c3217ec732807322023ab42e085351b5607640248eb283b319dc13c890e829b116402084a1003a51642c2850509f6361441293f32a7901860398061012e05342438dab1d6a36bc70a81f9162e136c87386270c1a076485c8b252362086c42f41d9838e189a0a6c0971c2a39947508ead089a17045a88b730a42037456c406180b600ec030829b2202117401580731d6605340ec8ead1cca3a8440885c10c3e14546ae41d99f8607620a6d1011d6617ec99f8ead0c1a0a0410d8daf029a3a1a14dc45d00561084825910100e6016c2fd933f11b63ab475986530502086410d8e651d423a1c93a83fb21d10a3619e81428197032c00f42818ca619dc4878ea10c3e2afc9d6427989362324479859b224a54ca10ec65312f2470a09ec13d16e50726333905504b624f4021909724d641fa039ce7b00e6056a086c10d003d01ce75781c9000201cc6dd8ec31b723a9470c85e908ae011c25092ed28b207e422a81cf09f631f459f81e920924ed20afc4a1008e199c48d81cf02be0a3465041cfa8e2246c12d8ff51dae1efc8bc832483933abc000807323fa3a920e1d34f211106c628b8ad880e73afc039815a801b2d5c00694e880e73abc039809700023a9470c811588ae4ec2039ceaf022a01cc880804108ba00aca2c8619003e39a475b94e31d82361ca8688d31d16247c7e882351efe089c065820e80e73abc08a82770093010422e8fd309f613cc24f84370092137c28286632a7a0a341a7404988ba127c21b804b239a11dc039828d009106a625e819ba2625504271415b800a3a620a8c15b09fe206c3ae8369017504560008ea4815f1e6c5d940ab81c6057a04fc15122ea02bc05581150f6606a41a085bf013e066c8ba87d9202e05ec244868d04560bb47438e3d077207e40e78fcd1935066e0bd866117bd027e1a0809f02f612243ec917504563a1c1dc81cf292635d433087e70d1e0e7c6b940af815e05468b8817a815f45d4055817b022a1ecc0574115a2ea02ac75940af835216fc6fc82ce813f027c0bd40ab838645d42e181a90f662dcc3ec8115202e02bc0bd80ab012e00ec0a8840307e6072477341518fb205441e1836b06de184c0cd90da82a3406c7f68307186102ae8ba85c316e61f6408a9017015e05ec05581b122021f641b381511abe0f0c3048fcd1ab6190c64241b1a2ea05ec2e180af022a1f6480b8b7301560ddc04781518fb20d9c6af83c319ba3f343168c850c7a3572055c36707860dc41b581b1182233c40558ba0822b02bc2e1817b22ea045415587d902a208741f9411582f6045405785c302f61f648ba82790bd635840d4815116e61f6c04b83eb1abd09e62e1817b22ea0aac10e42639fb606dc19c421d89121f646b081a902a22dcc3ed87b1033e357c1e48c2915d61434307841e83531f640d441c3855605ea0a8c7d902a102be11280ae82a3054419840af82f645c40bd80af013e1f641e540af8b8619b46df817b091210243ec9175064e08c4261821d03861ecc14d85eb0aae1e8ca12942b09b650cc6ba860f04c60ca46a8870b1fb617d41ac8cf51a221d3c3c08947114202bc2698ba7096a142c6ac41c3843a05ec24487d922ea08c426185c30cda36fc00082790f465094a1581c328664fa430784db020a0ca47ed8339079a0f6414082c12326309c9f88f4886531ccc284851f2326131400a8bd084f308740bd84890fb245d411884c30bd6170c5b982310fb209e41ec828107520ca41ad951887532bac7f6860f0d2109e62e1836704f108760bd917509121f6411884c30b860f9c155879f07be05cc118832704c21f64336827920520b7c10e439f8c1e2baa12ccebb024639620bdc17b1d5e05ec0008259073e15248d48ea4873f096424580c51722)) (q (ReplayFast.packedGroup 6 0x3168fe9447007a071c8ce800522ea02bc01d808f01e203ac2f4802901d2454c0f98201018a45b445b88af1f9e209c45d88cf245e3a946dd861f232a413c32684e520b61cec14b82290a5603540cd40c59d52371c76080c5209e03bc9838258815f00f405787d9038f1b548ba86d2815f03ac01e80f1011e00ec75a8daf0bd200a407491530402413c82d81bb03820f8c1874085a09e242c98581c10bf6203c11493f4807b0214a978085015e467401e4085a04e02120b5c6032805021636f8001282202bc8fe87d91bc2023c8ce838f1e6e02146314159877234820a8cc23035a358205ac53b013a44cc8488567016a02dc61a82e5112a2114932411587b60f3c16e411385ea10e2057d19d015d03d62de81f081e714ec29a8ed481df16f429a844324f102be04d952f23fa03bc05780011d5503be05780d3013602bc07787990bd20f8c8ba882122c203ac08980f30262511c0008ea31d4a44bc72740ef81a603d4a2380011d4a3a140778ea2818b3a3c76080ef1d7502be04d8eb501d645d405780c50227122c2f4862507c604dc2a3949129b903162f480c5015d03d62f480c589161e5c9ef80c4815f02bc07a83e31d2a511c7568e51011e431207ace951d0e511c75684351ca102be2f49175015e0f8c098879910424584079c23306fd02be7578e95252211c41908ea11d5a14d40e5816a80c300340308b80813700340308e7c80e7124c9684061801a01cc07a80610136025c70680051ce6000408a8e74813739742e28493000239d425888cb1192234c48f845b000a39cc15d8535003a04b4a2c84e5046a18642cc8fd10f62246c73f40618226056403980f5092601840068e81013639e42de80f31ce6115c04d8e790b7a14d42f483e3066602bc554815081e70e04706409ba5a603cc04d80470b09056600681131642225a0a8caab174a39fa089c00d01ea03e60008e7481eb003473b409b88e211ec3124061801a01cc00280611cee39cc00092d91ce901ae39b843c80c339dc73881131cf101262269270801b01240028e9b001a0014035804900e6018407a80971d3e39842e2809a81eb0014035804901ea3a7c3cd85e707c62084a389161044e06fa07ac00500923a7c07a8049000a0184039800d00d6179c7088e4d00f2150407c8e9d02a2000474980470942458c12982571d3a36746d0920702b2459c195819526150566708904908aa07e44fc945682a315cc726854100f226f422a945681eb0184039800500d6012474f889f00321524099942f02ae55542f38323063a3fd43eb80f5041a3dfc069400d80c201cc2498005009205440ac800d0962233442681c71c9a414473041c7800206c413b823c836350c46f0400d84ee00a42e28dd1012a116c02092ed09f6003400f415180c201cc002804902b200ec24981510962234c46a887710ca000474984a11d06398420681270f19057e1a782bc82b301240028061000200a4035807302ee00ec04791fd01d225dc4bc8de11e760e542f38f3916e6007c1a58b670b12101ca2b41518b8a39820a6c2010bce04cc2a48155069e0f5c0ac902280d701240358294800707e432989030006014a035c06100d60124095c00501a7000474940bf80524782035c00500d60184039804900523a5c99288cb119216f46d08d9d092602fc730950d1d062d5c22d812d25da034c83340bf9b4250840478e9d12ee0872035c00500c201cc2498049091a3a7c74b9325119601ac04b8e6112ee543410e8e8303923a72035d325119e20cc46585351c22057c74e86531206000c85140618dbe0126024806b00c201d60008ea680934b6403a806b00c201cc0958eb9264a232c46480bf08b2124c096845928b239ac6df80491f8204a4108904a82572c8403ac06b00c201d4039812b1c363b1c22a84570bd234b2095c097092612c4465845711924d445a8853508aa390a03ac06100d601cc2de8eb88007000c00382a480d701840398075029a01ac880809526462334426800104ee124c751950d1d0a36a40158b5720a208bc727406b80ea05340308073025600ac3b1801d09ca124c05f8e671d7a12c446588c922b2394c035815108ee086c9398e8882a3124c00e84e5017e399c25888cb1192456472988d510ca23348208ebd1b6a36c422c94590c3209dc0268409009201ac15f8477246e09e499686790e1217f429f853d0b2a49cc8f483e11e5d04ae29a85bd08b209dc0158493003a50c4a2c84e50c324c9446988cb10ee232413c812d046a1ac40f681510436016c7e08e8f09f604aa0a8c45928b2007413681f32a7a14142db804922bd0536813807580c201cc03a8001012e053470f81151d550536000809712ee124c0a680950b8a4c8c5b988cb0bc63a8c10e950d1d520724742414d8926115c08a8e0b0b8a4c8c5b988cb0bc6232470b853526a102fe2e280be80eb018403a807300023aac01687631d7a4c9446690a50a6a115c70f845503f229ec53e8c7d28ae04440e3908f1d9104b697690651efd04462db8a7d14f634cc26382a50cde0c6203ac07300ea0182057d49d02a101d603a8111090e443c87584db015e189c22085fb0926000425788cd11a6410442688771c263a1472781f904361504090907304e60cbc33d41118bd200040888e851d46044e3bb812c822300047518001022202a41b941118b7a) (q (ReplayFast.packedGroup 6 0x3fc88140c5800238e202ac035001e4b6495880c500aa390a062ce4502a644647124035a562003c19980351d2e3a740628e610c92054c7498e9b0916115406a8e990b8a12cc0d98e9f0f2e1b2408840d5891612846d0854300da02ec32e85d709ee4084981833a818b3a7406a8da10ca603a474c85e5040e393403c854127520312074d3a5053a3a4c3d883928197175c9a54035801e032c01a917101d202540008ea702a63aa2074c0350bca136c1229103222e04dc90840359d463aec8a793a31182247ca878649006a112c75c80e90ca654841c9823527fa3adc2c588c300f224fc72940cba75e00b40238245298244640658d7e83374104910406b8e7201aa09ec1e71cd2170c737411d81da416a085c54b01e700b4885911b0a02108a007c00f01e603e207ec1b3055d03ce079800f1ce503ce007855701e6115c9d7945901fa45d404b92510d5604f207ec0f308ae012c98e92ed28b24ebc08e83332862413c0ab814509e613ec27291751f7a03f408a810b0342064c0cd809b0b9230420cdc1c70d521d149c2410ba2ea494435586b70136172418d850916e503f608588f501fa39ea08ec11d01e5053673f81b31cf5042e73890a51cf6392473e85bd00c503ce079810b08ae4bb404b80ee82174ebc07984a10aae025c12a814d0912042c22b9459017f08ac05f414d8d9e04f604d87d90131042e250825501e6025c2ab833f08ae5164976814307c2069427f8ae681e703cc08593af0cda1b3c25080472862155c199809b0fb217243b7813d029a4e4422b945925da499c0f684fb0dc61bc408a87a51ac20e947ed414d8942011c8b1932918aa304209ec55716da1eac6b0932b1845042e07993af0942011c8bc866d0d9e155c04d87d90b921dbc9c8810b0f561284023917900f6154c3d283d10dc6499a085c4a1008e35841d2826281e754b473e40bf8d623f0413e400f801e104495880bf001e053470e80f32232155c085813d1c35053605f800f298a03ce70e911901e604f60a98e0a81e71284a6080f31c3504969588e1c8243386c70c8e090eee049414541118cc2534a007c0bf0222003c09e812102a6053422b92ed09ca51649d781bf028a5394734931b031f40bc07e4121829a4ebc34d8557024206bc085c45725da13eca2c93af094208c40cd845728b2063c7bf824902150486199814d08ae4bb427993af064e1284a18849529ca04847358dc11b7a0162090c4890462048420f84c7231e12c48c58697119a14cc151414d88ae4bb427294590c324ebc34d85570126494411a814d037207242de8ebe8393024c7bc81452a7212540e4414d81264944a9c84a124ce1ac40a641c99d7e214c72b41a589124c2209ec4950aae04f4329815308ae4ebca2c81bf22320f840d294e5263506960d288ca837f18647bf823503733f4448f88d3083506960a2855700221a24723828b28dd04f622b93af25da1394a608145027a069420d41af9cae39ac85f8ebe834b232c46480fd1d7d066e0b882d10c5a536c0a6c555231504f625080f2824312243078120821712248af94db0d2503ce47c810b29f901561128661005a184c88e8bdf04fe444a007c333027a054c04a9103066604f40a980950ca6003c1fd8495297a531402a8e552746063445e4055889616f4074400f866604f40a980950ca6125434d84551b520f7c049866d297a05347528e4f01e616f49178079240623344678007001e21344198245044610ec14f81f30d9601542f480d726d105361ef809302ae06e4aae9207285a00647d7413d827a453c225864901d216f4a5e8ebe827b453c7534121a3260692088c0bf02424ac409e814d1cda172c22b93af03365164a71853508aa422446688cb214a23240969351050a3f04088419ba75e3b020a6c45721b63b1209ed2b100023aa2090c1d12232091c75494b908960fec49f8e5900f2451207ec4930b7a4f42077c4a1008e13ec27b823a81d7194c29d849526362e9446688cb07fe0ff485290930aca3f843ba876b236d0166094805881d34e8c8fb942281a7054c88c8e22817f38440698e61017e3a740a980d5a29e3a6a069c001018b4464749405981ba172c20d8455119a233c46a8059106621948eb919f00ae3e740c884cf001600cc01881fb07163e8c15840bf80023a4c2e582511efe05149a99088815f1a5c3cc81c68133071c2f5813c80bf086c7584017a58e00a4191801700be0d3c8c04067a67e18c403388fd05ae44da01ed027007902160008ea2807b0314047803b20aa021474e82ef017e3a4c6d08e950052007c04c8297007a03c40e391530d9e07cc1a780af0cc208a4963801723760c2c72685730bf6150445f890d01f903160628085011e00ec014840722a6080401e80f1011e02fc01d80e9000a122c8ce917511b6071c2f3879701d6023c0008da9209e4a6c84381c1098e11ec0d740c5810a001404780bf233a3abc6d7848b007603a4014803d01e2071c8a994470bce03143cb8201029a03ac743904f1ca2421c0e0952902421504013822908f606bc83993f5098e213c2fd8fcf082503168ba80af89161e5c2f380f1046641149908625037e45842a385452802207c399932e810b47f404280d3015d02168fe803d038e00148ba80c50076023c07880eb0bd236dc7518ebb288e009c30f802901d2454c0f982010109) (ReplayFast.packedGroup 6 0x3a5c20d88cd11a642944268877017a02fe8ba80151d3a12540078e83223a08d41d98271068a0d0c07040ad802a003c0fc845522ea3a7424a84a104c2161ca42953f0c3208d420d88d3119e21dc48f8827106609c435286a10c96193402b838d0cb21c0c3f182f30f7a31bc4a840338a9203a4019843f036a03ba039c0ff172200cc36982a125a500360d9800c802b00549048072804b0a0c04a40158002009400a8e128063063c9174025802a45d470e807304c2009404b801522ea1254018848b1c16049446580bf1192383c3d180ad1c32171425080471ef200cc21f814509ca03442cd823b0a6604d4a7c4125802a00947059231264611049478e18817f01cc46a886527c238642e294671c1212840f740ada7c200c60188015004a382c24a8e1726ae2334852944f1c3100c600a8429017e005401281251c2d00968ba80151c3a113c9188015004a00c48228e1922ea12840d98e1f25a60a84019c22b1622078a018c0ff004b113c00a93d71c2d00560198031004a005404a800108a245d4754849524620bec46a85fb10ca02b40f18e84815b00041db817f01ba049c75285c50321005600091751d52125417d85fb03c645d40008ea9092a0bec2fd8da90cc203a4114847b27ea43fc099889f02aa00540c5402580660004012845122ea3aa40978ea2806706940b580ad006645d476081af1cda07ac11641afa2ea538c3d1802508a22dfa0d2c17f006505ae01980ff894203a6963911d020e0e8c8bf40dfa8d60622056c031092a0bec2fd803304c201563308054806745d40568ebb004a00c4056803304c211448ba883d099a39b4a02929b29c616ec0b180fe815b03a422880312462233c4198033015a037ca928e6681bf1144012849524de132c6d88db52462233c41988d3123e0bec38788cb064e19b41fc83611d6e17fc851800904ea20b4434821e806745d40198ebb006645d406f883d1cd9037e8ba84511d1e10d472c84cd253652bca71403381d21144018923111aa21941308e89223a08d401980971cce0f847bc83b71df900ce6d88db508a248c4467883311a6247c43b8025092a49bc17d88cb07f20d8475b81f921be428c2ff827101b6037c0048033076209d40b5412f892a04ba056d175034a3aec05681a522ea00c41308451012e39b4928904d03f208d41a940ad835e0694018826122ea3aec95780ad29c506be0d291751d7606bc0d29175006211447478e6d076e172c0fc907a835f06940d79175255e538c0b184f7295e177c2d98f8d258d06be8ba8eba834b00c4228923111a621dc7ae911c831708a4963911d23020a645aa83a305ed00de0838b13006d02b60b185df01fd01ce03980ac824b0b8c705407380e600c42084073a23201ca05fc441251e384a056c0730062453c70d8e0b02a60492039c0311c1900d6367809a806300c400780050062000473a803122ea01cc09e8035001e009422880ad012e0694a4c85e30f2e494402384a1091645d46b282b9047603bc09c80bf1ef502b601891751cfe00c48ba8073006a003c22880ad1d02053491840ada2ea04f401284512932128424585e70f2e4f7c02392d3015a0ae48b18257068d01ce0bf80358062003c22880351cf20b8c72e40358062003c228803500e639e473d818b10b213340fb418b80623a040c5800e834b3a040c5c40902cf45d4369817a80e700c401a800f08a239e474085c9000239d4a5788ed1c9100d601a91750062003c012845100e604f40978e78827b12542498f2080e7000401a803102c617840398e7501ff12948ba953f204a521423a80be80e700d401885e102c6000473a84f7295e4094356854d045244fa01ac031000a003a018d14f006a003c0d280ff000206e4199800f006a069407f807302e6009422883f91d7e36f46e0822d274e17142fd88cd119e2354458883310ca103c38781af01ba467c2658057001200cc01885ff03f618e40888ec504a2441c7bf8397028a4fdc147818a8223232c13a9483265901ce199807302a650c40b984511d8203747dc92d1247e044412888af1172086409e8f7f1f3220dc36381452152015c72a81f302ce441c1ea40ff81fe01d407f80950392124c0e585e503a20fe46e394b91f72081c45794171cb1072e2f281cb040e53dc6d441cb8ca653dc1fc8e4f235e4ab20e4cea529ee074476040ff81fe446473541bf848648c20dac137094250c414440ff804a3eac04980fe834b069400081b503733a9c000815325623aa20dac333006a50c41228221222e35fc0da86fb08ee19a42eb902117260d948e541a5806a003c19981a5256239ac012947b1cd906d612294c1041e1bec87941a58a86024c0b185db2872069490291e72aba0934009802f03fe0b741f2921701ae0be4841912c834b024c9fe41a18cc202ea0b5c1b5107d0446012845102d503fea458e68806b4ac4007803501fe453c228811105c639aa088c00122323a9a07fd14f1d7103a624a92ae806b0ccc01a80011d5236a40a980d5012900d6007947f1d764b44a7193a51cda3ee48219088801f00d40078e7281c703f404d40d3890e011c333825b20aa07f47fa809701c6071c1e9400f806a03e496c800e80ab08a48dd400f806a003c73c4035806a015406980011c51034e01a80552562034c8a78e2e81a7034c7184055806a015420840d58126)))) (q (q (ReplayFast.packedGroup 6 0x244019802f000206c401e8495002a19b46df91751b3e366c7498e97003a477c22d8039119a234c4658e9925da51648528877123e232429a81b309ca13ec30c812d27a2166411b823524ce052c3da86a10bda419c234846d15e60b7c9e5828b0992133c1c28111128207d43bd83b704e100de0208001000e3a4c25081b104c200da020c5570006024415d4037802a03a400a866d1b7e00dc02a4033800600f40038e60803b000400380031b0e4c8c79a91df1e8d005600a941100050056001802f04c200f413b8015000e368474c8e6109261714991800111963a4c464804108b600a400e92ed09ca13ec8ac815f02d23932017c007005e39ca00ec00704c2000474980151d321b3c74e803300c10056017800323be04ac003c003002a00f4003801d00b500e600191df29c9007600191df0072000c8808085003a51c4003401d802a0004003917508c2007201cc01501f100465848010802b4ac4003400d80ba1d1a003c003220200040068ea30002001c0068ea8800f00040068015001a000c0488007092a0076001803d012a39d4742950d1d4d001e000800d002a0c9c0018091007a09ec04a92db1b52369c753931b119a232c426823d1c9e080c0034015800636a40bc400d801a00e400e80151cd500360068039a2de000a006c01d002a3b14006802f003a005436780e31d7d00be0488002803b2c840014015802a19b40018091001a04f4367833f0962053404d4015801a538c006866d04c21b3c04d80151d76399c07e8eb6802b000c22c94590c3200742728277008201aca7284b111a6232c48f88c90072086c01780150ca61a8411a8f7f025a051474589b5047a395200acec11d1e456400a403984c219b401c814f006900e6130800308b2539425888cb119219b47368ec1025a08d41028034805f1164020806b1cbe3d8411e94e8802b08f472c400da3be000e00a8003001a3842008c5b50b66152c017400d801a000c208400f8a86472c1ce9358801b000c9d78011001a02b470b400da75e00442508003001a005400782610cda096ca3882550242383a008c0031c3200540078261001a19b436780671c39001e24a865300f20a9c07581470021000e00a8001000e3a4c003801508aa003c0fc82610942000c01c804b1d32124c25788cd109a21c41d982351efe09540a28e4d0a8251c483f830b0ae603ea025c4a1002a003c130953f290a1adc0654039800e005422a800f04c2003433686cf1d3a00e40338e988073128400a800f001a098401c40038942001c00a8455001e07e400682611d2e000c74e804b1d32124c99285bd119a429443883b3046a095472680630481012e00380151d2e000c0398e9c80071284003801508aa003c00682610cda000c0ad8039aa7e521411a8619297500be2a680f2800f115400a800f03f2012c000800d04c219b46d48da5000e3a9424984af119a234c8208827005e121c26d90e721a617ec306864f217207f43678ea90136194c3d994a50fb248843f485e5012e5252017c015001e07e422a80010096001c7528493095e233c419805711a621dc6d18da71d46000c7548871076609cc1c482eb218e036c11f90a2800714d422a8015001e003424984af119e20cc00188ca800f005400780010096369422a800d04c219b425280071d46121c26d85430bae472c2be925b0ca200bc20d84af1d5211844388051026e0de40e38097164900be6d28da903362332003c015001e0004025845503f2001c75488710072016446988cf10ee20cc136823521f200bc011805280b30054000804b000e3aa401c8163052636946d48455063e1194755892d0216466201cc455002a003c0fc804b0002070c7314007802a003c0008da31b4e11540069231119a232c4679041106644840038e851c9e016401c404b8942115400a800f03f20034130866d275e115c976945909f601d498e804b005a4d7403b92690d621adc04d8c7d050e41240e94077802a003c130845725da00b4250804704aa0bd203ac6cf0dde026c63e87d9167e3e3c3ea82fd060a074a039c015001e098459540678066026a003c495001a194c00a800f0a76063448180072145004e00990f8806712540d98076801b003401980c5000200340198015062638a2019c00d00ea019c8b8803280cf45d4006806711b600cc86d844122d2131c3098489000236fc7518da91d4a463c0fb80f50ece4dec7424067a2ea00040068ea90066436c8b4802d091245d400a800f000200346df82ab0a0236a420d8023119e20cc25291f3214601b4017914d00ce0e1a019c0150002003474940318a9e02ea006c00d1c3612840238031006653f2018c0151c21003603992d9008e1284018845500e6005400782611d7200b400f80871d7e48bc29a88cd001a213412d8ff504aa05146c18e56801b3afc13086cf001a3b12056c015001e09840694087a75e01ce01880151d3500c6a96803080674b1c016810d09dd00c68ba8dbf0942011c039808724a254040a2823504a600c40198106806300540568e99001e07e422a91751d3a125402384a10cc23a5c20d83b3037e16f429a8031119a234c10c8e9f049e13948528877104e1ec421f8271017e18641d787990c9a085439d8317103e39342f490bf1cc101ce250801522ea003c130809700e6005400780ad1d3207e422a91751d3a) (q (ReplayFast.packedGroup 6 0xcdc056805901f603bc04a4083a9660052029c5e102c612942d987c90d5a48549418fd500a602cc10b40538086011403e80ed017a0b72009c09d02c612946668f9b0026178404140138026096c9fe842f211e089c05f9175003247bc3d580a30a9e415c0d581c7012a0054033805302b1028e84782271f36058c76b8ccd013a12947c685df002102768ba91ef0123001400e4013a3de04240028013003902260e394a71845004e7cd81630bbe3f5407185431efa121c044817500250226252854309b6417c41c871d25c5020e3e280108083049c7374025804a000401e804080f3096c82a808b00864acc944817080531f440b7802880db11f425394b70069016e16382c5023900f6048803c8077129403640298756022a00fc0af0d2500363ec85c70f660f02000c001017e01d4006800701e9003603a817300520074a08806b000e05dc00684c7000202fc00f805909aa13745de848b0236464c2fd809d004e077420a8051239222ba00fc06b003e02b403a800d098e03f429d803b08b6477c976805109ca126c8a481490b82476a01dc029003a02d4035402980d601e403a8007003e02b40bb800d098e000405f910109be135ca978059012a14ec04e8653225201448ef803307f61264237885121220c2c061401f8002028a00bcf6f062e3bdc8608217010603fa000c075001a000404480c122ea016c1db802902ee00ec048832702e6086407492c7223a001c056801f09420e8c90c8081024e00cc19680170c3e04e45f440c1a2ea016c1db803b01220c9c0b980ad01d24b1c88e822909420e8c040911500660cb430f8cac805f50c40174089a822136c00e4001805200ec048800d064e030410c80e10112184c000801481830c9c0b98143005200ec00680c1003a504411480888183024400a83b700b2049c00684c7007605cca9780950522218443a845d021a09bc0f982351862035c28e818901be1a0c5918145212e4cfa053c0c1003902260d4801e801b0034044917528220072051d471017d022604480a3012200f40a180a30112024401e8139001a0074a08817f0a9247ec05340c3a182548a051c089001a0074a088007012200f405e822b16aa198401d8029051a2d5c589801f26be051c0f080a303bd02260068091007a00ec05e801d00e6001ca0880c904562d5404480cd00522d5c07a8b13258e447400f80cf26be030c035830b01462ea45ca932f02fa078c07c8058819b003400e9411012200f403981290236041402c40898192003400e94110122133404480588193024401e8073017e049c02d83b7001a00740648059099a2f9c1e383f32822001c05e8029258e44740c583a320ce3f041a7874517750326048800d003a50440bf82b9014f059c033408997220ae40e3405b81220052006c089001a00ac048803d0076016ca38825b01b254c483f801f064a1bcc05340898056440422e842108ee11c48259169007600ac00f809108ba1b3c02c92db007a01cc0038015012a02b4044865302520a345fb80c929d2044c6068033267e10ac60e40c9812a001c93980a5017e446c000906d064603ac028807f2169003696d803b012245a406686cf08ba039c61880c90a5214b400687d90bba026a066c14d02da0362064c0c9019a0b6c16982c70056109407b9298829b024401e805a823701cc08d806a81db03b40e081bb07b6050209ec13d0175052e241865d0cbe19f4a4641478dee1b8c3058bbc827f194c1c9413d867604bc2d7410b8cda09840b985570f560fcc0ce8b49021504be2a6875d017504b632986a2816b511c05a412b8f561b2c5c640b5a2da22d47da883b115e3e6401384cd086a02d2092c1bd232503ae37080ea8247194c5d5412180e602540a980ac823f0d8c853813a82232bb41bc8b8c821b086c139410b9da23a42083c45f0a6102d605a88ec82031d1429840538ee21ddc02940ff8a9202ea07ec11f00d503ee8908777122900c6330813f006203ba05ac123016903ce39c80f281f314ec47840f582ee08f2077c22922c9035613580d4813f161c04f40eb8dea0df2071c54b06e903860eb916b03b501be2a9806e81b7187c960405f8a9e0682001c0030b610006000805e81a7000419040d18002068a065c001055903160008dfe817f000474340bd800236aa056c0011d6502560008eb0810f00046fd4085800237c203bc0011c0101d60008e1480e70004732406b80023942033c0011d69018e0008e0280c300046fe405d80023daa02cc0011d59015e0008f6480ab00046fb405380023da2028c0011d5d012e0008de28083000478240398002373a01bc0011ea900ce0008ea0805f00046f940258002390200ec0011d2900560008e76800f00046d740039a1616ba000c01d002a45d4003844f000200941718eba8003000c01d8007089e007400a866d1b7e45d4245802500020b0401784a123be116ca718ec125da516425785c509ca13cc46588c90052456400f8e590a9202ec35891931efe1e7408094f8805f00548ba8ea8804b000c048803d002a45d47364007803a00548ba80071d390076001801d08b650c4976945909f6000c014801522ea44747e0818a803b0074001803304c200f40178025010900ce017801d0006024401e8e7905063972017c01d089e4f4c46688b10006024499980550029007600380370006) (ReplayFast.packedGroup 6 0x1e840528007002d004e0098003001a179404f800f0fb202140158577009a2e3c5c683390fbe1ccc5a380b301820c04064830d06b250f2009c029013e003c3ec825c801b00a404f800f0fb2097400690eb00f1003600180f30882000c04f800f0fb202140068015005200ac22b802f0096004c02e8037027e187c3e6805e8097027c0564013801e005400980bf0772000c04f87d9010a1ecc69180b5171d00be0178003013e003c3ec80851dd6012c2a28076805f000c014809f001e00ac062802f00c2048c031408785920b5404e4039817a0cc43f587e51ae9003600787d900061cdc00686f30dee151426a80390afa004c125400d8e6e000c00680ab000a012c00e807789b644240c2910a8097003c001809f000a00a41548077010e012c3d984db1aa233d40588c248157027c00787d900060212006c00d002a027c00787d90006021400980bf077202ac05e80bb014502f61988d230fba348205dc133017e000c04f800f0fb2021405a80cd032a3de431986e30de217d492b83348157003c0098003013e1f6404280050af215bc05d84a1003a02ac06686308157003c3ec83c31fee189a009c003013e003c3ec8085005604dc0268013171e2dcc5c687e506e22d1a006c7370052027c00784830bee19ac01c80ab0f1e04dc0788077010e00346e940ab8e6e120c2fb866b007211f404f800f0fb2000c0c187a701561c54042852b0786069c0514039800615ec26d8039204102ae335847d0052027c00787d90006060c3d38715010a0f0c05180b51126024c0d382c7252500a600180f30006027c00787d9010a175c2a18011094a00ac243804d21d603ac014850d0731027e0018005003a121c00787d90cce0774057809e801f019c001800f002202ac01a404380860584a3240ab80f2121c055800f801e01ca03cc00301e5003e007802b02e60132007c0e3003a136c24380bd00ce001c074800f02e601e2074c02b01c6008c00e8003004a4ebc01a40e38006001204fc91b1fe23b5a015c003000a0074243802b09b603d4210404181b62b6a001c003003f00f40484003800602bc0208003286203c42f180ef0916128405d85450a8e50c400180f1003e03a2020c02322ea009605680e30065000e5c883bd0f2e019c012809f22ea1e5c24580bd000e01440ee8543000613c409240258f2e15dc07e8e910bca009405180d10082013457040fd82fe15c48b4817a81f7079403a407980f207f206bc89301ad03e617e807481ef07a41828074812f0134048c00100e5020e00884a515aa020c570404d809a025a03ac04d012101a6034807481eb117403a403d807a01d2015c02b00e9023e04780748087129c021403b8fb200ea006c587001903ce002801c802f04d400b40ef88ee052a076c11f028503ae252813c8007129400140e7a2ae0052014c029056901e623d80788157129c05540e381b64742070c0db1f59037e250858480df055c03740db83f2005206cc047094210fa06bc2fd0139030e8cb80748107224c061405f83f2020a00fc05f003d022602f8088806b017c01a40d580be407204cc05f0131026e02f809a81a3017c06840cf80be08e2066c05f19b9032602f83088187017c856400580be0012060c05f26d902d602f90348167017c81b409780be025a057c05f038d028e02f83f2813b017c1fa409380be0fba048c05f0415005602f8014809f2b5c5a1804f161d021602f86cc8107036c9d1407d80be0b1416883f480b72b9c02d8ad480bf017c00380d480cb2ed403287eb0fce347a032cd210fda35c202fd2b1229e048202dc18715c101563b9876f1d19014e00890a729ea2402021c4570c520d549038100807701947ed401396e61f745c740118086004c00894b3012200ec8ea92c68087004c8ce807500761ec425293af008615343ae918b00a5010e009803b01c6177c00891d5017a058c3e883ab0086085a018c031084d010e23b80f30d5900a6097802880770044a5981c70bbe45442a681630b66038c58480bd01e652cc04885df22a2058c58480bd09063f541af9172806317e48a6402788320ba2008c011004e00c401cc3332412012a018c027007600c4282801102c617847ea84a52616024c0484027804e00ec0188011097205fc271402782c617847ea84a5007600c428286e72616024c00a8039233a004403a8013015a00740198027241500e627b8030802300ec26d803b0062004c26f84f7233a01d425c81630bc23f54252803900221f043e480f322361bf423b85f9222a18c41628c26807700c40b185e11faa004c8ce84a5007645a427b804300ea00e400887b100a70254019813f015900e683180770072015404294a91b7d010e01d81630bc2038c0168fd5094a426c97187c1017a446a01dd4b3012200ec0b185e11faa49ec021911d20ce01f402d403b817a058c2f08fd50076129423a8165006213e427b919d21f203948338745020d00ee9028093003a001407181630bc23f54252803b00be198400f80ee8063058c2f08fd5094a1ab42d884750a9a152ca598053017a442c00e8005003e00c2029c5e102c612942d8854b242a014c04186e702ba00b427140838106004c0b185e1242a52cc02990f9094a16c42a5854d0a6611d435692831faa027400f8005003a446c8a693af222a17e200fc233265e007a04ec4c7017e))) (q (ReplayFast.packedGroup 6 0x340618034800b00140008173009a000c0049175000a000402c8023004a54b40534009801a019c0068009094a01b2004c00d001600d4001800502e6002409d90a102063b5a004c0130012003a009c003000a04a402c400f800a468c0004009800a00040b980088017000c002800102e60ebc2ee8007019604ec02d800980520102003c00300a5001603983af000a45d401e8023004a003c2f48011001254b40019459008e036c02c801d000e133422980df01ee31da004c003001a0ebc0029175007a008c01280ad0022014402c85350cda115c00e83f9099a09a407388af116a0024005827510763ed402e8567003602da003c00300b2014429a801d099a09a445a8fb50026001c40f401380061d9c3cc80d30acd001e8ba8430800b00340088005013600d407880af094e001c028801d0026023c011825b003200cc226849701c220bc2f488bb26220124333861909ca4cf43e387bf0ff6008429780270a5500860cc80e48033000c008805100b214d400384a7008e3dfc9949179028a0584065806b22663e6422b835711d251643a2804306f600fa009c25b001a000c008809b01e2001c1ca84a70116055c1f494710281003e033800d800600343ec800f0f561d9c009801522ea02fc02c80d3012e004402a8051006e4dac57f8956801f089c001800f001a1f64010872100310086010800f01e600b40ed40218006003c00687d90e3a006658987a4801f00341ae800d0fb245d4057800f0096004480b805705560f0a007c7d9046600340ea937112460082006c003005e1f6400c8011002600ac079800d035606dc0cf808f001e0bf4016807501f6011416c82cd03d206040468f8b08e211f4a498061019601bc052911b006100be00187d90032004c015800d035606dc007909501a60e6c1d08ed700c100ae009800d0032023c00782fd0fb200ac06680748057004c0068019033e003c3ec8233005601140f2802f011900ae009800d0032023c07c800e80331f64006808700fa028c00782fd01920c34027400d801a00ac00780130fb202bc0258011011e05ec02f84890c260d9c11993f5007500360078013003201a43ec80af001a017c39983050a32147c2868c010e8e03dc07d803901b21b9437087f722161f4423b92328033001400787d9001a4dc43a387190b6e0072006c7d9015e018c2d680650b76000c01580130fb2003404b81510032032a031c7d9015e0034690402b8006018c01580130fb2005405f85eb077206b40698bed0ee60162015c02b0095017e16882c300e900ae3ec801100563fc402f402b80560156001801100a216fc02c402b802a02fc1dc800f1a360acc17381c50db60b8200cc157002204c40378018801f1f6405780550006004c025808f002a004400787d90232034c065815700de00647ed81b703f200aa00ccff10f9e1f4c0878019056d0156009804b0fb202bc0078055035a06dc04440558096003c009806503562c2a007c0130fb2003c038819f00a901c60018013001e01fc00a87d90096064c0ab80cb015e0bc2007c7d9001e018c7f88ed70fb2018c1d3800f801e018e008804a80af05ec079400f8fb2003c057891a801f004c3ec801f001e012c02b81ad00bf02bc01c40578006017400a805f017e1b6c1dc8bdd17da0d243b88773179608a402b405f80ba00543ec805f05e24474042405f8fb2248c1c1405d8006034c05480ca8097017400f400f80e2004c025847b08fa0204007805f00c601841b68359042501c600180130fb206dc2f5406388fa08ac0318c3b27e9017e23d800f0602004c3ec80a3012602d40db839b258e0182007c00301a60174001800e8097000c180873300261f6402f804b012606ac03880cb1b2e0c5c7fe80a1021d01c618087d90096024c00981ab019e0184330822b015e018e0bd84890d2901863ec80851822308c3ee8c2480bf000c39980130fb20b4c16582d104ae0e6c0468019042e01c41078483010a02e408b805d022a032c05f86db25390176026801280ab0c0406a404f844e4d7a025c301013900ae1a6825e8053031c1818f16802700ac01491750022004c3ec83ed009602bc5c7404ba2ea00de02887b3015900be05793e88057000c00b80150fb201cc00083bf0252026400184a500a604ec57080d7008100a60018059012a1dbc014802b00a201cc3b780150fb204a42e68001077e037408588eb0a760824035402b802a16fc29a8073025200041df80dd11d500a600880130052423c028802b2a9500a6001811901a600a4065402b8b7e1dbc00a88ef122e247c47b80ad295a04b43d98264802700ac0098aed0fb202ba015c003002e004c06980cb025201cc014c157062e065c014401780060162009c00300b208a40018013094e005c0a0814302ae428200bc01306c63b5a009c7d9003e03cc08c8085005601541b68017002500ae3ec80850232044400187d9025500a6a1781572771005e00b87670221005e1888029002e2bb2014c0150fb2147c28a85230052099c027825b0fb24e440e6811080534dc42db4017800600440764013968e04443f58b72801f01ec065400d800601643b780948007000c006848701e50036001809f001e1f6400680850bca00ac0268013014603445a340138026000c00685e501e6136c04f800f0fb20214015804d15da046c2a4858326ca) (q (ReplayFast.packedGroup 2 0x12005c00701ba0002003c009002201ca002c00702760014570800923ce00440418ad507ba3c5a004c01f000a002400b80150016007406d8269116e21dc8a0827080170c4c004c00d0006001400b803500120054a388ed710e202fc069830b01b609cc43a8005113a0d443bb80948013002404780908013) (ReplayFast.packedGroup 0 0x680030012004400380010016016403380970252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37208 : (runProg 6 (evenMask 217) (s37208,get4 s37208 0) p37208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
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
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h52 h56 h70 h71 h74 h82 h85 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1018 82),Z4312,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5160,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2552 52),(R Z6622 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u71 Z336 71),Z3568,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1235,Z4580,Z1235,Z1235⟩,⟨(R u101 Z1899 101),Z5381,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2790,(R (R Z6981 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨Z645,Z3763,Z645,Z645⟩,⟨(R u91 Z1427 91),(R Z4778 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2251 108),Z5674,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2947 57),(R Z7463 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z789,(R Z4048 u8 8),Z789,Z789⟩,⟨Z1551,(R Z4893 u8 8),Z1551,Z1551⟩,⟨Z2379,Z5994,Z2379,Z2379⟩,Z3183⟩⟩,⟨⟨⟨Z35,Z3314,Z35,Z35⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4396,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1760,(R Z5187 u56 56),Z1760,Z1760⟩,⟨(R u52 Z2601 52),Z6773,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1253,Z4644,Z1253,Z1253⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5417,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2829 u56 56),(R (R (R Z7001 u6 6) u70 70) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z677 10),Z3830,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1489,(R Z4804 u8 8),Z1489,Z1489⟩,⟨(R u108 Z2267 108),(R Z5748 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2979 121),Z7680,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z812,Z4120,Z812,Z812⟩,⟨(R u91 Z1586 91),(R Z5038 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2409,(R (R Z6064 u6 6) u70 70),Z2409,Z2409⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1175 85),Z4464,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1818,Z5272,Z1818,Z1818⟩,⟨(R u52 Z2661 52),(R Z6862 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z534,Z3649,Z534,Z534⟩,⟨(R u91 Z1378 91),(R Z4696 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2106 121),Z5485,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R Z7029 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3873,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1513,(R Z4848 u8 8),Z1513,Z1513⟩,⟨(R u37 Z2291 37),(R Z5784 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3090 108),(R Z7745 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z828,Z4180,Z828,Z828⟩,⟨Z1627,(R Z5084 u56 56),Z1627,Z1627⟩,⟨Z2439,(R (R Z6091 u6 6) u70 70),Z2439,Z2439⟩,Z3240⟩⟩,⟨⟨⟨Z181,Z3470,Z181,Z181⟩,⟨Z1201,Z4528,Z1201,Z1201⟩,⟨(R u37 Z1878 37),(R Z5309 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6936 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3718,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1395 27),(R Z4757 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2160,(R Z5582 u56 56),Z2160,Z2160⟩,⟨(R u121 Z2931 121),(R Z7426 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z3988 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1533,(R Z4876 u8 8),Z1533,Z1533⟩,⟨(R Z2350 u38 38),(R Z5848 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),Z7794,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4248,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R Z5134 u56 56),Z1647,Z1647⟩,⟨Z2471,Z6536,Z2471,Z2471⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3302,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1029 82),Z4332,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1712,Z5164,Z1712,Z1712⟩,⟨Z2573,(R (R Z6715 u6 6) u70 70),Z2573,Z2573⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3574,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1240,Z4596,Z1240,Z1240⟩,⟨(R u101 Z1937 101),Z5401,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2795,(R (R Z6986 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z657,Z3794,Z657,Z657⟩,⟨Z1446,(R Z4783 u8 8),Z1446,Z1446⟩,⟨(R u108 Z2255 108),Z5691,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2951 57),Z7478,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4072,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R Z4897 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2383,(R (R Z6038 u6 6) u70 70),Z2383,Z2383⟩,Z3188⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3337,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4416,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1765,Z5193,Z1765,Z1765⟩,⟨Z2639,Z6839,Z2639,Z2639⟩⟩,⟨⟨(R u10 Z463 10),Z3617,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4657 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2016,Z5453,Z2016,Z2016⟩,⟨Z2837,(R (R Z7007 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u10 Z684 10),Z3840,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1501,(R Z4811 u8 8),Z1501,Z1501⟩,⟨(R u108 Z2271 108),Z5760,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2998,Z7696,Z2998,Z2998⟩⟩,⟨⟨Z816,Z4140,Z816,Z816⟩,⟨(R u91 Z1596 91),Z5064,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2424,(R (R Z6068 u6 6) u70 70),Z2424,Z2424⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3439,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u71 Z1180 71),Z4480,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u52 Z1824 52),Z5282,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6920 u6 6) u70 70),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3666,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R Z4712 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u10 Z2124 10),Z5492,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2900,(R (R Z7036 u6 6) u70 70),Z2900,Z2900⟩⟩,⟨⟨Z728,Z3879,Z728,Z728⟩,⟨Z1518,(R Z4857 u8 8),Z1518,Z1518⟩,⟨(R u101 Z2311 101),(R Z5803 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,Z7756,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z924 82),Z4200,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1631,Z5090,Z1631,Z1631⟩,⟨Z2449,(R (R Z6098 u6 6) u70 70),Z2449,Z2449⟩,Z3247⟩⟩,⟨⟨⟨Z186,Z3527,Z186,Z186⟩,⟨Z1212,Z4544,Z1212,Z1212⟩,⟨(R u37 Z1883 37),Z5325,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6941 u6 6) u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z608,Z3742,Z608,Z608⟩,⟨(R u27 Z1399 27),(R Z4762 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2188,(R Z5604 u56 56),Z2188,Z2188⟩,⟨(R u121 Z2935 121),Z7434,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4008 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1538,(R Z4880 u8 8),Z1538,Z1538⟩,⟨(R Z2355 u38 38),(R Z5857 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3160,(R Z7807 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z971 91),Z4264,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5143,Z1651,Z1651⟩,⟨(R u108 Z2480 108),Z6546,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4356 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1735 u38 38),(R Z5174 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u82 Z2585 82),(R (R Z6721 u6 6) u70 70),(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R u71 Z385 71),Z3589,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1244,Z4612,Z1244,Z1244⟩,⟨(R u37 Z1959 37),Z5405,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,(R (R Z6991 u6 6) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R Z666 u69 69),Z3811,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1472 u21 21),(R Z4789 u8 8),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u108 Z2259 108),(R Z5704 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2955 57),Z7643,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4088,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z4901 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,(R (R Z6054 u6 6) u70 70),Z2392,Z2392⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,Z4432,Z1136,Z1136⟩,⟨Z1788,Z5213,Z1788,Z1788⟩,⟨(R Z2645 u116 116),Z6846,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3633,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u10 Z1319 10),Z4668,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5469 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2845,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z700,Z3859,Z700,Z700⟩,⟨Z1505,(R (R Z4834 u8 8) u56 56),Z1505,Z1505⟩,⟨(R u108 Z2275 108),Z5774,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7703,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z820,Z4156,Z820,Z820⟩,⟨Z1608,Z5072,Z1608,Z1608⟩,⟨Z2430,(R (R Z6077 u6 6) u70 70),Z2430,Z2430⟩,Z3211⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3446,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u71 Z1184 71),Z4496,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1831,Z5300,Z1831,Z1831⟩,⟨Z2700,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3692,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4728,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u10 Z2137 10),(R Z5504 u56 56),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R Z2909 u104 104),Z7344,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z749 u7 7),Z3883,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1524,(R (R Z4864 u8 8) u56 56),Z1524,Z1524⟩,⟨(R u101 Z2320 101),(R Z5813 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3116 57),Z7762,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u82 Z929 82),Z4216,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1636,Z5100,Z1636,Z1636⟩,⟨(R Z2458 u44 44),Z6312,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3259⟩⟩,⟨⟨⟨Z190,Z3539,Z190,Z190⟩,⟨(R (R Z1226 u8 8) u56 56),Z4560,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1889 101),(R Z5359 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2762,(R (R Z6971 u6 6) u70 70),Z2762,Z2762⟩⟩,⟨⟨(R Z612 u74 74),Z3749,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1403 27),(R Z4766 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2197 108),(R Z5634 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),(R Z7445 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z773,(R Z4024 u8 8),Z773,Z773⟩,⟨Z1542,(R Z4884 u8 8),Z1542,Z1542⟩,⟨Z2367,(R Z5869 u56 56),Z2367,Z2367⟩,⟨Z3173,(R Z7817 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R Z985 u81 81),Z4284,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1655,Z5150,Z1655,Z1655⟩,⟨Z2511,(R Z6570 u104 104),Z2511,Z2511⟩,(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z4376,Z1095,Z1095⟩,⟨Z1752,Z5181,Z1752,Z1752⟩,⟨Z2594,(R (R Z6726 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z406,Z3595,Z406,Z406⟩,⟨Z1248,Z4628,Z1248,Z1248⟩,⟨(R u37 Z1970 37),(R Z5413 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2805,(R (R Z6996 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨(R u85 Z1482 85),(R Z4796 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2263 108),(R Z5734 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2975 121),(R Z7652 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z808,Z4104,Z808,Z808⟩,⟨(R u27 Z1572 27),(R Z4948 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2403,(R (R Z6060 u6 6) u70 70),Z2403,Z2403⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1169 u7 7) u21 21),Z4448,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1813,(R Z5218 u56 56),Z1813,Z1813⟩,⟨(R u52 Z2651 52),Z6853,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨(R Z1356 u74 74),Z4684,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u121 Z2093 121),(R Z5477 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2852,(R (R Z7024 u6 6) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3863,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1509,(R Z4844 u8 8),Z1509,Z1509⟩,⟨(R u37 Z2284 37),(R Z5779 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7739,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z824,Z4168,Z824,Z824⟩,⟨Z1621,Z5078,Z1621,Z1621⟩,⟨Z2434,(R (R Z6082 u6 6) u70 70),Z2434,Z2434⟩,Z3232⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3463,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1189 85),Z4512,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1848,Z5304,Z1848,Z1848⟩,⟨(R u37 Z2714 37),(R (R Z6930 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z566 10),Z3708,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1391 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2148,(R Z5528 u56 56),Z2148,Z2148⟩,⟨(R u57 Z2917 57),(R Z7371 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z753,Z3891,Z753,Z753⟩,⟨Z1529,(R Z4869 u8 8),Z1529,Z1529⟩,⟨Z2341,(R Z5834 u56 56),Z2341,Z2341⟩,⟨(R u121 Z3137 121),Z7784,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4232,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1643,(R Z5111 u56 56),Z1643,Z1643⟩,⟨Z2464,Z6494,Z2464,Z2464⟩,Z3264⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3551,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1231,Z4572,Z1231,Z1231⟩,⟨(R u101 Z1894 101),Z5376,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6976 u6 6) u70 70),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z640,Z3757,Z640,Z640⟩,⟨(R u91 Z1423 91),(R Z4772 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2203 108),(R Z5659 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2943 121),Z7452,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z781,(R (R Z4035 u8 8) u56 56),Z781,Z781⟩,⟨Z1546,(R Z4888 u8 8),Z1546,Z1546⟩,⟨Z2374,(R (R Z5954 u6 6) u70 70),Z2374,Z2374⟩,Z3179⟩,⟨⟨(R u52 Z1008 52),(R Z4299 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5154,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2537 u81 81),(R Z6608 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3299,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1021,Z4320,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5161 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2553 52),(R Z6624 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u71 Z346 71),Z3569,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1236,Z4584,Z1236,Z1236⟩,⟨(R u101 Z1901 101),(R Z5386 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2791,(R (R Z6982 u6 6) u70 70),Z2791,Z2791⟩⟩,⟨⟨Z647,Z3764,Z647,Z647⟩,⟨(R u91 Z1428 91),(R Z4779 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2252 108),(R Z5676 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2948 57),(R Z7466 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z790,Z4052,Z790,Z790⟩,⟨Z1552,(R (R Z4894 u8 8) u56 56),Z1552,Z1552⟩,⟨Z2380,Z5996,Z2380,Z2380⟩,Z3184⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3315,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 Z1123 85),Z4404,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1761,(R Z5188 u56 56),Z1761,Z1761⟩,⟨(R u52 Z2604 52),Z6783,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4648,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1998 101),Z5445,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),(R (R Z7003 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z678 10),Z3833,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1493 85),(R Z4807 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2268 108),(R Z5749 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2980 121),Z7688,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z813,Z4124,Z813,Z813⟩,⟨(R u91 Z1590 91),Z5039,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2414,(R (R Z6065 u6 6) u70 70),Z2414,Z2414⟩,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3433,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1176 85),Z4468,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1819,Z5276,Z1819,Z1819⟩,⟨(R u52 Z2662 52),Z6871,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3661,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z4700,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2109 121),Z5487,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2887,(R (R Z7030 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3874,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1514,(R Z4849 u8 8),Z1514,Z1514⟩,⟨(R u101 Z2304 101),(R Z5785 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3094 108),(R Z7746 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z829,Z4184,Z829,Z829⟩,⟨Z1628,Z5085,Z1628,Z1628⟩,⟨Z2443,(R (R Z6092 u6 6) u70 70),Z2443,Z2443⟩,Z3241⟩⟩,⟨⟨⟨Z182,Z3472,Z182,Z182⟩,⟨Z1202,Z4532,Z1202,Z1202⟩,⟨(R u37 Z1879 37),Z5315,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R (R Z6937 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,⟨(R u27 Z1396 27),(R Z4758 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2168 u74 74),Z5591,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z3996 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1534,(R Z4877 u8 8),Z1534,Z1534⟩,⟨(R Z2351 u38 38),(R Z5849 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7803 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4252,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,Z5135,Z1648,Z1648⟩,⟨(R u108 Z2473 108),(R Z6538 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),Z4344,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1726,Z5165,Z1726,Z1726⟩,⟨(R u82 Z2574 82),(R (R Z6716 u6 6) u70 70),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3575,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1241,Z4600,Z1241,Z1241⟩,⟨(R u101 Z1939 101),Z5402,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,(R (R Z6987 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z660,Z3799,Z660,Z660⟩,⟨Z1447,(R Z4784 u8 8),Z1447,Z1447⟩,⟨(R u108 Z2256 108),(R Z5698 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2952 57),Z7481,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4076,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2385,(R (R Z6040 u6 6) u70 70),Z2385,Z2385⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1130 85),Z4420,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1773,Z5199,Z1773,Z1773⟩,⟨(R Z2641 u116 116),(R Z6840 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3619,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4659 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5457,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2839,(R (R Z7008 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z687,Z3841,Z687,Z687⟩,⟨Z1502,(R Z4812 u8 8),Z1502,Z1502⟩,⟨(R u108 Z2272 108),Z5767,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7699,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z817,Z4144,Z817,Z817⟩,⟨(R u91 Z1597 91),Z5065,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2427,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2427,Z2427⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3441,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z4484,Z1181,Z1181⟩,⟨Z1825,Z5293,Z1825,Z1825⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z6921 u6 6) u70 70),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3689,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z4716 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u10 Z2126 10),Z5493,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7299 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z731,Z3880,Z731,Z731⟩,⟨Z1519,(R Z4860 u8 8),Z1519,Z1519⟩,⟨(R u101 Z2313 101),(R Z5807 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7757,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u82 Z925 82),Z4204,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1632,Z5091,Z1632,Z1632⟩,⟨Z2450,(R (R Z6100 u6 6) u70 70),Z2450,Z2450⟩,Z3251⟩⟩,⟨⟨⟨Z187,Z3530,Z187,Z187⟩,⟨(R Z1223 u56 56),Z4548,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1885 37),Z5326,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6943 u6 6) u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3743,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1400 27),(R Z4763 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2193 u44 44),Z5610,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2936 121),Z7435,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4012 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1539,(R Z4881 u8 8),Z1539,Z1539⟩,⟨Z2358,(R Z5863 u56 56),Z2358,Z2358⟩,⟨Z3166,(R Z7809 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u91 Z979 91),Z4272,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R Z5144 u56 56),Z1652,Z1652⟩,⟨(R Z2485 u104 104),Z6552,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3307,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4360,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1736,Z5177,Z1736,Z1736⟩,⟨(R u82 Z2586 82),(R (R Z6722 u6 6) u70 70),(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R u71 Z387 71),Z3591,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1245,Z4616,Z1245,Z1245⟩,⟨(R u37 Z1960 37),(R Z5408 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,(R (R Z6992 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R Z668 u69 69),Z3813,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1475 85),(R Z4791 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2260 108),(R Z5713 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2956 57),(R Z7644 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z805,Z4092,Z805,Z805⟩,⟨(R u27 Z1566 27),(R Z4902 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2394,(R (R Z6056 u6 6) u70 70),Z2394,Z2394⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1139 82),Z4436,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1797,Z5214,Z1797,Z1797⟩,⟨Z2646,Z6847,Z2646,Z2646⟩⟩,⟨⟨(R u10 Z480 10),Z3635,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1329 u18 18),Z4672,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5471,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2847,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z701,Z3860,Z701,Z701⟩,⟨Z1506,(R Z4839 u8 8),Z1506,Z1506⟩,⟨Z2276,(R Z5775 u56 56),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7733 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z821,Z4160,Z821,Z821⟩,⟨Z1614,Z5073,Z1614,Z1614⟩,⟨Z2431,(R (R Z6078 u6 6) u70 70),Z2431,Z2431⟩,Z3219⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3449,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4500 u56 56),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u52 Z1834 52),Z5301,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2703 37),(R (R Z6926 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3694,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z4732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2138 u44 44),(R Z5505 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7356,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z750 u7 7),Z3885,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1526,(R Z4865 u8 8),Z1526,Z1526⟩,⟨(R u101 Z2322 101),(R Z5819 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R Z7770 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4220,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1640,Z5101,Z1640,Z1640⟩,⟨(R Z2460 u44 44),(R Z6318 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3260⟩⟩,⟨⟨⟨Z191,Z3540,Z191,Z191⟩,⟨(R (R Z1227 u8 8) u56 56),Z4561,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1890 101),Z5361,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2771,(R (R Z6972 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z618,Z3750,Z618,Z618⟩,⟨(R u27 Z1404 27),(R Z4767 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2198 108),Z5636,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2940 121),Z7447,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z777,(R Z4028 u8 8),Z777,Z777⟩,⟨Z1543,(R (R Z4885 u8 8) u56 56),Z1543,Z1543⟩,⟨Z2368,(R Z5870 u56 56),Z2368,Z2368⟩,⟨Z3174,Z7835,Z3174,Z3174⟩⟩,⟨⟨Z989,Z4288,Z989,Z989⟩,⟨Z1656,Z5151,Z1656,Z1656⟩,⟨(R u121 Z2516 121),(R Z6572 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3311,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z4380,Z1110,Z1110⟩,⟨Z1755,Z5182,Z1755,Z1755⟩,⟨(R u52 Z2595 52),(R (R Z6728 u6 6) u70 70),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3596,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1249,Z4632,Z1249,Z1249⟩,⟨(R u37 Z1972 37),(R Z5414 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,(R (R Z6998 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z672 10),Z3818,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1483,(R Z4797 u8 8),Z1483,Z1483⟩,⟨(R u108 Z2264 108),Z5736,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2976 121),(R Z7661 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z809,(R Z4108 u56 56),Z809,Z809⟩,⟨(R u91 Z1580 91),Z4981,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2404,(R (R Z6061 u6 6) u70 70),Z2404,Z2404⟩,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3417,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1170 u21 21),Z4452,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1814,Z5219,Z1814,Z1814⟩,⟨(R u52 Z2655 52),Z6855,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3642,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z4688,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2096 121),Z5478,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2853,(R (R Z7025 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3864,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1510,(R (R Z4845 u8 8) u56 56),Z1510,Z1510⟩,⟨(R u37 Z2285 37),Z5780,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,Z7740,Z3052,Z3052⟩⟩,⟨⟨Z825,Z4172,Z825,Z825⟩,⟨Z1622,Z5079,Z1622,Z1622⟩,⟨Z2435,(R (R Z6084 u6 6) u70 70),Z2435,Z2435⟩,Z3233⟩⟩,⟨⟨⟨Z172,Z3465,Z172,Z172⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4516,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z1853 108),Z5305,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2729 101),(R (R Z6931 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z567 10),Z3710,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1392 91),(R Z4752 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2154 108),Z5529,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2924 57),Z7383,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z754,(R Z3976 u8 8),Z754,Z754⟩,⟨Z1530,(R (R Z4872 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2342,(R Z5839 u56 56),Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7785,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4236,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1644,Z5112,Z1644,Z1644⟩,⟨Z2465,Z6496,Z2465,Z2465⟩,Z3265⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3563,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R Z4573 u56 56),Z1232,Z1232⟩,⟨(R u101 Z1895 101),Z5377,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6977 u6 6) u70 70),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z642,Z3758,Z642,Z642⟩,⟨(R u91 Z1424 91),(R Z4774 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2205 108),(R Z5668 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2944 121),Z7456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z783,(R (R Z4036 u8 8) u56 56),Z783,Z783⟩,⟨Z1548,(R (R Z4890 u8 8) u56 56),Z1548,Z1548⟩,⟨Z2376,(R (R Z5955 u6 6) u70 70),Z2376,Z2376⟩,Z3180⟩,⟨⟨(R u52 Z1009 52),(R Z4300 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5155,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,(R Z6610 u104 104),Z2541,Z2541⟩,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1026 82),Z4324,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5162,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2555 52),(R Z6626 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3570,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1237,Z4588,Z1237,Z1237⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5399 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2792,(R (R Z6983 u6 6) u70 70),Z2792,Z2792⟩⟩,⟨⟨Z650,Z3767,Z650,Z650⟩,⟨(R u91 Z1429 91),(R Z4781 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2253 108),Z5677,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2949 57),(R Z7467 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z793,Z4060,Z793,Z793⟩,⟨Z1553,(R Z4895 u8 8),Z1553,Z1553⟩,⟨Z2381,(R Z6000 u104 104),Z2381,Z2381⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1125 85),(R Z4408 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1762,(R Z5189 u56 56),Z1762,Z1762⟩,⟨Z2632,Z6787,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3615,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5450 u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2831 u56 56),(R (R Z7004 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z681,Z3835,Z681,Z681⟩,⟨Z1496,(R (R Z4809 u8 8) u56 56),Z1496,Z1496⟩,⟨(R u108 Z2269 108),(R Z5757 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2981 121),Z7691,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z814,Z4128,Z814,Z814⟩,⟨(R u91 Z1591 91),(R Z5043 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2417,(R (R Z6066 u6 6) u70 70),Z2417,Z2417⟩,Z3205⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z4472,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u52 Z1821 52),Z5280,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2663 52),Z6872,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3663,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z4704,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2112,(R Z5490 u56 56),Z2112,Z2112⟩,⟨Z2889,(R (R Z7034 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨Z1515,(R Z4854 u8 8),Z1515,Z1515⟩,⟨(R u101 Z2307 101),Z5788,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3097 108),(R Z7747 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u82 Z920 82),Z4188,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1629,Z5086,Z1629,Z1629⟩,⟨Z2444,(R (R Z6094 u6 6) u70 70),Z2444,Z2444⟩,Z3245⟩⟩,⟨⟨⟨Z184,Z3475,Z184,Z184⟩,⟨Z1203,Z4536,Z1203,Z1203⟩,⟨(R u37 Z1880 37),Z5318,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3722,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1397 27),(R Z4759 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2170,Z5601,Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7429,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,(R Z4000 u8 8),Z760,Z760⟩,⟨Z1536,(R Z4878 u8 8),Z1536,Z1536⟩,⟨(R Z2353 u38 38),(R Z5853 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,(R Z7805 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z967 91),Z4256,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z5138,Z1649,Z1649⟩,⟨(R u108 Z2474 108),(R Z6540 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3304,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1070 85),Z4348,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1733 u38 38),(R Z5168 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u82 Z2577 82),(R (R Z6719 u6 6) u70 70),(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3578,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1242,Z4604,Z1242,Z1242⟩,⟨(R (R Z1957 u70 70) u104 104),Z5403,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2797,(R (R Z6989 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z663,Z3800,Z663,Z663⟩,⟨(R Z1469 u21 21),(R Z4787 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2257 108),(R Z5702 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2953 57),Z7482,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4080,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R (R Z6042 u6 6) u70 70),Z2388,Z2388⟩,Z3193⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3341,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1132 82),Z4424,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1786,Z5203,Z1786,Z1786⟩,⟨(R Z2642 u116 116),Z6842,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3620,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4660 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5459,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2840,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u10 Z690 10),Z3854,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1503,(R (R Z4822 u8 8) u56 56),Z1503,Z1503⟩,⟨(R u108 Z2273 108),(R Z5770 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7700,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z818,Z4148,Z818,Z818⟩,⟨(R u91 Z1598 91),Z5066,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2428,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2428,Z2428⟩,Z3209⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,⟨(R u71 Z1182 71),Z4488,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u52 Z1828 52),(R Z5294 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z6922 u6 6) u70 70),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3690,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),(R Z4720 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u10 Z2135 10),(R Z5495 u56 56),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R Z2907 u116 116),Z7337,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z734,Z3881,Z734,Z734⟩,⟨Z1520,(R Z4861 u8 8),Z1520,Z1520⟩,⟨(R u101 Z2316 101),(R Z5811 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),Z7758,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u82 Z926 82),Z4208,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1634,(R Z5098 u56 56),Z1634,Z1634⟩,⟨Z2451,Z6254,Z2451,Z2451⟩,Z3257⟩⟩,⟨⟨⟨Z188,Z3531,Z188,Z188⟩,⟨(R (R Z1224 u8 8) u56 56),Z4552,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1887 37),(R Z5348 u56 56),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2753,(R (R Z6944 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u108 Z610 108),Z3746,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2194 u44 44),(R Z5613 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2937 121),Z7442,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4016 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1540,(R Z4882 u8 8),Z1540,Z1540⟩,⟨Z2361,(R Z5864 u56 56),Z2361,Z2361⟩,⟨Z3169,(R Z7810 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u91 Z980 91),Z4276,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z5146,Z1653,Z1653⟩,⟨Z2488,Z6561,Z2488,Z2488⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4364,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z1737 u38 38),(R Z5179 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u82 Z2587 82),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z396,Z3593,Z396,Z396⟩,⟨Z1246,Z4620,Z1246,Z1246⟩,⟨(R u37 Z1961 37),Z5409,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z669 u69 69),Z3814,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1476,(R Z4792 u8 8),Z1476,Z1476⟩,⟨(R u108 Z2261 108),Z5716,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2973 121),Z7646,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z806,Z4096,Z806,Z806⟩,⟨(R u27 Z1570 27),Z4912,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2398,(R (R Z6057 u6 6) u70 70),Z2398,Z2398⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z4440,Z1148,Z1148⟩,⟨Z1799,Z5215,Z1799,Z1799⟩,⟨(R u52 Z2649 52),(R Z6848 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u10 Z481 10),Z3637,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u82 Z1344 82),Z4676,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u57 Z2067 57),Z5472,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2849,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2849,Z2849⟩⟩,⟨⟨Z707,Z3861,Z707,Z707⟩,⟨Z1507,(R Z4841 u8 8),Z1507,Z1507⟩,⟨(R u37 Z2278 37),Z5776,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7735,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z822,Z4163,Z822,Z822⟩,⟨Z1616,Z5074,Z1616,Z1616⟩,⟨Z2432,(R (R Z6079 u6 6) u70 70),Z2432,Z2432⟩,Z3225⟩⟩,⟨⟨⟨Z165,Z3456,Z165,Z165⟩,⟨(R u85 Z1187 85),Z4504,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u52 Z1837 52),Z5302,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2706 37),(R (R Z6927 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z4733 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2144 108),Z5506,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7365,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,⟨Z1527,(R Z4866 u8 8),Z1527,Z1527⟩,⟨Z2325,(R Z5828 u56 56),Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R Z7771 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4224,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1641,Z5105,Z1641,Z1641⟩,⟨(R Z2461 u44 44),Z6332,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3262⟩⟩,⟨⟨⟨Z192,Z3546,Z192,Z192⟩,⟨Z1229,Z4564,Z1229,Z1229⟩,⟨(R u101 Z1891 101),(R Z5369 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6973 u6 6) u70 70),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z621,Z3752,Z621,Z621⟩,⟨(R u91 Z1421 91),(R Z4768 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2200 108),(R Z5649 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2941 121),Z7448,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z778,(R Z4032 u8 8),Z778,Z778⟩,⟨Z1544,(R Z4886 u8 8),Z1544,Z1544⟩,⟨Z2369,(R Z5871 u56 56),Z2369,Z2369⟩,⟨Z3175,Z7836,Z3175,Z3175⟩⟩,⟨⟨(R u52 Z996 52),Z4292,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1657,Z5152,Z1657,Z1657⟩,⟨(R u121 Z2519 121),Z6596,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4384,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1756,(R Z5183 u56 56),Z1756,Z1756⟩,⟨(R u52 Z2597 52),(R (R Z6729 u6 6) u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3599,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1250,(R Z4636 u56 56),Z1250,Z1250⟩,⟨(R u101 Z1995 101),Z5415,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,(R (R Z6999 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z674,Z3823,Z674,Z674⟩,⟨(R u85 Z1487 85),(R Z4801 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2265 108),(R Z5739 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2977 121),(R Z7662 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z810,Z4112,Z810,Z810⟩,⟨(R u91 Z1584 91),Z4988,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2406,(R (R Z6062 u6 6) u70 70),Z2406,Z2406⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1173 u7 7),(R Z4456 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1815,Z5221,Z1815,Z1815⟩,⟨(R u52 Z2656 52),(R Z6857 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3644,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z4692,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2100 121),Z5480,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,(R (R Z7026 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨(R Z720 u74 74),Z3866,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1511,(R Z4846 u8 8),Z1511,Z1511⟩,⟨(R u37 Z2287 37),Z5782,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u52 Z3070 52),(R Z7742 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z826,(R Z4175 u56 56),Z826,Z826⟩,⟨Z1623,Z5082,Z1623,Z1623⟩,⟨Z2437,(R (R Z6089 u6 6) u70 70),Z2437,Z2437⟩,Z3234⟩⟩,⟨⟨⟨Z175,Z3467,Z175,Z175⟩,⟨(R u71 Z1193 71),Z4520,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z1859 108),(R Z5307 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2732 101),(R (R Z6934 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z576 10),Z3713,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1393 91),(R Z4753 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2155 108),Z5550,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2929 57),Z7387,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z755 71),(R Z3980 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1531,(R Z4874 u8 8),Z1531,Z1531⟩,⟨Z2345,(R Z5843 u56 56),Z2345,Z2345⟩,⟨(R u121 Z3142 121),Z7788,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z936,(R Z4240 u56 56),Z936,Z936⟩,⟨Z1645,Z5116,Z1645,Z1645⟩,⟨(R u108 Z2467 108),Z6533,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3267⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3564,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1233,(R Z4575 u56 56),Z1233,Z1233⟩,⟨(R u101 Z1896 101),(R Z5378 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,(R (R Z6979 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z643,Z3760,Z643,Z643⟩,⟨(R u91 Z1425 91),(R Z4776 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2222,Z5670,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7459,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z784,(R Z4040 u8 8),Z784,Z784⟩,⟨Z1549,(R Z4891 u8 8),Z1549,Z1549⟩,⟨Z2377,(R (R Z5956 u6 6) u70 70),Z2377,Z2377⟩,Z3181⟩,⟨⟨(R Z1010 u18 18),Z4304,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5156,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2542 52),(R Z6612 u104 104),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3301,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1027 82),Z4328,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5163,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2566 u18 18),Z6656,(R Z2566 u18 18),(R Z2566 u18 18)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3572,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1238,Z4592,Z1238,Z1238⟩,⟨(R u101 Z1936 101),Z5400,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2794,(R (R (R Z6984 u6 6) u70 70) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z656,Z3783,Z656,Z656⟩,⟨(R u91 Z1430 91),(R Z4782 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2254 108),(R Z5689 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2950 57),Z7474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z796,Z4068,Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z4896 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,Z3187⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3326,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4412,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1763,Z5190,Z1763,Z1763⟩,⟨Z2633,Z6829,Z2633,Z2633⟩⟩,⟨⟨(R Z455 u74 74),Z3616,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4656,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5451,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2834,(R (R Z7006 u6 6) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u10 Z683 10),Z3837,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1500,(R Z4810 u8 8),Z1500,Z1500⟩,⟨(R u108 Z2270 108),Z5759,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2982 121),Z7695,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z815,Z4136,Z815,Z815⟩,⟨(R u91 Z1592 91),(R Z5053 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,(R (R Z6067 u6 6) u70 70),Z2418,Z2418⟩,Z3206⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1178 85),Z4476,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1822,(R Z5281 u56 56),Z1822,Z1822⟩,⟨(R u52 Z2667 52),(R (R Z6917 u6 6) u70 70),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3665,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z4708,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2117,Z5491,Z2117,Z2117⟩,⟨Z2894,(R (R Z7035 u6 6) u70 70),Z2894,Z2894⟩⟩,⟨⟨Z727,Z3876,Z727,Z727⟩,⟨Z1516,(R (R Z4855 u8 8) u56 56),Z1516,Z1516⟩,⟨(R u101 Z2310 101),(R Z5798 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3100 u116 116),Z7754,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u82 Z922 82),Z4192,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1630,Z5087,Z1630,Z1630⟩,⟨Z2445,(R (R Z6096 u6 6) u70 70),Z2445,Z2445⟩,Z3246⟩⟩,⟨⟨⟨Z185,Z3512,Z185,Z185⟩,⟨Z1206,(R Z4540 u56 56),Z1206,Z1206⟩,⟨(R u37 Z1881 37),(R Z5323 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6940 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3724,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1398 27),(R Z4761 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2181,Z5602,Z2181,Z2181⟩,⟨(R u121 Z2934 121),Z7432,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4004 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1537,(R (R Z4879 u8 8) u56 56),Z1537,Z1537⟩,⟨(R Z2354 u38 38),Z5854,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,(R Z7806 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z970 91),Z4260,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5139,Z1650,Z1650⟩,⟨Z2477,Z6545,Z2477,Z2477⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3305,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4352,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1734 u38 38),Z5171,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2584,(R (R Z6720 u6 6) u70 70),Z2584,Z2584⟩⟩,⟨⟨(R u71 Z384 71),Z3579,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1243,(R Z4608 u56 56),Z1243,Z1243⟩,⟨Z1958,(R Z5404 u56 56),Z1958,Z1958⟩,⟨Z2800,(R (R Z6990 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨(R Z665 u69 69),Z3810,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,(R Z4788 u8 8),Z1470,Z1470⟩,⟨(R u108 Z2258 108),(R Z5703 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2954 57),Z7633,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4084,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,(R (R Z6044 u6 6) u70 70),Z2389,Z2389⟩,Z3194⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R u82 Z1134 82),Z4428,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1787,(R Z5204 u56 56),Z1787,Z1787⟩,⟨(R Z2644 u116 116),Z6845,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u10 Z475 10),Z3632,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1307,Z4664,Z1307,Z1307⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5465,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z695 u6 6),Z3858,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1504,(R Z4828 u8 8),Z1504,Z1504⟩,⟨(R u108 Z2274 108),Z5773,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7702,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z819,Z4152,Z819,Z819⟩,⟨Z1606,Z5067,Z1606,Z1606⟩,⟨Z2429,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2429,Z2429⟩,Z3210⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z1183,Z4492,Z1183,Z1183⟩,⟨(R u52 Z1830 52),(R Z5299 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6923 u6 6) u70 70),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3691,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z4724,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u10 Z2136 10),(R Z5503 u56 56),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7343,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z747,Z3882,Z747,Z747⟩,⟨Z1521,(R Z4863 u8 8),Z1521,Z1521⟩,⟨(R u101 Z2317 101),(R Z5812 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z7761,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u82 Z927 82),Z4212,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1635,Z5099,Z1635,Z1635⟩,⟨Z2455,(R Z6262 u104 104),Z2455,Z2455⟩,Z3258⟩⟩,⟨⟨⟨Z189,Z3538,Z189,Z189⟩,⟨(R (R Z1225 u8 8) u56 56),Z4556,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5354,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2758,(R (R Z6945 u6 6) u70 70),Z2758,Z2758⟩⟩,⟨⟨(R u108 Z611 108),Z3747,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),(R Z4765 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2195 u44 44),Z5616,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2938 121),Z7444,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4020 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1541,(R Z4883 u8 8),Z1541,Z1541⟩,⟨Z2365,(R Z5865 u56 56),Z2365,Z2365⟩,⟨Z3172,(R Z7811 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z982 91),Z4280,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,Z5148,Z1654,Z1654⟩,⟨(R u57 Z2490 57),Z6564,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3309,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4372,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1750,Z5180,Z1750,Z1750⟩,⟨(R Z2588 u116 116),(R (R Z6725 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3594,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1247,Z4624,Z1247,Z1247⟩,⟨(R u37 Z1969 37),(R Z5412 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,(R (R Z6995 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2262 108),(R Z5721 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2974 121),Z7649,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z807,Z4100,Z807,Z807⟩,⟨(R u27 Z1571 27),(R Z4917 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2401,(R (R Z6058 u6 6) u70 70),Z2401,Z2401⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1157,Z4444,Z1157,Z1157⟩,⟨Z1812,Z5217,Z1812,Z1812⟩,⟨(R u52 Z2650 52),Z6850,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u10 Z484 10),Z3639,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u82 Z1351 82),(R Z4680 u56 56),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u57 Z2070 57),Z5473,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2850,(R (R Z7022 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z713,Z3862,Z713,Z713⟩,⟨Z1508,(R Z4842 u8 8),Z1508,Z1508⟩,⟨(R u37 Z2281 37),Z5778,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7736,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z823,Z4164,Z823,Z823⟩,⟨Z1620,Z5076,Z1620,Z1620⟩,⟨Z2433,(R (R Z6080 u6 6) u70 70),Z2433,Z2433⟩,Z3231⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3462,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4508,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z1846 108),(R Z5303 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2712 37),(R (R Z6929 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨(R u91 Z1390 91),(R Z4740 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2145 108),Z5507,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2915 57),Z7368,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 Z752 71),Z3888,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1528,(R Z4867 u8 8),Z1528,Z1528⟩,⟨Z2329,Z5829,Z2329,Z2329⟩,⟨(R u121 Z3136 121),(R Z7774 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4228,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1642,Z5107,Z1642,Z1642⟩,⟨(R u108 Z2462 108),Z6473,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3263⟩⟩,⟨⟨⟨Z193,Z3550,Z193,Z193⟩,⟨Z1230,Z4568,Z1230,Z1230⟩,⟨(R u101 Z1892 101),Z5373,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6974 u6 6) u70 70) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z639,Z3756,Z639,Z639⟩,⟨(R u91 Z1422 91),(R Z4769 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2201 108),Z5656,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2942 121),Z7451,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z780,(R (R Z4033 u8 8) u56 56),Z780,Z780⟩,⟨Z1545,(R Z4887 u8 8),Z1545,Z1545⟩,⟨Z2371,(R (R Z5953 u6 6) u70 70),Z2371,Z2371⟩,⟨Z3178,Z7847,Z3178,Z3178⟩⟩,⟨⟨(R u52 Z1007 52),Z4296,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1658,(R Z5153 u56 56),Z1658,Z1658⟩,⟨(R u121 Z2525 121),(R Z6606 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3313,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R (R Z1120 u6 6) u18 18) u21 21),Z4388,(R (R (R Z1120 u6 6) u18 18) u21 21),(R (R (R Z1120 u6 6) u18 18) u21 21)⟩,⟨Z1759,Z5184,Z1759,Z1759⟩,⟨(R u52 Z2600 52),(R (R Z6730 u6 6) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3602,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1251,Z4640,Z1251,Z1251⟩,⟨(R u101 Z1996 101),Z5416,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2827 u56 56),(R (R Z7000 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z675,Z3824,Z675,Z675⟩,⟨(R u85 Z1488 85),(R Z4803 u8 8),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u108 Z2266 108),(R Z5747 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2978 121),Z7673,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z811,Z4116,Z811,Z811⟩,⟨(R u91 Z1585 91),Z5020,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,(R (R Z6063 u6 6) u70 70),Z2407,Z2407⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3425,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1174 u7 7) u21 21),Z4460,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z1817,Z5263,Z1817,Z1817⟩,⟨(R u52 Z2657 52),(R Z6858 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3645,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),(R Z4693 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2102 121),Z5481,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,(R (R Z7028 u6 6) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z721 u70 70),Z3868,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1512,(R Z4847 u8 8),Z1512,Z1512⟩,⟨(R u37 Z2290 37),(R Z5783 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3075 u44 44),(R Z7743 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z827,(R Z4176 u56 56),Z827,Z827⟩,⟨Z1626,Z5083,Z1626,Z1626⟩,⟨Z2438,(R (R Z6090 u6 6) u70 70),Z2438,Z2438⟩,Z3239⟩⟩,⟨⟨⟨Z178,Z3469,Z178,Z178⟩,⟨(R u71 Z1194 71),Z4524,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5308 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u101 Z2734 101),(R (R Z6935 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 Z579 10),Z3716,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1394,(R Z4756 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2157 108),(R Z5555 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2930 121),Z7424,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z757,(R Z3984 u8 8),Z757,Z757⟩,⟨Z1532,(R Z4875 u8 8),Z1532,Z1532⟩,⟨Z2348,(R Z5847 u56 56),Z2348,Z2348⟩,⟨(R u121 Z3143 121),Z7789,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4244,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,(R Z5123 u56 56),Z1646,Z1646⟩,⟨(R u108 Z2468 108),Z6534,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3566,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1234,(R Z4576 u56 56),Z1234,Z1234⟩,⟨(R u101 Z1898 101),Z5379,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,(R (R Z6980 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z644,Z3762,Z644,Z644⟩,⟨(R u91 Z1426 91),(R Z4777 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2250 108),Z5671,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2946,(R Z7462 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z787,(R Z4044 u8 8),Z787,Z787⟩,⟨Z1550,(R Z4892 u8 8),Z1550,Z1550⟩,⟨Z2378,Z5990,Z2378,Z2378⟩,Z3182⟩,⟨⟨(R u82 Z1016 82),Z4308,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5159,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2544 52),(R Z6620 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37208 ok37208)
