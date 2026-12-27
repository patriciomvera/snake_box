import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s36736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 1144039662764933220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 9298059835337991585850) (lf 1597507) (lf 1597507)) (node (lf 139104127639781) (lf 1071944681640542240) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 112711552966797) (lf 3293533) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 98416223944724) (lf 14027432133) (lf 14027432133)) (node (lf 141303419347121) (lf 129751902421006) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143619768329) (lf 13087604776) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 131956831289446) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419007622332438) (lf 882802288551682096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114361) (lf 9445795903220870905888) (lf 16712114361) (lf 16712114361))) (node (node (lf 855771900802154638) (lf 954870335063883822) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971885) (lf 9298167905236374257692) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345375905) (lf 8707529810309797806088) (lf 141302345375905) (lf 141302345375905)) (lf 70926889590849))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 3959808045) (lf 109961363914776) (lf 3959808045) (lf 3959808045)) (node (lf 8412670172896167502018) (lf 9298239982621621616704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007367613317292) (lf 1071964472849842244) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113261375897743) (lf 3457383) (lf 113261375897743) (lf 113261375897743)) (node (lf 132504104607917) (lf 109962840309806) (lf 132504104607917) (lf 132504104607917)) (node (lf 647183) (lf 129754385711212) (lf 647183) (lf 647183)) (node (lf 2007251) (lf 7231970434992514236436) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 16913031292) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 6420223628153316507676) (lf 12416524441) (lf 12416524441)) (node (lf 16711950549) (lf 13154803780) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 140749300564016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 1144021519816441908) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 7822203205952626606120) (lf 12953575611) (lf 12953575611)) (node (lf 1603345245797105732) (lf 8707655911099364409352) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 141304358904033))) (node (node (node (lf 1613957) (lf 3440961) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 9372081013107238862932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192058031) (lf 1153052355886841966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1153057303823384590) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131061) (lf 129752305074196) (lf 8121131061) (lf 8121131061))) (node (node (lf 102265185861778) (lf 954870333855924252) (lf 102265185861778) (lf 102265185861778)) (node (lf 33539064504349) (lf 9371720694350722990108) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056411) (lf 1153057308252569680) (lf 2056411) (lf 2056411)) (node (lf 139104664527037) (lf 9445624786226239815748) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15369314467) (lf 963880284506996808) (lf 15369314467) (lf 15369314467)) (node (lf 70922862567457) (lf 7822257251347178405932) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143297191) (lf 114358336749576) (lf 131407143297191) (lf 131407143297191)) (lf 9482770504547611443392))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 131951999451166) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399305) (lf 806222407751811080) (lf 14027399305) (lf 14027399305)) (node (lf 70926084202577) (lf 96766553096206) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 131955623329876) (lf 1515699) (lf 1515699)) (node (lf 14698569875) (lf 1112518860265586708) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 8707745996286051516448) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223348365) (lf 1026927928699289640) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187765) (lf 8265006121918684200988) (lf 106115557187765) (lf 106115557187765)) (node (lf 1576312651909808158) (lf 9396355080) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 1153061709118619838) (lf 9445795924111591833670) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1026919682362589316) (lf 1008923977362178134) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115557171377) (lf 9372080991117006307372) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 792714907673296916) (lf 16846266603) (lf 16846266603)) (lf 3244303)))) (node (node (node (node (lf 548871) (lf 3424553) (lf 548871) (lf 548871)) (node (lf 10920724719606218145800) (lf 1144040762276560998) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 811075) (lf 9298194943326812946490) (lf 811075) (lf 811075)) (node (lf 139104396091597) (lf 936845488912203824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112161730035853) (lf 3277151) (lf 112161730035853) (lf 112161730035853)) (node (lf 62126769446953) (lf 105564659515436) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 135802303643708) (lf 13758931085) (lf 13758931085)) (node (lf 1085498367919390896) (lf 6493974571253223391252) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330428896601853558792) (lf 13087752250) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 138554572243056) (lf 4362543129) (lf 4362543129)) (node (lf 1108003719927611542) (lf 12013928496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523849851) (lf 107763951239216) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 1080971124630487086) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697964) (lf 9150620974244193681436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181492323) (lf 6936696422425988169736) (lf 7181492323) (lf 7181492323)) (lf 70926621089889))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966160048162) (lf 136349643374616) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8412670172895966150788) (lf 9372081002112122585152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 1062958373106712646) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220755) (lf 3260781) (lf 1220755) (lf 1220755)) (node (lf 1080961229026328744) (lf 131953073193006) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448463) (lf 135805659086958) (lf 14027448463) (lf 14027448463)) (node (lf 2023635) (lf 7674728321559367811092) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 9371702679952213475356) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711852185) (lf 1153057307447263300) (lf 16711852185) (lf 16711852185)) (node (lf 8658067565) (lf 8781532987974186729532) (lf 8658067565) (lf 8658067565))) (node (node (lf 864779649745649816) (lf 1080971125435793466) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325103) (lf 8486457129393218813992) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 8781496930589865377800) (lf 15369789637) (lf 15369789637)) (lf 141304224751841))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 131951865233436) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453641) (lf 9298276029010826690656) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 81373390077966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716797751741530132) (lf 125357211287616) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8855446076609906966728) (lf 846775146168942612) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 7231916398394055458848) (lf 7852564565) (lf 7852564565))) (node (node (lf 119859250970770) (lf 900827138461597726) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570860061) (lf 9297942725255005323292) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389304349) (lf 15973376110) (lf 8389304349) (lf 8389304349)) (node (lf 1153060609606910140) (lf 9445669822222513602628) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12148121769) (lf 1080973874818842696) (lf 12148121769) (lf 12148121769)) (node (lf 96716463925156082222497824) (lf 9298023798844391161900) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108016365720617126) (lf 130851011411976) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780697969049742) (lf 95668786282536) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 181426532761666) (lf 882803942382665736) (lf 181426532761666) (lf 181426532761666)) (node (lf 70926084186161) (lf 8781496933888400261134) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 136353804124246) (lf 2023609) (lf 2023609)) (node (lf 7852433477) (lf 891811143248035872) (lf 7852433477) (lf 7852433477)) (node (lf 974951) (lf 108862389141536) (lf 974951) (lf 974951))) (node (node (lf 846764701413179532) (lf 1135014319756378152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103916399665325) (lf 9298023790048298139676) (lf 103916399665325) (lf 103916399665325)) (node (lf 1056865) (lf 6936615357632695353352) (lf 1056865) (lf 1056865)) (node (lf 70927023841401) (lf 8781713142954398154832) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3154452519) (lf 1144031966183538774) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 8855301942174068244526) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 936830095749414932) (lf 1941613) (lf 1941613)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 1135043458626453624) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 8855337980866691924032) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 882808890453426236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014783430647814) (lf 3375461) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11216124835161333678124) (lf 126455380754476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5436465223) (lf 135802974732358) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8707583860102396117012) (lf 958563) (lf 958563))) (node (node (lf 88520954929289) (lf 14362894422) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 139654889193596) (lf 8120639513) (lf 8120639513)) (node (lf 14430150809) (lf 1153057306105086000) (lf 14430150809) (lf 14430150809)) (node (lf 17114833147) (lf 108863462883376) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 878307492533633076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 9372026939125384740892) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 87970057289736) (lf 15504007331) (lf 15504007331)) (lf 116061638510497148122693696))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 7315267629) (lf 92369446043676) (lf 7315267629) (lf 7315267629)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 1062963870664851536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1728659) (lf 3211631) (lf 1728659) (lf 1728659)) (node (lf 434227) (lf 123157382692916) (lf 434227) (lf 434227)) (node (lf 1071971074416623758) (lf 846775145766289422) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056371) (lf 9445615752638705991700) (lf 2056371) (lf 2056371))) (node (node (lf 14698143901) (lf 900827138058944536) (lf 14698143901) (lf 14698143901)) (node (lf 16845889723) (lf 7084324429206577840156) (lf 16845889723) (lf 16845889723)) (node (lf 16711753881) (lf 1062958370958917683) (lf 16711753881) (lf 16711753881)) (node (lf 8389500989) (lf 8707755018878469062716) (lf 8389500989) (lf 8389500989))) (node (node (lf 1008911880453079192) (lf 1008913531800387648) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 8707745983091911983112) (lf 16443547845) (lf 16443547845)) (lf 141304224555201))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 7449485359) (lf 92369580261406) (lf 7449485359) (lf 7449485359)) (node (lf 13490512069) (lf 9372081021903331885156) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 7231844330904412749838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 139650862661696) (lf 12685058197) (lf 12685058197)) (node (lf 1080987069898670280) (lf 936830091722645524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712114405) (lf 8707655924293503942688) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878293) (lf 1144021518340046878) (lf 4093878293) (lf 4093878293)) (node (lf 35738221912093) (lf 7822257242551085383708) (lf 35738221912093) (lf 35738221912093)) (node (lf 191323345420316) (lf 1153051258992459884) (lf 191323345420316) (lf 191323345420316)) (node (lf 8658083951) (lf 8781713136357328388164) (lf 8658083951) (lf 8658083951))) (node (node (lf 15369412777) (lf 963886881576763476) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268019740704) (lf 9150539918246993887276) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742819) (lf 720654015100354574) (lf 7315742819) (lf 7315742819)) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 3342673) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959783715618958) (lf 116559507521576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925325) (lf 1112503466297262088) (lf 1925325) (lf 1925325)) (node (lf 13577380161132323012656) (lf 8781532962685419290638) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 126458870415456) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 10738393120) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 114359947362336) (lf 2023655) (lf 2023655))) (node (node (lf 2080563215) (lf 900827139401121836) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 9298059818845317169180) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838113) (lf 9445372551661757775880) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808625) (lf 140753461313646) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745435815) (lf 1080987068958376032) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 9372026949020989390894) (lf 141300197695649) (lf 141300197695649)) (node (lf 68727060930605) (lf 1153002877863591956) (lf 68727060930605) (lf 68727060930605)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 94568200896536) (lf 11879653513) (lf 11879653513)) (node (lf 11953868501719538221060) (lf 9298167925027583557696) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167084) (lf 891820487754694724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113811198828687) (lf 3539301) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030849709) (lf 139649520484396) (lf 132503030849709) (lf 132503030849709)) (node (lf 647239) (lf 1466508) (lf 647239) (lf 647239)) (node (lf 111830139851395718072385586) (lf 7674638249566820237332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 15436636262) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 16711868617) (lf 16577429564) (lf 16711868617) (lf 16711868617)) (node (lf 17114816747) (lf 8707800048277673082928) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954589) (lf 1026927929504596020) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 7231916385199915925512) (lf 64328745918533) (lf 64328745918533)) (lf 141304359002305))) (node (node (node (lf 1155205) (lf 3277117) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 102265050841116) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489772093634) (lf 9298239993616737894484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110621361578709332567638062) (lf 15973056622) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 109963645616186) (lf 1482931) (lf 1482931)) (node (lf 1513262256791076936) (lf 12013649934) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 8781541973183208931348) (lf 2007157) (lf 2007157))) (node (node (lf 12550660243) (lf 1080971123154092056) (lf 12550660243) (lf 12550660243)) (node (lf 35738222026797) (lf 8486276978811053899804) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117010369560772760) (lf 16577593424) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105067180221) (lf 129754989428796) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 7084360466799689891884) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 108860778528776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9482770506747171700960))) (node (node (node (lf 10134610055) (lf 3490121) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 117658348077086) (lf 7449468943) (lf 7449468943)) (node (lf 13490512009) (lf 9372063014101892137072) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 8707583856803861233678) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516153) (lf 138551887888456) (lf 516153) (lf 516153)) (node (lf 14698586323) (lf 9933086740) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 103364830920736) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684894365) (lf 878307491728326696) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 9297996768450533867548) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523620383) (lf 792710509358350344) (lf 8523620383) (lf 8523620383)) (node (lf 141304358887615) (lf 129755660517446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369412741) (lf 1080980471888609364) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744829) (lf 9150593961442522431532) (lf 141300197744829) (lf 141300197744829)) (node (lf 876643) (lf 9530605582) (lf 876643) (lf 876643)) (lf 3293449))) (node (node (node (lf 900812293645844612) (lf 3178845) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622125) (lf 126455112319016) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794243) (lf 1071931485487259656) (lf 1794243) (lf 1794243)) (node (lf 141303419363537) (lf 8781541969884674048014) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429708439) (lf 10201096216) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 139653010145376) (lf 2023591) (lf 2023591)) (node (lf 1098995421161226388) (lf 1153019921635999776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 129753110380576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357582479) (lf 1144021519279570988) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 8265105201110486532124) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010214945) (lf 7231790284410349322248) (lf 70925010214945) (lf 70925010214945)) (lf 70927023743041)) (node (node (lf 15503515811) (lf 1035953271707844708) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9297996781644673400884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314407980) (lf 891800696545394720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 1080990367493259366) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 8855392020763685584954) (lf 565315) (lf 565315)) (node (lf 139104396091621) (lf 1153009474933358624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 94568470126724) (lf 3342685) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605737) (lf 95669054717996) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906513101) (lf 135799619289108) (lf 15906513101) (lf 15906513101)) (node (lf 132507057660081) (lf 130851414065166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619751945) (lf 13087637548) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639449) (lf 136354877866086) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 882802291974373424) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 103365904662576) (lf 17249018041) (lf 17249018041))) (node (node (lf 1318945) (lf 1008913530592428078) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 9371954881531346681884) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589553824) (lf 8781316786604770230280) (lf 140752589553824) (lf 140752589553824)) (lf 70926889525345))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 7181033517) (lf 125354526933016) (lf 7181033517) (lf 7181033517)) (node (lf 7822338331541218279556) (lf 9372026958916594040896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 1153029266142658628) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310790) (lf 3178861) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607913) (lf 116559910174766) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449731087) (lf 129751768293484) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 7305757411287486660628) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 17047249022) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 8264898035527627112476) (lf 16711622825) (lf 16711622825)) (node (lf 15101239449) (lf 13154312260) (lf 15101239449) (lf 15101239449)) (node (lf 2072701) (lf 8781713125362212110384) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 900827140340645946) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575599) (lf 9297942731852075089960) (lf 12953575599) (lf 12953575599)) (node (lf 1603345246266892356) (lf 8781442887394336833544) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 141304358904001))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 123155772080156) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 9150666047623862812768) (lf 1646665) (lf 1646665)) (node (lf 140203907735727) (lf 5903624714399380570126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840616371656237060) (lf 3424627) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 132505178579145) (lf 792714901700608020) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 130851816718356) (lf 8389566565) (lf 8389566565))) (node (node (lf 119857371906194) (lf 963877533110681628) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723570860085) (lf 8264925057125391384604) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402709) (lf 15839158380) (lf 8389402709) (lf 8389402709)) (node (lf 1153060609606975724) (lf 114362363281476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12148121763) (lf 1008916280780783688) (lf 12148121763) (lf 12148121763)) (node (lf 35737953509409) (lf 8264979109117012951084) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846534) (lf 8707800026287440527368) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482761497348356702400))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 138549069316126) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 806225706286743560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 70926084202545) (lf 8707655914397899292686) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 138552693194836) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 1112485875721568288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 8781532972581023940640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914654638229) (lf 1035935127954047016) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 8412580074508629049372) (lf 106115557187757) (lf 106115557187757)) (node (lf 1576329145255313438) (lf 1062926487001071624) (lf 1576329145255313438) (lf 1576329145255313438)) (node (lf 1153061708850118846) (lf 129756331606096) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1026919682631024772) (lf 1026938375871692886) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 106115557171361) (lf 7084360467899201519662) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 846758103201841172) (lf 16040943843) (lf 16040943843)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 1333096279248805926) (lf 1117024662070427760) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1614019) (lf 9298239979323086733370) (lf 1614019) (lf 1614019)) (node (lf 139104396091565) (lf 11812306992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11215908654132681343016) (lf 109962706092076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906480269) (lf 107764153155652) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731607728) (lf 6936696429023057936404) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 88520954929301) (lf 13087801408) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 139654083887216) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 11812134960) (lf 15101255893) (lf 15101255893)) (node (lf 8389615675) (lf 8707746005082144538672) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293661) (lf 1116999921649516590) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401632412) (lf 9298194926834138529820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 7231844327605877866504) (lf 15504023779) (lf 15504023779)) (lf 70926621089857))) (node (node (node (lf 4630585349) (lf 3473719) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370924) (lf 138548666662936) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 1071965572361470022) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 102266661453876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040714439) (lf 140754065391744) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 107762072190996) (lf 2023603) (lf 2023603))) (node (node (lf 6789122479188201341064) (lf 878297595049787416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819341499) (lf 6420241642551826022428) (lf 12819341499) (lf 12819341499)) (node (lf 16711950537) (lf 1112503470458011718) (lf 16711950537) (lf 16711950537)) (node (lf 70926889492541) (lf 9445615774628938547260) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008894837821505688) (lf 1144021520219095098) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325087) (lf 9150539916047970631720) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 7305793433487435923464) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751809))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 136349911810076) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773255855) (lf 8707529813608332689422) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685090997) (lf 131954281152576) (lf 12685090997) (lf 12685090997)) (node (lf 1008921229322191048) (lf 1112492471986126868) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564533) (lf 7305703374689027883040) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 1008913529518686238) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 7084360458003596869660) (lf 35738221977645) (lf 35738221977645)) (node (lf 191323345518676) (lf 16577839214) (lf 191323345518676) (lf 191323345518676)) (node (lf 1139548161054703804) (lf 129755526299716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11611218053) (lf 1117002671837872200) (lf 11611218053) (lf 11611218053)) (node (lf 96718788228421268288241712) (lf 9298059827641410191404) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 140746616209416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326211))) (node (node (node (lf 9740205152082650513412) (lf 3244369) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176731410598) (lf 102265856147496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695949) (lf 891811141637423112) (lf 1695949) (lf 1695949)) (node (lf 62129722499121) (lf 7305793436785970806798) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 138552827412566) (lf 1564851) (lf 1564851)) (node (lf 5704818709) (lf 936847139521822752) (lf 5704818709) (lf 5704818709)) (node (lf 974935) (lf 8707755003485306273824) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 9371810766343270563868) (lf 103916399665309) (lf 103916399665309)) (node (lf 794657) (lf 78074452492296) (lf 794657) (lf 794657)) (node (lf 70927023841393) (lf 9445795929609149972560) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912548903) (lf 1026943873429831776) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 9298023799943902789678) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930667) (lf 9933258772) (lf 68727060930667) (lf 68727060930667)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 1144050657881211000) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 9298059838636526469184) (lf 1613893) (lf 1613893)) (node (lf 130307497500845) (lf 891816089708183612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1216014783430770703) (lf 3391845) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11216124835161333678120) (lf 131952938975276) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 663631) (lf 114361222922320) (lf 663631) (lf 663631)) (node (lf 958547) (lf 8781370836397368541204) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 15033172035) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 7084252369413516525592) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 882808893070671932) (lf 15101255881) (lf 15101255881)) (node (lf 16980599019) (lf 8707755012281399296048) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 900827139937992756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 9298275991627431346204) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 8707583853505326350344) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361))) (node (node (node (lf 1122437) (lf 3440955) (lf 1122437) (lf 1122437)) (node (lf 7315365933) (lf 94568469331996) (lf 7315365933) (lf 7315365933)) (node (lf 127008023060679) (lf 8855464092651374805076) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 1071971069919608912) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3260783) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 131953475846196) (lf 483379) (lf 483379)) (node (lf 1712209) (lf 882803942785318926) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7674737328758622568468) (lf 1859795) (lf 1859795))) (node (node (lf 12550643859) (lf 954870333587488792) (lf 12550643859) (lf 12550643859)) (node (lf 1126004373065261234) (lf 7379472334386467536924) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227720) (lf 1062958375723958342) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658419772) (lf 8781541995173441486908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008911880453062808) (lf 1026927930309902400) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325151) (lf 8855220876281263800364) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260036) (lf 8781532959386884407304) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956250849))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 9298276032309361573990) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762365821102) (lf 7305631307199385174030) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525670533) (lf 3449251) (lf 117108525670533) (lf 117108525670533)) (node (lf 16443220149) (lf 126457259802696) (lf 16443220149) (lf 16443220149)) (node (lf 1080987069898653896) (lf 936830094340128788) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16712114389) (lf 8781442900588476366880) (lf 16712114389) (lf 16712114389))) (node (node (lf 1279055281669775380) (lf 878296496611885096) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723839311917) (lf 8412553052910864777244) (lf 68723839311917) (lf 68723839311917)) (node (lf 1567320846488993820) (lf 1153057310265835630) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8523833407) (lf 114362497499206) (lf 8523833407) (lf 8523833407))) (node (node (lf 15369314437) (lf 1008922877850550356) (lf 15369314437) (lf 15369314437)) (node (lf 96718788228420168508112928) (lf 9371900847131911159852) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8255283307) (lf 846754804666957838) (lf 8255283307) (lf 8255283307)) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 117659019165736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695939) (lf 12013600776) (lf 1695939) (lf 1695939)) (node (lf 141303419363565) (lf 7674737325460087685134) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 131956428636256) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 16577200160) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 8707800039481580060704) (lf 2023639) (lf 2023639))) (node (node (lf 10805829783) (lf 963877534184423468) (lf 10805829783) (lf 10805829783)) (node (lf 106115557138605) (lf 8265096193911231774748) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 5903624711100845686792) (lf 8657838161) (lf 8657838161)) (lf 70927023808609)) (node (node (lf 11342766215) (lf 1117015865977405536) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 9298276001523035996206) (lf 141300197630113) (lf 141300197630113)) (node (lf 68726792429613) (lf 792721504743063584) (lf 68726792429613) (lf 68726792429613)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 95667712540696) (lf 12416524425) (lf 12416524425)) (node (lf 11953940559313576148996) (lf 9371954901322555981888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855504637150434525356) (lf 936856484028481604) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988614) (lf 3359079) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783081) (lf 98967723868206) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 1146999) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 96766955749396) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 16107044931) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 1062952878165819452) (lf 14430052505) (lf 14430052505)) (node (lf 17114816731) (lf 8781587024572645507120) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910169) (lf 1080971125033140276) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 8264916051025648255006) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426180) (lf 7305703361494888349704) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3309885) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 105563585773596) (lf 15906250925) (lf 15906250925)) (node (lf 7896134315035445444742) (lf 9372026969911710318676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192090855) (lf 17181016192) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 123157785346106) (lf 1532083) (lf 1532083)) (node (lf 1513271052884099144) (lf 1062947927880466446) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389599349) (lf 114359142055956) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698143891) (lf 1116999920173121560) (lf 14698143891) (lf 14698143891)) (node (lf 35738222026781) (lf 8855211860285916020764) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867253129368) (lf 1062963873282097232) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224719085) (lf 130854501072956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1859747) (lf 1135014321366990912) (lf 1859747) (lf 1859747)) (node (lf 35738222010401) (lf 9297969755648862617644) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208400242012120989734) (lf 8707754990291166740488) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 9482770506747171700928))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 123155906297886) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399365) (lf 9372081028500401651824) (lf 14027399365) (lf 14027399365)) (node (lf 70926084202605) (lf 7231916388498450808846) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466983) (lf 139651399532616) (lf 466983) (lf 466983)) (node (lf 14295916691) (lf 1062930883168067604) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 7305793446681575456800) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312397) (lf 900827139132686376) (lf 10537312397) (lf 10537312397)) (node (lf 68723570810909) (lf 9371783744745506291740) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523538463) (lf 882782501905924104) (lf 8523538463) (lf 8523538463)) (node (lf 140204578824383) (lf 130855172161606) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810742502202294404) (lf 1117009268907638868) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115691323553) (lf 9298167914032467279916) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007723) (lf 1062927586781134862) (lf 1007723) (lf 1007723)) (lf 3326217))) (node (node (node (lf 7379454317793297612932) (lf 3195229) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688749) (lf 131952670539816) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925315) (lf 1071931486091722760) (lf 1925315) (lf 1925315)) (node (lf 141303419363505) (lf 9445624756539425865742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429642887) (lf 13087473688) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 131956697071716) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 1153057305031344160) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583224) (lf 130852622024736) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 105014166282383) (lf 878300895061114926) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 9371909845535072895004) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821457) (lf 7305577260705321746440) (lf 17248821457) (lf 17248821457)) (lf 70927023611969)) (node (node (lf 11745419399) (lf 1080989267981631588) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 7822284277342989189172) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429788191944845590572) (lf 936836692819181600) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490077))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 1117019164512288870) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 9150539925943575281722) (lf 581699) (lf 581699)) (node (lf 132507057823949) (lf 882802293383659568) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112160656171140) (lf 3162463) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695672361) (lf 98967589650476) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432077) (lf 98417029251104) (lf 14027432077) (lf 14027432077)) (node (lf 141303419117745) (lf 140747018862606) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31338296188937) (lf 13087653934) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 138553901154406) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 936847140595564592) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284664) (lf 7305793455477668479024) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749209) (lf 1026927929101942830) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 8855464061865049227292) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 9445399573259522048008) (lf 6913040483) (lf 6913040483)) (lf 70926889525313))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7181033507) (lf 126454038577176) (lf 7181033507) (lf 7181033507)) (node (lf 8412634141899923931268) (lf 9298276011418640646208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 936857583540109382) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 864788446912544936) (lf 123156980039726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027448519) (lf 135805524869228) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 103364025614356) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 878287699444989976) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 8486258964412544385052) (lf 16711622809) (lf 16711622809)) (node (lf 16711852233) (lf 16577495108) (lf 16711852233) (lf 16711852233)) (node (lf 8389615725) (lf 7305793462074738245692) (lf 8389615725) (lf 8389615725))) (node (node (lf 123708011454621) (lf 954870335869190202) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 7822257249148155150376) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 7231970428395444469768) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 15906349229) (lf 125354795368476) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453701) (lf 9298240000213807661152) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994799) (lf 6493920524759159963662) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716799950966136882) (lf 109964048269376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 132506252353741) (lf 792714906264010772) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566549) (lf 8781713109969049321492) (lf 8389566549) (lf 8389566549))) (node (node (lf 119859250970780) (lf 1008913529384468508) (lf 119859250970780) (lf 119859250970780)) (node (lf 33539064438813) (lf 8855220867485170778140) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510256157) (lf 16577822828) (lf 6510256157) (lf 6510256157)) (node (lf 9445872513900345131196) (lf 8707800059272789360708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369347235) (lf 1026930679290298440) (lf 15369347235) (lf 15369347235)) (node (lf 70922862534705) (lf 9297996777246626889772) (lf 70922862534705) (lf 70922862534705)) (node (lf 1108016365720846502) (lf 8781587002582412951560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 876623) (lf 806232303356608520) (lf 876623) (lf 876623)) (node (lf 62129856716849) (lf 8781442890692871716878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 123159664394326) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 882803943993278496) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 9445615759235775758368) (lf 991351) (lf 991351))) (node (node (lf 103914654638221) (lf 1080971124227833896) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 8855301932278463594524) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 1071933686255829000) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 130855843250256) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026919682631073924) (lf 1080981571400237142) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 141300197728441) (lf 7084387489496965791790) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846282987) (lf 882786900220870676) (lf 16846282987) (lf 16846282987)) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3506473) (lf 548899) (lf 548899)) (node (lf 1333096278779019272) (lf 1135039060579942512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1630403) (lf 9298276008120105762874) (lf 1630403) (lf 1630403)) (node (lf 132507057627309) (lf 1062946278478807088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 116559775957036) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1062963875027648652) (lf 135802840514628) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153054011597390000) (lf 7674566191972782178324) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 138555109113976) (lf 3825541145) (lf 3825541145)) (node (lf 14430150857) (lf 16577331248) (lf 14430150857) (lf 14430150857)) (node (lf 8523833451) (lf 8781532981377116962864) (lf 8523833451) (lf 8523833451))) (node (node (lf 53330676293657) (lf 1135014320159031342) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298010295745849426076) (lf 9150666010240467468316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 7305631303900850290696) (lf 15772459235) (lf 15772459235)) (lf 70926620958785))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574767) (lf 1153030365654286406) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237139) (lf 3342701) (lf 1237139) (lf 1237139)) (node (lf 1080969475564880040) (lf 105565196386356) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 13893165199) (lf 806225706689396750) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 8707745989688981749780) (lf 2056419) (lf 2056419))) (node (node (lf 10671595667) (lf 878300893584719896) (lf 10671595667) (lf 10671595667)) (node (lf 138001528627387) (lf 6641602571436743295004) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101141145) (lf 13289021510) (lf 15101141145) (lf 15101141145)) (node (lf 8658067517) (lf 7674737350748855124028) (lf 8658067517) (lf 8658067517))) (node (node (lf 8265006124671624773784) (lf 900827140743299136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 9298113868637915480104) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (lf 141304224686305))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 1477224663142137864) (lf 9372081019704308629600) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762366017742) (lf 8781316789903305113614) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 136352327729216) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823360118984) (lf 882803943187972116) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852433461) (lf 7674638256163890004000) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214830101) (lf 1026927928028200990) (lf 2214830101) (lf 2214830101)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 191321466372124) (lf 17181335680) (lf 191321466372124) (lf 191321466372124)) (node (lf 1153060609204256956) (lf 130855037943876) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 15369347241) (lf 1135017070347386952) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288241696) (lf 8265096202707324796972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 8781713103371979554824) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071953480082833550) (lf 105564391079976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679555) (lf 1112497968739041288) (lf 1679555) (lf 1679555)) (node (lf 70926083956785) (lf 107761669537806) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 139652339056726) (lf 1466535) (lf 1466535)) (node (lf 14295916741) (lf 10737836064) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8781541979780278698016) (lf 2040055) (lf 2040055))) (node (node (lf 18144022421519) (lf 878297596391964716) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 8855337961075482624028) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 8707502788712033533960) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 130857722298476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912598055) (lf 1035951072684589152) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 9150539919346505515054) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930661) (lf 1062930885316018196) (lf 68727060930661) (lf 68727060930661)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 1144052856904466556) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 8855446067257749012544) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127393965) (lf 12617613372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105864873598982) (lf 3424613) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124835161333661736) (lf 136350985551916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7449747535) (lf 135803645821008) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 9445453623052120358932) (lf 1007715) (lf 1007715))) (node (node (lf 10268893321) (lf 15033983072) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 7084360455804573614104) (lf 12416622761) (lf 12416622761)) (node (lf 16711950551) (lf 891816092325429308) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 8781541988576371720240) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 954870335466537012) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 9372062967922403770396) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8781370829800298774536) (lf 1876069) (lf 1876069)) (lf 141304359002353))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 95667980976156) (lf 59927477755949) (lf 59927477755949)) (node (lf 127007083520135) (lf 9150621005030519259220) (lf 127007083520135) (lf 127007083520135)) (node (lf 110621361578709332567834702) (lf 1153035863212425296) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (node (lf 62128917192777) (lf 891811142040076302) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 108861583835156) (lf 1859763) (lf 1859763))) (node (node (lf 14698127507) (lf 1008913529116033048) (lf 14698127507) (lf 14698127507)) (node (lf 1548349) (lf 7822194192156302082076) (lf 1548349) (lf 1548349)) (node (lf 1008923978503880856) (lf 1062958371697426502) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224768237) (lf 9445624781828193304636) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 9297942734051098345516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 9445615746041636225032) (lf 1892455) (lf 1892455)) (lf 141303956250817))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 105563719991326) (lf 3154436111) (lf 3154436111)) (node (lf 14027399367) (lf 9372081023002843512934) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762097385646) (lf 7674566188674247294990) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (node (lf 16443154581) (lf 131954818023496) (lf 16443154581) (lf 16443154581)) (node (lf 5839167571) (lf 1112503467102568468) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 7231970441589584003104) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805813397) (lf 878297596123529256) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311901) (lf 8855274910680699322396) (lf 68723839311901) (lf 68723839311901)) (node (lf 8523620439) (lf 666609719791747080) (lf 8523620439) (lf 8523620439)) (node (lf 115457138711704186634747966) (lf 8707800060372300988486) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148121733) (lf 1026937276360065108) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421873) (lf 8265105209906579554348) (lf 106115691421873) (lf 106115691421873)) (node (lf 893035) (lf 891790800940744718) (lf 893035) (lf 893035)) (lf 3211529))) (node (node (node (lf 756688309476966532) (lf 3424599) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (node (lf 1794255) (lf 16577003528) (lf 1794255) (lf 1794255)) (node (lf 132507192107217) (lf 108861181181966) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 3211649) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 136354475212896) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 1062947929088426016) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 8781587015776552484896) (lf 2039929) (lf 2039929))) (node (node (lf 10805829775) (lf 1035935128222482476) (lf 10805829775) (lf 10805829775)) (node (lf 106115557138589) (lf 9150539909450900865052) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223393) (lf 6493920521460625080328) (lf 6510223393) (lf 6510223393)) (lf 70927023808577)) (node (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 9372080992216517935150) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788193594314408036) (lf 846764700271607840) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473689)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 98966247473176) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 9298185939426093072448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368015970476) (lf 13154484292) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113260302033030) (lf 3408231) (lf 113260302033030) (lf 113260302033030)) (node (lf 132504104607919) (lf 102266258800686) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302181903) (lf 2023564) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 8707655917696434176020) (lf 2056437) (lf 2056437))) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 891820490371940420) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 129754184122416) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954585) (lf 1116999922052169780) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 9371720695450234617886) (lf 8523341883) (lf 8523341883)) (node (lf 1603345246266892386) (lf 7674638242969750470664) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 141304358969569))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 109961632350236) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 9298276022413756923988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 1071986463082397804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 125356808634426) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756686) (lf 1071955127135223822) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121131109) (lf 8707800032884510294036) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698373279) (lf 1135014318682636312) (lf 14698373279) (lf 14698373279)) (node (lf 68723839311931) (lf 9150359765465805717532) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867118911640) (lf 1071971072536854608) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224719037) (lf 140750105870396) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11611218083) (lf 1144021520621748288) (lf 11611218083) (lf 11611218083)) (node (lf 35738221944865) (lf 7084387488397454164012) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171569856))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 125354929586206) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 9372081032898448162936) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856946257) (lf 7305703364793423233038) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516119) (lf 123159530176596) (lf 516119) (lf 516119)) (node (lf 14698602707) (lf 1062947928283119636) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 7674728328156437577760) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861589) (lf 954870334661230632) (lf 12684861589) (lf 12684861589)) (node (lf 68723570745373) (lf 7379562406379015110684) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523472927) (lf 891789701160681480) (lf 8523472927) (lf 8523472927)) (node (lf 1153061709118619886) (lf 140750776959046) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1026919682631073954) (lf 1135023667417153620) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197744817) (lf 9371954890327439704108) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1071934786035892238) (lf 16040960235) (lf 16040960235)) (lf 3162383))) (node (node (node (lf 900812294652502150) (lf 3244381) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 136350717116456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925339) (lf 1153057303420731400) (lf 1925339) (lf 1925339)) (node (lf 132507191877809) (lf 114358739402766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 846775148047990832) (lf 5839151175) (lf 5839151175)) (node (lf 1693423836756623416) (lf 140748226822176) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10671546511) (lf 878307492130979886) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472861) (lf 8855446047466539712540) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101206689) (lf 7674512142180183867400) (lf 15101206689) (lf 15101206689)) (lf 70926889590897)) (node (node (lf 15503581351) (lf 1117018065000661092) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 9298023803242437673012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314358828) (lf 10738565152) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178785))))) (node (node (node (node (node (lf 286727) (lf 3408169) (lf 286727) (lf 286727)) (node (lf 31339370061833) (lf 1135033563021803622) (lf 31339370061833) (lf 31339370061833)) (node (lf 680003) (lf 9298113878533520130106) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 891809492638416944) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112161729912964) (lf 3211615) (lf 112161729912964) (lf 112161729912964)) (node (lf 62126769446957) (lf 102266124582956) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 135800424595488) (lf 15906480325) (lf 15906480325)) (node (lf 1153054011731837104) (lf 8781713106670514438158) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10330428900450345598996) (lf 13087703092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 136355548954736) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 11811577904) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 7674728336952530599984) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293663) (lf 1035935128356700206) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 9298185919634883772444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181475939) (lf 6493974564656153624584) (lf 7181475939) (lf 7181475939)) (lf 70926889394241))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 7181131823) (lf 131951596797976) (lf 7181131823) (lf 7181131823)) (node (lf 8412670170696942895236) (lf 9372062987713613070400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929839) (lf 13288702022) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320616) (lf 125356003328046) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040730831) (lf 130853897338990) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 8781496937186935144468) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 878294296514854936) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405299277976) (lf 9297915703657241051164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14295834777) (lf 1062957276212330564) (lf 14295834777) (lf 14295834777)) (node (lf 8389615677) (lf 107764756545596) (lf 8389615677) (lf 8389615677))) (node (node (lf 123708011454617) (lf 1026927929907249210) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 9297996775047603634216) (lf 17114341567) (lf 17114341567)) (node (lf 15906676963) (lf 103363220307976) (lf 15906676963) (lf 15906676963)) (lf 141304224751857))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 126454307012636) (lf 15906218125) (lf 15906218125)) (node (lf 40136939708425) (lf 9372026976508780085344) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 7305577264003856629774) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 123158187999296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 1112485874916261908) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 9445804903823055896596) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250954386) (lf 1116999920441557020) (lf 119859250954386) (lf 119859250954386)) (node (lf 68723570860077) (lf 9150368772665060474908) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402653) (lf 15972810803) (lf 8389402653) (lf 8389402653)) (node (lf 1153060609606975676) (lf 8781587035567761784900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15369412771) (lf 1035937878545055816) (lf 15369412771) (lf 15369412771)) (node (lf 70922862469153) (lf 8265006130714777223212) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108012517094375590) (lf 129751499767816) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458745999) (lf 94569274638376) (lf 131404458745999) (lf 131404458745999)) (node (lf 876611) (lf 846775145363636232) (lf 876611) (lf 876611)) (node (lf 70926084186193) (lf 103363622961166) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838675991) (lf 3473789) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 131955757547606) (lf 1515671) (lf 1515671)) (node (lf 5704933445) (lf 1112496870838009888) (lf 5704933445) (lf 5704933445)) (node (lf 1040503) (lf 7674737335355692335136) (lf 1040503) (lf 1040503))) (node (node (lf 103914386137229) (lf 1116999921246863400) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 9150449837458353291292) (lf 139101174472891) (lf 139101174472891)) (node (lf 794705) (lf 1152998479548645384) (lf 794705) (lf 794705)) (node (lf 2105473) (lf 140751448047696) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 9297996778346138517550) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 891794099475628052) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 1144046259834699888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728707) (lf 9372080998813587701818) (lf 1728707) (lf 1728707)) (node (lf 139104127590605) (lf 1071953477733564464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1216014782356905990) (lf 3514795) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124826914795126824) (lf 123156845821996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1695823) (lf 108863664783430) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 87970862596116) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 14228676692) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 139654620758136) (lf 8120639529) (lf 8120639529)) (node (lf 16711868629) (lf 1112518862144634928) (lf 16711868629) (lf 16711868629)) (node (lf 8523833403) (lf 7674737344151785357360) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 1144021519413788718) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808193998979228) (lf 9298239962830412316700) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 7674566185375712411656) (lf 15772475619) (lf 15772475619)) (lf 70926084087873))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 4094042157) (lf 86871887822876) (lf 4094042157) (lf 4094042157)) (node (lf 98530627489893313900199942) (lf 9372026963314640552008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324327) (lf 13959790672) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564863656) (lf 109963242962996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16040714383) (lf 806232303759261710) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 8781532965983954173972) (lf 2056403) (lf 2056403))) (node (node (lf 12550660253) (lf 878307490654584856) (lf 12550660253) (lf 12550660253)) (node (lf 16845873339) (lf 6862963500321660567580) (lf 16845873339) (lf 16845873339)) (node (lf 16711950489) (lf 16577511494) (lf 16711950489) (lf 16711950489)) (node (lf 8389566573) (lf 108864268189756) (lf 8389566573) (lf 8389566573))) (node (node (lf 1008911880453079196) (lf 954870336271843392) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819226783) (lf 9371900844932887904296) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933)) (lf 141304224686273))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 3288719375) (lf 139648446742556) (lf 3288719375) (lf 3288719375)) (node (lf 114912455614661) (lf 9298276031209849946212) (lf 114912455614661) (lf 114912455614661)) (node (lf 9372026984762366017710) (lf 6493974567954688507918) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622741) (lf 138551351017536) (lf 12416622741) (lf 12416622741)) (node (lf 1080987069898670284) (lf 891811142442729492) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980582645) (lf 96767761055776) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093911069) (lf 1080971123556745246) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311925) (lf 7379535384781250838556) (lf 68723839311925) (lf 68723839311925)) (node (lf 191323345518620) (lf 17181892736) (lf 191323345518620) (lf 191323345518620)) (node (lf 2089087) (lf 140750642741316) (lf 2089087) (lf 2089087))) (node (node (lf 12148088965) (lf 1144024269602144328) (lf 12148088965) (lf 12148088965)) (node (lf 96718788228421268288176160) (lf 8486457131592242069548) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449976939) (lf 666610819571810318) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731410574) (lf 109962437656616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794253) (lf 936847137911209992) (lf 1794253) (lf 1794253)) (node (lf 13577380161132323242032) (lf 8707745986390446866446) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 125359358771296) (lf 1466519) (lf 1466519)) (node (lf 14295916693) (lf 12013797408) (lf 14295916693) (lf 14295916693)) (node (lf 2089207) (lf 9445624766435030515744) (lf 2089207) (lf 2089207))) (node (node (lf 2214846479) (lf 878307491996762156) (lf 2214846479) (lf 2214846479)) (node (lf 103916399599773) (lf 9150485866255372320796) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510223393) (lf 8781289765007005958152) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841345) (lf 140753327095916) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342766243) (lf 1080987063388209219) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 8855446057362144362542) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129722662957) (lf 1071938084570775572) (lf 62129722662957) (lf 62129722662957)) (lf 3326229)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 85772107743256) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910847266882) (lf 9150593972437638709312) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298240007368016167116) (lf 1071960074803331132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 3457381) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 138550008840236) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465167) (lf 1146931) (lf 5436465167) (lf 5436465167)) (node (lf 1007699) (lf 7231916391796985692180) (lf 1007699) (lf 1007699))) (node (node (lf 88520954912905) (lf 15302418532) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 12617932860) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 114361021104176) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910173) (lf 1008913530995081268) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 9372080982320913285148) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 9445453616455050592264) (lf 59930162520133) (lf 59930162520133)) (lf 141304359002337))) (node (node (node (lf 10000375941) (lf 3195197) (lf 10000375941) (lf 10000375941)) (node (lf 12685025453) (lf 98966515908636) (lf 12685025453) (lf 12685025453)) (node (lf 127008023044231) (lf 9150666041026793046100) (lf 127008023044231) (lf 127008023044231)) (node (lf 110620845065368920025317422) (lf 15838838892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (node (lf 417811) (lf 105565599039546) (lf 417811) (lf 417811)) (node (lf 12396716473473078771784) (lf 936847138313863182) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9224480056518695862450) (lf 8707754996888236507156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373277) (lf 1026927927625547800) (lf 14698373277) (lf 14698373277)) (node (lf 35738222026805) (lf 8412490002516081475612) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253227672) (lf 13960110160) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768189) (lf 114361826410556) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 6862999537914772619308) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 7674737322161552801800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141303419248833))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 4228243471) (lf 109961766567966) (lf 4228243471) (lf 4228243471)) (node (lf 114912455614601) (lf 9298276037806919712880) (lf 114912455614601) (lf 114912455614601)) (node (lf 9372022478413690945710) (lf 87970459942926) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 136352864600136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 9932529684) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 7305757417884556427296) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813389) (lf 878300894658461736) (lf 10805813389) (lf 10805813389)) (node (lf 33538661785629) (lf 9150422815860589019164) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510272543) (lf 720652915320291336) (lf 6510272543) (lf 6510272543)) (node (lf 141304358985967) (lf 8781587036667273412678) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15369412781) (lf 1035944475614822484) (lf 15369412781) (lf 15369412781)) (node (lf 106115691421857) (lf 9371909854331165917228) (lf 106115691421857) (lf 106115691421857)) (node (lf 909419) (lf 936826797214531598) (lf 909419) (lf 909419)) (lf 3227913))) (node (node (node (lf 900803497552822404) (lf 3490135) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189365801) (lf 125355600674856) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925327) (lf 1062947927477813256) (lf 1925327) (lf 1925327)) (node (lf 132507192107185) (lf 8707754993589701623822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 3309953) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 138553498501216) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 1071955128343183392) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836756623476) (lf 9445669802431304302624) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12819112095) (lf 1135014320024813612) (lf 12819112095) (lf 12819112095)) (node (lf 139101174472885) (lf 9298113862040845713436) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 6936642379230459625480) (lf 8657838113) (lf 8657838113)) (lf 70927023743073)) (node (node (lf 11745419427) (lf 1144037463741677664) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 7084387492795500675124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429734148749317144620) (lf 882793497290637344) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 105563317338136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125908377247941) (lf 9150666030031676768320) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298226494919463764140) (lf 1062957273595084868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113261375774854) (lf 3424615) (lf 113261375774854) (lf 113261375774854)) (node (lf 106114751766697) (lf 105564793733166) (lf 106114751766697) (lf 106114751766697)) (node (lf 909391) (lf 129751768203315) (lf 909391) (lf 909391)) (node (lf 2007267) (lf 8781442893991406600212) (lf 2007267) (lf 2007267))) (node (node (lf 10268876937) (lf 16644595832) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 13153894451) (lf 15101239497) (lf 15101239497)) (node (lf 16846250171) (lf 130853695766576) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 1135014320561684532) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 7822194198753371848744) (lf 8523341871) (lf 8523341871)) (node (lf 1603340847750594628) (lf 96766150443016) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 141304358969537))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 116558702215196) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 9372062998708729348180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735783) (lf 1153051256375214188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 131953878499386) (lf 1466515) (lf 1466515)) (node (lf 1513271053890756680) (lf 1153019920428040206) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8121131093) (lf 9445669795834234535956) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373267) (lf 1144021517937393688) (lf 14698373267) (lf 14698373267)) (node (lf 33539064504365) (lf 9297933718055750565916) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794259) (lf 1112519963803762768) (lf 1794259) (lf 1794259)) (node (lf 141304224653501) (lf 108864805060676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12148088995) (lf 954873085252239432) (lf 12148088995) (lf 12148088995)) (node (lf 70922862567473) (lf 7379535393577343860780) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526567) (lf 9445624753240890982408) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506746634698944))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 126454441230366) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490495625) (lf 98415687041032) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946225) (lf 7674638246268285353998) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 126458065109076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134419) (lf 1062930883906732052) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 107762877497376) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861581) (lf 1008913530189774888) (lf 12684861581) (lf 12684861581)) (node (lf 95509714830349899516968988) (lf 7822284264148849655836) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1576329145255379022) (lf 936825697434468360) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 9445881521099734106302) (lf 8781713137456840015942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026915284316078212) (lf 1144030866671910996) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197744801) (lf 9298239971626505338924) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726115) (lf 720657313635237908) (lf 15906726115) (lf 15906726115)) (lf 3211535))) (node (node (node (lf 900812294652502148) (lf 3277149) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (node (lf 1053962173398220994) (lf 78074721230862) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 141303419347153) (lf 8781587005880947834894) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 138553766936676) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 1112492473865175088) (lf 5839052823) (lf 5839052823)) (node (lf 17249018101) (lf 8781713116566119088160) (lf 17249018101) (lf 17249018101))) (node (node (lf 12819095695) (lf 900827139535339566) (lf 12819095695) (lf 12819095695)) (node (lf 103915996946589) (lf 9150593952646429409308) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821409) (lf 81372987424776) (lf 17248821409) (lf 17248821409)) (lf 70926889590881)) (node (node (lf 15503515783) (lf 1135032463510175844) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 9298023806540972556346) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507057873069) (lf 1062937482385784864) (lf 132507057873069) (lf 132507057873069)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p36736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389413a849f1c56092c5498a97107319e43a4455d8926119441c90c11e623b5c7968485216217e445288a911ba22d43ff88f510fe15740a590c28abb127c79990a51e6a0f1c2b887910aba0642860c839092643040a5814f1dce431624290c380720212860c493107242f42478465218a0ef4864816b2186121486088dd114a21ec2fc849f21973d7c2a785650ae2133c33c8f60a1870ef485e84651eaa430c2fc50c9a18a0ef42498839217a123c050824d0522205c46e887b218f15ac2a750a9a17a123c23290a91ea94316249883904ea3b9c77584851152127c45a8eed10fe42941fd8eef077e1d2456750a5891e19e426785650a9d20e67098839029e37e241cd0b908ca37e41de883902d642941de90c3914a2374860c7ff0ad60642856c051013d20e685c848f08ca429c46e881705220a5412680a30022006c8528203217209d445488b5107242b285fc443099542f6116823521773f4c7aa50a98bf242a445250b9846a38a2400c8b5100142de46e887aa16b055c0d750b39152204c2a750a991ba205c85450b1845e08c479850af829e153a856c35f0582092c0ed50ab80a20272854c291049a0282775c4651dd63b5c11a85f8a14f229423290a58bf238a2851c4bf052a428640c886ea13f0bb435a85c4a13b11ac04e509b806a01ea84cc7370e7a1ada84bc05708a610f284ac2690cad424e11b82a4a12317e4847c8ab110142361ef83f105f5422e2369089857e0af401250878e061f0a842c7c30c861ef2841c7030a6d20664458818a103220c2a6507f8916022a83ec17902f60bea83dc1eb1eed41e62ba84be9157222c45550778912022a83ac041084d3fd637783ad1fe91d86377876086d30aec1b482d7007a070c0548024a0e700d422f8426a0e30c8c10f506f8e121b9c3b5862d0ea941b615c80cb062e0b5a835c679099d41a63dd85210f7d21964328468a0cf21244345021874e0fda3ebc8cb0fad23ae81088eaa0cb1f7c831c8dd114941863698704a0bf0e9c3d183fc86530acc19448ed91da23aa82ec2f307f9416e0d283faa0b31f7c424c8dd1091415e42b88cb0fc1415644288db10cd210e421884511d1414e08f8076a0a302ec163482f91da20ba37ec6e50df9413e1d78268a09b3c5c78884451e11412e0fa85c6a0870e8c821504981763aaa823c0e909aa1402822c6ef0ec20bcc28448bf816e22fc163504383e20a6c13450418cda19a43318f68a07f049403b4ff18dda3fc2804c2b10d82402281ec125035940ee36b86030e8540e61d283fca0131b941829008a06f046c06b50358762190c0f88272a0671abc3a350318dda0c8c7f8502f87621942806c6d7201940b617882e3043d40ae18d83a705460fda382c6ed06461c12811c6ed0e093e8e81181de904b082c16f8fa310091f3e3e78824858f0ac416350298dde1c443ae5027a02e0422812c2b906ee0c4c36d82d69fef1bc47fb50238c061d22810c8ed1199405618786e52029407e809820e901722f4405501d8c161d2280dc84111a3234c46850198dae1d1a80bc7cd11ad405610786fb2027202c45e88d4a0230ae418982d6a01f182c125500d8c061d12805c30f0dca0ac436090098df60b14803c81f119d401646e87fea0071b5c30185b30d5a1d0a800c6db0e8d3ffe3e788429ffb01d423148a1917a22827fdc6ed0da23fdc17287049ff31bb436a83190e0922fe3f981068fa31f4445f86988fe321cc3f847f3903e1fca7fbc58b0b8d207e471881e9feb1c743b048278fa2209c16f48099082234c404489b91da226a7f9c0671afd3fc63678704917722f445d483f8d620bea1e4c83f07913fbe37783b10ec21d8c358825d05f53fb6092807a9fd7111463547f781fa0bea3e6c7cd0fed3fa615d86ef0e3a1ada7f3c11f00f53f9644d88ed0fe13f8e44d88ed10093f862ea85f890e723b4439426f8e221d7a136c26d05e209ba7efc1b904011fb645a87ec8e9b0aec19986a505f51d263a6869d0e913f7636c874a87ff1bc40fc85910b890fee1ff82e307f5316660d8c470f16312a60fcc1f18ae1dbc62c4fdb8152050a7ecc03b01093f5e36e85b29fab0c8410f4fd380723e427e8c1611f9f00dc0424fcd87de0f7417d4fcb848e122c01c8086914f229c425c8cb10953f2618d821f1f8f0bc41fb4f8780763e1a21ec40d08793f1601d8489010d3f0e18d832103613f0611c80869f7f0afc0798f8c8b9307d42e44fbd83fa162c2e24fbb813a027c03c807701f20ebc1908f8c9f731214252840d00ba0094042812d0139203e46d880e9f6f0c4c1fc4813916a21fa3e4c7c910253ed62ee847e9f671a0c2674fb18cea177430d481191ba20427d7c25301213e4e0488f9310213eb625484cc9f57175c128822890a7236c4294fa98cbe17da7d3c5d50bed3e9616f881d1f4723b44134fa1843201e27cfc103031d3e7602680909f37120c33a8f99894e13327cbc3b31f1f1c447c747dd91b61f727cac11105f53e4e46e87de9f23121404344d38952027a268c4d108d6134a7c7c6ef0f2e1d827c6c6f103ea0bea7c5c4af01453e260e081d300493e1e24484249f0b0e5c0c383d08c931bbc3248f8383fa172a7c0c1f50b893dfe28480f10a793df62c2859c9ef70bfc158834b05893de617f833707953dde2c285b69eeb11ec7b9c1bd0396009237bc6e50ded) (ReplayFast.packedGroup 6 0x45de40885d5049e216c00682289f27453420d422b849e3e4c115517588d602128b9c447083145c6092807ca2df21e42a6516da27201d28b5c26d14693f662448fd8a2d301147d7516787e606c28b2c8c11139458e0aa8fdaa2c306e401248f387e619ec1564835906a23ca7ddc1551f75457e2d485b10d6d4576275841ca2b7044410a514f807a453a8acc03500ae114c03c51418f8e23c289ac033043201d2887c117221d4436131809ea1f3011404750c9a28201d208cc10b02320bea854c4ab087541ee13184af0141411e256805d01453eee05480d884571754127822a9eff1c741d690d89ef3094c7ce4f77803e035a47bc5cf04a618e2471c229000e025210ac215043a0bea470c4ad00ba027246ec3ed21f1236e0288fba91a71bcc7bf48cb892244d2464c4a72151231e257910c918b1bac82348bd8dd241ea44ac6e91eed16e637485b88b771ba42dd45b78dd216da20cc40308311076201841c882f100c20b441b8806106a37cc6e50df11bee37286fa8a031bac28047558dce1d52218c40508610b0e15882c2858b0ac416242c985620b22217c405085d223e1c98f78908b0aec8644835908a20d23fcc8450ff1218646988608f8f234c3e3483d91a622523e5c83d0f951fbe41e87ee8fcf20f43f3485b91ba216a007c8dd001d21de447887690b3223c42c47fb911e1fea44bc8bd112d230647188c09187238c470489391c6224a418c8e31061222e44588f69077222c41d48579196215a414c8db10511f1646d87c4915f236c457488591b6221234cc8c90d31218e463869890c3230c34c485f918a1a62234c86108d1217642f846890b72174234482b90c611a2414c85b08d10b7e41582de8f8f20a416f400f8f8e003a3e5c7cb001d1f163e2800e9f3b12747ce5157806a1092839c40b20e541be1cf906ea0971bc4825426f8dde09ba83ac40b20e940ae3d1902a9f7b1bc47de45c98de21722220c40d088110e620684388ebb1bbc3ae47658dde1d923afc6ef0ebd138e20784e28847102c21147638dde1d8a16bc2b905ad171e37885c69f071bc47c145cb8de2172a2e1c6f10b853dee3658f7a9f031bc47c045c58de2171221fc40d087d10ee206843a8b2710442c9442188161082214c40b0851109e2058426884b102c21245098de61422899c4af2265427e355909ea2ab12a48554f878f4e40c245ac40b1f0d22ce31c85631166222645a8888a2a7015c08b803122a3116403b514f85f6046416780d6a29b21243ea514b895611fa8a4c25b1fbd451e12d82fa916f222c45b51458ea218e28a1c125036545061f69138a27f00f40ef513d8faa1f7c034808f01fe05ac0d5513980a644e289dc3db04c20ab289cc05505f520961868824a26f16542fe4fe39fc6082a453c8a70bed1f6e41e87daa26b112425d407f8ada12f203ec07d002201fa0f2c7310a9d07760f2801503b944ce02d8265013d44c636b874aa25f05f417d50d18932434241cc499107144b63fe8190a257423c2fd5129919a1bda416c2df108a20b2893c8d10ded40160c9887ba00a21ea892c7ff0325448e2058481084544861e38729159d447e2058041084944761e38f3c9e571ca4795511b936226f43b989b890ff21fc45a884c86670aec2a08332a23305d404e51178e361d8288ac7310bf1444e76084eb1e954446028910f806201d2886c75904ce194a881c3a522060602885c31d21bb437409550b388ca1cc48595109890a133a883cad1158e1dcc56651058aee153a881c2e707e944063988acea1ff0b9413550fd877a0a4287dc161023606aa87cc1270361227e469889e903720f440d50f7835e06ac18e83f6a1eb004487450f389ae1ada878c21b023a01d2859d0b30bf1230646086988abb12642ae50ef806e056c05480dea1db00640a450eb8036077a874c01b03b5439e38b8146a1cb2b2c2638ac4a1c7007423f50e18a9a437e85b8868914b229446e88688abb157479747e991ba1fa22aecf590e62157286ec2f307e91fae46587ea90eb234c43a50db83e209aa86cc2bb0665435e19282faa1ab01440178078900720f440150d388fe42ee2f285e30d6d42e61de81909dd7052c0a14e6b881600d422f84249073124c24f8f568abb3cbc249855d045a08d485d90b88abb3bac2ae883921a212842428fd1091e119473b8e470bf222a445a887f02a2153c2a8856509d6132c22d8e6aa1a3124c7a950cf804211fa866c0ff01b120e62ae84931c4a20e46ea50a78d3e1ab43a5483984ea092c5498a97107209d4136824f15053bae775814f214d432e0548146a1931c5c19950c188221ada853c55d0942394a852c02f01093bae11790a71dd61574852824f1ce942961de855d0926123c2328291102e2374452887b0bf239dc7aa84a3090a432a775d0a70aba124c7738e531dd6121425188a511523bb446e88b5102e21fc8528eef077e093c14850a7a17215746fc83bd214e237440b8291049e3752858c157216120de46e8836a17b0c741fa50b58ad2153a796c2cf01b923d684681b08abb3cbc2ae88f5091e3cb40ba814b013a006400890b1810a11bc0a14f2d8aba05d479650a98b0241aa796c49311ea1574247809d00223cb479ac4851e63055c0424f2da17a11947aa90a90bf20edc45488b510fe153c2b290b491eb23d47094ed7822e01da47ac4932172)) (q (ReplayFast.packedGroup 6 0x1146cd5345808a01aa9a1c03d01ad4d0633592c4a4eb0a442ae881924e94cfe28484330a794cf6253867909914cee2e7849510514ce633584bca66f16542135335a51e12f2999c02f00ed4cc69818445265f21a442491b2a65b124c42d514387e6450a287c50f08754cae05884e2a65301342185327875e09aa992c48501094c8e24284cca64303dc0768076a63f01dc03c81f1243d4c764098552a63700bc91953198952132a98bc7510ac54c561f382aaa62701342175311806a114c46d530f893e175c8a2530d8e621542985c87f0aa14c2643f854ca60f05d48aa530589163f3a981c44524f14c0608e92ff859a035a97ec047085d4bee8338418a2eb00bc8ba90aca467122c91952f9895e42b297bc45900f6147421d52f59ff2076a310c6bd0ded186630c84710c414bce32092f183fa1712977c06720294bb6012908903ee0bea404c80907a11c4e389871508fd481e01f8451240d4bae1cf8754a5d3004400d81e2a5cf099c0bd80a0a5cb111425c52e38d821bea970c70f06514b7e0d2837507f14b7602e84ad013d4b6e3848754a5b31b14184834f20a14b5e02b843b0a2e01da96acef90e523bf280bc6bf020e405c37c52d387320f32968c48122ad4b3e1c1906ca59b02ec08352cb872e4b263c0830b0df2406c1e652c78cd6232a962c49709764a4404852c38bba1872960c7110ec14afe24184c8a57b49f446552bb8472022a95cc3b30ec94ade2b98661096d4ad68b285b6a5671734391861ca563159c2a652af9052228c2fc4fc180723f02956c7d724ad4aae8b288bca553202c4105237a46e3f6a403c20b100e1672953c47d0c35201e44988068bdf17bc20d52a58df2406c1e551ef805247ba951c15b1fb54a8694284b8a53f049c08982faa31346243e9529d88d24a6e409854aa3bb188430d871323b94a6681281dca52f0fcc157528b88c63854945929582b63f62949d18910cd4a463f38870a51f20a4433528d90ce1f7487c528b88c638542218f371e5e369c7528491008e00a49438ed923de4a263eb886b24f14a1e0ab8fd8a50b1f6c43852838ace12e2940c845029149fe2d7823b0852466430d527d90ae21aa8e9c5dd0cee098c257913323a6186a93dd0df0aa549e62ba84b8a4ef22ac93ac86f097549ce3ee8814a4e312840b78092a4df001c92450d3881a434a936c5dd0ca549ae3f38864a4d300ac24e844721f2416682c841aa4a700ec9295267a3ae1582932c49b23b1498e2c586b6a4c3175411885f724bf22ac415525d8baa20a292dc04d093a023a92cc5050875495e015841900d213948665255a0c61ffa929d0ef03ae41da928c5d510b5488e27a9222a49f42ac1d790aca49b158427d843aa1a712ac869524b84a6024a924c5d5046208a28fac14723ea050a923c45911b54916920841891b712b402b843d11b610ea7d7c4a31f5d490e27591b3248321fc90a523f8e5215dc2a9523d860a1be291dc2591f391fb617b826a8183213442887ed0fb6001600280c0a29b00b40238447229900160028068a4731c741d6875ea29b47bc8a691b2a46f0eac0a351b3805a46ca91ac8c30e6548ce1208086a46313b485d522f8b8a10e2916c16f0ad6480a915c5410a7e16962d285ab0d6d48a685b9214a44f48548fc92258fce220a911c4510845488617d811d22213ea62e78fa8a43f04a408a82faa43b127c4145147813a451c04f521b862e0b5a90cc11f226b014489a5147875e451a90bc03300a23e8290ac56b0a99484e23f81470e3e4362908c1c700493cb60908f2ca41f141417d520d84ce0282905c4af013947ce24391f2a25f05fc8975209807e481e24384f50845481600d81e0900b209c402820e821f048408782faa3d310348f45203a3f2063c900c8010fc53f9e0188fe6a3ff00cc03b51fd821a0bea8fdc06105f547e6250816f011d47de1d590d8a3eb0eac42251f38b5e46828f8c04500d147be0818068a0af10c482b808ea3db15a42a551eb8916091c01c808aa3d317748a551e78916090404451e5837e00928f1c0d70dc203628f0c4af226641f4855510d895e44328efc5e123bb177c35b51db886209342da8650a3b3175c42d51d790b6221a8eac40b090e11fa8e9cff70ca1474628184e2a39f080c03551c9890e47228e6c5030156138a8e5c01f03bd47262d7911ea27f44fc16b40e18862415c7ce40db81c2004c06d51c7824e06ca8e2c53f0d6d470e01e81df003e03628e0c3a9108946862ee823b234146fe3ee91a6a37b12bc855518d806a46328ddc45f00ed46e639d86b6a36f121c22985af22ad46d601a8125231946ce2758418a19308ec86451b184823f128d7c0410b5e10a28d6c7c30f821c443b251ab875a1c743b251a98b16171242fc59d112e217a8d3c24f1f39228623584770c350b7e45082dea34b027402c82faa34713d421451a18cee186a8b4c4a322d1467e2ca861aa33b00cc02882192337049403a51998bc2177c89dc4ed09e61ada864c0330cee0864154913b055e09748648f9582463e528cbc50501f9465622c8078a327121c2d5861f0db210a28c8c6d90e8d463e01c823901054636229805700ed462e17d80f301ee00928c4c7dd011d461e36e84f8a30b1ca433485fca307006403b518188be108a8bfc057004945f639486690bf145ee288843aa2f3093c8bb87df0121) (q (ReplayFast.packedGroup 6 0x4f762c58f808f9711647f342b7807a4f7215ac49708060adc15a8045089600ac25d87cb10e1527e33f861ca93b12247e0549b8aea153283bc03b20ed52662299156a5a311749685497808e4d82a4ad32f24f1524e2488449275d490e0a69242a923056419581770281456ea48807722b601e2a48c05500a63e5410a807ca91f0924043548d89061a0c2664ed780623b5a7d0c0331f41522e90f807aa07f014481f5489a7c60beaa43c05722a15216252843aa907219c3ee88691022093c93793d4a903050c23a809c9f67120c7d9513d808a44f2a3fc0c500494a0e2499282a7cf124c93c50c1808a47e27dcc40f21810a6624280870952115402e93e71f722384266843d03ee0ebc14c864104d5495e0b5809ca103056c05492568fdf091c30f40058aea112c01584eb0206053484087db0fde0012a3ec45b116951ee24a865d097551e633e8f98a8ef101424c8828a8eb194432783b30bca1d82a39c5950841468e01f91a2a8e3464430b4b158a9a124c4098b14a49b128492651af890e46baa37c03508a6108a946c497251a49e2a36c84710a2212c3ee87db10d60244035827f097551ae8d98106a7e305bc250856b27e151a60a480a902d1519e24b9278a8cb128404754638afa1342a30c67d08ba12047cc531f80a24432901c16f240545560289155263e4fb28e0c19b270d19561b891c08c9f195423b864ea00f5124803934a83cb159c99d887903c9458605481408c9710340309160883f107c27c46478c8e192c23f42c78d960b1aa2fc6e101a2486aa2ec1ed0c562252a2dc3530be61ccaa2cc6bd28af0c3c37c545586b20b12a29c31126e1514618786fca24f449c472544f8afa133aa26c82f103948f61e586c12479512e35d86f890871b1c16343cd86161aec19e870b079a210c39954498d820b12a23c82f0651511610c81dea88723b496d54418e160ca2a1fc3b10ec550f61c08748a8770ea4329523da03648f29fdc4a327f54b2635d92c8a87342643de543787624b02404c3071012082aa1ac31905ad476e24e91daa8671b8406a9010a8631a0439f861ca85f002404850dd922a0092858c31d0342437284ec17502ae42c40428019213950b622a84d0a63f0ebc98f50538062414a9f8d3f10ac150ae3f3888ca8530c8417d542786f20feaa12c09324e60a42a11c4bd21420a42a10c3bf0e5a1e42a0fc0330596086c0ed541d80ba0092a0dc5050b820beaa0cc15b1f9d505e9ea935b8fba4d6aa0ad3d524e60a3aa09c4851fa150462ba84bca81f00e41218086a81b11ec32b4f9f829a3e7a942c04708924a12a05c4ad00ba238421d940982d613ec2b054078afa132a942d28511954fee9fd8090a80b004c0a350dfa1be153aa01c47b0049500613192dc82db4a3c25b4049809205b404753ff823e01f28c4d18900d14ff627c853ca1d7004487553fb8fca22dc31c53f980360ffc21e53f7894a115c9fac05708794fce2c585c2a7e322343f3808ea76312949d853ef892e011425d9285a50a01aa9f6c05109a54fae0178f90a7d313ec31a85b508714f9e02e84d2a7cb059411e8082a7c702b40b98142a7c3059404153df829e42e29eec2d103b54f6e0b183eb071d4f6610981b903b54f5e053810d01b94f561278090a7a7086415753d18b5a169c35b48b3813a027c0b5824d11654f3e0cc88e0a79b159c9e5c49309794f2624984baa78f0fac1f3868aa54f11bc9534427806a109a9e2c4952366419c95b482d85660e6c41645b98b0a16e25dec16f17794f0e257805d0b7a10f29e0c4950cba12f2867c541065e433a88fc481223d476e02687dd10a6476c04853bf8916092404453bd877a0a529ddc4851f814e8e230802f094a4b5c9d15181805e12248c053b9829e15ac0f253b7846219ac2ea84bd114a17da9dac02b089610629d9d0ad249e4c7a8b2c5850ba6459444a524d910a1f742b591f902de010c92653b188aa132a9d7c04708614eb620c887f90fe152a9d5c57b09a14ea634f84f8a74f3e9496c53a58902113c21153a3890a115c26553a18e7e18629cfc3e1042e0aba966c30325994e7624290a4a3f7017c8fd539b8912108a9ccc2f7043d4e5e190812aa72b236437d53939ec64e462228f58a71f00ec214538d808a125c950d2a100d14e2e4698532a713011c2238068a297082c5e1d0130df52d2e7fa8bc2962b21b425c4b1396962c4c05c8b1497f719b425f4b15816e2fea589cb1516252c5e206914a962b2c5405e8b1696c70174256843a96bf2d745af841516c54e1e18e83f8a70b224c46750cfa19e051a9c1c44b097148160089204a70312549bfc66509754df680382c8a3ef051c8fb8142a6f700f406e9379803e07829bbc33915594c4e24e9312a6eb285c51b80bb147d2d2e5898b4b01762d7a9b9c4a901394dc635f86f8a6df1b643a1536d87661d8a9b4d15f26d14dae5598acb066e2afa9b4c04108512ef6022918900d52ede5db8bc917760cdc5e24bb7976e2ef41a18bb8976f0cf41a78bb6a6cf1114697536580563e4c9b0536381de03ac0125361889600ac034535f892e02429aecc73089634829adc86709754d6633992c2a6af01140268d5ca6ab03d4012535381e600929a8c49701254d3e026849d01294d3623e846f0ce6185a9a5c6c1247923a63e788e8a693124425d53478de21bbc3264d9b809a) (ReplayFast.packedGroup 6 0x558423584af010e1a242e4822d144e2c041478295031a1ba40f683c307720f1c579851f0a56144c5708b0715ce514c07388cd104e0ac40e48ab2aac319ac25d886f1032080c856824d04620a3aaafd133243d045686a8051005e01d4296866b022a12bc3449560822b4354028802f00ea0454209866b249e42b4028955b05da0994344955eaabb553c146955ca1e300bc02890f102b6422c7e755638cca2472aaed55d1df200bc855846b010e08b4028809b049a46f4247956304063c74a8e84bb2143428414755638d1200bc78e951d2ac5557677c955d1e3a1a24017951d2ac60144017951d123a422410d8213225d55960b38082aac72b5402880750a5a55862b78af2aabf01942f780752ab629ec296853103ce2bcc5838579061e083480986fcaabb12bc9279133005e0144209955b0436350c89753b3805e01449d9890d2111556e03a921f2ab30ae415e86a30d6a16cc0f0554faa9e38da2f7c21b04260bea114c007000217bc114555782ba051aaaac1df03c20b441255275877a49d2aa9c0ed05f555461679342a1fb08d487e54f5a3c653d2aa7ce0b18da389c248866b29ee5536434951f88064942636c4ad081a547c63684592765552e32e8f1eaa3b19947b64c6d98da382a906c56f096d43c6019805121e244ba636cc6d1bfe12b4028828d08b210f42da849327ce21bc45b920d1c7a199499ac5d726694836256805108b210f42e0843b0a0a1034a8f8033241a01ec10d8f8d225e31c29b3c01f03b531c6133904698db100c2ea95232a390a3614693672a1631b463884471a5531b6225844518d9542e256950aa6cf0a3469c86f30de2110c028843f26cd552611a91149f4f08c47d35547888a389aa8ecdfd1c1619ac9e5428d851a34dc209844526ba34b4028840d2a3955160c9887b0aa5550e2e7865f255d55060ad953f8072090c041553da43a21e2a9dc0a9007211b42378025254606e48975539878e15c40c85537a8ee54d643c93b8aa6751dc8b7c56b029a13ac8b75531815a0522906c129243e44bc9065091a7721cc48484817a0c6205aa82c14d2a0954be3a88c22aa5b02a40ad80d8aa5302a40ae934288d3053423488132a0b13ac90a52678ad6499a993c8e1264e4b7299ac2510c6d0a36221933508d612b425795051c5e549c86a8203051920560968024851b549c0178087045a104c201904d1de23d8c7b285d504a2197ca948815051a0ef4a95d40f1e6d54a690e8f64aa0b100c22295051eb23d6c2b79423a7824cec4335335a66a110ca118e2f2766549e7a984471b81508e221844b088a36e471393b380a200bc9d95335a8464cd44708e2f0072020c0af9526a66b110c46d84030896371c6c88d9f0baa124c2b7866b2669548e9968868a84708b422188e125ba093446d95232a4e112c6e38d911b4e367c249856f077a19aca11552782d63cdc7788f631e2e54960a7856b277221ec85c5523aa46112c1218d60aa47090c71748db8066236aa90c57707820642a8fc0512a3b00cc844551b84be02841d282aaa423076490851cb8026472aa8cc2b9057a078aa8bc043239e43aaa8ac2d102c65442a89c40d08c62432a88c3e7071d543e237847d0c39543602d9146aa171bc4379805d088154260ba8144a61313ac98491b2aa0f097c0bd809a80e301c403e5111822e444210ecd950cc2365a10ac6f1088101c696e825f11c212b498f8051043a0854038843d0876427c07c8f8c842b087496e825f04b62384256840d263e014484488db29b6110437883ff042954162228ee8a98311aca60550387fe077c10b8f8ca97352e49f355018bae4872a7fc21729c553f615f82bb028d53ee24a8ec2a9f303cc0769342a9ef111425d5349888a4d22a7acfb9004953ce10d8074a9e315f498c54ef8152057401e82d101bd47162a091c4a9db014476b53cb8ade4f2a833d067097d53ae237847d0c3d53a643493cca9cf140c35b54e582ea2382a71c2cb03b9538623584770c3d537ea6d8440a34b41f48d254dd8ea23162a6dc6f301f20beaa6cc389025e0e3a9a9c6612799451624f9144842b014410a807126a5535e1f682aea9ab0f8415754d3821a4442a68c4a92995533e3a88b0aa99b51dc43354a5a94a106aa65c4612919532616881dc8c6321a4981446588ca18c2115c231045545de1189176a8b71b0ca2d43cd8f020f325dec4a117794c0e2489302a6cb112c9b252f780ae4bda80bc311202d4b2e35d92caa5af116496b5253a4a64e3aa63c49310554ade24a92b691ef197c47b5007860a401aa2ac6c328a9512e3be944aa60300c498052df86264b7a8aec02d22b9523e245948ea3830e948e053d780624f5aa24c30528914f6601993d8a653127499454c5890a0222971c30525c54b861ce92e0a5cf12bc9735223807e488a453c8a7083550ce1ba9432a73700ec9cd538f89124e3a967c6db259d530e3688704a98311dc30e54bf961e2b443c08b10a97b52e425d513fa27e0772a5dc05708ae3e82a5cd067083552de252948ca96b03b40c054b3878e0a42a58c3a304e152be12c8090a0ab18b42b146318ace189c31893cd20aa158a98bc569262d52b62be942ca9571d8432954a982424bfaa53c15502ee45841d081ac8233046406b54a5909621ac94154a390d24a0a817d02f0c9951160199444a943103405493f90049)))) (q (q (ReplayFast.packedGroup 6 0x577e0ac81a8abbb0e6440455db88c2485aaecc5c70d5a1d82adbc1552b6d575e22a843ca9ff08dca7f514b861e452a849c3e7212557562b684b6aba7128441455d19ff20782ae7c237054d573600d801500ed486e36f921aa2b700cc8ad55cb80ae10faae4c4152b85571e357874298e731d463982faab8b03fcad955c38b9e196c2fa5189808a4622327c6ef0c9d570633e84a7289d56fe32d85cf0e5217e2adec01f002a037aaddc47508de1332adcc72b161156de054914eab6b0b3c8fd55b389ca3eeaaccc3e72b3145c610c9170ab631bb437787c0a83712ac3e187bf0e061d648fd843b283610f2ad7c1b301da06baacfc6852b3d545611b9514ab5b0d3c54255ab88064972ad4c03d02363eeaad3c03d1f7556962e7865d0bf1568e2e7865d0bed56868e28148ab3f160426852fba5f612eaacec11b1eed566e1728272ab3308dc157559788e611b4267559580ba10ea882c729220918d637386e90c69564e2758d82ab2300c48aa552985a254a2ac7c05102464782ac6c57f0f7d562e275930cab130e841b38844816b02d40344f2d807a3cb2ac3c41103760092a59c6692965561647587548c6f125431b5481888a112c6dc42cd82420b329f0c31305f54c9e43493c8a13b00e49f043c380ba12b421e92dd03fa4c9a166c2cd01b5026604c83c32902026484e83c3878638baac1c4f705aa037231bc5cf0c6d560684785fc87870264ab783c2aaff05ac2b0557d8a4e06caab7d09d29030044009817502ae5202aa7c493294523d62bf88f4a9474944a51554daa02219a9f0c24327c1236e11a87310bf90f0e1e1844b088a236aa35c85b1161236e2218e271ac2326446d5245a4a2221a1e1c3c31c1512fe2b984be8787124c1e18e369fcb22f47f2946aa1a31d8432b4cff845a17e2137c79904dd048e019812329e5336e1d183f6851b1bb429d4229874609aa04cc28d0132336c67f8f1704523bc241bc3bf1ded08a6aa78dc11ec600acaa08f3704521f5441b8849083213941de8235029e1cc4aa6835e845337047b1954f2a823cdc1de82350056100c2ea93b9029e1cc492295252122220443c887d09ca05ac45587c9107620a442585fb06be43442ca82c1208e55bc1268228aaf70ef4802c56b2772053c8025579803e4d0aabbc5cf093620a2abac5cf0936216a060c02b020646cc275814d018155ce3db83faaa8708d43989542aae30e9c3b1556f80d201ac07f820326f533fe7178cdb81320a3466d8cfeaabb159c0b64cdb99b63b3caae8493080655ae44892789fc722f40f581051fc55586126864ea63b46cc275814d263a2132aaeccdb1e39556e2e0844099b7336caad866b2791556e9478cdaaaab46cc7474cdb99b63be2aa6c2c121dd4ef63358235277954ee1019284a54706ec2c94cdb99b619ac9479078a4df175411885f8a1e3100ca8050cd877a49ba66fc20303c1336e95193e7000a21a442493b509ca21c4401803919b615bc79c83bd1d82053c0ad80a9219a064a66dc86910924ed4015841b0d921654272840321e2336c66f84e7265a17642ed885ea88f081408a52a39b22371c33590791b8e4a3e249954ca15f1cc485750f18072090c878526f84a208bc14850f182ce0b4406f87c5803e078a05ac0b50f89432e0ad90ca99ff382c6fe80991c6e19ac1468cff049a35848789078a2eb53bc70a50ffa88e237a878c86910d620443eb90f1007a49bc8f78deaa1e300ac434884908361654335886f103221ac3eb8811046249241478007036a080c8f795551bd53446168937a99ff026471b92dd19fe389c2ea8403258e12449474cff8cd6100c6ae849129ee22462ea928e902b1b2408acf7d112a226c4484099813234e404c828d022a205401790f11a1e1bbc37686a50d360bd41748cff07ea43fc32c86671a221d2c3dd50ff846617548488ce2a1e3090c636c15f010520566a2950b0786124469743c38cd6553425d4115993a026608a828d18da3bc487883c32a9e205423a80992545205692790ff2a750f0e017805122ea42b404d8473078606e440a43c3a15a014401784732112026c1e1802f00a2026c209817f2ab5554632f8f64a1e33bc4aa7913321e246f2aa7d2431d7553762f7955a823b0474aa84c6d9c5e04561468c6d2a9e557408a94dd1d9d54ee028924f04d6056c176953b21491fb617987ec901f203c924555f874a0de41fa54ddaac204a408a866b2abe1a24ab794dd2ad6436aa6ec02f0252557c08f90d50a5a14c43358e8f1df600b42e78231114e1654ab883b107461f04a6e55719df609ac0fb81e103be090c1fa82d70d3a1b6c3b287c329bb3bf42b694dcaadf3becab6c2511551559e35985b2aabf33bcaaf556180a200bc03a811504265584ab3826b2ad7100c927846b214a503c0a58efb2ad3079476c55678426086c0178051215a026c2399089225d5586028802f00ea084c10d91bd19de44baaafd1bd226644ba9d9c34f200d483605680248773404c37c429585720af40f04115822a124c1dc920d2a960a54257924ea41b047c249920d10d221248d98e9a877301440178075022a0ee4aa591bd226634241e1c21b225d0ee608a802f241a21a485b93b924863c0c74d82432ac90a56aa58d092abd0456335811509260a5403993b315aa12bc34442958cd604541018051005e01dc25d886f1032) (ReplayFast.packedGroup 6 0x42dc66488f900763282664c2ed05d60b841778403248649441f748f9999a349c08188f924a1328617682eb05c20bbc2058fd92112057c02191ef07de4ee46644c5f80e2318c62f9243293a31a2094cd0922fe4a0c434849300e232840948c7718be00dc9194129a16e01c49dc9251080604a462f4ca19a1245fc941886710a621a485b84932bee43bc65093b90252323c94ac40524a104a601b92950252344a650cca102b64a549828d26994312cc6478ca12a9a524c65385b52c47098c25785dd0cee1942877cd0922fe4a0c434884905724ed427290ef193157de15e82bf081a01740128037193145fe03882bd057e57dc8bf84490896588c15c8d1d09ea43bc6475623881a0174012803f26b957de64c95f722ff01c48bf55f7888615bc2498449089657dca4e8d1cabef0af415f840d00ba502c4708025111a05ac01d88031f3e33328bfc2ed05d60b841778c7299c30af415f840d22fd2da60288ce0969b2da41a18b4cabbf11bc0a455d595762ac419b8ac6ab2b28e451b8337147554f6124907ea2eb5654717953d0c4652840388d612baa21a442490b71c3a4ed427293b922e9576e0b588e0a677002499d55d58cba4f2aaabc0a9065e555a89ac14f22695286256845100ba00fca50553daa7a56566bc8e26aaff02c48af553d9c5e54f402e84ad0cba12542289595087a13ec2da856f279621bc43388b7110a18dc126957f208d163e2c785c4aa7b531470e953d000a37aaa9ecf430b9e54f475d55c385960f84193553d880654f4a8255a38b2a4a2c45a4d799af255346fe558782b6020aaa6cd792a9a53122e4c5c927e60ffc0ef554d9af238bc224849b080a553493c5565890e468a7bbcf77056d555601b81289af335e4aa3c15b231d531e45594c6a64f4cb499354dd888a490aa6ac23d1f894a2632e8405119649944344da582be4efa6bcd4dd29aa01c4a4e8d791b4a11142248d8a9b4b3b7c20295032aa935e6a6a949d0472463c7e594dd085601c46d28d790892118c7608a8b0466057c7524d79893610146bc8d81088a173c32e857502d93696a6a949d231e3f2ca6e8071251236942228dae9b4b4a24a658dc7093615d425b8869109246cc32e85d702be36941199090a9bb5354038949d2a8e3aeca6e8ef0aa8f10aca938f42a9bb490c7a154d59c5e01c46fe8d611bd64a26224804709364a22a65c65d1b8d4ade95b88a52b7d4a2694491eea98b01c46b0531f88923d0a987c0a92aad41e6202814f20f148662429418a42f1ca4ae1519d847a057ca6250798e6241e28a0c30f041544d63988552a0f3540443c90c680e3485c22f9079226a049490b845f2282485c03884591e7d450690b845f080a45040388edea283467490b84432a9a4f9a1ddc3bb2281467690b845f00e20144afb8f42a28f00d422f903ea15b110ca05507980e24c7c7a64ce1881600d48444cdd806a117c90f8076995308fca6a4071a43201c25e6c8a52b4504a611e956480e301c4b118129263e38e2094d19d2bb62f34038cfc108d642b412d9135215603b49278051005e422c11c8219231e01c4209812d02be561c09494dd0d360b5c2d981dc979b38bc5e6865d080658d46ef954d20f12f360388ded00e2490c6ff43ef99c2337417d42a5888a3d6a038d19d2c460a94a65821900e208b48a483ef054a42b412f825b26364c7c654914687df0144152809d263642b412f817d00e208b48a4825b049a0fbc5e68c95228d2f3624995df2baa21bc45b9147261e32aa1f7d31b0d020abc1f78bcca29300ccafc42a5a43208641525147a43e44d2152d149054a097c12d931b095a01c41169135006657e48a35503aa02211a152c2a522934c6c25484ad29a24c7cb1842a5a63612b498f8051013601c411682a5074a44d401995f901da540c8a49147a43e32446438c830bae54ca5e6c0511932451a038d219179a110c03884a9291901c65e6844300a24c7caa390ad04b6097cb1980712c5610f2b19d31b29a1551e5e6931b095a5346aa38e2e979b534498d9217226a08ec29685272c66159c5e684eb1bd558d69218dfcac6737ec9218de8ac6338049218deea28f32748a3562f8a4601f2aefc6611c7501c622c8070abab41e4aea8e02ab231184ac854d382ea577a8b3c1250afe459a819c6a120654886a699220abf708fcafd5503a7e6540ab16c1490286056486c562b8de258aaafdc6812bf558ae84f921eac5305240a1836506de0abab13c367028d20fe352883eac27584c79b5625869e2cfab11c443242d58865248a3b0ef2293a108c21704220beaa5bc457296d521602b845729094b9624892e4ac3f4bb40fd82faac330a9c1729618ac3b12ac926561b8e0a14f2af5c4a52bd558661718272ac2f1b3c3a35615815205540a356138ada3cf28eec23f0c321d048ee561182c60f9c0d9560f8ff2041ab06c72d2169582eaf88650a31312848c456098152055406b5607908a1862b02c11f2a51580e08f80d6a0cf419c20d55f3843257cab00c2190f97015c3e555618b6a5582affc3a70ca557c612e95f0abfb05747ed55fb87d20abaafcc2b9057a076aafbc4611f4157d634293aaabe711849ff55f184c20beaaf7c04d23f157b60a380b10d6d57ae22a84c8a7c30ae49f055e981523cb2af3c31f07f157963b49006abc703b409555e18e9e441c3ba877b15e9)) (q (ReplayFast.packedGroup 6 0x59ceb1b826aace359ac60f966facd659bab36d671183e59acb3656718ee21de43b58c24acdf1e1462e566b8f161dd4b35566d8ee21da4610566b8f02316ab34c3af29b5599e3b487731831599614d831b19b5216642c88d6aaaf116caab5663829a48b2b30c167277d59460269226a80f116ca03555789ea448a322c7df2ca1163e32281fd0b1d217e2a095568b0f161c42f565f82de159c2a688791106204c3ee880310da024c0c88281279959762848536acb716549c7558b82a2562a05ac0290169480e0819202acb31994b2bc7dd10ce5042b2ac8190521594e0b38fceaa93173c32f9548aca3093c049564fa90612eab26c5750cd6504443490b7215d52ce118824f22fa205ca59564b88aa1332b24c675099d591e3328495097916460fc85910b8d4e56072882d27294ece3c093b2ac8b0c0c05d82c8a5571ba42c292aaac875304329564197222e343b98b7cac7f58fcb208c170ef2312ab20c7770f1e309ab1fc78b0f121dc460d563d807a0b440f140ef81da03bc04e563b8ed22b3ab1cd5e115f1164e2ef85928a1f14942875637813e0ebc04e56359bfa05346f5562b8066077c18a85ef22724832a7bc16121494aee01c92baa8cb12a4267541d808a5192a0bc46f289d4ef653d8a6d050229a295ed2bd29254d061d383a10e41479e02e84ad08793f462448fd09a3b350c68e81291932055c8f34d1d9a863474855c2ed05c2087c8558c98a663087c15e82b9007a078293ac48b1fa142ae15e82b90072091c0ed4feba52248ea798c165277d34ce02294169a4f0af415f840d283934766a18c990252346e017848b1e61345603880989a272aec558834315ed33362448ce8995b0bb41708cad199a08ec10f4cf585760ae411f8fea99d3055c8524ccd857a0ae42d781e0996b0bb417082bd2c6932ce15d82bf02ea05640a04ad395a618a456d4cb1808a4f52094c129193123e62ba9308825323e49ae8ccd025209d42598d15196233946748caf0922469c3ee8fcb10ce33d433594f699633f2c259812904ea333447c8d1526ba00bc1f78cb5092232c46938d13196619ac11a83bd049e05bca124cb59a6632d465dc66b092e520ca084cb1857a0ae42488d1b197632c433594f710d221bc83188191f4e4ef42ca8cde9a3712448d387dd10ce53dc3358d4287df00bc35a86a3057a0ae412183ee9a2b00bc17082bb057201448459089214a021c2398909120e42acaaf890b066e3f2c04c940f1a2531a6017808698cf00bca474c65877a2a7a630c3bd121523e6094827505d60b84b1b83f5199a1ac43518fcb11f23394b158d1291f33f2c094827509660bb4175809904d200e447c9089025209d47e584b30132010c17582e12c6e0fd4634844b18ca319c63083bd2c6131a609482750966026417582e107ea4cc415d82b915362a7454f83371a364d0465848f9825209d417582e12c6e0fd466682ed081a11cc00e88f92c7208b4123927504d231a420682bb05722424483890b120a0cdc13e828118ce3454015928498d332cc68e8d2718d2125ca4192c6a4eb04a413a84b30132027c6728d271a2609343359274ac7300e415e812904ea0bb41709635857258d2b1bc039025209d417682e1057a0ae41219635843e076ab19cb0720122aca666cfd902be33328f7c44923dd33366668d16ac570ef4b155631849e2a7a666c12919de0ef4666827505d60b841fa86b10d4658ae3a595f785760ae4aa6caad156e0d0c5675331849e32e2666c03b048e32b2647c6b50d460af415c8239007252741f7c5b303c504a6684812919de323c1f78cb89943102c01d908898ef13d49cd4c6b87d21d2a631c8132a090fbe64c83ef18bf08e462f43ef99320fbc15e82bf1942010c026804518d6103401c802487df32643fe886710f24cc48a49467088615d40a5815b02be0fbc9cd84e50a990fbe2ba849707de31dc666938318c531de2ba8c7702de3e7c6344c778aea0014275913518cd0fbe17682eb05c20bbc1f78d27000a31da998c86719321ac4351802f19c245240a5815b02be1d2ca4e954d266234cc9818d26aa9b333c9818ccca66315d443c87fd092e0ae4998816f1a26063c398913501762ad2998c575266213ac89a8d14a6bb00bc6705305a4a21f7a647cc8f19314a3624380350845452617582ef05760afc83fc18102813fae39f8388999308ec62f4cad857a0ae42d781e2991f04a46778d0904824c6c6478feb229232b4120931b000a4522656c2bb057e332483f8037195a4a340b581409993056c6648caca293318424b949522fe318a7f5cc8f08263faa647d31b0482323c221914918c231a4205803b20ee4e6c844814b09ca010c9135149991e110c1208cb90aea125c8a4816f21f21f8c4008f9f199a45fe01b815b20fd452602290772736052c877c4e5244d3fae98d935c991f4c6c6478cb318d233260b7928c991f323c24b8cb8991f00ec205908900864c6c6478c8118c132863ee91f8991f0bb4177931b0076102c84480630086122c647927910d61f5c8f792231959323e01d840b2112010c640d1f90fba219ca334c5f84324522094c12919dd23e647c8c690892347247cc44b1fd521d647888750a0104a62b784931a1201c417082ef22fe4a0c434886b10e21f5c40181290256317c47c8c8123de3e7c023816b11c2323a47ccc5f1f96) (q (ReplayFast.packedGroup 6 0x2f0ab79cd791b192d3e9f09161028e066c5a796eeade30ee483ad1cb02810d1e5198a39068e293259acb3516a20d1c5bb434986922b0c1a28a9686930d741a48a8687bb0f7434d86db0dbe0b5415c83170e9a5bc48c7945f20ea5bcc1ed82112dea472c11d8e371c3a3854b6b8deaadeb0c5c3a683dd0dbe0b54b79819b2de20502b79d6f1025601c410c96752dde0502b78c1a1025608647d090eb047205a21eec31705ae046c1ee564195f22b942ad8a5aab9735842258e2ea63f572c21d84ab07fd2dc637686ef0f710f761ee8b709e571cb47958f389a3359045c087830ed62e0a5c0cb930f122e025b8c74d062e0b5c83691c122c10f7683683b707ba346467980ff200a35148f58c9c963b520458e931f1e7d0f7618b82b91f9a0f7416b80c520da1d340a3907f169f11d4a864b3396e22d3c1a38b32addf0e9483f56ed88165bae30185b2ada71bbc1d393e087730c5c16b869b057247040cd8fcd03725b4a104c30f07720822b74c3a30de207f49f056e7874a4582b71c1a12dc3032c09556d18d36046c16b547fa0e604aa89fc0cb02d12e1e1198e1096a71db479e4b3782a237bc6f492b71bd907fe5c38b53068e2cda0fcc1f903fd32262a4854713a507fe0ff947e963b52046d7474d87420c5c6448b1d21b220fc3a6801d2da1404e2a4854715b92de68a086bb20251d36b7083170742436441f8b7907ea322458e81390d3a0b5c067864b05721a94108871f0d5a3dfc9c3874d28fe0804b7182a10cf64fcc89f56e388e6194c2e15013a0261bdab70c3170742436441f869d05ae0ae45bc83f50d4a084438f86ad108a1d3414b81fb053a44fca3f840b08da484e30e85b299135b848364b7b990e053c6444b798336068458ed6e307423f6c23a847924252c6e1d090d896332c6458d8b790ab62e0a58dc5590aae2dea58ccb1b1632155458e537380b64dcab72c05b04b6026ab71c31707420b5cb70c69d21b15b7eb6e8a430a8628fab6eca4d15c6151457b56dbadb63c3432e8f06adb719ac32f8f46adb318ac08a56d78e6205442758b76adab146c21e8508ada70c5c16b812b0dbe5112b68c3a10e9a066c0c0813907ea016c0388025007a04aa3a6c1b90e9951fe067947e83df07cc0f752358e160e7496d88ef046248d2b67c12508be01f28a8c057024a45422f5c56709d646cc423884d109651dc409886b0a9617ac9e45333824a015c22c9332ad9b190c1355229a45241560b784970aea1f7c434888701264154a0856cbaa0a05344418803031d5b260a69226a16b1ca485a56c7887210ec2c581ff0d6e46a42a085e5162d484e2379212ad8b01149f856238fce43028c4c16f23113e5e2ee913304c6588c7fb80a10ca63e5c30b40e1809a127407056c389523ecaa41c49729064ce2b60c81124a20944006c00d24915afe0b7924aa85312bc028913300ee01e4b1b80ef28515af624b884710961f74429886b2d77496c9898557097107be0f78024ad731bf452556b78d7a1be2b5ac7190eb95ace33f95eaa57f19d495f56b1865e1c82a4fc483293d5abe0f882709f6b12bc7da527b8aea49ec93c56ad86fa1d22b55c57b27615aa6a3b8846a1c712a487184d2ad4f23ac9a55213a1b202a42a09212ad4b12840229178acfb496c94892e4acd3194c32681fd0b8d4ab642492ac8b4b121ca37403f807e169421252a1809a320287fc3a507ed2f365e693c09faf011c9504bf78906557a5e4c07d00f2015490f4bbb84ce3e2a5dccbbb17720d741ab8bfc97732eec5e4835b17712eee1a88355069a2eea5eec6dd09f21acc7eb4bd78e1643fc3994bd583d209dc1054b9d83e259a21e9c2b9062a0bea1e7c3a5033e060216cc3d305b20f3a5cdc359068e2fda264c4a909912e665cc8bd51736156c5ee4b9997ae2e642aa8b9c97af155c2ac8bd697f30ce41a9834b17f159aeb1f8c1fac8a307cb358c22a31b015c2298035231a01e428893dd2b9559b68fc92912795599e01a845300ae01ea8e3c57f238d5926240967cac8b1d3cb3655838eea599a656c0411959557e2539648a48f349c92355518cd65542aa5c03d2b055476335951caa4f19acaa55481a902549aa3cc1972abd4e7e11b939e879b0e4c1e6525382b6494a932c40524c923de25188f68377169c0dd5311890a51e291bc0a9246d323e7e58c8e8d9b1b34b224cf587d233d25b4cb692621512e187944a99d704a46754d3b9a3a34ea459c49f116545962cc9164a4ff121c93f5179846245e2b51c71908fd4cf62bd933cad43040cb31569f8912488ab2cc4912cb23de2b4ec03f023613d47dd569b88b2414a949c497008a4a4c9c140e18ca6193412685b501c15a6625087dd105200248fc569780fa460c0e480d6ad2b12bcb49d13325ce46928e3c3f1238d18de32e8636aaef1014abb558d87e656328bdd499084e11ac8bd4cdda266493c66e56919f9634520ddc1bb0b7a164ab47c161231d5a3622891c8a3a7443402e91d2a543124422492a0ad17173c92f8fa8ad13091c30d506b894e41aab43d02f04d15a16326902f222d5a062309680ad0711dc30b56818cfe15ec95f567f888e476aaabc03f2aad501e2409406a497128c925567d88ba132a8ddc035237559ee39487311e79460e0099182acf33d2c78486691e9d59de32183b10ebd59d6009801900f1005600d801500f1) (ReplayFast.packedGroup 6 0xc5c040957301861fac095947f2a1a5b8c2f985f10e525b2c1ec83d51e415b2e040837506e60c5c3f5812b2dbe51fcab996cb1c0a378459a84eb18655b8e1ba83732dbe0ddcb658e051be63784275814d16ed1fae3f580808187020406187eb834e5432061c1ff01020dcc1ba831701fe0b04095947f2dbe37fc70f8ded005a13ac0a680c30fd621f4a8256df805e020ab6ec7b70d195b5e168812a951b2a5c519854915195b461d283a301355b2e1b9964184324f1aaefc3eb1ff155ce040837506ee14b4532555b81323c2aa86c37529c30ddc532549588f20092a2fcae315fe105456c43cf874a0f3c03883fca6d3534470e51e584262dea89fc03300da47920ffc31701020ddc1b0837506e607fc9b4913f29d6538430c8147028a00641d2818100e20ff404f867304d55116a228a5b07362aeaa22caf715ea2aec57c86bb0ed22f5aa06c3a502894f1e01990eb00f144fea75913ea6d302041bb837329d60dd41b0913f01020c5c095837706e60d84a75930e83ff02041b9831703fe0f9c16881b9288a04aa95bc2f92a19482e2b596ca83ff02041bb837306ea0c5c0ff920a96e7016c5b9520b8c320bc459a8a64a27f066c0a24a6594ca5b7a0ffd13f01020dcc1ba831703fe0d8406891cb0256066c0a0513f81020dcc0ff803316f540165268a39149e0e745eb4b7385e20be45b94d199bee05346f24bb588da11ec30f4b73a5da027a0ffc1cf01020ddc1b9861905e20c5c1518b3503fe1b8406882130256149c8e48b7303f2136c27c4b73a9c2186430f84cb0bba4f1a0ffc08106e60dd418b83770c320bc41518b3503fe5b7a59ac1a70f6e0ff20ffc08106ee0dcc30c82a305e20c5c0ff83fd0f6e29920ffc08106ee069c53241f988da07ba040c31703f2020417883f503fe046c8124add923a241413f890083ff2b740ff854916692cde1cd8328966b0c5c0fc808105e20fd40d38af703fe151456ed45f15c60c5c0fc808105e20fd40d3945f15ba151c0ffc31703f2020417883f50342517c51f831703f2020417883f50342069c0ff8543148507fe0fc8081062e0bc41fa819b07ee06840d38a4d0f3207fa58cc47328192bb65b986bf16fd2a9e51f86bf1495026e028809a94e329345278769149529be35f86c51725234e13b914a8e9b0c3c9b841e58efe1db45ca4081a4160e94b69874d010211c423e81450292068459b8013227e2c64b3a852d154d0206576920b074a4adc0fc874d28be0794237814502920684967906d01962cdc36f816908d6006405181a101fe1214245808120e60edc53841e5a4160e94b69945f03ca06848368b370d421b540198a6f227e2c644698aa78a362962469c03311a52a8e2b585671d9929c65538a7115462cd48898f631df21284b2f4b358e6208d41278bb495473a048028e5694e33cdcaad8e6694df07e495b81e5166e032c0d0906d0dbe517c839803307f64b3c1db80ff0f6e14b430b913f15462c64aef8a7714e210545374b198392021a551c0ff04064354aef8aa3154f3c0c76790051e392a8e551827f15c2093c2758e4895472a9c55084151545234e299807900ae234a0f2c1f903ca2c64599c1a72ae52c6690583a515da5b4c0ffca43145e156452741e5a56e1d3490583a5028a11d40a0801901460c5c8b082d70dbe1b54a2f80b10a820bd415c93690026409457696d303f2194c30b81e5034e0f7c68c80851e7a092c0ff8b351c46105458c8b3283cb0edc07f83fb0f7214b428b857b0876577cb20883903ca3b0477c8f63272652520f2c4032dae3aec0f28ec2abbf3c9c76f90051e952bb690583a5256e5b4c0fc874d062e052c57681a707f61edc3d891610282051416b8517003211d4237847d0dbe14b42bd80a30ca6185c21d95df2c833c0c79b8f2f1db23cecb2c8e6695db052c90583a50e9a45845764bb38cbe09445d94aeda04a2bb2aefc151029e3a247218e9120263a32aadcf031e72404e2b3948295db517c532c14b20265b7252cd64115da29942aa8a5895db155c2ac8aeca4170c5c0fc920aa56f07e418b83a324170fd4b6893e0a38309a4905826a83f70e8c0fd93e0a0eb066cb774b818ee62e5a5a7c0610956556a1eec77f171d0ee63be8b8083f30f743a681f9169e01cc8c7906d01961b7c11c8fc10772472caef4b4f83f2463c59bc3172dc507e61ee874d28be2cdc06280cb22c2051c8e0819b2dde11d423c846f0a7e1504038851b0a5a07e45a782b908c632749b44b4f8d0a133a0fcc2b92a1601740fc8440966f2d3c0b48b3697872f0c7e7cdfd1c5e4a847134bc380e2376259bc317169e0f74095807328be0b5c36f86d5166e1d34b788275052e2f0a5a7c31705ae1a7459b83dd034e0f6c0cd81a107e61d8458cc51b16312cde3a683170572052c59b8fcf169e0b5c1dc96350d361b7c1ed821120e92d3e0a5874d018a45840a3819b08de2d3a7e7c14b231d2dee0dc81de966f1d341ee8443052e0a845bd81a707b6066c1f9822d029605148b0847508de11f488b84cf231e194c11d8b3702a23cdc79e8f39256e385a59bcde3166e37c25bdc14b07ba1d34a2f8317169e11bc0a380c50256463c0eb823b08c241cc2464b4f82962d3c8c79634969f052c3a68317057203147e796e716f62d3a0fcc1f91f99452e0f4914a978728c451f8a35149607a48a0830f0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac523474d8e9a2aec2a38ac28e9b1d3452d854714c51d3641885570e9a2bda418caeb0e9b1c2c59b883311a21d3457a8af714ea0c3c35d86fa8e9b155c5398ae915d60c3c104c77f0df9033e092808106ea0ddc062820900da033c0ec81d100f119c61188bb2819f020406783d906ea0d8400c805120fd18b600c81408413149c53240cf81020dd41b98b85019e0b44b1a40cf862e0204067837506c20824293862d2cea41d40a043dd881e102c27c43b987ba2dfc1dc8b7c87bb0f745c9878317190826040837306ea5b7c10443dd8f120f72104c3170102031406183750412083c71d8a4b14861e2452442098102033c03280c501860dcc1ba8377041118b603896d107f9082651a8a31149a2a9c5258a43146609dc0f4877f041116ee107905f0d0e1a342538656873b1c847dc40c5819e03140d3808106ea0d8418b8a8d025614b41ce43cf8ed22a021cec3cf2cea05020ffc8cd03fd083e1d1829d07f907fe18786fa818b069c29180c301020dcc1b0876707d21edc3d28671117603142a480cf03fe1bc41078b9f17a62f445e08bcf28960e7431494431199083e2a4837306c20ddc19a85f10c5a338c687814d2a1e4c3c66341ff819e19c4062854911761e9404083d90ece148c061837306c20cd49f081e70b76019410785f10c5a07fc5d28c0528960c3c80f41ff8e9a1aec61f81ff25c230d441896e911de41bc5f6474d8e161ccc5eb88e5073a234461f944b175d18b6142827b17562ebc5d28ba10d765ba491a86291751083e5cf8bd317a22f04a25830f0e121aec1ce88cd11aa233c476880b11861d54107865f0e6516ee04081a7062e5b5a0ffc39d0c524b8441a92da818b0204291806d06ee03140ff81d1175907fe040833506ee148c3b380c506c2301c3d28c4115e2233406194511879031645d87a501021d9c061837306c20ddc0628bc5181a303c06785bb174d033e0e8806c818b22ec3d2808107b21d9c0d380c306ee18b462e86bf018a4f843788c5505a2030c040837718ba0dcc5f0806d062e07440958bb100ca0a140f58208818b030c040837718ba0dcc5f0806d062e079c06281d102562ec403282852029031617c808106ee28541b98be1062e033c06281ff17e918b645d808107b21d9c19a839d0e1e237c466862d0eaa23bc41892e08c5b030c04083770c5a18a4537874d17e65ba46294a6f81020ddc18b8b0505725ba47c68ba291bf20bc5e448bb8ce21e943db8523018602041b08377066a237c45d88cd105e29bc2a48c5b1792302a537cc3b25c2300a46fcc570a9230da45dc0810a460ddc3db88bb0ece1bda45dc6bf0d7630e2338c081066a0dd43b387b706ee0d841b980c30a461e945908671171a2e445c78af1119a2cba338c081066a0ddc1b0837506e6030c29187670f6e1e945908671167a2cfc5a086bb0e160e7445d88cd11da1d54837862916565ba459c48bb8dee2cf2338c67101020cd41bb836106ea0dcc06185230ece1edc3d28b2111762e4c5bb8b9714de44a4387839d11da08843aa8b490c525ba45c548bb8e1617c43998a6f0d762dd2338c081066a0ddc1b0837506e6030c29187670f6e1e9459088e511ce234445d867111be2c9ca258221168e5ba45924b2781021d9c29180c306ea0ddc5c9874d16ed2c96142944b0be22e245ca86290cdd237e59e944b167d19c646f88ed05720c5c040833506ee0d841ba83730186148c3b383d90f6e1e945908b250ce22d0458f839d25b63e343148b38964b2c9c5cb8f8d073a1c3c3aa8629171519c646f88ed01020cd41bb836106ea0dcc06185230ece1edc3d28b2116a22ca4338839d25b65ba43148b2496a3237c47682b9062e020419a837706c20dd41b980c30a461d9c1ec87b70f4a2c847c68b5117122e541ce862925b52d4647288d1165f1aec37b4b21965e2d545ac8b5b16a22d5c2f8870914de449c399467184422c822ddc285061e1d3446688d51136202c45d900517ce5ba460481eb0c5216ec1078671089214b46005005850a07a48a04bf584422fd25e4c081066a4b82578c82f25c11fae1d3876083ff0e8c0fd92ec81870ae4040836106ea030c06280cf062e1bb43f540c380da14c40408317018607fc09543d5874e1e7c1fe43298bba590a0ffc1d903a21bb415c8bc907b23fe2061d5df010101b6061852901860344040837306ea0d8418b806d07ce0f5409580710432472c83f406d818603440ff808106e60dd41b08377066a0c5c5c2806d0256148c288819b07d640141948af714c6155c57543298a8e2bbc52d8a8f15ca2aec57a86bd0be60e6c37580e905661c2ca2283292da620cc0f3883d0f8e1674187858514ea07d45785005948a28cc5268a4b148617cc3bf8e3e80db02041ba837301862e1406886e106c20ddc19a831718665b4c09285230a4e4f1c03684db09f2455c2378145074a0ff43b39635148a28cc5268a4b0d7a17cc802406d80da06fc019913f21ba23f42a38920986700cc8f24b858072020a5b9c5d529652cd6a418e6c8187030c546c0cf01020dcc1ba8083018a0d8418b82b9193a1fae8b0930f20ea44bc23a847916e5030e040837506e60ddc5469573062e1fac095808106ea0dccb6f947f01860ddca8696cb04ea2cd4a2f8d1914992cd62f985f10e525b8c59a8c330a922e12b71c3d91c0637c40a68a44ad97) (ReplayFast.packedGroup 6 0x1ed49fe4c5788c2049403e857d09a231940378c5698cb00cc9904c5f806a448a62dc03322a1315e14681770bdd31562be82f105d60bd417988f518aa142435084d72c35315629a90610a750a36379828c98a711d423784ca81d315cc074918498971cfc168824527b52d5e0f88b56988306d466f4c3f988631143c08c14987b2bd43c08ac6987718fc3de48298fba173c41480091f5d30e637986f1087130de6258c4d0f02306a61ac2e705c60602607c3172dc1303619083230a75302e300860f08fd3026189831b03c1301e23d846d049230165f9861c98072fcc1228bb498030914b1e4bf58e6a1cec7dc4bf38e721d047dc4bed909a204c0a8930c97d71ca48f64be78cd6125cb274be58db60b5a44ac48b283121d6248844924f11a5e0f6863311291a4e07896d48d1f1a5c46686f90d1e1a4c43a87548d2f23b443987550d2e14025f1c39525912f86240842097af06ec8e686b690fb13ac201854d10f221f4414884b0b9a467c8ae4bd3a16e216c959854e962b196c394958121691b7e2b38b14802b0864b20801500fa076c36f906c855b08441564bd189ca51ca5e7c563049a1d3c3294bc9808a125c015844b28d92f163cf875e97670de41fc4b95a1c24ce25c1c4df08812dae22d91c896cf131c57a4b6197062d9c5b5877316c12e0e5c18b950ef62dfa5c1c7750f1a2e0a5d8ca49050e28ea5d7c4831f612eb60158f9326892eae1718270975301842e0843c974f19d432944b7a1c212da5d2d1850e5215a494d88a89747015c22c8fa0974317541199114973f004421d4b97894e1a0c24196c304c64b747cb4b91813e0164154951b04212e365188a49051228ea5c5c2b1072e3e945aa4b8983124b225bbc31f20452dd61d3911696b70ebc8c54b57875e554a5aac6c7069e0b123f9c6cd0fe64b320f7c03503de426a5a8c38320012d263cc837707ed2d1e01e80dc96831b54a1a40fb81f64d5259fd36301012cf636486cd0b42225c41047f181ce135405d85010fe204220f9c1f31ee52ce6b5a90290c392cde272965a965f111c9d74b2b8bae126c4324b2984822282593c4a52c952c96066812a9643173c2518864953b32646478d08953711c404248bb91763424664821900665562546c4612621179e240806f0bcd2a062da863691770af468448358a4a147c3e145e788b63eb215ec2bd293a324c22d82bd293a324c0378481099a12a426895bb05d60bbc15d82bf0afa06040a4439b8afa116c26842bd82524a1c64c4291ac8a59c4614422b833e0272037c39b1a120e6c14890ab05220e6c037822d05da0b8410f822a852301bc14882311a850a46037822d0bd2347469b93eb193108ae35a86a3057a0ae40ed81dd008216ca037c39b05d620d4037822b09520bb454082eb106a01bc11582ed1176179c17082ed043e0a42540c01104d6027a148c291052928d62b585608bcf326441a822b00de1ad435882ed05d6121413585e721c608ac41a84a905d601bc176826b0142134c0088131264922ee13593ec8d5711548f3422b84563422148c6072bf108ae355883500de196417682eb05c20bbc51a8a810cfe352465c8c731a86094c2519169008a1f7c3f2906310320a4464c88bb00721654afc85fd0456090c19e8d16950328d403790ab0d0d28d635582ed05d601bc13882e1006628d4afc86071502352465c95591a2e094c54d8a8d2d9e0fd254dc2bb05722a6c19b8a9c951b1ac435182bb05722f8c5f283430e962faa540c6ab006657e41218c988d5720d4037865905da0b84101909f043e4fdc6848d4919721aac6964a73890a503a537c2530946505251ac033052923962c2889d1126168241ac06f1a6e34742f486888d57013424e8253282901be537806f0737323c64c406f80de326417682e1043e0e6c3558d3690673e9c83293d48d5704a401c92872ab10e6e33c8c991a12121435886a3281e0e6a037c06f150201bc64c865914e61aac69b8d3b0252317c84e8cfd0baa1cc441946aba6ba34b2037cc990cb21aac472806f07df17a452d406fa6ba00bc1f7855d00de093c046827505da0bac1348a35120a5054021908880df0fbc046827505da0bac1708fc504d201bc0e696cf025233ac1fa883518ca3cda037cca1116a01bc54643ef87de2ba6244940e91cb326425386750cf2239435186b107de0e6e3a2827505c20bac1fb8d4d0736345a355cc9915d234dc3558cb891cb2394b2446ab85c21a8c33c902327d64e7433a8275005e46f497c86ab00a251e43218d512112242c578c92315d71dd448f4ae9825255bc65c4a8d80820a52540c67d1a1129ce2f486771a3a3412537c5e90cea296e68e8d36946b080caac4a2f84325b3a472c46127d64b448c088df839a58ba355c679237a1a8c9ce93eb05c209d4a3c86ab05de0bac15f802f00a24fb497686b10e864c1c6a68cef0e520f1c4dd48d382ca3f6245dc039052920d61278cb6906717e4418d47711451d3655a833715850e6e1df95f681d3229499c40d1876603e43b086af0a11033e0229364818b2bd457b876915f1030e34194c11f6502060408375019e0c5c036812b01a20314a70406d8102031403685112a1901b603681d10102066c06280c306e60dd41b08377066a1d345268a4b147228c45208a2f14661aec372830f056603a41cd86fb11a6233451a88272dd2)) (q (ReplayFast.packedGroup 6 0x41649ea403f8056426a000cc9d0b5e387464c8595007e0b7400084e5082e212c43584ff1bfa56449f38e2e89ff01c47058c9d193253b4629958f08b238bc71c883926fd000616e80711c16014401f85af1c3a047c2018c9d1932169c2d6800129da314c888958f08b238bc09181d1039a084c71c88390ace4f5c06d82fb20fa19940a5963711ea4f24235868b17a621a2000c0711c16014408f8065193a32646fe95911c5e000471387cb03a231ca000c595297200042b5803d0166100c64e8c9b192e326424c930310d2219c43890b710924cb44298803082e10bc21884e909ce13ec27f858918e60b440e881c71c2a053c1de93df0a9e064c0b5855b0e4e02a4ad08863292a00943e684e302123fa4186896a98e702a45a342dd823e376416e8c5308c244a46fe8e27009a01f410c8c731c1544a6230912885bb376408f85af05ba38bc2d7811f007a38742ca803f22a6389cb5e95b3082d0b7616e913180ae11648ff403f8b5e00fc629915326d12eee3ad926c807f16bc221811f007a37f489881c10432086c1098e0b007e3764639804323fd00fe2218c9d193201448aa8e2f26d210345b191e701f63e348d4803f177531ce2b580b302de47e43f1880127be31ca898c44327fd44a602b9052a24f43c471c5115857e02c49e850e382e654c243fc58128c9009e013873f007a00e42d787230b2a37ac70e8e1509d6054483f402790fe110c01e8039004e16bc3918deb1c3a38ec2758f978ad24eb26a8cf97029e3542855c4a7213f0b347fb864c90ff427c2b2803d007216bc39185951bd63874275887f22b9427e01c8603213e1344717509f807a00e42d785950e4637ac70e84eb22ba159c43f509b8896529283fd30b22b941d62238eb4a0c33c3482ac24f1ce114ce376853295072a4c533827f1505407e17885c7205d406e25091788aa34e6c45a84e50b2a56042a85005a16e15cc394854a96af0c845ab4fcf8176210a7d9c31b0546417a7d8c5f30d86516446a88cf112e230c2ce869528b53eb61db865905124ef27d0c24320ed3e5e6a881511bbd3e4e38b874a9daf05346f04de3846237ca4c5c98d0f02262a6a8c1011be9350e029920c9a2f0c448138d169a5b0e941d180a09a2f1afc37d4d0f81ca0e5c4134bd587460a6c1fe42c58d8e0b149548bd49a1307b4b6c4d058f562dda67ec0e72599338e3d6901c998f18448984cb78afe3fe2650c0312d2d2f1618d829f07ed23be0d090bc918f0c6c14f83f491830c4c1b983f487a30c2c1e8901b2d6d22fe8fd844090db1b4c5bb475386061d4a421c3031085218605e80b9125920b646792e28f8f2f1434e8b768ea71b0445f462781ca20b22d1c31306e60fda2c8c77d0bda514c80b88d5112e13ac2d144f18216020216fc6f103fa0bea16ed3691f9d0b3632681fd0ca507be24385af0c35030e2bf823b018504060a6814f1bc500fe6fe856b02d601c4705803f1c2a4f7c0a787ff100207ba01fcdfd092615ac0b5803f0202158c443888903df42dc436921509ca0b32080c03f00e2382c6fe84930ad605ac3a781010ffe21a40c8953927964ce416683b71c76196471b873f20d100fe0388e0b1bfa124c259856b193232740a596350152217c980912f03de222443692790c4e4ce416684431c3a38dc2788487007d07be0288dfd092612cc2b5816b0ac213ec5a782dd1c3a102c22f811f03dd04066fe856b216e153c38492150d8a13942498335192e326c311816b020235840388e0b059a219c4388885100615840c8953909aa0e6496d88ef11862304399840924a10b360388e0b092612cc6fe856b24f2189c99c84431c3a4a3471b4101892615ac0b581010ffa2004442886d0ac249e443a84fb08862d8c713410189ca15ac64c8c9d192e326c0b58f9f031e06446f58101020a0e643b792db11e21f1c0f3912f02ba0b3216ec2dd1c5e124c6fe857502d6189c43388850ac2158c43587d710d221243118c971936389ca6884ff09fa16446b092bd00564ed4a4b841b250a13a408292ab117a07ac3a982de8b2305ac6fe862710ce221416e8e2f0aea124c2b1874f10d242dca828deb10e2200c437881900e2345408f8e0b27be38540bf85dd006201442578dfd19323274054886104ca195c42f815d0b2253d2430c5dd00e2382c0188051095e326464e870d0cae19341268673244238ec10183c705251c362c885c70822009216ecdfd1c5e15d4249816b0c4e219c44285630e9e21a485b95051bd615844298849095e188c2018659265a173438685d90c9a194c2da809704c609940548e0b0cda0b7471385910b8e524c2088d610062009216ece2f092637f42ba8c97193610aca0584591ac24ed426a84e910c2218c47888770eaa0b742804627895e38bc24984131bfa15d40b58c99193a49e49e5844326d2572c32c8b63175201c468a84fb0a0a382c2ee8a350cda221c4468e3b216e200c463950527be0bec6f58e15015205749804625892e15d482a932d0c4e18940498c8fa856158a639ce1518cb54a46f54805872a07a418388048d23116c24093188b3f167c34885a298af093c7844c559dbe314e092857d08c20a3403e8c571f8613440378c5b18aa44e48dd8461024a01f462b8c5508c204942be918309a2314c62b81b1035601f47e182a3051a01bc89c8ed702b258b41fb86af0d3a) (q (ReplayFast.packedGroup 6 0x48d604f8e6ca44318fc2e14fc785ca3f1a906c411081a27e48258960a03f11ec2088473081a407a8fbc32322ad47b637787111f712d5617f8b54a3cb59948158b18a39b11ec2398fb30636083c32b498b931625f28a9d15312d1467e231852d00e9462e2058017246638728c1c53100e91076011801708394576a6181daa2b73d3412c8e6ca2af11ec2368ff120461b4430b515585c21a8c8114a05940a281a8a9c9590f02259a502ca050f0226d289fc9e7085a3cfa894c7112129449e23d8479063e4d041fc507fa0fe28345058781136d41f683e891ca22344444f989f50efa27c2888d111141a1e2450851118f061dfc50550b982360372855c711212a283c3ba8a0aa12b42543bc878b1425426e84d87790f0a285284dca0f0ede283284ac9bd0ee226e283fd07f13761df44dc507f8f161e14508507d923e1df44904b2d965a38ea833c31b17a941760118017003a008486e4c0787f20b942e345cb83ea172a314c9190c52248a596cc07165a3d9a82cc46d002e021c0429233284d2cb69dd9059165a11b400b8087010a509c485505988da4164a078f3ca0b34eec7908b2d077a3bf2603cc071e4211b47e04c658c4e2362603cb2d1dfa301c13a84b318ca1a32813c6f105ea0be437790949eef11b400b808706f20212632cb2d04ea3ddc00b948e980f24743358f6f180e2cb477e4c07965a09d4094866518ca301c7bbc3fb18c23cf26a9c90b12420d3c4834c6588f611cc6324c0588f611b411f8c0498cb4d1c6a94ba7881610346314b2d965a102c2068ba718c72c74a894ba788da33a471d4b598aaa24425a6c16526492cb600b8f351c7521fe08d952890a31b5c2d9484f8062561a0eac1c303aa0092425c0e70622409c37c47db85ce41721d6cb4d066e0d3c5ac4329965a589459840018b5e38742018595000237ac8ae8847075a540471c85dd09d6213440988512a0a37f4425886b110a1f6c1228c9d1932213c235846f0906181471784930ace15340a591152922050c0b581750ac637643a79293213e0ca41668d6108b2456c82748518e461cfc2a585691c75213e96186590cea4f3471747db9c3a37ac39c832f22ba211c4268813110a17848788e390fb6150439047dbaa0a37f4275874f0e361d5c71d85690a9a052ca8481451bb205ac2508562875b00046f58c9d0b5e387464c85ad0b2a3854275915d02a2211c4268813075a1abc2f08541109e3dfc87887db0a9a38e430986070ace434c8558e2e909f16542d78e1d000237ac70a83ad0a8217848ae884d1026211c0a890f12c1a1f6c71c8e3b0c2215e63ab8720875b327464c93d10a7e32742ca85af1c3a00046f58e15222a45744268813108e054427585790b4e16b430083ad256238ba1d6cc9d1932213cb1695a107520eb489385dd094e2e9a427c4830332557c89347dba2ba2134409815109d658342a6907f1c76159c391949f1c5d180688a91f68b1300848fa4579800237ac6fe85af1c3a16548ae8c631099132624c804d02de023c16ed2012171030e241867f10fd01a601e82d1048a058c7bb40018b5e38742ca80011ac200ac0618dfd0af201a4a5c8e2e80d3180471d82dd015201a216ec57b05ba120c2ca85af1c3a00046b080c31bfa15e42c48e27193232746328dd9099213bc29293d10e6a1ee43ab906680d315e40008d610b12389c02385af1c3a00ac2ca841b10a21f6c2bd8483018637f46328dd900d203fcb618e0b109e20ec01e80dd01b20b0416881d7029638541de9059045e38e41af872326b118062c48e27018637f40008d610b5e38742ca86011bb231960b792688c0300042c484830af20b742d785950952319430090679c7241662eb8e271c3a358401596a9083518063008c9d193216b484f87111f724f4429f8fb498cb120c2bc82dd018637f42d78e1d0002358401584030b2a106c423884d1026540471c92c3048a3854393c14f2c19162624182dd164d15e616e80011ac216bc70e95cb088e120c5938e2685bb030c6fe80011ac200f42d78e1d05ba110cae584470cea389c2bc91a90152192a2bcc4a52bae10e48f3804309f64fc46ec42dd8b2a16bc70e800105ba38ec3938659018637f46b085790d06162470545799c3a00ac2bc4727818615dc6fe45898b5e38740008d61005616540618dfd0cb20b7471d8579078e09d43018c9d19321c9c27793d110be1622393c5950b5e38740008d610056030c6fe865905ba38ec2bc83c704ea180ca7785899c7638541fd872d21ca30622bcce1d1c5e15e483342dd8cb235840158588818716bc70e80011ac200ac2ca80c30cb20b7471d85898cfe19cc71795cb1c721254a5e441da9864bd216ec03d023616542d78e1d0002030c30282dd2b663584015841d108e1f742c484432b9653c434186751bb213fe70591691c710b760598c64818716bc70e8c9d023600046b0802b1932030c71d84ff05ba382cad384e509de4f442c487392a29162670a872d1f2d13fe6b095cb088e120c2be95eb1c4d0b762d78e1d0002358401585950836211c3ee803f1c5e120c2be95eb28ca389c6ec804709324f52061c11b007a327464c80c327a213bc7dd40c38b5e38740008d610056100c2ca873505ba382c061958d2b961d5c20d95031c710b762d78e1d0afe00ac2ca803f1c5e120ca3296b31bb2389c250804d088e) (ReplayFast.packedGroup 6 0x102c0118017167a2e1c4dd874907060e140ed81e30dae400ca618743225226da59ecb3d170f028c596840b0e523d2a59ec8fd12aa028c596840b0046005c59e89210e920e0c1c281e30dae400c8558742967b2e1c051841108162cf4603c6d10b652cf601180171ff20784208840b081a1c1482586d3140e2cf4298851d227e273259ec9ff0b0a27744cf8b3d12792fce0118017083a3fe40f14b8791fa028c01180170e921b3c1c1838503c6104420585b2969b1b3c388874294230ddc7db4a0588f611cc4c6c3a32bfd262e15083fa8fe703943f9495592aa3ddc2058e1c92f3005c01080d70a46037a4bac37908f200841b1814692bf11b4239959712b314ac2664955881625644af846d002e0a8404380a312aa240a4b7c411081a48824afc0a312b2102c7a5868712be190c66d831f12de3c9c78482350496240a4b7cb2d08da005c042905b0e9225ba4afc0a312b2005c23d84730d0e10442068fc70b8e195c1d383f708163d2c59680231e4e1cac4908711201a30224accb2d0146102c48e895912ea11b400b8f4b0cb63d344bc895f052e021c70e497988da57024bac0a3081659e448e495f88f61044239840d203e301c32849599e96199c7a14955970e387a17ec4110816008c00b85b305a6076a051c9750816348469282fd0146080c8c589550cea262c1fd8bf312b1255617e80a30406462c2058017003a10344aa897707f525564af8b2d08163d0c33682fd12aa0e8c4ba8d211a4a028c101918b17e6248448e864312461da448f831f12f20ff24aad18b08160074239809f12aa24124c5c46d12f215f4aaf49798816005c00e840d12ef466c631497592ea257c2058f4d12ee39b4129890492ef007482a897588160bf48c583a304d60b947e383fd1e6238724b7c96f12ea27dc3b489f492eb1dcc3bf8a1492df2844509876d13e508ae00e8473045525b636c84f892cf276c4ec877113bd258e208840d0c823e0a17ec2fd1215257e8c5840b1e11254e0f5901485fb462c20582fd1e1124be4978a150ef627d2497c7870ede27da17ecb2d014609f449783b705fa254c4c5907f12af0ec4321876292a70bf42058b2d077e3c9c051828304fa24bc4ac89530f0e255a4acc47b08da091430e49579ff225644ab890692b314bc192898320461a74b3b49579ff2028c101840b002e00744ab85250a4201ec4e1893500ce36ba4abc40b002e008406e8eab121e02ec47d42fd965a0efc2058f2701460a24141892f002e008417e89271ff2254c3c3876f134227dc290852f01ba277c824893e92a709144bb492fa3162cb42058d251a423c245f983bf1e4d0bf63ba82fd12f1249e509876f142120b638b961685fb1e043ba8a150c16283a149d06104b2094472d40a3965a028c149882d124e0edc18f831b05fa259c4b44927965a41fc8fb896512b21e144b4482d8526028c946918b08163c246908d25165a11ec00b847300422fcc79383bf05fa198c7a6864d0e2240048c8892712b226444d78321105a24ba493c40b002e008418d831d12ae2574493882d81ba412217ec965063626da149d18b08163c246908d25165a0a4c17e8bf30c163c9c4c683bf12dd0bf614982fd176a1074596840b014624848a983150b3626e44c8896f0ed20d644de8f271fea0e222cdc781123d0bf614980a3251a17a4596860705fa0c8c18a8a05105a28444ff899f0d8216142cd482d965a1cb420582451e4d166e2cd889310590bf605182fd251a462c2058f090bd22cb44b1915312b225a44b08ff9064a0efc3c385850d86255c493895f0b36148444c895d0f9e4142149c0a306362402051d28d2316102c7848d211a4a2cb40518bf31e4e0efc149860b131a254c4b7897523ca59948158f4d12da18cc4bc498d881634846928bf31e4e462c1178f0885272cb48c5840b1e1234846928bf31e4e0efc7f88293136e198c84a8f4d0e22407c3b04293a31611e401092a881474a348c5840b1e122cb423d846d0526455c30e8617222241fc4c681cd014526368c5847900420ff40d2897d833e050a149d28d08163484692918b165a1964480897d0cea3d0c5a691cd0526190c0f8821f23c22632149c3b70816103479f84911e124a6c736804d18ae4f549398292969b24044be8675169a190c205918b1e12103479f8f4309221964596929b1cda013462b9415131608b4a618bb4a537007482ac473013d2d36205890112fa19d47a18659251a462c7848d211a4a2cb458c81f1043e2634ac78edf078e242a4c6c24d0816103479f84911e123484692847b08f2103c736804d26be50543f2822d10322ed414993d1077e1c84793832d04d125f68c5840b1e122cb400b868b1e9a25f482a929b131a0efc7938b4d1c394a6e8c5847900424a6c954c3f7074a0e840a4529b88163484692847b08f2103c6019235ad624f4282ad18b08163c246908d25165a11ec23c840f1dbe0f1c4c683fb07fa0e8439093d1180526365968751137925f62058f4d23163c245969235131a3b7c7d983c704a225f24c6d18b246a102c7a6868b1e1255c482a8251131948d61d890daa0ab102c00e847320aa094c91a5055965a25f43c3857d1305255662b8e6c8147258c205801d08e60e8c1d383a512aa25ac58c80a30c6641524b3c77d12cd4a36208840d2096171c0fe89550816462c00e847318ae)))) (q (q (ReplayFast.packedGroup 6 0xa7c3608ff907191b061628c08853f2cb40a986c10fe20f6c34c87c70d321034360847b08e61b9c14b86511ff6008c14f88608fe3283c3c189f68dcf2fcc34c46c18d32008c00b841d05420a8c0ef40d181a2242a34cc0d112162cb448f877f0046005c00e802121ba2cb43bf836d0296166e23c802112f9165e0f6890486db41740d288fc858b0e84189836107ed054e0a98921165a1da448f42b386260e841b083f8856311ec23c82f507420e720a9c74f165a0b140a982b10a420acc06c836d133e028c20685150a5614bc4f389cd127a105418189ff29863fec4b48307140d036629082b901b10db6596876b02a60ac429082b3014610344cd85150a5614bc4f289c91272166c18194c31ff62594501830780ce10b43f842b393ba1dac4ec42b185621dac3b689f0856328343bb89f482a7054c158852b0a3227d42aa89e6856310740a982b31399054e20e806f058a1d3c596876d02a627ac29080d90a5e10744cc852b0a42005c01080dd0a42275449b80bb138a103428a89e3056248342168eb48563005c00e820300f63fca0a9cb2d0eda1074162831f08f611b420580170042054c298852b0a4a24d428c8ff913a627844cb80dd01761d442ad8c890e52444c761894b128a187c33b947882a72cb43b682c505620c1c0a9886d13a5054e03782c50e9e148406c852f0a4214544e880170042037420e8411004610341b6895d0546412c4eb842d1d6a078c0a98941034a509a1b6c023002e337a183c9c30a4226fa158c709165a1db416286e70146105415889c281b31bb423d8479002e008429786d51f721c841d0836125be03645a042b18146105427286c3083a01bc3768b2d0816005c010852f1ff21454498899301ba270415880bb09aa0c1c34c85970e5a444c6018ea4860f0c0c05184150f9e1fe4a2a8fcf19fa25c419a818313150b163a780d101462cb44dd89bd0ed614844db89af083a14ac4d98415135903460518b2d076e03443a7876f137a249c84d852b0a4210744e689dd082a27fa068c0d112410ace7fc89ff0146008c00b841513ba1b4c38281e081a32cb43c3836d01a20acc49786c12cee1a743828822856703441b680a30a420acc162852b12ae0f22162c2b3165a1e14051859b12a90ace59687850822103c20694c30da23fec297841d213627644b28939140614547f486c5060e1ba40f589e51352039c1598393067a209c40e90511ff2266a068c36d165a028c16280d10a422524402909b0a5610741e44805965a1e14051847b08e6103428a8ff526da1d14383852f0a5620147fd841d0ca1201631188051392256c4df89c51382268c31f86c509aa0acc95589c6900b166c31f8933082a26144b089f9126e278c40289a6926726044ae89d7126627444d2880584fa1ba403380e71009252605194c30a560f243a2869d0e090f264e78a01082a277a068cb2d0f0e028c208840d125e260c068839513c21bac1e494c31ff21c1482589eb132e1b4c4f682b105fe274c0f68415138614c449a80e7274d0f2659688230d810b161b68b2d0f0e0b14360898312960f24411c94913d61076411841c900b0acc40249498b2a008c430c0172ba10f261ca8b2d0f0e028c208840d29863fe4382904b13d6265c36989ed05620bfc4e986e903da10544e18531129e24d2162c36d076e028c208840d079214ac430822d06a610745da8521058a3fe4825852f129a17cc79c8389131225fc4a489c7132624c437481ed05fe03945c5494d93aa26144a689f9133224dc1ca86e903da0ac417f894fa5b203947d242c587922184116836d083a2ed41a9852b076e028c2978ff90a42253c2f98f3907120b144c4c4151fea277a162c35312b625fc4c983070589253e4ea894d126e26640c287f287930db459687850822103c84d8989129e148428a839513b22794375899513f6530c36889650a5e3fa418381e904fa24e44d4818505660cf468783c8932b2cb43c280a3082a255629589c890c30db4295890d0a42028c481890f082a245c411c607180d1fee1b78f7e8e8b0ecc3b0459b93f610544ec436d8b362cb20a9c861132a02dc49940a3965a102c0518de513723d2c0a987291429054e051836d165a26e44da8c07167a1d143b7899f13fe0bfc1a68955127a062405b82c710461fec0a9495586da2cb46f289b912aa14bc4dec92f137a26ec3b689b093730db43678b3d0296028c23d846d08e61d24867874293231b3c8aa91ec8e8b3fe41b646c18d8228343c789f48d831e143c389f08b431b6c8f6436d80422cf40a58479028e2cf40a5895501462cb400b80211fea42542d089270e2e0db49b780df0e8a315c50545a1965a25547fa9095014626e44db89bd0ed226ec38b836d13221b043a4903b066a16825c3cb872235249e49387810eea2852631c6ef0e2201bc7dc4745965a102c207877512da2cf463187451bcb2cf40a58d2188f200847fa814698c7028c2058749167a052c23c846d002e00840a38371011637923a2c9df017a26821b6c6db0e2e0db43a24c5781461d2459e8023002e1d0c81d86db18ae0dc40f14c57829611e40108146980f10442058c069813008c00b915d03c52e1e5c389f70eea27ca5c3c78d0ef6284a4dac955121516864d984110046005c206899103c251248258821136a225c2c285a0967b23f44aa80a3165a) (ReplayFast.packedGroup 6 0xa5c0118017003a00847668171154643720b8c40d1d96102c7648445121a5af43b385650f3a147c296967d123e243c47d81712366405a14fc921016e0a7c2bd8310885b0b9c9cc431188da0a7c23984cb08c210b4475829f016e19fc14b80b70ece1044206904b1232242c47d831b0f6a1e8c10f882f123e248c0f883110df21c244258904885b11b414f84730996008c00b801d004218cc05b83b7053e19fc4178411081a412c216890703a207242f9442d816e1d9c17f8b55103e233c21648eb88da0a7c23984cb0046005c00e8021127a4372182c30526fa4d2a425c8eb126120be208840b0d721aec36185b313f91a4e18886f8885b1be448f429f853e255c417874f016e008c00b801d004210b43de8633a1ba149449c442d905e255c4858399053e257447d840b081a118c03280b70ece0a5c23d846d0f66144c28f891f1222243c35d94531096233405d88ed120e4b6c0e481d10c46187c344429f905e1044206904b00de1d3c23d840b002e0074239840d123224345d38077085a1a4c5ab8657120a18cc14f8f4c8d27103c00e847311fe1a4c2ad8910885b10343798911085a34ba4abc82f0e1202dc3b38411081a412c0378023002e0074010831b0f6a1edc48c891f21ba1aec37b88cd11da156449888ff120a2e745ac49318c664baa417c0b712ae24c405b829712b6248c3cd87a1206a06344ae890b016e1d9c2058023002e0074010840d121a247c86e890506161aec0c3818b072a413437c88ff11fa0ef4466882f025e5104484495d881610344ae418d8046005c00e802103192576039846292b724c449180b70f3640d448f890b120a2f8c1a9834f120607244834931852e11cc00e809f03e224c4491418d921643740c688fa92af1e8c4914955ace609b24a9c40f081a03e428445f381a21d9c4908919123e245c48589030d760c2c2f985850df24e142ce495188da11cc2068443099a52024a7c47b08da104420586d1039a484a49ac40b081a24d24a6c33d2549252e2c09596928b0d648034297852e248405b88d5128a25264998ba6928b086414b48d58d0a08645d34297924202dc14b891f0c922e9c342895e8c93005c00e88d4852f248414b80b7120209d437a86bb12821f0c3dd857b0c922e9c03290149283240413a8411081a19ec34285c3174e24640328952852f02dc4a08297123d250600b801d0f6a257c5d388d5a30601e214bc0b70ece240413a86bb28ae233446a88ed101625041508297123a24140f4906f202a248c03287a52b2e2e9a4a0c9010046005c206914103be079c0f58ff712311926208840d03d207ac4828649123124f629389398a86243a49bcf7f0f7524d623189338af6565a3afc7311be90c1e3af830692630ec4b66492f80564e22495c3a71691249e11f943091f3101459547ef89161fba462c057263d21b60388da690c3120cb59484386a62e6a159c7790565209e1c28ce287ab0c7c1ea482389524462402c4a7257d1fc601b952c8f8f1ec4b56475f999232b2373c6cf1a091b4e22e8c5e8d831e945ba469989562ea2137c3a704dd02de39180b68b770ae4b154557ab62506a20fc475282d10762e79164860f010493f42b38cb259ba158c14d11f10a960c19174853f0a947b2420f880a55d2100c14f2a4107fe36e841e83db332486441538822103482540d9924202de59680d9016e008c00b801d0042247c3bf90dc816f02dc2968153124603440f6829f016e3ecc263840b002e00742068ffc816f02dc0f6cb2d01b241f205bc0d901a20a7c0a980a308f61044206806f016e0c6c1518fb320962f541fe8a131412263c1d283a105621b9435d81ed12a226ac0ff83c90dc226841829395056507fe151831b0b5a16ea05bc0d901a20a7c2cd8901121a25bc1d386ef00de028c011801d016e0c7428b820f20be080413a82fb01da247c35d85230aae0c1c43981fe860f4054223891111fe231448740b792de247c35d830f060e07a420e905f07f60c4c47d92ef0df609dc467881f066a241c481884306f202dc47e441d84ea4bbc47d43078d760c1c13a829d1256261c0f592ee860f417c1fd8313066a0c1c805897a860f417c17283a72d990ace291893e81b3028c159852101b20c0620e852b07390366159852101a20c7c376829f02a6028c06c912707f20bac1d38fb90da214ac1e440d9856614ac159852101a2054c051840d0d32036456d83c913be2684a618ffb0a2a14bc4b58a0913d224fc18083068d330a7c06882b3063e0f5437680a304ea2a746028521180e0e7648b890d082a243a159c0d110da2cb4159839d1ff2265c3c1899a873b0b0414f80d1063e2cb40a982b30fe20e9c1ce8c89128a2ecc604439d8f06150c4ec42b381a20a7c0a982b3073a27dc56d85250a86277a1cec31f20be3ecc48683a70816005c00e840d0a6201d45bb84630d3a19f43af42b381a20c7c14f841d08861a641598fb30d810ace20e806f0dda034414f8153014611ec23c83c913421b4c159839c8d83034414f8023002e417c15081de8d33034414f81530d320b04221841d0146008c00b86d307923ecc0f0469996ee03422abc1e903d6261a14fc0d10aae0a7a2cdc1531245155e0d2859a853f054c207840d053e0bcc1d383a513ee2544284855713d10a7e14f8699063e0fdc4ba86990d820dd460446c18d32)) (q (ReplayFast.packedGroup 6 0x4644487431182a6243a181c6d907b90b6e16d81970342060c05b837d0296054c487836d11f623fc48e94330db20f74072890701660c0c08387f911b20c443b3877723221c444914311816e2cb49a587ab123d0b6e0cb80b706fa052c0a987af121e0db447f91910e221564491426f816e1ec41be81a50f8e41640b4422b882210342f885c282a702dc0a983a704564b020a9c22b165a02dc4918153123a1dc41374153816e104420581530dae5baa0a9c4e504560b6c48a80a302a6080c2058017003a10341ce84c7233d0c0618080a285b72cb405b877304df1b9c48f422b816e008c00b801d004205c63cc87b10b35054e27280b70822102c0118017003a0084480815304de0c44491822b123a18a416d87670f621eac86e891f0d7e1bdc466889b02e2245c36b8d491a962fd42d941718622246405b826f124600742398697120a0a6c1d196af02e2027216dc0b7165a1dc4818891e845702dc137892305461ebc7c382db165a028c48f839d0ee62454263868a82a7240405b8411081a0e4c037904b0f5e3e1c8e68b2d123e08ac0a991ec8457248c58c8773208608ac48a43938be2281405b83558f324b0216dc6030d0d054e05b86db0dae008c00b902b06f6078a06cd51d2a4e3c72068c2eb07e902de0a98017003a02dc03a80790a4e243c490854302a602dc00b801d00ea01e42968914816f03640688023002e007401080b70f661e6c2cd429785fa248a05bc0d11242008c00b801d0042247c2f9890b016e23f414b854721b90a5e1aa87a112460e642a48b89121e148c47d40b782a6240405b80d11242187448285f312161d9c48f86bb061e1be446688ed052e007423982db122a1e84491870907321d543118393067a2424097809d04d90e4e48a87a112461874482896312321d9c35d830f0df22334476870907321d54317814b0506240c46c8fff119e230c32c840b08024b4c399921d1146219c43c8fa9279615342ca93b309ca241c1bf8f37098e0e7479342db82a6240405b80d11242187448285f312160a0c48182970aca42143de86330ff61594485891f12120e4c2a192c905b61fb44878183031a0b945924633866a0cf47bf89088be703440118017003a00842f9461d8046005c00e802104fa242c2f9c7a30f6e166e4918555a1ba0bf62ac817111fd02de0688153052e1044205840d1202248405b8ba70cf2170c48c81eb05fa3c447848d9f088e2434263890b016e1d9c5bc891f0f3614c4491818d2bb90bf60a98901123207ac49080b70ece03443da8b79123d05c62aa89531221034617e8ba702e203440a98017003a01e403a86490f3d0bf60b8893301a105c60b882fd06c2008423c8375028d0bf60b88313052e17cc2cd894b05f9166e810859a8be705c4189829707f60fd417980810c650bf60a98171174e005c00e8075022202020b8c15302e2008c00b81e082e3248405b81710c3a054c14f8017003a252403a831d0be60a5c17e83f507462b7217ec37905f918760a98017003a252403a85f308da021408f963511f917ce2058017003a10344a5897682e305c414b846d281e382a17ec47b08da187417e417182e20a5c386859b0be63482386c2971e0618cc3868921120e0d6c47e479f8a5a1f0a386c2971e0610346a988ef05e2281478f8ff711de0e9c44f463382a611b400b801d08e601d449a84cd174d17ce59680d120b644422f8c47b002e00742398021081a0b34386864c853f240448e8289121505c64908153016e24cc3248ba682a70a7c49081530be2054c490829f02e117c60e685f285b70074239895482e324742f8890282a7248405b8767053e054c4a781cd03a2247c4818945120d054e4178921053e11ec23686171a7618cc0b8815305b51b5637686ef0f750b6e05b87670822103c47d890b122e246418486c31efa226444988970f9e233c4738b552d6e241c48f86d503921bb435b89030e0e516a0b8c47b053e11b430b882f02e207c414b840b05b652c404c8f0b1ea2558c7a242db92420a7c48b815305b518ce417847b053e11b430b8d3b02e20a5c31983a310950b6e3618623016e11ec0118017003a11cc010864d12321e7c3d28f7d123e437408a889305b6233c104489f8c522472425c1f108f6007423991c121b64d1c5ab463388e60074417847b053e11b430b8d3b02e218cc3768b57013a07c414b8269203e09b2319c82f08f60a7c23686171a76248405b817103e20a5c00e87bb0dde0ec4319482f924202dc14f89328c672d5c8e0462b9b2636c49218d808be7245c2f6891c872b56149a54171853e11cc23d81710ca60c444908923120a247448c876b20de23c444f88d128ba245c4a7891f269607444834171853e248405b81710f3e0e522e5c25104b2397a1cac905123a247c1ca847b082211cc20685f2872b1aec05b87672356242418889190dee233444d945d122e08840e689028623104420685ca82e3248405b829f052e11ec0118017003a11cc010890b120a247414081710622054c3ce86511232565c86e862b0ade3c6a188c905123a0a041ca847b082211cc206891f062217ce825865086230c2c35d80b70ece46ac4a6890882e32484482890b053e247414080b708e6007404f829708f6008c00b802102e2252c18890dd02a6194448c862b0ace3c6a188c57f016d05c614f8e571266) (q (ReplayFast.packedGroup 6 0x7405b8171002e02f405d89251276209c37d8929119e207c7bd401782e202cc2ca8085003a02dc0118017031a267449d80b9128e209c1c18be5062a077a0c6c3dd00422cb43ba822b00422cb41ee8775031908ae042806f016e24b42d0893e831b008405b80b9124623f4483871116a105c6042806f016e05c448f818d08f247b20c6c021165a0f743ba892283170e0480e4171923e1b241ee808500422cb400e80b70df6233c46b881f0f9a3dec163833507820d340b88943104e25ca0b8c085004202dc67e901d1251034604280b708225bb2042c021165a034405b890b123a02143c58991123d02160108b2d01a2242c48e87791245008600e80b708f6104420784730ece1eb43cb83dd004216d4326818b061608ac15c86db02e224744918629073202141e58d4b0d6e1c1c38b8755121223c419c88d112065adc0c64085908223441ee8085031505c611583dd016e00743d680d102e108ae00e80b70f2e248c0c580210b6a0f7400e80b70f2e1eb43b3839904561004140870f123a241c31483948457062c3b3822b120e5a9c1ee839903160c2c01085b5003a02dc3cb87ad0ece247431489090eaa4d2c91e8695119a0d2c44d89030b6e19542cb422b87ba0e640c58767120e0c2c19b923c8317007405b87a9123d061e36d86b682e30a7c0e48400810b0c2c3b386fc8043007405b87970f5a08ac48c401d82e2062c00e80b708da005c042808706061e544918023004209ba00ec0230042005c00e90dd01a2242c2368087010a02dcacb891d0f1e2cb4ad88187120e4b3c0e48075174d061e068890b123a1e3c59680b7002e11b40438085070a0aec0c386cf052d0aee05b801708da021c042838505020cdc15d8f36852f034448580b70822103c54e8f030d6e0cdc38b890882e3062c0b8418d83ae245a0c5c0b703161b3c0c68b2d0f260a5a137c01d0aa9062e0118021002e007486e80d1121609d405b84110816247c3c68b2d030e241c15c86db23da1f0434085b3122e235435e8940830f0344485891f06161e349a588d91ffe3e1444788ff121204bc47e818b069a0b620b8c0d1121603441378b2d060a56c4acb8171016e0c441c281871e063cdc48e82bb8cd63ce468e8bf4830f02dc0b8831101a209bc59683052b62061c0c1836d05762fd414080b7070a242438b812f1f26331c47f86cf122e0e5c1e8891e850302dc484891d0caa0a0448242bb857624221b6c0d104de2cb418295b1016e0cdc2a3836d17ea0ae4483436d816e05c418883850e961c4414b431181a209bc59683052b6202dc208840f08022a7484c8bf506221b6c7c9836c86230c1420080d104de2cb4ad880b7153a2fd401180170622301c0f143118802034459680b7153a008c00b87c123da1b5c0f1430584de2cb405b8795052d09be0688305121609bc48a4305816e1b3c0c64303870a40720c3c305030e06361888914830f061c0b880d1016e10442078b2d031a0e1418195b121322a74200890a86070c0c05b418d830e0c1405b8411081e063415d871707261ada0c6cb2d030e02dc0c683038f4e247a0c6d597060606341ee836d0803240c143891c86db3c0c481833912110c0e0688a9d025233ac6308f36831b034459695b1016e2fd41254187860a02dc0c68b2d030e10041818411081e321c84c4303860a06345968187080202dc1818903060a063459681870802034437a80b723da403c3e043039be6321c6fa8bf505b708d477c418d8dea034405b8b8706da47b43c4878d05b5061e05b817101a2063418192cf122a242c3b3830b030e243c483937111fe233c097881f12120cdca244305816e1b3c182891f122a2cb4068878d12150c160b883050a8f02dc23cc6db120d0c1605b873d02d21b3c48f80b30ece1ae41824297852e2452200c06f2b2e33aa1eec0d112150db606889b1016e2e1c4f991ed0f1601bc4f842db80de26da0b8c17108f253f40118021002e007486e82db016e47b414b431181a2242c05b878f0ef6247417ecc6312450b6e068890b016e1cf43678b2d04df1e3448f4171816e11e42c441538132386a068c171016e008c00b801d00420b6c06883131256248c0a983f70f6215520a9c0b701a240941378479246d034606880b702a6243c36c826f0816005c2078021206e13e2068c0b702a6243c36c826f02e2034416dc26f004211e4b1380b681a3104420782fd05b61adc17080d085b70ba417a83f482e3005c05b8023003a00840b882da85fb11e401090e685b709d405b8a9d06221b648f6892305fa24540a9890f06da0b6c13a80a3153a02dc205840f003a1b6427c91ed0a3e414c4a889ce86db09bc05b840b0046005c20782a105460c4436c84f912f20ddc7d142db8e9e2cb413780b708f2008416d87712c4e0db21c9c6ed123d0db65968153016e102c207801d06da0e4c4b386d909f2147c82943938dce02da1b6c26f02a602dc23c802106da276c416814686db028c290851f12a2272a16dc0a302a602dc205840f003a276436c84f90a3e414c4a889c884df02dc00b801d08e600841be82db08020f741b687c704de41641c992df270e0fe406e831b00ea147ca468ba686db0db448a43dd86da0f7405b440186da0b6c05b837d07f60f763d8891487270df423c83a1074a51a2181c0cd06050db617e80b706fa054c49187990e22) (ReplayFast.packedGroup 6 0x165489591348fdb57bc91293b88f9f1244202926b2bdd1f3613185968f8f1cb457b47b789ca2faa3dac10323111ece12892488f5f35e46e645db8bb6216a3d6c445008e00ac7eb949300d63f8c20d47a38296139422187a28f573fac93c47a9891609048e947a7877a44723d2c66d1d611e8e391927a8f43040c7eb46c989ea1fc22c3c41b08321b2427385868f3f00bca14479b903243320eac14f077a07540c94105888a011c7eb949300d604142c281eb022a199440341d581fe1fc200bc01703a91e5600b8d428eab005c60541f3802e07ca399c01716b51c4e00b961e8e1f005c59f40fb802e03ea386c0171f6916ee00b85ba8e0f005c9084647802e191a37ec01721111be600b87128def005c7c4447f802e11fa37ac0171ee5009600b80248dc3219c9e646c7ab7e22949a946bd88be472215bc033056e006c08f80748d2f22945d04625815e4f422fed115029117ae95391f48b6f19b41df8aca884f052c5e94107820e37f216dc6650d2d041e16d949d020d0b6e0838fd902be041c3128fcb084e3b3c33582da884f3f2c08385fd1da1041e77485b7020e17cc76f85b70c4a041c21382390bd503de23780f68bd700bc91986bd088a125c043884f08d611c410c85eb0e6208cc35f8a970cb21d24157879901c117ae22285eb1d151af611c8445005e48cc4278e910d775af48d944278b6e041c3128ee9084e17ce11e815f2dbd109e0179233084e3b547708ee30cba1af2213c02f2466111421386bb1df5109e22284b3084e1f7c42491b31d2208e442741079dd23b3c08385f30c49041e0838ece8d7f49dc5d046bda47641945d046bba4764a44a3d469784a64b122a3c5471ef117f620786251df20b6e5f38443116a165476c82db0e6217f4327c8ab10de4f322f9c40f0be61792083c1070c9e3ba234ac14b10f91956275854c8c9f17cc314d283237e219a083c1071ca63944222928310d221248d988951c8518960838e568be7111476f45e589220f2e9ad91a6820f041c2f2807109660f2c88680112466364c83d82631b1a17cc6c4823d18d917ce2ea816b0922101425787310ace4cb4a3b8887114621e42b18ba10a9e1d3c32c814b1536194a2f2c6291fb2057c00b85f3095e16dc927805125f246f431484891f8a3f6401d8625026204b423f864728063dd42f2863d038a01d421490bd0a52148c7ee87bb2cd63bf2324c4430c67139436f462f82a21b7a314c5f30b6e00bc09484b30c52523c04c8ee11db63b24673866b0baa1014248942908865572314cecf1dd217cc2db84b3080a124431280991dc23b5433585d524be2e82312c017237a122c7da8131214918762b3854e8be717cc2e18ee9080a3f640a58efb02be55a22f9c4b30b8617a404c8ede8be322c499a45c39f963be22dbc1071b211686224859b88da4a0a2cbc6f10c9d109e77f8d7924763962083c1071bf9003e014800e820f109ca4e810686ab0e9c1aa458980520952105c0470fba214c9af95612925041e6fe8edf1dd2109c2c4810704163bec32e8ef8841700ac32c8275089204a46788cf319da06d472b81df84aa4a0a0dac23904c612bc5c84107847209d476f802b2a76112424888cb10ce214c97e886b0fae4af401c8047080a00aca5e92fb125e4a142ca830d01ce07ac0ef820b036a20343e680b5020d1626213855589163f022a4d23b0a8f49943ef453389221124a5e92fb26924af494285850d9221ac0f587d7100e0c34497447b8b5e186223cd4bd102a4bea239d2c708db21a42489294884f3b3c774840b081e124420288cb10d2494477c44118cd61754aae440f8cd63be2206cfe52979102e7e58dfc880300ac248844926924a14a5e92fb257a219c43586c909d6161442987d70b3a4bf4497889901ce0c34b0743dd8e6a46e212bc53d072614ea12ac045092e219c43587dd0fae0244047934523e2095c12a80e510490f466bc8ee8879701c4b798d94879305548b0439d8bae0944a359144872f1b8480843958a82434a1c9c6dd21e50dfea4293f725a21b4c9ee85112ccd0da6272842681ef005c05480372196050c91b8181186a03b407b91e306d2035a1b6c76f0eea2c321add2912d7d0d5e27d9484869b45848b1854116350d0e1ad8357152d0d061a1834114990c4655f8a4906822aca184cfc729610c1600b91172d461d82180c70322710bf6240845b26790b6661d87c2858f017496e84ad049a2a0422042bb88aa2d8a14fc37f16810a5e1a780208503037c29380d684df1bcc299422b82de18920c6c5672cf905c624892e524fa10c2068cf591df23a049508f62817b4a0c05dd0f110cd02e69218c82816f07c432840a385e65972042c04d2035008e17482f507ed00863638b5511d21cca00ec2e105d62a7413a83fc802f0214010801d0046005c487808500de02dc36c91ed07ba00845788b2c80471484180401789ca00840518017003a008c29780b90739008e00b801d0046145405d80b909ca0f7401080a3165a245c1e484150eea272a05dc021016e103c2068711208902e61ee8021165a2bac04280b70dae0bf2011c01709ca0214010801d060214e200bc3dd003a14ac289852d002e0c24185893a802f02dc00b80230dae245a011c3dd010a008459680b70822102c01187752dd627f2011c08500de02dc8f680d11401005e36483dd010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c4206879b0d8a12ccab7815723d620bc737440d8f361b142068449088a36c43d4c15723d510360ab91eb0f361b1406c840d0c521ea2206c1831d5a10346c0479b8b361b143cd47a9a50621a442491b31b32340c68085888f4740fc73647a19a363d2a3cdc4b308562c72364c56721be4f32362c42b250e00fa35fcec52636360a35dc1511e71192674e86bb1e150f2e24883cb0cb2476c0b64545aab6398a270c86d1ad1107601485750f4110062ba8106856b4d1c0da428ba4ba211a106d0eb2335077e997928282c3211c8d940d9885600dc06c8443007e05840ef81171942020a0efc443096610ac63b8b1c82e31384a4a40d982e20364215803f1fa255bc7364171885600fcb47842b007e0a2c06c862902c23c747848489234641dc7d08595045a3c0c39885d5106217ea0b6c8672505036606c84b302da05c468a842b007e3a040ef968f1cc1077e248866b213a1afc73340d9896605b40b88d1500ca10ac01f816129ee045cb6f846b08e25a3c65081df0aca43ec0d9816b074a496c3f087dd10ae219c99493490b6a196406c865104d2410c02a910e83bf12cc059967d03be05ac34480d921f6289c28f852b01ca2b8468b8b0683bf058424884b3097259f4433816b23b643ecb6e81a882e305b4215848b29ee00fa0b6c42b007e5a3c0c1828b096602640b68e811ad63984335928902e105b60b08183051612cc209842b08c6124420284010056077c34480d916da4d249f792bd056a52f497d81eb0dd2139c2a2816d083a08320efc02b0c92342c68381de8c93188c0c181710cd6103610692828803367c5f38dc6851710ac93a803e841b00ac434886710921f744298401276a106c7ce932909d23422103d3e32b6d05c624884bb10ce214c97e92bd10d61f5c43488490056525c94280e7040e1032084d4cd25050346398854a809f1e6c437403f820e00fc0688431009e042403891f31bb21f3c71b41098aea124470581090b2a00049db8e368213382c248857508be41cc27a91c909ca58d45ca8e36809f10c4083803f01a212cc9b48bc31c3a4c0c43387dd1c16013c8d38dd8809f382c02894dd1bd6019408f804f2a523852027d30310e2200c437881929ba15d40a793df045e0ef40c9816b01ca3e2c126828b061a04243fa880b041a013c0f58170896f0914a6444798dde02a4ad08f7f1fd253bc26c95fc88db0ecc9364431820e00fc0688431009a35842248c80886300fc0688623092210140838dd91ac2011c43a886910d61f5c8f78deb0862387436292511c6d10c643a886b0fae219c4298869109215d425b85e908f1034608380d10f9e041c2368239086201c4a4e8e6d29ba213c7244431a93a09d42ba8623092212cc58e846324f221a4433886b1092214c3eb84311cda1eb46b54431847212bc7e0910d04c611c40218aa1151610c411085b51572194432b867b1fe911b6083857501a21244324848908da110c22488b50b2a1e8c3fc93b70d923c0a3d1d3b71b3d1b261218c688c9304a43248443088a1b24692879f1cd91b262598b1c8c930344083846d880a1244ab540d18922041c236804d01a21224364940f1e72053c324844321de4e6a324c4910d9249e443387dd234e2052068c46d011a0342236c491020e11b43248e810d9317748f585af239246bc3d187ee8c9311b40838e811cda47aca6e815b1c9112de981886b0fae219c4298869109211142ba80470f5a00ac9da9493083601ac274944688db041c0948575092212bc236949d096e351478e86491b8e014466e4649891215d4023887510d621c43eb880323de3b04b298f39029e0ef40c980ff0d9112de2ee824723d647248d781ef0296110c2728659096d11b6259846d2d22223a236c1070aea188c24884b3163a49e4434886710d6212442987d708da1ea47a584791b8d11b67e584b301323d2a01fc107007e19242368dd91c7215d4412446d820e11b44068575104a1eba406c48909223a0c32e8575282221a4a0790b7215e399a236c46d0aea2094026880d1e9911b6736846d26051eae0af953e8c9300fc24881070c92226471b8e391bb2472422187aa913300fc32481071c7238746ec8feb2605192608380d10c923db47409659102b527478e4649a3d647248d7814b0c9103462598fcb1e96111406846c58002559201fc1070aea00fc2598e391af218c63628e0a807f10140838575007e508c083803f0c621ebea4e848909223c7cb26940f1e7518c62ba84050f5e508c2488405102a01c46d992510c6120562f484b301322054786484b82be2e123d7c46d10e911e6259884b013100fe0838575007e527423c8fcb1e3a1b16b23926510d111e67e58f6c807f041c01f888f01764c0a082c02b297100fe259803f1f961ebc7a8403f8aea21d4434886710d6212442987d7007e09d43d68fcb1ea100fe43a886710a6524c43587d710d242dc2ba84b3113247ac0a59215218e1b147a6802b08f2041401f447980561124248928503d611e244cc0991ea12246a078da8911f3f2c7a5484b84ea1eb2420c0711c151e963d28e96905f026474047af9a2a1ebc04c482d8f4e3c841e08f02904f1dbc58548259fd64f023fcc5d504661fe234bc6972821205620284910aea1fea406c4451901201e0af8f388f9f17543e747fb91224ce23fcc731007612249cd842509ca) (ReplayFast.packedGroup 6 0x19dc0678da700ae0864439816908da44c490d831723962472236c033043212ac2ee8677268e09d454e823b03764f640ee81db0b5a007c8e28143186a11642364873819e58046d34693a4da0e9c15340cf8ace47cc2f28919019e35440b48a3d1486160c289851f0a5614b43b38a41147e292c5538a1709aa1a4c25cc0e7119a21cc28040cf895608eca00863323e624642b385dd0cee4d1c13a8a9d015212e43f780cf124756d438346338cee098493683a70555033e05487ef0b2a18cc07f8e11019e374a25cc49302d612e443387dd283a374a236c4ab0bba19dc9a3892104c211b2490d4db23f642a248fc0a905aa0b3c8e2923723ea47ec3838618923b1c1c5f286188c67246401e80a901ae31cc0a586329233112c7934917887a143422048ff877e19b447f49158e82187a488c103008a598a218c4312505243e7bf943b21b1242e02e890a921b053c0a88d729217479c289844092133c9c0a88eaa920f3c0c0a88e9a920b0ecc9604903a38a47a2480ca85150e0cdc54448ff8ada428a47ecaf30efa2bd21eec5030a0a0f7247dc58314e923c6856928291d71f7447548eda15213ec46b888d0fce23ae127935091d3116485448e788b24fd246bc49702de15bc2b048d589f642a2468c0572d35232e01885889187144485448b1829a597a452cb4f05f50f762558c390d3219cc2bf908d07ba155a44fc66d16f9226e2b390e1279922660ac838e90eb15a4984443190d242dc218483782b25442412d139015e009240ac24529c5203630a87ff8df240023f7c619254e4a023e7c62f0291058e08d81628f8f2f4c3ff47ad885a4e5a0b1c24502c6007cb1e470d88de185a318c5691c6918be7bf926c8c53000478b461b890e14ca215c4870bba464c30d861f0ce610aa2f2cfcb08190b6e16d93d48bbf1abc34e84f8865b0cb48c891ae8b431c443cb87468b1302a40124161a3b605822c3c1691462072451b454bad0e1942299d22b08fd12462bd906a88e73cdc41688371d9910ae37c8746881b000471743cb85e23fdc81743699c621eb471a432d8bba09140f742278432424a112cf0904470264730416385a2058c9a1420b865a1c820f6c4ed084506368ef847e82db175c2064109ace6027a06cc16318020b4408b9578807f29d41418ac6800310ac0008183007d02d612287ac814b472428f91ae801f199c71d4001801e168406c842b020e0004052844322e23582052c4050922528c007c0a5001e111406c80b5193e328c2c340b5800208ec1b485dd014a003c13a802b0a66196422283cb2d7a106c2ca88a12cfe05b2052c0d9014a358c019800f088a0f2c000842b020e0364b5e818d236605ac8b881251bda3eeca948155069a147c81e40a580020da42158107014a08ec33b85dd03da086434d86a5268e4a5cacc8747298102961e5800f088a5af41b480010cee1774215810701b2063494191b302d6219c6aa91db08ea458a007c0d90856041c1b48001001e1124239400f8796152c2ef80d906d200046518c9f0796013413a842b020e10143e781090ace4a0c2e6886710d61f7442987d71f3a496c9898223044e08940b584fb0ab6003c052820b1fea0f242c48dec814b38fc05280b5046e407479c872d15863fd458840b5816a3fd454c40b587922efc6f6851f016a2f02052c0a5046e40743e38f38814b2d2c5cc400f87961f7492d816b009a0da4000842b020e0364202867b0416476c3ab875908ea58b48b180a5001e37b22efc00106d247cc33b823b01b232342ee8491080a1f3c2b3928310ce1f7410591db24b611ac23a94c1114205ac5e98711222a3baa2a5c00106d210ac08380d908e7152c8f98c8d08e5152e70f8a2f1ac511ce8f981ed1ab510c62b3854a8003036423980011c161124314400181b2382c000843108e5000606c8e0b000211cc06c85df0856041c2f2866d1ac2387471d81250afe5af40c691b302d637aca948155069a40f22f2c0d90bca177e259842b26d1000606c8d611c6e00043f744738bbe0f2c06c84731c15177e1e585e906d210ac08380d90966177c6ec809919163234ac78d5a8bbf03646ec842b020e03648a38d608797036471b8d1d0796177c22480d91936325c70e8587a506112424884050b0e21a22efc3cb01b2376424385af234603646f58369235e13cc27684e5090e16bc22485dd01b232742ef865903de09143178e148bbf4af42da85df0e1a150435b43cb879603646ec83690856041c06c8c9d2b1d15260ac832f02890da61b4863101b215246ec480b800243aa3fac01326f1161e01588490bb6161c42d45df8bbe4a8a318c63101b238e422485d702111a0634083068c630f2c2b3807101b218c471c47ef890e39aa3f2cd6500e237723e7c4910fbe215443496ba8f5f15fc8a147ad8ce64e823d1c12523751e8611f93148d8b05a45214649a65a53a22cdc723216e152a206d21d0dc10da606c8e3880ff19b403f40e98ae64ce443480e9200a16541b443cb81b2358216dc7e5049e595206cc42b01b2463c0ab803e81b31b142cd80d9088a223a06cc42b007e1034674859b1a3611c423584b30f421b1406c882f009a192416d83cb1ed91e862cd840d0d8a10ac3d0803e8b3710ac01f840d0d8a166c22184451e1210c401c87a2886301342489178881b103421584310f37055c8c7440d8856)) (q (ReplayFast.packedGroup 6 0x5684422891f1293159c7b3491fabc252fa44bcf3712321b7a1e2d16121b21a7419fc0a912790b0e06780b3085a40b405382c3030109e65638aa504f22a3a161c06f0956542c96e864116ae479c220850d18e502ce01e80cf014e19cc1fd80b303ba0784902860d0c16007c0dc91e9067e0e4444b813705fe160cb098f031e7a2b1c55d8ab115ee0f14161944d2881225e1718896867f47a4067867300de06ec25585dd067e409c239c10f2a96471219fc3fb00de12ac04e92dd027a1904321858305fe479c2208f3729b613bc2928f2c814f23440534295852a0cfc9bb429595560d2c55b40cd9a4e563a053c0a70956177406781bb08e60a5406682d5018e0e8a386cacb159a1dc456843a3875e4d1cad08331121d033606782950bba12ac1d7902d05c6029c01e920503c2007c1d188c32172033441081b0874700f40678295205a078400f920508e6029c0dd84ab0e1a03741d187118a621474854470d8bba0ebc9a387110ca60ea4ad094690db21c32388c5dd0eb23dfc3ad946923221c321d1c0cf052a177425583af205a06ec2399347007a078400f891f0ca60e8c1d495a10dc61cec388491f8eb23dfc1d387119c5e160c70a85672ba90a560678473014e12ac2ee934703761c4414a82cf018e47ec48f45a18b42251e1668945a382194a2d0c92b0b4206c24a1c0170c31247e16a95a1002e581a48ec2e5037202dc0f04711819e029c14a8473095617749a382cf23f6035406382d5007a04c43258017225e18641348bd70e2249b2239c2ed08e51d3616682690ca513be79e856d2c710a56053815505290bfeaa6874d067a0d3c5554295807a029c25585dd268e033c054864b08e60a5447082ff021e037217fc0a9007a192c0dd84ab04d249b47bf847928d21b649a69116852b033c054803d0c9611cc25585dd268e043c25580cf015200f4325847318e60bfc14a447385c24cc217fd071240a143a14ac0a7019e02a401e864b052a31cc17f842d03010eb621a853a85ff04bc067813123d212ac2ee814b268e077430a910309ca0c9c4908443106a1b7c79b84732a990a5625585dd268e029c054803d0c9631cc09891e923aa04bc06781bb00ba349c287912f18e61394054814b2a9613bc35b82950dea0c6c30c87350b060eb417f86de875b3cdc2398a89155a0cfc55b42ff923a246214ac5dd03ba0c9c30a8579284d097636f8e2e8427046c0d440a78426177425583af014e0b549a381bb01520ae449e40b7885a02dc10f4213814e12ac2ee934703760b3c15c91fb007a16240e1891e814f0eb4053411d882a3d0a053c4ab0bba4d1c12e803d023a084c10d80a705f60afcb0140a780ae029a08ec03d052a078400f81b901ae04748fe425d895617749a382ff007a0a5412e48c387be336c1d3926c8e1756740f043ad85c60bc406788d1112d008651b8a39149a28ec1d6870b00410ebe1d983af0ca5225e01e821f240a078400f95bd01ae0a0446148218a3e142c85446cb8a3e10ea086d347178a0fc484680b79f1a02da053c0a70a0a0434a7c80fc85ff00f406780a901ae192c7ea42c9949228dc5228a3b0d960bfc1648821103e225c4678f7d148e17048388a4b0f165ae212ec1e1003e06e412e40cf819e38ba4a0c1511bd124fe2c18536882f386c20b92411bf518ce2558632927b47140a1493b89de4f4249cc1d1055d24d68fd84430d32483c85449338c1e1be480c492d9bd621d470e49199232369a439cb6d16ba1e2c5b74843ac7e31646218775182918ce11d86328fdf05446f847cf8fde2edc4218bfd067e2ffa236c0a9007a192c48f825d821e035a067c275153a033c236825d095621cc3e742b39c46359c01594a4852359141488c1f05661df46134873847619dc171869317ca074430c47cf8956177433b934710e61f3a494c4350a791f3e11d8619254e409449482ae84bb033c25585dd0cee4d1c13a8a9d037602b449685ad238a1f3c2558275153a033c49680ad0bba19dc9a3825d0f63085c8fd86f684bb177413a8a9d095619dc9a380cf015a1ec411d8275153a0abc15483ed032e068412e91fb1263465c17d492d815a177433b93470476186495381dd12521f3e13081770f9d24a6108884521c502b62ee8677268e08ec009801f015a02c40ed81e327a2085c10895f117751ec606784ab0bba19dc9a38275153a08ec0dd85eb0b5a471430093e3028e3dfc19882cd107e0844a6b446d8956177433b934704ea2a7411d81bb0152055423685eb04c205dc2d6847924d9033e33b87b102d2033c439823b0c3217ac5f28217239521ce11d85ad03a2404415745eb8bd61862067c7b102d2354406784ab047628cc3198a3706b20cfc526884514711a4e33b82610d251fbe1db8bf9176d1ec601e80a90c96033c25585dd0cee4d1c13a8a9d047606ec319846d0f6212ac11d8633007a177433b934704ea2a740dd88730886043c06e954b09de1adc48e84ab0bba19dc9a38275153a160c28587350eae10ec834805f1f991ec616a82cf20da03548fd82fb0b121c1c0df86190fde0abc07c8a110dce1ec429b492588963872439c10f10e600f406e851f123b159c466cab1151e0d6419f8af7108a2aea439ca8b155e0d6419f8ad9108a2ae2236c0a9007a09d454e823b123e037c06b82810a2210ec00d805f0422076a067d4010476) (q (ReplayFast.packedGroup 6 0x47ec07587990e9903ae31185e90ece19cc05983df033642c49a68115128603ac03641158c3217741f78928821b188c2f480cf014e1d9c3398021016612ac2ee9347037604340d1819507de045439d92cf238a077430a8b16822b19cc9a687c30f7e2d043ac87570fea58b2086c673037612ac08683ef1299043631185e9019e029c3b38673004202cc25585dd268e296c2bf87c32b5e227c28e8b4e816735440b48a4522161eb45248b8d1b3e3b3c78b8e9b0cde001445c883d0b3d008689880210e6a1cec25585dd0ce64d1c06781bb0166043481681e70396052c10481b1025e04c40ba8b170c2a0fbc35b80b705ca0c8c18a854b25d2045422184330a6e13944a7825d852a2402104d02d095617743398797279e1d320f3c79907e20b3410f41cb816615fc0d94187a6ea0b22086c0b300421cd439d8673014e033c25585dd021a15fc0c38197204a1e641ef9205128d061e053814b095617749a380cf037606c40988175162e18541f781dd21d61adc5a08be505ca152c08a8443086614dc272825c822b140c854410d8166008433980cf0956177408681b303561e641668653030e413a086c57f01670084053816907de19cc0dd84ab1299008689886730c3217749a684ab268e029c0678021097202cc0e481cb085a40b4086811505da247208ad07111fd04362ee85e90366296c08640b3897212ac06780a7004219cc2ee934d268e06ec2f4854307ba24c40cb83df07e20fbc8fd80b3168214643fa8b4f0fed02ce0c186230f7223fc7bf875703ce2d3c2e0850d0a061adc35c8937041204540598b0084132af45118aff15fa2bbc52e830d0dca319410440b3822a2b7c5828a5f144a02cc581493794ee045453c493189561774339934703621f0c1d781730a321c0c5a783ef05f50f760538543097212ac06780210ce64d342ee93470d3223fc5a092052152029c25580cf004206ec1f783dc91ff1f0c3dc81971efe0524a9882bf2119150e25c84ab019e029c01086730bba4d1c2f481b303560f7c1f88a5b09aa110c196854289ab1a6449044b98956033c053857f004319cc30c85dd0bca17a46a88169142e29241f78021146212e452184d50a87290c526854304b9135603384b51b8100863b381c9039640b4463891d004241c449b44b98ece0c3447f8a3d0a3e144c2958a3f14825ae426a84b891ff019c6b0489f8f7e1f0c3ac90d68f8b004c3e2487387de12ac2ee9347037621cc36d880d23965682439c3ef095617749a381bb0fea56840a486a10db21b3cb4285370a0a4cfa196c32d1c2916463648f36865b05446f541ad819e40b44228fc9085a40c425585dd268e080c05392dd2a1205d41268265254e1c540d683d3045a0cb48c885650b22110c439889f125a38ea2c8c59111fe24644a089090896358247fc873113f1fbc4a088ff120d21ce79b8f031e7a24c433690a08b2321cc48c889f1c5e16441df8d9f08963c2248cc9191e6d21ce4398e3a929f1b7c79b494d8bba4d1c39d8735238a243caf649319e6e2fec7814187895617740dd9347126221140ba9509028214fc38a82bf030e1fd24a5c5dd0c1a005c09a8b16927f12ac32581491efe243c329833104d118be2558143028e192c827862e926312ac1d78c7092534f8c0a1810d0fe9233661f88cd18921e2c60c48fb8ae638ba466c7850f061df460b489f9c5e20867a7844b1b951e9679b8f032c26227a2c8cb1316ca2d7c3d240b381ca1642053c0b3023602cc0aa80a6879b24a432b436d94d60f3453642d595822c3419e8acc823352fc1b6963b1599029e46880cf014e19cc0598119059e0b540d590ff03650b5608c82cf019e0b544108061043e43aa410c4ab112e170410f882123850b56053811905aa01bc06781bb0bba183406589028b1300f42c443cf94fe0f3c53e48978882144c21e470b97b62f643c08bc689df12ac31f88e6878b0ecc182411991a2046219fcf21045e3cf20f2c1e517022e4a08cc0b302aa033c01e80b3023240b4385421395ae1da456d4119867e1774067803d019602cc053867300de04640f08fc90425046601e801f0372046219fc0b3014e19cc01e80cf067e40b41d983ab074a07740f0860b003e56f417f80d71e6e067429484ee867f53e42ee80cf019602cc053806f058700f4054864b2b6d085661b958318921dbc60b40d58de60852059c8d10165032e255950b204d02ce053806f019e06ec25585dd01660b5416780cb00ba018410f90eb204e183448140cb814e02cc16a806f0376032c17a82c3067e031c06a91c52b420cc45eb42c381960bd405380b305aa01bc0dd85dd07660eac161813101aa2c5c304872117ad0b0e05491c5028d032e059803d019606fc2c440cb814e02cc16780cf00de00f40dd84ab0bba0b0c4709027078a031c065864b12610b0e3398ff9059e033c037803d0586031c06a80cb0c96536c49f42c3859e0b0c339806f037612ac2ee902705aa0fec05491c5002e47d40a38f7f0b06247c23ccf21085611ce2b386308857160c47d8ac705062a3a161c06f09564b74899864129bd02ce06780a700de06ec25585dd016640b4161801900ba4ba403090270c1a11cc8f442c3819e02cc816803d014e19cc1fd806f037612ac2ee82c311c2409c1e2814b01521bd4325842b1faa41c463984e50b06225c466954b08f2) (ReplayFast.packedGroup 6 0x160c5b041cf827a09741968590835b3cf43f78a3b146e0d2c5194113802e177425580cf014e0fbc81680b705ca02cc010811302d2079c47081ad1f85061e38681870f161de458741ad895609a47c7926c830f2c1c3ba8b0a8227005c2ee84ab019e0fbc81680b7062a02cc089846f0c2a1f148fa4113802e177425580cf014e0fbc81680b7062a0c8417280b300423f242f486f923220c140c386531aa206b413440b38166033c0108017032a3f242ee811303e604dc7bf8133162e04643068331062a073c0fc821e86633cf4187c33f03f72a24ad68a9683e7029c0898169016619640678021002e06548168fc9085a0fbc25585dd019607cca7581fb0292004c00f81e3062a0f4c7c688bf0d32144c28d81b083f7052c0cc812d03f60bfc18a81bf039e47ec01241fb9e7a584c61e859083e718340f941138166033c0108017032a3f24053813b02323dfc089413b9e7a1fbc09d8a3b149a07241a78a36822706548168fc90956044c0a2846f29d607ce18281c9033b04640cdc2ff1e7906568388b4f0a321a6209dcf3d0fde047651d8a4d06a628ca089d02d085a12ac2ee80cb022653ac0a38013003e078c18a83d305ae3efc0f8869d21a1044e8168fc9095618340e491e905fe04ec1828f3d03e641c408c40b38bba185c24380170956033c05383ef205a02dc18a832106460b940108fc90bd2020417f8f7f21b2194c14886af0d3a09a43f784f900ba0274097818681033cdc7818f3d0cda01ce5848b070f022b2a00bc0cf014e00842558073023a02cc08980172162066c59990f705e60e8404087f50281005e053802101660c3c25580cf00e6047400b8195033a53ac8e581491efe07ea187cb410a3a14c490290a8833b029c00b80730c1a47a409b80cf016612ac010811d0346385416a8e3b007e1e343bf8ace807f2aec563833d15ed005e05984ab019e029c0108073023a005ca7581dd23962d041d68143028e06747bf891f0fde00fa00bc073016612ac06780a70042047400b81af0a5e145c29684390c7e07ee08c8e3a802f01cc30691e90bba033c06580b30956029c010811d07de05dc09e813b060a07ec18b91fb002d07ee25580cf014e0084039811d016606749028711066102ce03980a7016607ec305929883f702cc25580cf014e0084039811d0682065c82d830f0c1a07ec8f48b41026e0db470a430fa9d607748e582c5029107ee06784ab014e008403980b30682416c2ee860d019647a409b8b75061e252c1cb805f03f60f32187c021061e0db62398d12868302cc25580cf014e0084039811d068206ac1dc86c10a822c6c0a087f516820cb45268a4b149e1da471d43418956033c053802100e604741d2819f07ee0c4c18f81dd0c1a47a409e9117066307a418787ef128215cc689430f9e7a584c06241e9948628e451b83412c2502ce25580a7004201cc0598113066207a4a7581dd239605245a08f7f0232008471d41e98956033c053802100e6047405983310226060c1f781bb0bba17a430680cb23d204dc8e286b91c2a0bfc5a082d506da38ec08c8643061e1b9470586fb077e236455b8a55143e2a7c0f4862686db0db453f43318956008403980a70226052c2ee813123aa2c5c30681dd21d62d0471d81190c7e10f4221892c81db2a243c08a96807f3c0c79e9613007e1c2a059c4ab004201cc08980cf0956029c0108073023a06a40598b4101da53ac8e583ad028e3fd419843ad947628c45228a4d149628cc3c08fb081db033c25580a7004201cc08e860d01da05dc8f4911706630464104c7ef1e7902ce25580cf014e0084039811d036606a41f781bb03ba481430680d502ee47a405991c50a3e14ac37140ed947629340768e14823b0fec6a88169147620b476c8113149a0d3c51b8b4114961e0477e41138c1618243ff81dc81db177419e8353147228cc09e860d162d01ce01080a7019e12ac039811d01da42c40cd81a7063a230c87b40ed823a033c01080ed0296044c39192cf03ba18548f481371c76382c1048f370cda1642089c5dd0c2e11bc067811d014e008403980ed032a068c2558113024e0c340a487f5168238ec47d88cc861b243c38e8331059a20fa076c11d019e029c010807301da06bc297832d171a28ec5248a4b0f163c82076c11d019e029c010807307de177407681270619047606780a7004201cc255811d075a065c82d83dd2b1221ca1eecfc70bba185c30c846f07ba168c18988c287bb1fd49028149121e1c741d08944875b0474053802109560eb481286e703ba18541968a17146e292c97186f9119e464440f86cd147d0eb608e80cf014e008425585dd0c2e11bc1d683b98286051416287f4875b01cc1d7819f07ee0c7c71d832d07710c362559347075e0b2617d84d50a362d3a14ad1cb029108269b5866d1c5d079e2ee83af02ea4b040e5c2cd209e194a08ec0cf0042382c71d8e150b6e38ba08ac4370759043609782ff1c2902ce25588970b8242a44908515064d01ce1fd8d5102d22e3451d882d1d9d008605980210956029c33991b7006604340398057215204946a881690a2228f496b8a451492290c51f84b50239043605980eb80ae00cc8ca40b3804219cc06784ab0bba02cc7ea8321205a0bb405b40b38c4617a406780a70ece19cc01080b3095617749a3810d03360f7c1f888e107de)))) (q (q (ReplayFast.packedGroup 6 0x58d408a41ad82662c2c3b68b0882671e243bb8b0e822b1b7c20b40f9802e091408e84ab0d2609d454e86190b5a17749a381bb022a06b415783e107d22ddc2c180f9026624f207cc4ab268e09d454e80f9169e554c29b40f989564d1c07c84332c1506b6acc80168353159c717413386ca568208ac6990956005c122869304ea2a742ee9347273e044e8fd925905f502ae23780ab002d042e142827b14d1033e57a9009156102ce47e8af681570b4401e84ab2a5202a40ae95fd29de48dc325828129fa53e42888c3909aa453c5b18c34802f3f2c00b40218ace3bdc75f92431e91005e25580cf002e0084019810b022a02cc62d86030c0e19cc1fd9131243602aa059c4ab0042033c2ee8113131a015c62d80b2822712ac0108033022a316c089411580ae521c28e84590875044e0858021002e35440b491312436015c019845900f2073451d8a33146e292c1a5900880f7487c255805701aa00cc03d90a9038203ec2f7410b91a20082059c03307ea42f4a7940ab8ce613bc0e740238956015c06a8ce1120500860108673019e02cc01180aa818f0d241a340b3802e0084301867301561bb437781191a9d02ae00b80210c0a01bc2d681bb1205008600b85ad019e06ec25585dd268e02cc01080ab131a031c1f78169202204dc0cb811d11c206a4ad040ed856638d2063c0cf016602ac2ee84ab131a23bc0108017007a32d40639589035a044a063c0b30042177425580cf015600f465a8137018e26349a38017124602cc01085dd0956033c055803d196a04dc063864b2a1e26344779347002e076c06e801b127626340aa83fb0eae194c390812f2381031e063811c8157008405984ab0bba4d1c00b85ad019e06ec05583ef238a1d5408581bf1682045409991150e421d5c16a80ed067e079c3be878b159d079e5658abf067a2c22076c0ed1c7504560678017037e02ac383805d0b5a0b5c17182e524362d0425581bb0bba4d1c1f780b3238a05a40d48114839738d441082b2822b017425585dd0292152c0cc8114837f042c00b80cf095606ec2ee934707de16b405991c50eaa00843e7812f026623841d181a99efe1d32085c1bb002e16b425585dd268e033c05583ef016647143aa8021010206a43df8757037a445408541bd906a155a0d4c57f02d1042e25585dd268e1efc3ab91d127a102ae01080b3019e00f465a80ab018e0b3c25585dd268e005c2d681bb0e0e0e8c8fd40ab8042033c01e8cb5095617749a380170b5a06ec0df802101561f3ca8780cf007a042c05940ab8042543c067803d196a02cc00b85af12320204055950f007a042e2ee80a9025e238449f40ab829612ac2ee9347002e06a44a784e5015600f432580dd0346042c44f41a9807a052c25585dd268e51a41d7812d0c96253c272810f18e504ee2b388cd0565044e01e84ab0bba4d1c30786f9015224ec06e40cd9596209c58440b3895617749a380170b5a06ec1f781bf0042033400b85ad016640442ee84ab019e0fbc09b8113027304e41a18ab506ba2a1209cca3714660d6452641139e060cb4089411d80264d9a089ca3314920a1451840b387de12ac2ee9347002e16b40dd81bf019a005c089921b03b22d0406783ef004212ac2ee93472a1e04ec0de811d1aa206a405981390c5d04ee066801702262d040678021095617749a3813b037b543c04087bb0eae1802089c0cf019a0fbc01084ab0bba4d1c00b85ad037606fc0898f03065a06f20dfc60f120506f65d88a32819b008400b80cf007a32d406641ad859e1774255898d07ea13c49a3969323f616b40d6892b039616820d6c5dd095626349a3950f059e17748fd83f70e0e02ae055857927a104ee09d81ad06a20d1455b41ad950e0cec544413b947228cc19c8a3a826f40b418d80b682272ee40fd8a3b069628da040cf371e063cf4040866d29862b2c549828314f5033625585dd268e16b40dd91c5246e11b2059c4ab0bba4d1c2d681bb238a05d4a84875527c6050c7bf830d0026007c0598b4103a2404414887bb1e42082419f8b1f16760a2459840b383b60c8c18d82910f76082419f83291e79029e28f90a8804312ac2ee9347002e16b40dd85e90c26296c4814017802e00cc01080a7019e03340598113037a03ac0df8057026e2f94a758b41095603542dd84ef02760b14a0640b3814e033400b80330042033c05981e3027e06f40d641cf82320cc20d6c03309de073c01981ad22a207ca09fc05708b201dc28e88c48167029c00b8033037a008400b80cd014e18348f4860b0956015c01980b3027e1bd20e7d15107f504ee08c813a827f454496b8d51027e07a2066c01700ae029c066813717ca044c30c41378066086c18b80748227015c01981c923290336255801700ae03540198021014e033c2ee81130c324a9c0f1801f0bd605a406681e7127d044e00b80330042029c06784ab0166086c09b8113037b45440b4413787f6230c5e24113837a086c1018033095617743ca830d022645446a885830b0e28ec51c83370f49044e79e87ef2b2902ce0758017804202cc06784ab0226182437c900123d2182c32c8723002e3f240e7814b026e09742c841f99476292c3ba8a4e839f029c01080cf002e3f2405981130c1612ac30486f9200206b481691e9222e19643918195039e07cc0d490f71faa145c5a741f39aa2) (ReplayFast.packedGroup 6 0x12ac02b813f00660914a8c80d503764fd485481950c32061432082791e4104fe0108033002e091401180b51ff204fc0f141958e821ce4a7341858c3218fc10a413b98b60082097c03300f7015c22c8fec804706ec01085ad006601ec01141118ad2252207ac4ab00ae035422c8699291503ae075802081970a1c790406d822201b49ec8f9480f7008400b807b0066015c845860f08de12ac06a85dd08b21a6408990a90a064f443ad820a80f7008417182e50066015c84584ab01aa116403d407380e6032c3c2878b1619032e566877d159d02de18d8814815b00ac0168d54814f12ac34c8c390225008601080a7002e09140dd85dd23d2032c29f854107de47149e889148157441caf096390f1a2c3a053c021037612ac2ee82750cee468454e93470b5a240a010c017048a12ac2ee80a70e72183c304873f00420ddc3f581dd059a194c18d829b043d008600b8245014e183c39f860908de12ac2ee802125823fd41d78633205a0a52010c4ab0bba029c3049347002e183c39c874108de09140dd82cd015a0fbc35b80210a0602ac216902d07a64ba421d851f0f8a138a055c46f239643ac36584e2804302b400b8245014e1d04307873f01c618240558487016e061c79080af00422bcc5638287151d038e7fc870503b902de00b80a70e8212ac2ee8609268e1ce40dd80ad07de1adc307846f048a038c05b81dd239643ac1c18503087655f427140e3802e029c3a084ab0bba18249a387390376122c05683ef0d6e0b3439f860f048a17a440a90311faa06cc0a58503181a14dc22184e5030e1b7c1b440af90423d9a056c5dd014e18242558653059a4d1c00b873f0c1e1ce43a080ab090e11bc0dd85e50c4609d4a7f8261153a3fc48fd893505f61adc0718507015e10ec271851f0a4e465c0b9818700422b1c57a8af915ca0c2c1cc868e814f02ac243801709561774053806f0ce619dc05682d3059603d41ba80cb025e18fc1d387eb23f61abc27c889714c904be2ee80a70cee005c05680f506c20dd4165860500de11bc12284ab016e472c0a340f5814e19cc056801705960b4c302867700de02ac2438245037603d437786430c7e3fd41c5812f205a24d40ac81850b0604ea0c2c569004104ee5528137951e088455d412f8dde12ac8758fdf0882141428182fb0eb61ada07ac0a70ce602b400b82cb0c0a19dc037846f048a12ac2ee80b7239643ac06a80f50b06225c2e08641025e5244a44412f86d6068c0cc9197076a0bea07ac0a70c0a005c12285dd095601bc33b80ad059602dc3398ff90156121c24585e9123e3c84097842b01ea0082097c017048a029c33b80ad0bba12ac03782cb016e181487580d502b20e2c0d781b32b5e0eac16440ad814e181433b867300de005c12284ab0bba077481680ad06360ff405b8ff502b20e32056c0a7002e0914339838f025e02b42c1412f8bba12ac053806f0cee181400b824503ba19cc1c48ff5016e0b940ca902d25d202ac243848b0bd2073c48f94d91e42470407a802104f103d64108368816f40b4216821f1f1a07c432b40ad82b2005a053c0ab08de005c12284ab0bba4d1c30c85ad014e0ae416581c703b202b41b08375131a1c3c8fd8025016e03d409787eb07fa1abc0ff8a65022b067c0a2410b82162a0a07ac4ab268e0fa41f38b770b061fac35781ff0a6e03d499f960a816f17749a382cd0e42189417d40ad802e091430c80a703b2071c0e882cb0572165425585dd268e121c245846f015a02dc0978ff51ff2045409b8935075e1d6c2fe41378b0604ec0768631119904be3ab875927a247ec01280af09be229208ac5dd002e0914237848b090e18642ca80a7059607440e381d9015a02dc7fa80fd82b20e2a067d3bd150609dc1428aa8816f0ae42559347059a194c39980b7019e1efc3dd852b0a2a044c21d83a921d9033e2c18ff92cd611e205bc0b70f7e32dc3dd40b79ff202ca056c017048a186449c80a7802e091430c8595095617749a3848709160cd405683ef014e04dc81680b7071e0e241728323064202cc38e812f11c244542a586f7086a033c52b8ad9158a2b5c51081852595033e24584871c5e24946b040b38f7606fa053c48b015602b41f78017048a18642ca84ab0bba4d1c243846f023a02cc053898d01fa033c1f28757126a4f4428184e309ca0452085c10b14f609dc55440cf87aa0cd42c18473019d03f62ee84ab014e263424580b3002e091408e83ef0c3216b42ca9347090e11bc16680fd07ca0bec0de81130a0a147c0d441bd87de0f9417d91fb048a047430c87b90a1e14140d4c4e3246903f62c18b77035a072a053c0ad002e091408e83ef0c3212ac2ee934708de0e3c1c4832b025e0cbc47093d10e9a3fd407e91fb0352140c05384e2835306f48e840fda10e1e7419385030a46138a059c017048a047424583ef0c3216b42ca84ab0bba4d1c24381cf07ae0f8c1f5902301fa3fd41c681a5126a03b40d480b281fb12ac9a382cd0c9a0bec8fd81e708664a7c0b980fc835b06b405941e9960e2c2c3b48b0883cf12ac08941cf802e091444c41bf8522072a07ccac715e61de457c40ad802e091430c84ab0bba4d1c13a8a9d01f218cc05687b081f309d454e8017048a18642ca84ab0bba4d1c055848709161a4c07c84e5230e135c5a78837055e0f840898443022b)) (q (ReplayFast.packedGroup 6 0x48e05a8f20815b09b48148187010240c47f88aa914f6033c09382930926289c05694bd00ce367a08ac159028903f66088c2d0eea30ba075c5691085032e71d823b002e008481480cb2b121b9c07e92a701d503f601080cb0dce0f9cac480172052406407dc71501d503b65258a490ee2293a075c13301ab069408a40cb802e0084814823b0196061a034c11b00d1032e81896191fe102d672080b52ad9031e79b80011c2502d63328e4081674ef40598fad041902ce565827d155102be874812280433f2c0108060810319b43308f1e80db00cc902919a80c3103471340219f96316c00b806d00420184040822d047655c41db80af1e423d9c7b88e851b96124c332804505b502be09981ad14e2067c075832c8103005c036802100c2530430c85950b5e020435280d5003202bc1018b1b016633046a08d2904f631f2059d571026606940cf8140815f0ba417a83f705f2005c13982a8810318642d394c1004201b400b80811f920f6c07d4081802e01b401080612ae202047e394b102163c8478181ad018e0b1409c408180420fb41ed91fb0c32169c2d785952982005c03680612ae20aa49788897087a110c09980ec80c33fe45bb869f0b5a1864065823b00c23f1c7e485c5240a02ca010c0210dda1bbc1488d4e8043316c010407b866611fa030c061019604bc38284590d3e3e049fa40618066073403d4021810201b401080b5002e08ec8168763039a032c2f49071021a07d40308897015d0086040823b002e09b4036802101fa01cc7908f671ee23a143328253155103f606580170bd23fe490280fd021a02bc08ec7630eba0b8c34e9022815f0474057410d832a4722057cff9015e061429881b1021a06ca08ec56901f103f628a852b0875032e23596828043008405ac0731c75008604081d70b5a16bc2ca806d002e17a4811832505ce0b8c3b182c303960084086832d2c4100860c181b10a4214ac01081850e5a2462040c0cb0c3216b40368081016a1c140e88073061d02d630c806d019602042d685a72982005c08e8073016a48e407e411d8196005c790826d021503f6811829505ca2eaa065c6190b5a169c2d794c1002e4f4c06582170e0a03ec17980fd05223fbc15540fd8c3216540e540cb8c3216b4a87806d002e0a9ca1f80cb05c60ea481182911e7a1f3cb0a82d68197005c30c82a7287e16b408e81d28167110428c843c80db02cc0368f311922000464a406d826e0f5c12280b301fa032c03685ef006618640e08794835b06940d6406d826e0f8c12280b301fa032c1eb806d006645b209bc2451e6202cc30c85ad002e04dc38281d1071248e40ec4137848a3cc405986190b5a04dc171902300e6050a09bcf310166005c3b1813703b30a440a1ce2d000238d209bc24501fa032c01986190b5a408ca0f801b2335032e30c801727e616b42d78b1d08c607ec56c8ad501962b145bb9571026e2b4c0008f6481971e1406540fd848a186400b8f310b5a0f9c07e814303a222620a1c76307ce050c0e9c2911c75050e1f395cf023b566c81140b39e6202cc12286192982035402b86ef05f20bd479885ad0b4e005c0a181e704e2047414a41438dde1bb41f38291195502ce12286190b5a169ca6080170286477c0e9826d01660f8c1eb91fb03b20472059c1d3016507667c08b830ded074e0a182450c3216b48ef85a72982005c1f380fd01f620dcae781d905964bc413991fb0882137c3254143802e0914a60861903a60a5c1eb826d07c647ecab885ad0b4e543c08e8f810dee110426f8286823b005cab882450c3216b45bb950f02163c840d6819f034a050c0a282c502390a5e0e980b3848a18642d685a70b5e530400b80b305e20b8c2e2902304da0a5c473902c852f165414a91ab0712076403d8073039502ce12286190b5a169c2d785952982005c3b1826d052a3e0438288e701650a560858f21052215a481180f905ca1454295922e83a709141f381d301fb0f9c30c80fd054e0744195838881fb0f9c1d480fc83a7091430c85ad0b4e543ca60801701f60a54ae740fb8382085c7c0821103a603ec45f42958ec609cc97882e5117e140c143d6b10d6d04ce1438133160e1dcc585428795f22bd43b88af2850b11d4b42410588960412075c1550699004e00980ea84ff1bcc1c9427b88962eb2110c2ed044109e6256890a84ef15ec430401580660052134c7671e55088617b92b684270be4109421589261284739421385ea09a42cb420d84fe2a7a104d36b26f61484104419996821fd49b5814702920664104d5d50f1e1ddc56841ff8ace3cda0fdc13f08c62a2a0f9c2451019079e17482f9043d078e34f86ad0e8d073e0198ff91fe248141928074838f122cb4441bd837a4f420dfc1071dcd06f6019821b038220942f741bb8a621c0c8b640179f96005a0d4c0330419068e377871b0d6e137426c853881d7137c05b4017802e03aa0cac525235d061656c8aaf15b62b14384876f052d04fe22191c9163904ee1098ad8826f2b6456b8ad50efa3d72075c5e51c4d02de07d8508816b3fe45bb87ce804726343a6402194c62ad451587f315c5005e09d8017004602d401082450b06044407580b7027e086483383fd154a0e8409b413f848a077425b91cb204a0d841ba94eb028d03ae0108459002e008c05a813b0222160c01080eb0432) (q (ReplayFast.packedGroup 6 0x13ac5f691b2819f457c36e839481970f941ec80a6816b056c05492ac81671be428587b90e32068c23f40a584da2fba051c7e7164101a63a58fdd0b6210a2010c0b5002e008403480a30ea202ca010c0a30ea2005c3b38021205215a457c40a3814a028a059c5690165008611d847b0041031e2439499231a1692052c0210ada0294063801700d102ce3b380b2818f0084063856d014b029457940c78042005c3308d4b060d02d6052802080db00ac22594bc8043032c2b8806d00421d9c00b858301b23cdc1e080b501aa031c1fd814f0e5a033cb068c19091621e4441902910a6200c60d963f0ea21b3c3a386f9091e039473f84ad1eae03acb488dc481d7111c97e855b2a4103960b79520819f0f042b887670e5a306481480cf183503562aa80d4816b032c03680210ece160c00b80b50aaa386a071c16f21824804a9040b58ae21d9c7838f470cc60f1c3a880b481b3369406ac06d1c5d033e3a88e32819700840368ef081035ad43ae871b08fd01b6036866d0ada00843b3858315e501b601087670b0601b404040c787f620b460a40818ada2bca036c0210ece160c2b680170cc20204063806d1c1e3b4c24580cb1e060fec416872d183240a407586cf0e8e1be425680011e29032e24582492cc231a474f80051b4501b6330856d0926032c046806d019e15543f240cf8ada124c0658767270604144348595216e033c245824116522ce4099951b2bce03e2067c7271c2d01b6038808d092615b411f80cf0fca122cb30806d277d033e11f856d0ece04142ca8619205238e49df837d01f1032e700848b048248cc0448037029621f474940c78cc2124c2b687671c423b8c786848b263609049198db301122ce401b814b01f23abc4898bd3076e040c89240818cc215b406380cb1c1e3994769816f2526368c63380811e05032e330856d0ece032c20186610ada033c06c80d52636377470b816f0103053c040820081b3124c2b6938310d2219c85b87dd21821c9c73440d5892615b46d48d651ade0f040a7848b048205bc3e38190819f124c11f80d5019e4c6c71c40d58926112c9c1810510ce16543ee861921821c8c6ee931d2cc23932067cd65091659846c1814d10f9032e20184931c02122c98d8241043a4e0c434842723d5031e249856d1ce238847718f0d02de4c6c6d990f90fc620041008f9f1e52598475740b3988e55c4814811d1199020643d960c80ff100c03ac663093e0e72010c075004255bc717407580fe01d4059856d0176591a03fc0750ada02cc24f875100421d9c00b80810ec650fc0bd90470cc2000403f886f111650847928f311c31026e22c83c281030204059407580ea02cc330875100421d9c00b8fcb018e356404d8b0a818f3f2ca62407580ea02cc3308fcb018e381422584bf10d221249da84e5278a56a46f040c79f9608ec0108065016619842b687510ece005c70e802b089612fc434886f1092222c20d85950c321c8c81481e30f22311c61783b708c60aac978827880eb02cc010801700ea3cc433085e91a3a1d443b38245018e35640288b0b0ec640a4a60963680eb019479880b30cc217a468e80751c0a00ac22584bf10d2212420d8595278a058c6f0407580421d9c00b83e70f4201d4a1f86ed2a1604fc23180fc81371d8ca1f817b0135031e0388c7500e902ce00b8fcb1c7101d63d0825f04b608fc1f382af273e08448d280591142530437b87390c4901b634a8d82804302cc03a8021018e01b433187510b961d9c00b8f311e6e0efc065943f0612308a065cbf12ae22fa2010c0b30ece324c010406d8ece01b2063c0b30ece005c69e8020816b311cab88c1481671d9c2f48d1d004102be201816c8147005c7b240818cc2533a03ac76704ea01b654e802080d302040598f1680433f2c0108069006645440a1402180d201b401080af002e40a406795890146036403a80fb2001028e00b80cb016a0084308806d00d200cc8a880d509620adc4994075822e00ccb04406d80d2008403a806d043602bc01980cb002e1af40929151016a033cac490250146038c18880c681c701a401080af066a58ca051c1a506fa40cc1fb896d014501b6019801722a212c40d481f300d901d60658017016a01d406ac0cf03a200843078069015e00cc00b9029030604948a884b112661be419a837d07ae06f43798b071566289c57380ed01ce1d4a03ac0170042184403480af006640a4067902503b6006c03a81a70265033e0108069015e005c8148186815f02bc81881ce815f00cc30894c31fe23fe405740b5810238ba059c6631ec902b63148f1080d3032c01080ad00d20914308801704da40a405a80cf030e1b3c8188ff11ff21d1c05981270e2e08247814069815a032c00b826d004240a405a8069019f1b9cac48133034a067c8b04069830e40c47f88ff9019e0b8c0348f03108a0972056c0cb002e008405682450c2209b481480b501aa1b9c812958901ca38ba06ac1870d9e40c43a380b30e2e1c540cc8f02815b032c00b826d004240a405691af021a02940f781331e42042c0f39198815b032c00b8021205202b42ca92a701c602d40c381332b12035205ac26d1e4202d47b340e38d9e038a056c26d205238bc05686e7204a562409180e5830604cc04081a5033e069c1888b07156629245308a2701ca1d4a056c26d015a) (ReplayFast.packedGroup 6 0x53c2b5816f05ba5afa02ac0eb006a4544075806101d201bc22f81250afe0a3401a87a32b9a015402988f502ee0c040a140eb81e655bc0798d1b00c203cc07480eb0d1103ce0798c5b025d03ce7a18e2f01e6346c04c40f381e6346c71740f380c21a240748e2f01d701bc0ab802f214a11ac2388083204e03ca074c68d002e1a2a030c0e900420182074c0eb01d23c72075c127236a0184075866d01d2049c0a980eb01d20004714415391a6067a075c127199a38c4074c127199a03a4093803501d645440008e0681d73c5c074c12701d60184118845f01d103ae0938035228e45446eb80eb1c4903a624980e8824f061478e815300c206140938767213a1d240308667213a56e4781419f8ece1d2479c872d161106160c28153033e049a0c2c12700c242740c241cb8e923112093ce0b1c6e387468a815300c215b409341858ece1d240a987290cda2c220a9cf171ec6054c84e818482a7072c0a98dd683973d8c03084a11c36100c0dec6690e5206c20c2c0610cd23cdc3958767030906c692e88a324dd06be3a4885f0e8506964b686d92b8d06460008f5a822305640d740a58ace111498440618046346c030409b8cca3d32030ce3b00c2008c7058e2f0afe005c04d8e390cca37642b380a4819f000479f40b38fce4d3a025cda11e32159c24985451e16112c9c1802b10d24e3401c884901fe46cc9da95b31d39008e00f8f1d004606c4025801f1e4206940008f1109120442011c01f1cc2012c0d8801f004602cc0d484512736139445a85951d9e2a8c0678fd91f8a052c11692270a9a2f3402288792c3a368a067c04b0362007c228939b09ca06440a6889b2a4e343406741918912488c74d40b38096008c0d8801f1d9a397c0598f0f1cbe05bc250856b09121144911939b1d3213940a6854d2d9221e4004924d032212ac78d40b3880a02ca0d6c4fb0345012e00f81ad009506ce01792468097007c011804b1e2e3b3c0d981bd1cb65b6cb368009026d06f6201856728463c7a0d9c56703663c24112816f2526367a0d9c1a309f63c241128403092606ae0b785d524cd068e02b88e88323397c59087e70b96024a024c4a10ad64ee402488790b9e5a62025c1ab034501260b793b9029e21e444187dd110a5a6440191f90092024c2b185d30322012c975839f0775068e011801f1d9a3c1c78784030132397c059c16f09324c1492d40238362007c7908023036502b6941886920c642dc2b3854f0862052c2729077271e08b489b4023807602b4228939b091222d427980b31e2e159c2bf8a9d0046068c78f41b3803e06cc7848f17037a0706201954e837b112c6cf41b3803e06c478b9333035106c600f8e0a834719740d141ad81323c220d5c01f0353000478841a78de210fa0d2c01f1e2d068e4f79422832b15bc0d3411d813235aa086d237296a54a2031c2ef05da018c37e40079066228c003880e803f007c086811d1e95029612980a4823b0264086811d0926159c0ca81a3034a35b472c9383000a21a44388e4b1bb6212440193b509ca55040ea8f38834b159c77c816f2526371a0d1c10d105e065408e810d02da116402b81a3216e38dc0d2845900ae159c77c816f0352591c4768f6c835305bc4338871249a200c23593df2ca63ce20d3c35b2c8d069676095051df1068e4348887279a3be4a8e88d511ad065608e8099021a065471b8e810072159c6e3802b08962f249c68419236657147604195832a0474086819fa66605b20cac10d1c6d03ce092857f238e06ac0d983df227245b437a80f30bdd04767b1810d823a04320c2c7491611043600f810d1e85050e29e81850a7504360a180990219050e00f8f43032a02640a19333033e39f2051c4030145067e2508ef102de067a051c0a32d7d06560ca8f52833f45dc3224199a14e21420cac099010a39f20c2c4d7016d050e08e8e2e824705540d5401f8286048c00f816d80023d620a1c14300761224091801f0926114463b88b527361b74272816d030a103c7b78ec101660534b2f8e80830b007c0a18451273613940bdcfd90296226a0b6c14308a24e6c45a86dd007612240918d3b003e05b4a8e8f6f0afe02cc011c451273622d436e84ed091216a4011416d88a24e6c2728c7711a63ce444d81511d8105161be81408287048c71b40038006192209cd4831ce904de2ea864881a3236c59b80d0825f00047134127a9063762091c01f023b19ac48d84930ace1fea08bcb632812411a08ad237040d04462288041084a108c2d880b281fb015c26d84d7118a009200fcf63003e03f4717956f021b3704b528e7c8047084c35b84ab21761d5c37c80230f7d02cea858d270165042e84c8556820b127cb6085f081fb007c6668e2e81f705dc195811481d7013480d8dd6803f007c717848901d6114491188b5273613cc7b38d371a723bc46e08ebb0166040c0a68e7d008a48b2059c4ad00ba2d8c8f3850f0a1614442c580b304ad03ae7178f531de212242ea95372a55007e717801f2aa23bc469c8d3708be460463b80cf0f3e139407540cf891251bc276949926ba033a07cc45f116a3f140e690d4803f38bc8c080650826117c45a8fc5045a007c29481cd00f903b60b7952481d73d4c75d8e7d01cb0134b6440d982222bca00fcad515262c1c22688590c424b8c57d81d71565004e00f801281ab))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfa036c217016a017c2018a9d00da12bc7e08471056a196409b406d842e049c02f8217016a08942258fc1231e08e4235814b00da056c2b393091d8501b601580010896125432e947b00da4bec434886b0b2a13ac85b87d72a2e02740b5815b03ea041c9dc8ea282a7000408382b11d7102d62598153002e02d474081c100bd02d62598153002e085c02f844b042602d43cd825c84e3077c748425d9df20ac476042578002041c1588eb6816b00dc022844b250621a405a886a8427017c24b82170896100c109822504ae3a3c12dc28b2365095e015844b0562519c66b8cd904a908963cd82168427056c95d846f1fb605ac2b3929282a7017c0a982131d05054e10b805f089601143cd8153044a4a0c434886b10921f5c8d9821d1d250896022844b1901054e02f844b02a64a0a10ec0372101085e02f82170966005c71b81c18896070210dd1d910d1085e02f8e39042712542b380bb2705080605d927883a700ec24484ab08a2075445a8c390401069e37981a683531964330802280bf017c0d481d300be3c220e9c05f03a607ec22891e729ca12cc00b92dd0c82008c3b380d9021a3c72106c68900461d9c06c41fb88a20f0a0e9c05f03a639840fd8e0b15d23c0c24b84b3002e3c7408686971d9d07ee70584b3002e3c7408688d31e061cc4364969d120d074e02f81d31c1607ec7e242098cb2008a0fdc4b30d1208b40118f1f0d8e3c720e9ce0b048e3f12086c4b30cb2199c011405f80be04340e94125829e049402441858fba06120e9c0011b710436086805f03f6358457492871b92081c6d381d31b21081e25980171b8d08068af85b1072907ee6b08ae91ac246c40fd41ff921a36240a68d7683f74a1cb4f8567092a532c25e8869216e07ec228939b09ca07fc6c4814d293507fe0a8889a83f735dc6b993b91b0107ce3ee8d91030b05bc0c2969883df1f7412c942f2a0107b61158d6c830b11949a8413f9872073a02fc10d293a043402f8185027e2a740f681ef08a22d8c27d88e102d6159c0f993c083df2a742288b630a0612b4a8584950ace38dc243823f039e07bc210865909ca466425e861f0b3621a20f7c487039e47720f6c4b303de197415294e503da35443af86c883eb19749e6886f10ce22dc44282c709f6023a0f7d4e503da35440b481ef1c6d07ce4338885011d07be22884ad090e2d8c281950b039e108428585671485073e24385ab039d07b631194a080f7436438f807a830b52740c241e39aa205a452641d588a207b20c2c1d50cba06120eac1d5027d06160c28dd883ab11448e48e36827f1254259813f03aa19740f78fc5045a08f40f1928703df04fc0ea92891c4d078e0838401179a1a5cad141d987ce05d4a6996e5253e541c00c949083ab12cc0ea8d79250e075471b8449080a175c64e93270cb20c1a0eace2723623d6209fc13f03a2000473a84950cba041c0a9941083a34a1c097413f83a200040b68e75020e12cc09f946702a7219c3ee815283a300040e891b11c4d07469438e28839f477c299405f821a017ca4e8e3880bf017ca00810d02b30004a4e8e26824b1ca433386c881f7005c0b640a78926159c478408f8926159c2b0405f821a04940e78e390966005c02f81251c6e000454e808f0cb2199c7138e3b07e615fcad88a9d08a2155c39180fb014e385207dc5670baa010424b8233122620ac94e88ab09ca4cdc2fd40a7814e1cdc39e85a922be471489d85032655023e0008e27008a125c9e6886910ce418c3ee8ba1011e38540b584ab08a230e40ac80a70b5216c48e2893d0a9255fa053c451008253fc21280a708de03ea0e7c1e30219017e092805f03a207640e78045000238ac71e92072d4237ba0e7c4b30303005c71b405f824a38e4092812f024a078c0ea8dfd08a237ac64b8c9b244611bcb6281cf09f63854854930f2bfa0cac02f818083ab07546fe41e3824a3762089d4a902250496943812503c65354259800103de041c0f3804503e63d7c44a8eb883e7005c79c8eb7029e43bc92941ef83de3db444a8ec283df1224259801724463b020f3ce79002e39da0f1c1d103aa076677d84b3002e3be20eac0450aea053490141d189663a0c00b8e80839f053c0718048824b124c0928731039e041c200814f0ff2110c86f9278839f073c24481d324463a3a0e7c029039e041c200841d03a1073e0a882330e6217540e741d38aea11443fc41d182061fe4221938d1ce9073e22888b50b2a17ec45488130c390496a6a8489096600040928ed9029a073c9458c771d45073e9118ea4824b535400085d51e5e535425981ff08a24e6c272854d10f23b64b4c8e66821b36bc70e879b021a049470e419f892a197434b4125824a223a0c2c15302ef1f743704153808a09649af412582a6049c2598d790cba049476a918f0e62052c36441258cba12542ba941110d221c48318803231e056c5d08f25024a3a820a9ce6d0cba1254311915b008a4d7cb2b8ede821b04346d74113a46e044a086c10d1c39049e11c884a821b12cc08681771e9904360a9879b021a39b40228edf2d8a59b437586671a3e0124793410d9cda057ca07846f021a159c2ea8edf02de5a643fe812682ef005c7a5415380023cfca008f4c824f3e7c7554125abb63e7a086c10d2bf90366074858301b103ce32f954904a622b440d90fc80c3) (ReplayFast.packedGroup 6 0x1f74113824d26764d7a006d3c110d2418c0008107000a1b1c5e695a50e62384c2ca821904ea0f9c11b82270b9230cc5448a6704e62a440f583911011002e0068575000600040058f151cf2520c7af400b80020034001800b1e26065473b400b80020034001800b1cea15d49e08869216e42bc244940f29063c0a006d49d001704bc001c0050006031c04540038006031c0024003801600340018005006e3c8c0cf8b6927963a1c053c86702de23aa01bc00d006e12cc0d440378016003401b408b8016000c77c400d800a022c71c80050116002c6fe80050116002c03880031c6e376400284530b4a139490496352451002e8da8004800717a4001810d006d000e0018005011638e2001c00508a6015c006808b23fe017c2ca80ff043219742e784930ace4f04434886720c617d400181ef1ba1000e392872f0b9e19742b393c110de22dc31a8871100621a43f48867000a3f9c0c2800318fe373ca80814d0812002c2038193017e1f4440e8b548117114c45a918d2735017e02b845322f500de259820c801b2da4002c037000a00346d74037806e00040068db8800f093c0038fa6806f114400680a7000a017c3358d61116a165408e400d806e00340454037806e00340974037806e0034002805f014e5a946ec4037817a0034053800500be19ac22891e70926159c9e485b510d221bc43388b7110a045c12686371c7219042ea8036817b110c8f385b5001a001402f80a70cd609d42f484b30926159c9e6886910de219c83188b7110a045c12686371c72190401182310baa45f2056cdfd19763762006c0050002003479f80ad092e003400080e711a63cbc2b380bc81cf0234006800500be00040538401027102b600680011cea55bc006800500be0004053866b0bd21004574855d017a3cba006c0a7000a017cb52800d015a001473640ad801a039c002805f15d2044c053866b0e6202b2073c44301cd04763278fa68227001402f80a717ce399a006c00500be029c33592dd049a4f342ea88690c92204400640d1846a0342073d39b09ca001402f80a70cd605ea068d64d029e42ca057cfa724de1b0c3d99335036e02ba05ec0a7000a017c335933910d242dc83180d0816b019c50b40af91ca16e2053c001014e3d647e580011c4e029e0538dc7014e02bc002805f1d02125c0cf81771961029eb4680a6815f029c05a80af1a3a001402f81d3091200ec02e84ad2a16347413a84b30d12007c3b3808108a2075445a91e72736457c8d4850f281e1be47e38290816b38dc057c00500be09d405384b3002e07ea053c0a7000a3d2a053cfcb0117001470e403792364cb2002c0af0ace02f4a4181890886039c094811d017a001409b8413096602d4053823d163a37246c88c7509561a6492688792a0a35fc01b8167011611bc0548112831302f40c48be7015d062605380b501ce04740028d91056255546bf411d800a3582073c0bd01ce404c057c0af000a371a05ec0af000a12cc08e8005016a029c05e81891ad6070611e910d002231b20c4c0bd01ce029c05a8005026e02bc2018d951b9a124caaa8d830baa11a2002c005031202bc24b844b033e34ca0c4c44b000a062420184930821067e13a84b30cb219b400f4189815e00142598275105d054e0c48a1a826f054c05781371b8d054e2b380bb2781047613a811c815f02bc259801702a502be0cf8665015d067e0cf8da5014d054e0a98dc8833f35840a9c1371f9612cc0364137800a112c201849504364e02053c00500be029c2b382071b4e124c39884030baa08cc92e929d1146219c2fd84152505029e05e80e7016a001402f80a71b2204dc24981531b9a36a463d8c79024a35ba0a9c403033e50444338153030a13820a9c18502a5067e32e81ec82a7067c6b6413780be001405a80e7017a36442ba80a70bd20904245917f03fe124c09b86bf2b26226c32c887c826f35ac0f9916f1afd03de0c28866814f000443680a701ee04dc6de819f1b7504de05385750806551c09b8dcd2b2617543988493253904de470816b0806125409b844316c613ec2eb9266826f104c0cf862a81ef029c0008241091645fc9198089002203dc6de8d7b024f43c48b740f7814e100c25688e125ba05ac098847f0b9a163c8f38441088613ec15894fb24cd029e2018d95020e175c878932d10ce221c05340e7817a1e6c05a40bd800a358205ac0051b3d012e3448022800b012c10b800500be02d4259809908962a8c249938310d2219c42487dd2366020c05e90c11d11020e01b815b283203dc04140b58966012c10b800500be2a8c22584b3002e124c9c18867112a43c476982b11d3d012e10b800500be00ac22584b301ce0264249804b021a12ec97d886910d613ac42487d7016a02f46628cc304a902d622580b5008a0872025c05f082612cc02540e78f52085a05ec1df1c8902d6259822280db005c71c4005816a017c015844b080612cc000806d000a005c83d9401221a34c469a816b0086124c2b3928310d2219c43588490bb6216c44287d7083217642b0936109d2139c43180e710ee1402002c06d042e02d402f844b096608940028107107249e443380bd246600dc8788152817b000405e8f5e800b001424982410916022447084ad080604c423f85cd0ace548c9c140058896124caa38005040209c2002cec5000a)) (q (ReplayFast.packedGroup 6 0x3aea09cc0011a7d04de0008f62825f00046e1412980023d52092c0011ed504760008ef2822f000475e411380023c1a086c0011b59041e0008f4481fb00047a140fb80023b7207bc0011d5103d60008cd281e300046be40eb800237a2073c0011d7d03660008cd481a3000474640cf80023342063c0011d3102fe0008ecc817b000478b40bb80023702057c0011de102b60008f66814f000469c40a580023d5a04dc0011d65023e0008db680db0004712405f80023c3a02bc0011a55014e0008d8e809f00046ce403780023822007c0011c5d002e0008e7e800b000472a40039cfa0006259800f002e002c71c800b0966003c00b800500063a0c00081b31eb5002e2598005001600dcb4884b3000a013c13a80550cca002c24a80031cae02eca08403789660014027827500aa19940058495001e005c01b80511bfa0004a088e2710d2116425690b727f254144658dea809f002c007800500a6122c98d804f214a06cc0a58f11014a506474d4053800a210401b404f801e000c00280372636398201bc0031bb1002e0028037015e06cc0054037806e000e0078057048e45fc047805f00a612cc00780170006013c7614003811e003c02f827500a612cc00b8003013601b202fc053000a12cc007801700ae4c6c78f405780ae014e02f8053011e000c0ca8f0880a7014c02fc403011e08ac02f408f800a12cc04780550816003a047c00f1f960014019821904762e8c083880b2335013e24b804e80a70014029800e80db12cc007801700063c342ba84b3001e005c00180051c424f34017816f10e2200ca4793df1e51017e07b93ca80af12cc036800e80a74c6c057400f801e015a027c4eb1161003e027800f033e029c9e5404f801e12cc002827500aa02b2007c00f1e3a014c0c18005009e003c047823917464e44427825680af013c00284b31a2a003c740405380be001405e8053213a015a029c237000a0864019800f1a3a32946ff82272336006400d80532922507c38940bd800a017c04780150f36116408340ad801e3be2047c00f1c6d017e007800509660154768404f801e000c7a54037800639b2007c05f009e003c01b810d251e4f2a02fc04f001e12cc002803700aa345476790131cad00de00284b31a2a1e6c041805f011e00145d1803680bf001419a80150886035402f408f800a17cc76c405f81063a3c66b8e4919b2049202bcba3020d003e00284b3009e3454007827500aa02b2007c0051176382c0078005043212cc0278d151bb204bc6fe816f00ae11643e591ff1bd603fc905400f800a086401984b3000645c402f86590cba003c71c8c9d0afe1ebc8b383f311e609840dd81310f821234323405f800a45c4221804f08061754993404f800a017c057804f036602f42b7808e817b00140d984b304ea015400190131ca1013e259800504ea015400181070002013c3d58f2480bf02bc0028003000202f405f810d1d923c149e581b310ce017c72d40bf800a01c405e80031a3e348c76f8e6d024a17cc79340bd800a000c25980eb017a199c7a781570f5d02f60028003096603ac999802f27ca3c9c79f84050baa531c5d040af80063872047c0031669017e2ea9698802b463c11c8014809f15d433580d0806f08e4002918f0be60004002801508860ac475a400b819e000e002800316d2013a001c00100be00dc2598005001601540948003002e188c6ed808b03cd017e002804f16d2023c3358005009e015c22981a70966002c02a81290006022c8ac90a923fe03c42f784ab212e00dc01a8dd10aea4b5c28185110926017c06c8af328de59348af87570c7611bc6e987370415023e00580371cc1013e002812f01f2000473a8037800a013c259800b00aa000c0948037011712ac84b85bd00ae114c0d3808b215100de00184b3006e0602045c0350115013e01b84b301f6000a01bc0370006013c00284ab212e16f402b8453034e42a4259800b00aa04a400b803523fe456407885ef0a064b5c28e810d01b242641ec82d8806f000c02780050956425c2de805708a6069c85484b3001601540948035006e022e24488b5273616c407e839504fd00de001804f095600dc25980050016015401a857511a24b5c08086c4809f013c65d8036809f00040058f10806f12cc002800b00aa04a40018017006a041c2298057095642a40d390970b7a00dc8ff915901e217bc28192d70a3a043406c875907b250e201bc4b3000a002c02a810708a6000c0948017021a074c259800500aa041c02b875f20a63544364400d8cf64a5a005c4b30006005c00594d51c6e000c002800b29aa01c40ac805703461e8c24984fb1bfa37640b793f1011e0024922400b800a527410c800300160af413a8035025e12ac0d196670f964bdc07a85110a2e159c6a8816916fe09845a18aed22962c8a005c005006a45440e84003800200340018005001603e4715400d800200dc0018005001601c40458005001a12cc02a8401020e381c0278e128117001407c800a806f00040058003006e2ba424a84b3000a01c402a84011c0e38a4332964710d221bc8318811116e104c057400b806e002a027c04f2c8d00de35e8004801b1994788400b80060644001816d0006002c0838005199a00040018dd50ace000c0058107000a12cc02a80352782219c0068037000208cc7094037800a) (q (ReplayFast.packedGroup 6 0x58604680830019055e0b684a102ce05ec20180e1a4a205bc25087df110e496c51a81ad00d900360068017094e077c070802902ae3872070c1571d56055c76f891102ae003400b84a703be038462980291ab503860ab800d002e03840b0846108aa36aa070c157001a005c25381df0bba12740268161088611840708d8b0e9e47e40b781c78ad6323a0b0c1e70019055e0b0800d002e129c0ef827f02c2055c00681df002e120c1308b270bba077c00b84a7268e120c23f854120ea071c6f38ccf04b5071e2ee80170906129c01581df23b603843e98847268a106c10185950c2e0d540e380170906077c6ef8de102de12443a2822484c312840b08157001a17740ef8017094e120c1428ddf218205bc2b587e10fc6215c44485630e9e19342da8b2f164e379a0b2c23b0425058600680170906129c0ef81650afa00a40f695eb0886389c00b84a703be17740b0416582ca003413085dd002e120c253847f03be4d1c677825a850b4eec00b42619bfa0596006815703ce110c060415782ae05940ab8d7e82cb00340ef8017094e11849918dea82af059400680170906129c0ef85dd18a615f401495eb03da055c6ae4165801a005c0b281e70886118422a92431b19096e123821282cb003400b84a703be17740f3815788860582006c157001a3d2a014c485289d00360ab8eab001a055c130802902ca15f425381570cfa133c2428e1c82cb055c07e4029801a055c01484a1008a45e412d402981fa00a40b2931108861ed476f425b92223b220b2c9111bed055e0b28ec104b605940068e3705161284015857d052e0a148d9884902ae44f2145c9111df10a162238f5884b7059409b421b80723cd20b2c1650436003412d804520363a6a12dc25b0cfa129c13fc57d099e12146f5425b88064eec12d42718516106a12dc4a104e2377a110c5770441059610d800d04b64eec27584850942129c015827f119215f4265844323660354426884910262fac79e8165227909fe022901b12223b3a12dc21b001a096c13ec0452036382a12dc27d0cfa1284201857d09a2110c12d427d922237f210dc21b02b109c698290c084370034022901b043602f43cd800e8437003414a80650886520414280ae801b00346d7800d1b8e003413e8db9043600346bf421b84360aa413f800d010a00b424284a709d60ac46c3857d20d60aac13842b189d60392155c485217d0aa60068d6084ff086c006827e843702ec006c00d1e9609f4006821b0552315407e42a981fa11840c18e1d090a4e749f58f99267a509c18182a91e0a44847a042a9a73a052c20285d50456574c790829390f2441210dc00d01fa188c14984612622086a149c27d001a03f4149846118a64c446fb4293951a060c70c8d19080a127423095f51c4642d4126d25d10f1089e250816f0ad62f3c93841b18cf24eaa092cc531df1003613e800d024a06c47608c531d3608ac74741b1801a09f4149812503624e740a5848508c2314c99e8ef909d63c74b288f6102de089ca8241b1801a09f41498125055212142308c53267a3e6432c8ecf049a100c24e92d503610aa627593eb045a4e740a5848508c24cf47cc865904563c84394923f110222ac7f042939c6e049414942a78e0614f2092c125151a0a966298dfc824b2a346f58e37024a389a10ccc531be50036006813702b209f410c8055015d0866092822b00bd04962ea9532801b09f410c800f231e08e40a582a5022e4e4c43a9243024a003408e42a582b217cc0c280150886035214ad243015d0a1e0b79538850b12ac14341ab894206ac0b3427d84fa0a1414a82a51b6236646ad8455090a0a5c99e8d8b16e636d2152c4ab08aa358414b82a51b260a1c6c042a5852e367c1158d90852f12142be93b0852b0a549d18c531c0a37dc1158e1e852b115c25582952746314c6f682871bfd0a569d1829398a6382c146c22b1bf90a1613e80bb0956015422c828501f6041c1158112850b0a1408e8117050f49348b74285817a08ac057427d84fa52ec13fd3bb1ac109f65d180ba84f7005c253848303be177413cd09f07960c12139c6590cd2008a138cf210e523e5a130d6a51e1109765b38c3084af406c6f9425584261d52126d3a31dd1090600b84a703be17741208245034d090684f83cb2581066e148819a833f12840ef87dd110a024c2b1824d0e9e067a11ec5dd002e129c0ef93470906249c11f91dd0402069c36b9262846f177400b84a703be4d1c30d92d0846b05bc92687fd27bd08ae127816f0942024c8bb87de844f21eca9c422594c229441448a5484472dcc6f84221878e1ca4aa2421da11e48fa034c6f900d1086e70f94611c79085e1ab8e06842714fc2a093d1254d08368af911e84171f9c049420780aa043200fc6592082007a085d5b1021507be25181ee820b197c0824069808201a20ecccb303b1022e9ae808a803f09d400f420188fa0a120cfc19f24d907fe1728220834f069c96141fb8a7e4caa0facb97002d07ce5d7801683db201400b41eb97ee005a0f3cf9b002d077e33a801683a330e4b63411582aa04520ddc4a3105106de37c8742835309b455241a78906005a0cfc4a7002d000600085ca832b0004637419180023da20c4c0011ec906160008f3683030004719417b800238c20bbc0011de905b60008d5e82cf00046fd41598002) (ReplayFast.packedGroup 6 0x7e011801f030a02bc03081aa81a3007c0c28023017a04a445188a90fba204c06881910239034645781ab04a6173c39880f311ee03440a887dd09460822094c1ab001a0184094402380461ea409b4023803e06140d585cf0376031c0f781510e6217a445188792b16583408980231f8a196467f41ef83de06aa0ddc1ab2a9206ec4514209a43a153c00485590129007e00f8209017a084c02a8f310356128c09785d722d21f9c0cf88d3020d084e6d2811c803f08240d580bd04a60034046815f04da369400f8117029a1a245a2420d82be45aa104c1ab017a17a4006808d048609b43448670840f1f9c938410d821a17cc0894201801a38e20c6c04504a64fea059c259016623e2058c2bf016247140c641ed9dbe0f1c7a741e78cc650920eac00d1dd9074690b8efc839f1184afa41c7850e48048fc41bf8ba2174c95a41ad8fba09649384191801a5afc0c841ab801a06220d1c041041a13b48914195801a3d320bbc00d1e3d05ce341946282db116c88f4163aa92423c857413f87a205da094c1772a920472080c82b01cb094432f88ab10321f247d4828f1f56165462040e18cbe552440b90cc811712840b781c7218100de0a681030441003600680370116033e2539406811f29241c28b088117003401b9287001d01362ea92ae806f003401b82fd2aae116c026808f019e03849cd84ed001a052c9cd84e5273a22d424084a7011a452404580e5281e0402072c14b001a41dc116859501c9040635d8e9081cb03946cb96a51e41023e02680cf01c200dc006845b05fa4e6c27688b5094e023c0808cf91b2e3c8467d8045039e406c7804101801a00dc22d810103ce3be2080c00d08b622d42ca90b5110222ac7678231230903965d28ece811f116c45a939b094e023a070c04d001a00dc17e80cf08b603846ab81e7008a095c6ff40e19c0632146f992d10da608dc2ca84e51bfe378c5d240cf809a003401b845b262237f2026c08d009a052c8a4800d006e0bf4aab845b0902129c0a6814f019e03849ce939b116a41dc27284ed0b2a08b4072940f1e72332c0e740e581ca43043ef90b717d608ac79040e59aea2e946c240e1811a052c8a480cf029a3b5c07081e704460392070c00d046e088c6f640cf829a1284253800d28c24c440808c831be2355486096c50fbe13ec06780e50bba08fc30d81f2819f42dc5f5925109ca10148918b9f1bcd022e09f827a809b003401b82fd2aae116c067800d094e022c988939b09ca05bc90a922710f2220c022804d249a200c6df95391b35022e00684a701c2022c07ac4e501db010489140e1801a1204253867d057a038407285dd23aa4d1c29f8541039e08f4a388be081cb358c4888dec81c315ac0b780e10ffa21e40c790b51be2040c6b340e18fba22140769698819f003401b82fd25a21b4c272946108b6129c045808fac92237c9f5408b8ad605bc913854d009a21e4441924d1006381ca9c8e2c810b057c9ce4037801a00dc02fc4f524a6003a01bc03700be02bc00b800d15d20614024c14f1222038c08b80f5019e012202fc0eb1222059a01bc00d006e12ac228805f02da014c0ca80f1007612249cd88b5029a12840b781d509ca13cc90a8879110a28d427d81d080bf003404581a309f6005c0bd816727e200240d54037802e003401b816d00a604bc04787ed15d2061201bc03701c200348c0801700be06fc05f80850239017e272801700be045c072812880bf00342728489281e017c0c240e1a93a003201bc06d080a00dc00b817b01c2059a0b0c4a12c46067a085c7e7033d032e065810a82ab440479e411598a60152076c5cd044d018e24e804d20ad00de046849d04290036006816101da00dc2be8c53094e06b40ef84832bd6058c08d808d007a018c0ef85dd268e00f40aa80a9294e0454b0491e300f6084c0eb91c50792070c2c985bf02e656da0b1c163189609020d6d4131c6d0586076800d02c200dc629941304fa35820b0c0ed006e15f4253867d099e11c420f800d0236584413a8a9d022b4d1c08a96151efe0b3201bc01701da058401b81ad020e081cb528112835b005c09b81ad08060614006811b0fe2139400b85d50e621284ae9929d114615a41048ba0835b21fc006403781da058402a8017006e05ecb52816c82c30034076968f001d055e242965281db03b40068157243238720abc0fd01db00340ab889501da055c00b8483094e077c2ee847f09222c9c10085b51bfa128486087e110ae2cbc713415782c2055c6fe419f880621920abc0ed094243043ef951f1c6d03b600680ed112a03b46b080170906129c0ef85dd001a0234b4084610062047c0f6948d0aca067c64282191c0658146fa872d077e11fc1008017094e17740ef9347090602a42a081ad044a052c116854f110220ec0ab419f801a581400b84a72d02077c2ee848308c25234416847f0402047c0189347011a06b40a5819e82af0d7c16080dd09ee46440ab91c4844b077c0f99019034d067e0f6856502de067c89641ad8a8202a48a491e3238a1d1c0abc58b0c2d03b60b080ed02ae06b46b18d57045635620d6c1ad04320a346ff41ad88c2129c00681ad1c1a15acb028f39029e08d42648e28835b0034b028403094208ac92e95351e05055e0768d612be60032076c00d011a020c0ab405f829e03b4913804d00bd)))) (q (q (ReplayFast.packedGroup 6 0x4406b4055a11e49ba027c0011d0901260008dd8808b000474040438002395a011c0011cc100362419464801312a488440079c3a111c7134001800e00049dd800902de15ac01184a3001a00040038485011a0114129924b00c21f8c4449317008601242bd81a880933cf4b29826d0306294c61a9039041a578c0a98a9e80870024022802302de492c3f188010ad6001c00093eb08c24e74017822d0296063c07f807700fa010c1018a6f0cb24eac0af804e808b0004003804527d608b4046800d04da00240b7856b0046128c2eb8259154a15ec7909317110e223440887e711c501166cf808d001a09b4004856b00460004045875104b201247904023804605dc004816f00aa020c0428205008a111c0158009001a351c92d806324d21f7c37488bd0b0a212444e84191126139c274859d037e0582042c04500aa002401584471779020e00080832aae0652041c00900aa2444006856b02de43043f1880127be3a9c0008a73000d011602a80830122024c042804500120034003800112225b140e38ec51d7213ec0a5814f094a1154753843b002254f2049c00d00122444763409180aa0024006856b02de43043f1880127be3cec0008157000d020e0418085ad4a0152041c0550012003400380831ebe15ac0b7891121823ae43f1966110024f7c79940838002003413b8f6c80ab000402a857b011a003413a826d0012093c2b58aa480ab0234006827504da01540038001273a09d4004818327d6509c1278a9f010a1e9a02ac055001a000400384851121015613a800903060cd41fd83bd011a00341369630803f17a413a81830e920fec416912102a9002600480070436000200acd911dd2111c76f40098046007c00a80090002001c2428d911d9e45a43ef9063281e552476c402380024eec003401f8b86001a004c009003e0494000401f800e000412393ea801300046298461000e4e8c0048595116a007c20184051db5007e0038001003e173c23093eb045a314c242921d1146008c9d58659281e17e43988ed880474fac11685cf243a228cadf8efc803f00046298015801a3bea004c0070002314c23093a3001a121400a81cf0af64eac2658659091e002400f92611da5007e000800727d608b42e785f710623ba2004c00700024e740a593eb045a100c233840500123b6c2fb81d51d961b4c45188a904a613943ee88af1026025431c85590a9900560038001273a052c9f5822d1df600542028b151ddd00562e7921d11460742003c0151c6e000400f805525a216540068023039e38e470584a30cbe001a02ac0831c39008e02a80830002007c6298015001a38dc71c8e1d2aae0dfc01140838806007c00a800d0002128402a816f0106073c71c8e371c76173c8eb93168107015400a800d010638f41158e0e8107005471b80550146382a02ac001054a007e00f80551ac2011410084a30b9e38740cf87e7295d01d63b3865b0aee072a00fc01f00ab005471b401f801a007c71c40239c4e58d471d95770525007e2e784a30002116c240801f00aa129401194071c06196c3a8856900ea221445793e90abd0156251935700aa020c8bc8e06810701549ab800d041e1f7c0418faf1ab1020e10787df09fd015600f805480eb21e4451921717a22faa02ac5cf0002116c2408e2728ee015443c8dfd0b2a567c21087b71c7501562e7800128ee228c6fe92172b3e38ea011c4812d55007e00095571bd606b443c800108b6053407a9214802b003400a8e0b003e008c00a81151c72175c71d8d610ea2198c0c6401f80022dac70e8023002a045471c800104ee007c2a38d5c803f100c251801f22d1014e331952e809f094c251806102de20b40f38f3c8047008c2b58dfc804738e4046801504da008c00a8259094600045b58e051bee5afc0b787e311124c5c71180498af62a92011c0150046100c25180011be6175c0b781610166499c10b8d588047100c25180010046175c03a819f1c061f9c13b923b1bf1008e25196bf003f47643ef40158402175c00a801f122205840008e1d2aae37aa00fc0450bae09642518001004602543f3819f003e3872011c16b00021a0c0118dfd02e6107c2218e1d21e2211c8d991631bd5008e000801f8d060e6c6fe4015800200540b782a51ac1005600a8001003e073c0598d5c803f096400a801f016638b200fc4a3262e082c44640158bae0964251800108aa09dca5b8173003e355c6b3816f0029007e00082770946011404887e30fce22240cf8dfd094600040b78911262e37c4aab8e22802b4c5c103888c8003003c000879b015e005400f89110175007e00a8023003e0614057814f0002036407880550092038c07b868101cd0056011801f030a02bc00081ab2636005408b90791746026a00ac001263602bc0d58015024e527408340158002007c0c280af009e0054221829501f9013e22f856b0ff1007e00085f329aa013c07d8053008a06ac2eb82590946007a027c0010be6008c02780558356175c02a816101e1015609381aa809f0004a6a827501ee24440864023811a020a000c08d009e0154011818510fe000202ac001017a024c02a88950356128c097969d0bae45a4085810681270234027c0830001008e0dd80bc803f042c0484001803e008c05f80c701a22444027816f0356128c04686bd0002044c2eb810b0125) (q (ReplayFast.packedGroup 6 0x2e601b8e36800b000c25484cf08e200b40ff82630ca6576400240b3800615ec2548685099e11c400e8043005a07fc13193471f9a0ab2051c2fb1f9a1c0c8d6409b800612a40ff867d2802098c05094750b8e1ab42f194aa812b004400c815d25fd024e001812523561c6c0a4409180060dbc0144043800601640be809c806f000c25484830d0600dc021823f233a523422196c303fe0074289851f08b607ec048809305d20f8418a91dd29b21d54098813d070d024e0018175225e33cca7780b91919024600184a903fe1a0c00e8037008646746548c9d225d015600184830a8202ea021c0032d8612a4a46852b0af61a0c241803702ea00b402a82e90d361a941fc874700850156001823b2d8612a4a4685130a3e07ec00e803702fa1a0c241802d03fe0594108807b055e17849f093d103b900de001802d0952120c04e8019006e00a40a081490a82000c254809d002248cc00c948d2d861a0c241857d0a3e15ec296852b02d203745a892df022638ea01bc0030952027402c802d0d0607fc01b8049a73e007417d40458a56061a01bc003095200b4341809d00b200dc11f81f5014201140248d4e809f0d9c0a2404980061bb425484830102006c0088049030e419c50881da8093024c001404580061bb4254802d09061a0c04e8059006e08fc00c80a12a1e58a414d80438226353a01bccf52bf61cfc1f486d5042100b600184a904be05fc05040058006098c33e86508007001400192190091008e92a926e800b024404a80490046026c0688003090a0474275800501e600b422191b324862134059881311922fac051402d823a03cc2758003090a4c4499e80bf01461ca4334805517d500160018485023a100c24c802d08c24e74002814b0caa21e492e8044805b1264275802d000245cc423811d2b560112011c00308aa026c01193110091008e024800308aa026c048811d090a4e8c14b933d0002025401180d1008a010c02784eb006d024604d80030122000408686d28123024406781d30091033e06780d70006038c059845b05fa053408180a3009204749cd931101e6139411080be819f000c067809a81af000c22d809b05fa04fc2728499080a053c0a88049023a4c4406b80f11e42039c0a6824d247d05460678002829f000c17e814f0091043600184a7009251f422d810d11be59220a7c04f023a011424c8405037900162b28005099504fe001845b01d9044e18282908137012404d811d0226011204bc4a9013a134c8978265012d04460ba8110820308c408040d984220aba05dc5e100f5024e2418052800300046b04085958e509c521407b895211fa014c07b02fe0ea405040018002367c9dd80ba80033f2c6e38001017600e414c8fd3045a1214a0784a902a236442ea8da7010a00a4a9b8dbe805309d40a880bb090a503c6c8800109523f4c11680390532430c0a58da7010a0fec3a483bd0e621754334857722fa00a460c88a9098e50640a78813027e44d42758dae810b17542bd84cf0cb24242000c1511b2202ec2428001010a503c7e9849101b208b404985d50cd242420a8c21b0175053e6c08d771af61754a9b413f8e62053c2a841178af61a42026c729009903d694f9082818f1b3c3a1408d88fa11dc4118175003202840a483a92c59022e22d94f0810b021406380f4810b047400040538afa5192025c4a9264500a65c78c21284e2f7a00ec01d094e01bc02580291931012e0488c99153a09d400e84a700de1ad435886a305d60b840048485099a1244593852b0ec20ff4b3485dd0e860a446a6401d953a0bb413a82eb04d601bc00e809127da0bb41708275043e12a435a86a3057251942418481013e16cc902401d85d61ac43b2857d0af6012c0458085011a1d4400e404b8bce0bac3588765009615ec6a6404b8afa012c54e8cf700fe3392025ca9d0af615f403782eb05c209d41e383fd00a6329c254848512b2061a00ec06f153a00741e38116800b001402584a9023a0122025c0050952012425384a9008a031c04d400582a2012c2b58004809704bc0a88569095e12b409f804a82a3000cab7800e827f15ac09f412f9f96003a04bc097021204b40fb802482530ec41824125a5721d941d880a08017002c09f411d848e3f4c00141178cc6308a089c003018f044c53980c682274eec01140c78226038406341138436010a086d3eb0005042e24f87290ea2157c44390b720c657245f541078db206da07dc6b32751036e3509566814b057406d4083843a56fa02bc0830175005ea858056801703f4005812702b1002e0ac80fd01f6002c00180171a2a02eca4080c0801702948a6800b01765a440c040fb81fa03ec0058107017606cc0c0410780160174256810324ae482a07dc0fd002e000c68a80990176098c081904702d6482a072c23101c903e60c28017047206d4a00867b163a118c3988749179503de2f48272800300046b640f5800235ba079c0011ced03c60008e6281cf000472240e38002391a06cc0011ad1035e0008e4e81a30004724400b8002002a063c0011ccd00160008004817f000472e40b38002394a051c0011cf5026e0008e82812b00047364093800235c2048c001197102360008cbe8117000465e4085800232ba041c00f0106000cb4880fc8107000c07c800e80c729f41418a948007000400140618032) (ReplayFast.packedGroup 6 0x19400281c503ae2f7406d80b7008200a40958173064a0664034c09500d2007e2bd8491003e1ef2034c0350339010604a8009009615ec295803502261d240cd4029839a02540488005005216cc42886d1002e00ee2bd85368053025404886a70b1a429c03d8017026204d42bd849102a60284049812102ea000a00fc095024a1c642a0807a800715ec00e87bd0e0614640018a5900b604f200bc14b012a00d4089816f0116131c0428ad105fe2d4c5674005890205b400b80010076060c0028fc51fb2073422d815b022e4e6c2918113281e022a002c0a52aae05b42d7803b002e0004002801f1bd638dc081957a803f120404a816d0b5e0cd4034803b03063f140eb802905fe045c06b400582da16bc01d8481000a503c79c8117003d00160b685af008200ec0c18595090238dcb1a80051c4e113c0a293a50a161394af58659242a423c7d3400582da16bc71b803b002e00046f58103030658d402085950902101422d842309ca08841188e3b267a38e424d968a8007000c0028096822304440014125824a000a014c029000503de00280f6822f045c0014085800a0212084c0050212000a0bbc6ab000501ee03d8002811b0234001405380a6000a025c04b000500360068002801300240014115800a04520bac005045105ce002910a82df0014416416b8576000a061c0c30005059600287da82c30014816415f800a168a0aec0051181056e348800282b334b40014157800a0f520aac8230005054e9b9800282a30014b3c414fad2a000a077c0ef00050526b1b8002828b2d8c0014141800a0f0c00140998006001404c413faa16000a09ed12f000504e6a84800282530a640014127aade000a090d3190005047696e800282270014a13410da786000a085d2e7000503e6899800281e7001483840f1800a3f5204fc09f000503b6002868680b7016c00140e9800a03a2073c0051d35038e002826a81bb099c00140d9800a0fd206bc00507f5034600283fc819f00141fb40bf800a3c2205ec005017902ee002824a8173001478840b5800a087a028c051000502860508002813b027400140b389a6000a056c1750005029e0bc8002814b001470540a3895a000a04ac4a90005017602e800281170014416806f943e2b140338a6c8077000c240808b08b601bc01d8dfc80df33cc0018481095213340b691230dba01bc04a847f2462000c00284a9090213340b693190b5e15ec3434095800612a424084cd02da448c36e85a900de471200bc45d002d020e0028ece80e3000c002807080eb000c00281e1240a06e4084407196f643ac08440598006016c0f884d2806f001417282f107f900d600183c502520282016c02d0efe1dcc3c68c28805b00b43bd878718b900b6612876d184d005e001803500a2120436993190a4601da005c25d0eea304a002c005001e08e40028fcb026e000c03880050016005c0c2956f1f8a463c0ad814b01fa09d454e80a7015a02bc0ac84eb0466020c07c8188802f000c00b81c10059005e01b8005005a5274aaa80168093238400140378006001405381d88017002c016c005001d002ea4e800b0cf6000c00295472ade005e07e80af02b2049c0c4400b800655bc0028275153a005ca4e802d00163f340018fc1047211aca8d80d8802f000c00b8d790f9a04e2005c0032ade001489981ff08d612b4005402d800655bc002805902fa010c88688e108d6002ea0c800a800b4eec001800500920aec28584a9008607fc00e802d2a160becaf48003014600dc02486ab280212a40ff85c50d3e1ab43a192dd1f7a0014a85857d017201d4b3d81e280eb000c254804303fe007401694ff05f50126002857d00ea012429585210a5e0c8c18c8095014a02cc0a580bb0aca02d470e93091bd502ee0018005009201c40008007016b148429580ec8167000c03880012c6a026e51e80b51461025603a8049063200142978521014615f405c80372cf61d2463981e28093001404a84c5098e196403a857d0092555cb1a800305d200142b280a3017200742548043005a084402081a3223e448c2a0859509ca148c03d85cd0136570cb3d409b8aa6423c2fa40498006025401680a301361d8c03a84a9008600dc71d80b30b2a0124a7f87490231012617480488167000c04a807505d212a4021802d0166012615182a1009102ce0518e3b012a00b404d87630166400c08c40b38172028c71d8729005a026c3b180b3183a31443ba8c4e8167028c03a803729fe1d2204ac02d0146026c3b18075017200dc71d818707c21d240f4865b1c7101d600184a9008607fc00e802d193a0bea024c003095207fc14e93e121ea134a002c003009200b405180050d2202e400e84a9008600dc0ff8c9d05f602ec03a86ab0576115496e92f309f61a7c35687431c7637f471c8e1d0e5215c40858c2a80eb000c34880710002001c00184a9008607fc00e802d01721a4464e82fb0176012432c80a3000a1d8c01b8e3b1bfa38e470e8729248615c42e787511bd622cc6268121012a1d22024cc9d000612a402181ff003a00b417d80bb0146001405c8037009259ec71d8dfd00ea38e2024c0030952010c01681ff00910016001867d28020012051c003003a12a40218037005a07fc342857b017e02cc05140bf8d361a94ad88c6b16e102e69dd80b88177000c0ba857d11b9))) (q (ReplayFast.packedGroup 6 0x2ea01cc7670036035c05b8d5102d2015a00dc01700121d9c2be801b00f6003401c806280f7006c004857d0221006e00b801b00f60d8c057407b8036005c3b38009012a05642be80cf001a0c7c01c80c5007e001448481e48073025401a8483090a02ea00dc569001215f404a8197013a006c0d0876702b2005c1bc80cf063e0124008814305ce00345e28005007214dc2ef87eb018900e63b38009012a05640af80050a12137435086af0fd604cc261807b240a17fc01c40b9801202543b38ac700c62b3c01486430f062b2a050c0cd14fe0a245674099819a1e143b58ad0801b4074006874881231a6c352874280db0ecc06e80a080d350dc48280a080c7018c5688acf0eda2b1a031c06316221e1c57c40638ede1dec57b4057949e28ec3b78a4c809f092401740318296051a000c0bf00620002011c09d0032013a010c01d0dda0c8c03c80ea802f00240118a99002e2a243bc876f0ef61dd45498a97151e2a547c3852f098e008200bc0231532005c00480950ece01d402f831d063e008454a87710ee62a4c2638a8e8047002404a8767006a005c00480950ece008c54984c300ae2a240348075063a008202bc00900462a4c2628a8f09061e343c3805680470024241802315121e2c3c28057952a024454b4023802e002404a876702ae01a403a831d152a00843c484c1151d008650c8a671516019c03e40178012007400280950ece00fc00b802115321bbc7fa8029006a042c0a7848325822a5c13483e307122a2418a83190f02018a010c74f013215f4004c76701d20084017817b005e0024017806d02ce1ca405e8669029a15dc02b83c70206008c0c9406d8e5202f4334802f0baa49bc45180ad28ee012403640af815a18b405740b79f9600ba057c139015a11d404e408f9596023c3c38af2814b0ba417a80d081332a3c54c87730ef61db454a8a890dce2a5a043c02f1c6d020e19a8075063e0dcc1bd8a29143a5794515407f801e001470e407780b6014497490eb062a01da03ac15901a1017e0ac805e809b4bcc07680fb054d00fe0018183000e02e201dc0ad0141001e02080051bfa00fc31180070076030c03f8e3a8077175c311802b011238dc32f803b114d00fe026803f01ce52b2026c57d009a38e40f58e36809b389c71c8c9d01f2042c2f4857d088e00ac201801d029e02242ea94770932211c42e804d0832215c71d84e525fa13ec05b404d8cd2013201dc5e9005e104c00380871c4e011c0418dfd1c72165404c80950056010406080e11bd6385401e82d10076039403a40878bd200fc04c4007888605040034083808217a40178e39080601fc24f95431c7638542f483eb01321604088407980b201da017c127000602bc00181370006022404c80fd0baa1224041940f21220612001c127005e1214001402f890a00bc0439325012a014404e812d0dea032c03c4089811204dc11880bc811302941168f91005e010411880a5045a3e440178041090a0224117880681d70254028809f019600cc05a809c814b38dc11880a481cf0474320817681c7010c07c82fa81b71624a9481b9021d03662ea849b020101d63ec91ce807700f401d8071038601d206ac2e505c6038a04fc09500a2027a05ac07916ae0002032c065025501de03280b4800301dc000407980f2000203ec07d0001032e2308000817f047c00040b9822a0002017c02f000100c60188000806700cc000405180a2000205bc2e901e9028e08680ca812f184412a409383da005a048c7931699022e04a84ce810b0254266407780a201da03cc05100f1020e07b80bc801300240754069874e017e18d80d08083007c05e811d008205dc22a864100960292020c01f017a00fe22a8140807700f403881e105a202ea01cc58d0b65007e05e80a52432007c073402d823602b40914029a6da50fc050401f802e00a405c8447003d00a609380a4803f005c8d9884d102654140414017817e001405e401583be069a005c05d00160ffc012400b80ba028c48b400980be03f4097809880075064a0780391f96431400280170012066404a80430252001406d850917ba019400a800b0dda1b442d9858d00f604c4050801f00520b8c1d890230af6000c0904029812a02840a980050da216cc2c686ed01b614240328015003a0bec071870304f2190c01484c714b100a696a8ad8803f056418f80d88017019400f81730076035a004c039025201940028017002a0254a0780431f963f4c042800902c2231c02c80f3001500260328095281e43140218085007204a40028017002a3f2c7e98029003e0a7c03a9205013a02cc098847f0c7a0024295804a803f001404a800b803e00d401f8291123e00b42638adb25aa002a01fcee51e023cf406a8e948053503c01c8fd3012a056406b815d092201d200bcfd3218a0254a07809100863f2c0328029010a024c00b829f039200fc0ac815c807f025400f803502de022c221803f098e0a448728acf159217b47b7403f923e3cf42b5803e802f019404a8043010a3f4c8628091281e005c0b088c700b203cc0344017a18a3f4c7e5940f008200e404a80750922005a049c095008601940958c0f02e60c940344085807204a4a078fcb012a1be47ee87490e9615ec24886ff0d421b6c28480750a6e016407840299fa6431404a940f0122010c01c81291f96) (q (ReplayFast.packedGroup 6 0x17a401780070016215421784fd275e00ac3ea806b0ad6325c311859900124aac39293ac80174944006400989ca165400685e9005e1264201820324ba0034003914d1bd61f4c43c892f277203fc6888e14800b100c001801f001a17a40028009005e001c8a6856b1bd6058c01e8e1505a20362004c0b71c71001600685e9005e389c001c0410006002c00480270009002e00685e9005e04fc0058dfc8007000c00685e90111000e00a801b001a17a4007800301da008a007c0250b6a003400781051c71003e007801c802b005400685e9005e005c2ea9090802f006c00180171c29005632c801b0046000c00d8020801b0054043800d000500567e58086801b006400a40018002003200bc0170019005600a800c8027004c006400b80160032013c03f0019001e003800c804b05dc006402380960032010d3ab00190076b55800c801f12140064005800a003a00dc455001900662bd800c800b0014006401782d6140c2bd801d0cf2028a00ac4830cfe022a009c01d000a15ec06580eb0d361aa427c826e802300440178003800638ea008c0031f9638ea007c0031e9d002e02480a7012a01740a4811d0b02030c00e800508aa05dc0b5942d036207f416f8503253e1c0c8e3804d267e034c064800a801b02dc00740099dfa000e0068003045a002400b80110112120c30f85e101190046004801b00260044059800d000608b400480950ece022424180150032035403a81188027005c0068003045a002404a8089002a01c402c80128037005c001822d00121d9c0108ff903b9005e001822d0012003404a87670112120c00a85ad0032008c00b80110166042406a801b02aa00da00dc7672046006a011c7670012000c0448483003200341168015012a0164382810900a201e418d8118802f002404a800d000608b4044801509061d9c00b810921ea3fe4011831302ea00ec03a40238ece002400c801b801a046200bc009012a000c04484830b4e16b402d82f9037202c4012400d800608b400480950112005c02d82f901f2016400681b9003601c2006c767002e0b947f8800d006e002402c82f7000602242418019045a3f4c019803d008201940c380ab098e01ea00dc09509061be400e802727a205c43aa401780120254001808909061be43b38019045a0034009903b002e029401c40178012000c0448483012a1be43b3822d002640ec00e8096802707cc03b8108801b1d9c0048003012a15f400680ad00460442006c22d012a1d2424180530df2180c80092e902a9000e00480030afa00b40064003802e00243b3800309060064009801b0c1600e200dc01b00271d9c0018017048a035a001c0130012003400b801d012a1d9c001811302b2035c01b80a5021e018406d40038026000c00680170ece006c3a48385007a02a4140401b801a000c009801b0a4a14c46394019812a00d2009c003002e1d9c7fc8019002650f400dc009012a1d9c0398119098600d2009c767002e004c00cc37301ad004e00484830ece3fe400b809500260e04039811903be0202009c009090602543b38055006a400408c40038026000c00440138012003400b80950ece004c00c801b006214bc031802909a100c60068009012a004c3b38019003602a4018808509a2120c2908b47001200340008041002e1d9ca1e81c900ad00c60068009012a004c3b380190036005c01480630a423fe4639800c80531b3c30581ae80371d9c004800d002e025400d40138012003400b80950ece004c00dc0350052120c036876110be02ea009c009001a005c04a87670026006c05581870606062c30584c50152041c01e80de80370dec06b4013801200340008017003a02543b3813b0232056406b8037014a017c0878045079d00060658000801b004c00b800d0036002400e8005012a1d9c021804f0dde00d40148ff500da1d8407586af0d3a1ab42ef803100e6130c07384c5271500c6241846f000a0254089816500ea017c1b9831d00621154260965c8063026c01885b30fe9013e0218013002e0034027801b0ece0464089963514e1011603380831459010e0098017001a013c00d8009012a1d9c3768019008a023c031852f0a56010c0a480510082008403d4043801202540278043003a0bec02c807d00de01a4020408f808a1d9c00480950dda0074014806d01c5011600d8017001a013cb1a87670012025400d80190026005c006804f008a018c2958323064a01f400480410ece025400c807b80de01a61e38dfc80af0264050404586321c04192832305c61d9c0048095003600643768013002e0034027801d000a00d4014876109061ab42d980eb240a01040598643008a130403783c7000e024a022c041009e002400287670172023c1e3800702a1006618f80748027003400b8371070a0dec027801b001202543b38069008a004cb1a962080271d9c004809500d211bc241809100ae00140d284c5098602ac01080c70d5a004c077832500c9004e04d85350062006400980b325e605da02bc009003a0254028809f01960274a0280b4808b002404a86f90ece005c00d800d06f601a401c860b018e0e140fc804f2c6900e600480450115003600d8017001202543b380d70072003480e8749090601a4022c045010900e600480950ece00e402b84850069015e01c8767002e002404a80350906) (ReplayFast.packedGroup 1 0x4400180130002000e05b807f000a000c00685e9005e389c006802b0806111c24c82710932111c0238403001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36736 : (runProg 6 (evenMask 217) (s36736,get4 s36736 0) p36736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h46 h47 h52 h72 h77 h82 h85 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s36736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z4692,Z985,Z985⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨Z2784,(R Z6944 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z293,Z3747,Z293,Z293⟩,⟨Z1210,(R (R Z4798 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u101 Z1932 101),(R Z6034 u6 6),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2900,(R (R Z7167 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z570,(R (R Z3988 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1396 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2194 u44 44),Z6453,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u108 Z3094 108),Z7487,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z775 u111 111),Z4388,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1544,Z5176,Z1544,Z1544⟩,⟨Z2481,Z6761,Z2481,Z2481⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),(R (R Z4741 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1759,Z5748,Z1759,Z1759⟩,⟨Z2805,(R Z6999 u6 6),Z2805,Z2805⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3789,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1242,(R (R Z4816 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6090 u6 6),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2933 121),Z7238,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4044 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z5074,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2261 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,(R (R Z7684 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z815,Z4468,Z815,Z815⟩,⟨(R u91 Z1580 91),Z5331,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6826,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3298⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3616,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1137,(R (R Z4760 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨Z2839,(R Z7036 u6 6),Z2839,Z2839⟩⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,⟨Z1307,(R (R Z4846 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2048,Z6168,Z2048,Z2048⟩,⟨(R u57 Z2950 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4156,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1506,Z5101,Z1506,Z1506⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6628,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨Z3202,Z7740,Z3202,Z3202⟩⟩,⟨⟨(R u82 Z913 82),Z4560,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1622,Z5445,Z1622,Z1622⟩,⟨Z2639,(R (R Z6859 u52 52) u116 116),Z2639,Z2639⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,(R (R Z4780 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z1862 108),Z5958,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2867,(R (R Z7114 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨Z511,Z3874,Z511,Z511⟩,⟨(R u91 Z1378 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2109 121),Z6224,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2982 121),Z7450,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,Z4292,Z708,Z708⟩,⟨Z1527,Z5141,Z1527,Z1527⟩,⟨(R u47 (R Z2404 u45 45) 47),(R (R (R Z6727 u6 6) u52 52) u116 116),(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,⟨(R Z3260 u111 111),Z7795,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u82 Z933 82),Z4624,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1643,Z5508,Z1643,Z1643⟩,⟨(R u101 Z2734 101),(R Z6905 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1010 u18 18),Z4708,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5700,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2793,(R Z6974 u6 6),Z2793,Z2793⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3754,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1219,(R (R Z4802 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 Z1938 101),(R Z6060 u6 6),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2908 u116 116),Z7190,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4004 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2222 u111 111),(R (R Z6478 u52 52) u116 116),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u57 Z3106 57),(R (R Z7648 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,Z4408,Z789,Z789⟩,⟨Z1548,Z5184,Z1548,Z1548⟩,⟨(R u57 Z2499 57),Z6782,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4748 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1763,Z5752,Z1763,Z1763⟩,⟨Z2811,(R Z7006 u6 6),Z2811,Z2811⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3814,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1250 u72 72),(R (R Z4822 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1988 101),(R Z6096 u6 6),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2937 121),Z7249,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4064,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u13 13),Z5087,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u108 Z2265 108),Z6568,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u46 Z3172 46),Z7695,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z824 u72 72),Z4500,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1590 91),Z5385,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2577 82),Z6837,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R (R Z4764 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1825,Z5850,Z1825,Z1825⟩,⟨Z2850,(R (R Z7049 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,⟨(R Z1331 u18 18),(R (R Z4853 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2058,Z6190,Z2058,Z2058⟩,⟨(R u57 Z2954 57),Z7424,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4216,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1510,Z5113,Z1510,Z1510⟩,⟨(R u46 Z2348 46),(R (R Z6694 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3208 u110 110),Z7747,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u82 Z920 82),Z4576,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1627,Z5462,Z1627,Z1627⟩,⟨(R Z2645 u116 116),(R (R Z6879 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3326⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3690,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z4785 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z5990,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨Z2874,Z7126,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2134 46),Z6314,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7457 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z723 u110 110),Z4308,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1531,Z5146,Z1531,Z1531⟩,⟨(R u47 (R u46 Z2438 46) 47),Z6737,(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,⟨Z3265,Z7815,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z941 27),Z4648,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z5538,Z1647,Z1647⟩,⟨Z2753,(R Z6909 u6 6),Z2753,Z2753⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1016 82),Z4724,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5713,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,(R Z6982 u6 6),Z2797,Z2797⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3775,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z4808 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1959 37),(R Z6068 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),Z7199,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z596,(R (R Z4020 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1404 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2253 108),Z6492,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3132 121),(R (R Z7656 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4428,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨(R u121 Z2529 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1099 21),(R (R Z4752 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1788,Z5786,Z1788,Z1788⟩,⟨Z2821,(R Z7013 u6 6),Z2821,Z2821⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3820,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4831 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2009 u111 111),Z6126,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z2941 121),Z7256,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z648 77),Z4084,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1489 77),Z5091,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u108 Z2269 108),Z6589,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3178 46),Z7702,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z828 u72 72),Z4528,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2587 82),Z6845,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1152 21),(R (R Z4768 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1846 108),Z5862,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2855,Z7072,Z2855,Z2855⟩⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,⟨(R u82 Z1350 82),(R (R Z4858 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2062 u72 72),Z6201,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2974 121),Z7431,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4252,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1514,Z5129,Z1514,Z1514⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6706,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,⟨(R u47 Z3219 47),Z7766,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨(R u82 Z924 82),Z4592,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1631,Z5478,Z1631,Z1631⟩,⟨(R u37 Z2706 37),(R Z6886 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3341⟩⟩,⟨⟨⟨Z183,Z3696,Z183,Z183⟩,⟨Z1199,(R (R Z4790 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1892 101),Z6000,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2884 u52 52),Z7135,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3883,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2152,(R (R Z6335 u52 52) u116 116),Z2152,Z2152⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7464 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4332,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1535,Z5155,Z1535,Z1535⟩,⟨(R u47 Z2445 47),Z6747,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3269,(R (R Z7851 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z967 91),Z4660,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z5583,Z1651,Z1651⟩,⟨Z2768,(R Z6916 u6 6),Z2768,Z2768⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1027 82),(R (R Z4736 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1734 u38 38),Z5736,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2801,(R Z6992 u6 6),Z2801,Z2801⟩⟩,⟨⟨Z346,Z3783,Z346,Z346⟩,⟨Z1231,(R (R Z4812 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R (R Z6086 u6 6) u52 52) u116 116),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2929 57),Z7230,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R (R Z4032 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2257 108),(R (R Z6520 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3142 121),Z7664,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z807,Z4448,Z807,Z807⟩,⟨(R u27 Z1560 27),Z5214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,Z6819,Z2558,Z2558⟩,Z3294⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3602,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1133 82),(R (R Z4756 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1812,Z5812,Z1812,Z1812⟩,⟨Z2830,(R (R (R Z7032 u6 6) u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4839 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6154 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2946,Z7263,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z656 77),Z4108,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1502,Z5097,Z1502,Z1502⟩,⟨(R u108 Z2273 108),(R (R Z6616 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3193,(R (R Z7727 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4544,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1614,Z5432,Z1614,Z1614⟩,⟨(R Z2618 u52 52),(R (R Z6852 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3658,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1164 21),(R (R Z4776 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z1853 108),Z5870,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2859,Z7079,Z2859,Z2859⟩⟩,⟨⟨Z507,Z3864,Z507,Z507⟩,⟨(R u27 Z1363 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2096 121),(R (R Z6219 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),(R (R Z7440 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z700 77),Z4272,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1518,Z5136,Z1518,Z1518⟩,⟨(R u47 Z2392 47),(R Z6719 u6 6),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3246,(R (R Z7791 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z929 82),Z4608,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1636,Z5491,Z1636,Z1636⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z6897 u6 6) u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3357⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3742,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1203,(R (R Z4794 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1898 101),Z6021,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2893,Z7143,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3975 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2168 u110 110),Z6346,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z3074 u52 52),(R (R Z7483 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z755,Z4368,Z755,Z755⟩,⟨Z1540,Z5165,Z1540,Z1540⟩,⟨Z2455,Z6754,Z2455,Z2455⟩,Z3273⟩,⟨⟨(R u91 Z977 91),Z4676,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5596,Z1655,Z1655⟩,⟨(R Z2777 u38 38),(R Z6937 u6 6),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z4696,Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5676,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2790,(R Z6945 u6 6),Z2790,Z2790⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3749,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1212,(R (R Z4799 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z1934 101),(R Z6036 u6 6),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2901,(R (R Z7168 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z576,(R (R Z3992 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1397 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6455,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3097 108),(R (R Z7639 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z777,Z4396,Z777,Z777⟩,⟨Z1545,Z5177,Z1545,Z1545⟩,⟨(R (R Z2485 u110 110) u111 111),Z6762,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1046 21),(R (R Z4745 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1760,Z5749,Z1760,Z1760⟩,⟨Z2806,(R Z7000 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R Z352 u69 69),Z3810,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1245,(R (R Z4817 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u37 Z1974 37),(R Z6091 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),Z7239,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,(R (R Z4048 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1429 91),Z5081,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2262 108),(R (R Z6555 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3158,Z7685,Z3158,Z3158⟩⟩,⟨⟨Z816,Z4476,Z816,Z816⟩,⟨(R u91 Z1584 91),Z5338,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2567 u18 18) u52 52),Z6827,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3299⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u82 Z1138 82),(R (R Z4761 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1818,Z5847,Z1818,Z1818⟩,⟨Z2841,Z7038,Z2841,Z2841⟩⟩,⟨⟨Z485,Z3837,Z485,Z485⟩,⟨(R Z1328 u18 18),(R (R Z4847 u8 8) u72 72),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2049,Z6185,Z2049,Z2049⟩,⟨(R u57 Z2951 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4160,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1507,Z5108,Z1507,Z1507⟩,⟨(R u46 Z2341 46),(R (R Z6690 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3205 u110 110),(R (R Z7744 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u82 Z914 82),Z4564,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1623,Z5447,Z1623,Z1623⟩,⟨(R Z2641 u116 116),Z6860,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3316⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨Z1184,(R (R Z4782 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z1867 u116 116),Z5962,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2868,Z7115,Z2868,Z2868⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u91 Z1379 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,Z6304,Z2112,Z2112⟩,⟨Z2998,Z7451,Z2998,Z2998⟩⟩,⟨⟨Z709,Z4296,Z709,Z709⟩,⟨Z1528,Z5142,Z1528,Z1528⟩,⟨(R u47 (R Z2406 u45 45) 47),(R Z6728 u6 6),(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,⟨(R Z3262 u111 111),(R (R Z7812 u52 52) u116 116),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u82 Z934 82),Z4628,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1644,Z5510,Z1644,Z1644⟩,⟨(R u101 Z2738 101),(R Z6906 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4712,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5703,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2794,(R (R (R Z6978 u6 6) u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1222 u8 8),(R (R Z4803 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1941 101),(R Z6062 u6 6),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2910 u116 116),Z7191,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z592,(R (R Z4008 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1401 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2250 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3112 57),Z7649,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z793,Z4412,Z793,Z793⟩,⟨Z1550,Z5185,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6783,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4749 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2813,(R Z7007 u6 6),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1251 u72 72),(R (R Z4826 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1996 101),(R Z6100 u6 6),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2938 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,⟨(R u77 Z1476 77),Z5088,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u108 Z2266 108),Z6572,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3173,Z7696,Z3173,Z3173⟩⟩,⟨⟨(R Z825 u72 72),Z4512,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1591 91),Z5387,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z6839,Z2584,Z2584⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1831,Z5851,Z1831,Z1831⟩,⟨Z2852,Z7050,Z2852,Z2852⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨(R u82 Z1344 82),(R (R Z4855 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2059 u72 72),Z6192,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z2955 57),Z7425,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨Z1511,Z5116,Z1511,Z1511⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z6696 u52 52) u116 116),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨(R Z3209 u110 110),(R (R Z7763 u52 52) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u82 Z921 82),Z4580,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1628,Z5471,Z1628,Z1628⟩,⟨Z2646,(R (R Z6880 u52 52) u116 116),Z2646,Z2646⟩,Z3327⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3691,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1889 101),Z5994,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2875,Z7128,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2135 46),Z6318,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7458,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨Z1532,Z5147,Z1532,Z1532⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z6744 u52 52) u116 116),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,⟨Z3266,Z7816,Z3266,Z3266⟩⟩,⟨⟨(R u27 Z945 27),Z4652,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z5540,Z1648,Z1648⟩,⟨Z2755,(R (R (R Z6913 u6 6) u52 52) u116 116),Z2755,Z2755⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1018 82),Z4728,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨Z2798,(R Z6983 u6 6),Z2798,Z2798⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3776,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z4809 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6070 u6 6),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2917 57),Z7200,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4023 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1421 91),Z4910,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2254 108),Z6494,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3136 121),Z7657,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4432,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),Z5190,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,Z6790,Z2537,Z2537⟩,Z3291⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3593,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1104 21),(R (R Z4753 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨Z2824,(R Z7014 u6 6),Z2824,Z2824⟩⟩,⟨⟨Z459,Z3822,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4834 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2011,Z6130,Z2011,Z2011⟩,⟨(R u121 Z2942 121),Z7257,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z650 77),Z4088,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R Z1495 u85 85),Z5092,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2270 108),Z6590,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3180,Z7703,Z3180,Z3180⟩⟩,⟨⟨(R Z829 u72 72),Z4532,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1598 91),Z5427,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u116 116),Z6846,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R Z4770 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1848,Z5866,Z1848,Z1848⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,⟨(R u82 Z1351 82),(R (R Z4863 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2063 u72 72),Z6203,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2975 121),Z7432,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z4256,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨Z1515,Z5132,Z1515,Z1515⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6712,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u47 Z3227 47),(R (R Z7772 u52 52) u116 116),(R u47 Z3227 47),(R u47 Z3227 47)⟩⟩,⟨⟨(R u82 Z925 82),Z4596,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1632,Z5480,Z1632,Z1632⟩,⟨(R u37 Z2708 37),(R Z6890 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3351⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨(R Z1200 u85 85),(R (R Z4791 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1894 101),(R (R Z6014 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2887,Z7137,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7465,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 Z751 77),Z4340,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1537,Z5158,Z1537,Z1537⟩,⟨(R u46 Z2449 46),Z6749,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3270⟩,⟨⟨(R u91 Z970 91),Z4664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z5584,Z1652,Z1652⟩,⟨Z2771,(R Z6934 u6 6),Z2771,Z2771⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1029 82),(R (R Z4737 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1735 u38 38),Z5737,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2802,(R Z6993 u6 6),Z2802,Z2802⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3784,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1232,(R (R Z4813 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R (R (R Z6087 u6 6) u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4035 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),Z6522,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3143 121),Z7665,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z809,Z4456,Z809,Z809⟩,⟨(R u27 Z1565 27),Z5215,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u52 52),Z6820,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1134 82),(R (R Z4757 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1813,Z5813,Z1813,Z1813⟩,⟨Z2833,(R (R (R Z7033 u6 6) u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4842 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6158,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z7268 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z657 77),Z4112,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1503,Z5098,Z1503,Z1503⟩,⟨(R u108 Z2274 108),Z6618,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3195,(R (R Z7728 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4548,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1618,Z5441,Z1618,Z1618⟩,⟨(R Z2619 u52 52),Z6853,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R (R Z4777 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z1855 108),Z5871,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2861,Z7108,Z2861,Z2861⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨(R u27 Z1364 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2100 121),Z6221,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),Z7444,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4276,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1519,Z5137,Z1519,Z1519⟩,⟨(R u47 Z2401 47),(R Z6721 u6 6),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3252,(R (R Z7792 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u82 Z930 82),Z4612,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6898 u6 6),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3359⟩⟩,⟨⟨⟨Z191,Z3743,Z191,Z191⟩,⟨Z1205,(R (R Z4795 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u101 Z1899 101),Z6023,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2894,Z7144,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3976 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z6348,Z2170,Z2170⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7484 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z758,Z4372,Z758,Z758⟩,⟨Z1541,Z5171,Z1541,Z1541⟩,⟨(R u108 Z2478 108),Z6755,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3274⟩,⟨⟨(R u91 Z979 91),Z4680,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z5599,Z1656,Z1656⟩,⟨(R Z2778 u38 38),(R Z6938 u6 6),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z995,Z4700,Z995,Z995⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5677,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2791,(R Z6972 u6 6),Z2791,Z2791⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3750,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1214,(R (R Z4800 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u101 Z1935 101),(R Z6042 u6 6),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2905,(R (R Z7169 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z582,(R (R Z3996 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1398 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z6462,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3100 u116 116),Z7643,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z783,Z4400,Z783,Z783⟩,⟨Z1546,Z5179,Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z6763,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3279⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1055 21),(R (R Z4746 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1761,Z5750,Z1761,Z1761⟩,⟨Z2808,(R Z7001 u6 6),Z2808,Z2808⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R Z1248 u72 72),(R (R Z4819 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1985 101),(R Z6092 u6 6),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2935 121),(R (R Z7244 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4052,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1430 91),Z5083,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2263 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u46 Z3166 46),Z7688,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z819,Z4480,Z819,Z819⟩,⟨(R u91 Z1585 91),Z5354,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z6829,Z2573,Z2573⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1139 82),(R (R Z4762 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1819,Z5848,Z1819,Z1819⟩,⟨Z2845,Z7041,Z2845,Z2845⟩⟩,⟨⟨Z488,Z3839,Z488,Z488⟩,⟨(R Z1329 u18 18),(R (R Z4849 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2051,Z6187,Z2051,Z2051⟩,⟨(R u57 Z2952 57),Z7290,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4164,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1508,Z5111,Z1508,Z1508⟩,⟨(R u46 Z2342 46),(R (R Z6692 u52 52) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3206,Z7745,Z3206,Z3206⟩⟩,⟨⟨(R u82 Z916 82),Z4568,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1624,Z5452,Z1624,Z1624⟩,⟨(R Z2642 u116 116),Z6861,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z1193,(R (R Z4783 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1880 37),Z5970,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2869,Z7116,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,Z6310,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7452,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z711,Z4300,Z711,Z711⟩,⟨Z1529,Z5144,Z1529,Z1529⟩,⟨Z2435,(R Z6729 u6 6),Z2435,Z2435⟩,⟨(R Z3263 u111 111),(R (R Z7813 u52 52) u116 116),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u82 Z935 82),Z4636,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1645,Z5521,Z1645,Z1645⟩,⟨(R u101 Z2740 101),(R Z6907 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3514,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4716,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5705,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2795,(R Z6979 u6 6),Z2795,Z2795⟩⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z1223,(R (R Z4804 u8 8) u72 72),Z1223,Z1223⟩,⟨(R Z1957 u110 110),(R Z6064 u6 6),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R Z2911 u116 116),Z7194,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z593,(R (R Z4012 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1402 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2251 108),(R (R Z6480 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3116 57),Z7650,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z796,Z4416,Z796,Z796⟩,⟨Z1551,Z5187,Z1551,Z1551⟩,⟨(R u121 Z2519 121),Z6784,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4750 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1773,Z5783,Z1773,Z1773⟩,⟨Z2815,(R Z7008 u6 6),Z2815,Z2815⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3817,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1252 u72 72),(R (R Z4827 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1997 101),Z6102,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),Z7254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4072,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1477,Z5089,Z1477,Z1477⟩,⟨(R u108 Z2267 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u46 Z3174 46),Z7697,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z826,Z4516,Z826,Z826⟩,⟨(R u91 Z1592 91),Z5388,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2585 82),Z6840,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4766 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z1844 u44 44) u52 52),Z5852,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2853,Z7051,Z2853,Z2853⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨Z1345,(R (R Z4856 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2060 u72 72),Z6194,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z2956 57),Z7426,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z684 46),Z4232,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z6698 u52 52) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,⟨(R Z3210 u110 110),(R (R Z7764 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u82 Z922 82),Z4584,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1629,Z5474,Z1629,Z1629⟩,⟨Z2700,Z6881,Z2700,Z2700⟩,Z3337⟩⟩,⟨⟨⟨Z175,Z3692,Z175,Z175⟩,⟨(R Z1197 u85 85),(R (R Z4788 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1890 101),Z5996,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2879,(R (R Z7133 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2145 108),(R (R Z6333 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7459,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z729,Z4316,Z729,Z729⟩,⟨Z1533,Z5153,Z1533,Z1533⟩,⟨(R u47 Z2443 47),Z6745,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3267,(R (R Z7849 u52 52) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z954 27),Z4656,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z5556,Z1649,Z1649⟩,⟨Z2764,(R Z6914 u6 6),Z2764,Z2764⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,Z4732,Z1021,Z1021⟩,⟨Z1726,Z5734,Z1726,Z1726⟩,⟨Z2799,(R (R (R Z6988 u6 6) u52 52) u116 116),Z2799,Z2799⟩⟩,⟨⟨(R Z326 u5 5),Z3778,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1227 u8 8),(R (R Z4810 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1961 37),(R Z6072 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2923 57),Z7201,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4024 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),Z4980,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2255 108),Z6498,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3137 121),Z7658,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,Z4436,Z804,Z804⟩,⟨(R u27 Z1558 27),Z5191,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z6791,Z2541,Z2541⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,(R (R Z4754 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1801,Z5808,Z1801,Z1801⟩,⟨Z2827,(R Z7015 u6 6),Z2827,Z2827⟩⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4836 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2028,Z6134,Z2028,Z2028⟩,⟨(R u121 Z2943 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z651 77),Z4096,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨(R u108 Z2271 108),Z6591,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3186,Z7704,Z3186,Z3186⟩⟩,⟨⟨Z830,Z4536,Z830,Z830⟩,⟨Z1603,Z5429,Z1603,Z1603⟩,⟨Z2594,Z6847,Z2594,Z2594⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1160 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z1849 108),Z5868,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2857,Z7074,Z2857,Z2857⟩⟩,⟨⟨Z504,Z3862,Z504,Z504⟩,⟨(R u82 Z1353 82),(R (R Z4864 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u57 Z2067 57),Z6204,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z7434,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4260,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1516,Z5134,Z1516,Z1516⟩,⟨(R u47 Z2388 47),(R Z6714 u6 6),(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3233,Z7773,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z926 82),Z4600,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1634,Z5481,Z1634,Z1634⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6892 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3352⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3719,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,(R (R Z4792 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1895 101),(R (R Z6016 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2888,(R (R Z7141 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z554 91),Z3888,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),Z6338,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3052,Z7466,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z752 77),Z4352,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1538,Z5162,Z1538,Z1538⟩,⟨(R u46 Z2450 46),Z6752,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3271⟩,⟨⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5586,Z1653,Z1653⟩,⟨(R Z2774 u38 38),(R Z6935 u6 6),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z4738 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1737 u38 38),Z5741,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2803,(R (R (R Z6997 u6 6) u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3786,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1236,(R (R Z4814 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z1971 37),(R (R (R Z6088 u6 6) u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),Z7235,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z605,(R (R Z4036 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),Z6534,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R (R Z7682 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z810,Z4460,Z810,Z810⟩,⟨(R u27 Z1566 27),Z5221,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6821,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3296⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3613,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1135,(R (R Z4758 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨Z2836,(R Z7034 u6 6),Z2836,Z2836⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4843 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6162,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2948 57),Z7269,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z660 77),Z4116,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1504,Z5099,Z1504,Z1504⟩,⟨(R u108 Z2275 108),Z6622,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3197,(R (R Z7729 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u82 Z910 82),Z4552,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1620,Z5443,Z1620,Z1620⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z4778 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1857,Z5872,Z1857,Z1857⟩,⟨Z2862,Z7109,Z2862,Z2862⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨(R u27 Z1372 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2102 121),Z6222,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),Z7445,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z703 77),Z4280,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1520,Z5138,Z1520,Z1520⟩,⟨(R u47 Z2402 47),(R Z6722 u6 6),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3258 u111 111),(R (R Z7793 u52 52) u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u82 Z931 82),Z4616,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1641,Z5493,Z1641,Z1641⟩,⟨(R u101 Z2729 101),(R Z6899 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3382⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3745,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,(R (R Z4796 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z1901 101),Z6028,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2895,(R (R Z7148 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨Z560,(R (R Z3980 u8 8) u72 72),Z560,Z560⟩,⟨Z1394,(R (R Z4891 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u47 Z2181 47),Z6450,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7485 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u77 Z761 77),Z4380,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1542,Z5174,Z1542,Z1542⟩,⟨(R u108 Z2479 108),Z6756,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3275⟩,⟨⟨(R u91 Z980 91),Z4684,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5606,Z1657,Z1657⟩,⟨(R Z2779 u38 38),(R (R (R Z6942 u6 6) u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3509,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1006,Z4704,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5678,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2792,(R Z6973 u6 6),Z2792,Z2792⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3752,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1216,(R (R Z4801 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u101 Z1937 101),(R Z6044 u6 6),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2907 u116 116),Z7170,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4000 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2211,(R (R Z6477 u52 52) u116 116),Z2211,Z2211⟩,⟨Z3105,Z7644,Z3105,Z3105⟩⟩,⟨⟨Z787,Z4404,Z787,Z787⟩,⟨Z1547,Z5181,Z1547,Z1547⟩,⟨(R u57 Z2493 57),Z6781,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3280⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u21 Z1057 21),(R (R Z4747 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1762,Z5751,Z1762,Z1762⟩,⟨Z2810,(R (R (R Z7005 u6 6) u52 52) u116 116),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1249,(R (R Z4820 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z1987 101),(R Z6094 u6 6),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2936 121),Z7246,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4060,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1446,Z5086,Z1446,Z1446⟩,⟨(R u108 Z2264 108),Z6558,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u46 Z3168 46),(R (R Z7693 u52 52) u116 116),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z822,Z4492,Z822,Z822⟩,⟨(R u91 Z1586 91),Z5361,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2574 82),(R (R Z6835 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1140 82),(R (R Z4763 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1822,Z5849,Z1822,Z1822⟩,⟨Z2847,Z7044,Z2847,Z2847⟩⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,⟨Z1330,(R (R Z4852 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2054,Z6188,Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7292,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4180,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1509,Z5112,Z1509,Z1509⟩,⟨(R u46 Z2345 46),(R (R Z6693 u52 52) u116 116),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R Z3207 u110 110),Z7746,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u82 Z918 82),Z4572,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1626,Z5457,Z1626,Z1626⟩,⟨(R Z2644 u116 116),(R (R Z6878 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3319⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1194,(R (R Z4784 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1883 37),Z5986,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2873,(R (R Z7124 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u27 Z522 27),Z3877,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2122 46),Z6312,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7453,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z714,Z4304,Z714,Z714⟩,⟨Z1530,Z5145,Z1530,Z1530⟩,⟨(R u47 (R u46 Z2437 46) 47),(R Z6730 u6 6),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,⟨Z3264,(R (R Z7814 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z936,Z4644,Z936,Z936⟩,⟨Z1646,Z5530,Z1646,Z1646⟩,⟨(R Z2748 u85 85),(R Z6908 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1014 u52 52),Z4720,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5707,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2796,(R Z6980 u6 6),Z2796,Z2796⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3763,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z4806 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1958,(R Z6066 u6 6),Z1958,Z1958⟩,⟨(R u57 Z2915 57),(R (R Z7198 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4016 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2252 108),Z6484,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3118 57),Z7652,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4420,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1552,Z5188,Z1552,Z1552⟩,⟨(R u121 Z2525 121),Z6785,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1097 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1787,Z5785,Z1787,Z1787⟩,⟨Z2817,(R (R (R Z7012 u6 6) u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1253 u72 72),(R (R Z4828 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2000 101),Z6110,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),Z7255,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z647 77),Z4080,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1483 77),Z5090,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u108 Z2268 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u46 Z3175 46),(R (R Z7701 u52 52) u116 116),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z827 u72 72),Z4520,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1596 91),Z5389,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2586 82),(R (R Z6844 u52 52) u116 116),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1151 21),(R (R Z4767 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1845,Z5860,Z1845,Z1845⟩,⟨Z2854,Z7070,Z2854,Z2854⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R u82 Z1347 82),(R (R Z4857 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2061 u72 72),Z6198,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2973 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4240,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1513,Z5128,Z1513,Z1513⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R Z6700 u52 52) u116 116),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,⟨Z3211,(R (R Z7765 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z923 82),Z4588,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1630,Z5476,Z1630,Z1630⟩,⟨(R u37 Z2703 37),(R Z6884 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3339⟩⟩,⟨⟨⟨Z177,Z3694,Z177,Z177⟩,⟨(R Z1198 u85 85),(R (R Z4789 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1891 101),Z5998,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2881 u52 52),Z7134,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3882,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2147 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7460,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u47 Z733 47),Z4328,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1534,Z5154,Z1534,Z1534⟩,⟨(R u47 Z2444 47),Z6746,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3268,(R (R Z7850 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z964 91),Z4659,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,Z5568,Z1650,Z1650⟩,⟨Z2766,(R Z6915 u6 6),Z2766,Z2766⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1026 82),(R (R Z4733 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1733 u38 38),Z5735,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2800,(R Z6990 u6 6),Z2800,Z2800⟩⟩,⟨⟨Z343,Z3780,Z343,Z343⟩,⟨Z1229,(R (R Z4811 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1962 37),(R (R (R Z6085 u6 6) u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2924 57),Z7228,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z602,(R (R Z4028 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1423 91),Z5003,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2256 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3138 121),(R (R Z7663 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z806,Z4444,Z806,Z806⟩,⟨(R u27 Z1559 27),Z5192,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,Z6792,Z2547,Z2547⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1132 82),(R (R Z4755 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1811,Z5811,Z1811,Z1811⟩,⟨Z2829,(R (R (R Z7031 u6 6) u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4838 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2032 u38 38),Z6138,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2945 121),Z7262,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u77 Z654 77),Z4100,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1501,Z5096,Z1501,Z1501⟩,⟨(R u108 Z2272 108),(R (R Z6614 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3188,(R (R Z7708 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4540,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨(R Z2616 u52 52),Z6848,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1162 21),(R (R Z4774 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1851,Z5869,Z1851,Z1851⟩,⟨Z2858,(R (R Z7078 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,⟨Z1356,(R (R Z4865 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u121 Z2093 121),(R (R Z6217 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),Z7435,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4264,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1517,Z5135,Z1517,Z1517⟩,⟨(R u47 Z2389 47),(R Z6716 u6 6),(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3239,Z7774,Z3239,Z3239⟩⟩,⟨⟨(R u82 Z927 82),Z4604,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1635,Z5487,Z1635,Z1635⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6893 u6 6),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3353⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3722,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1202,(R (R Z4793 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1896 101),Z6018,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2889,Z7142,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z555 91),Z3891,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2159 108),Z6342,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7467,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u77 Z753 77),Z4364,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1539,Z5163,Z1539,Z1539⟩,⟨(R u46 Z2451 46),Z6753,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3272⟩,⟨⟨(R u91 Z973 91),Z4672,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5587,Z1654,Z1654⟩,⟨(R Z2776 u38 38),(R Z6936 u6 6),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u116 116),(R (R Z4740 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1755,Z5747,Z1755,Z1755⟩,⟨Z2804,(R Z6998 u6 6),Z2804,Z2804⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3787,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1238,(R (R Z4815 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z6089 u6 6),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2932 121),Z7236,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4040 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2260 108),(R (R Z6553 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3149 121),(R (R Z7683 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,Z4464,Z813,Z813⟩,⟨(R u27 Z1571 27),Z5318,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2564 u18 18) u52 52),(R (R Z6825 u52 52) u116 116),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,(R (R Z4759 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1815,Z5815,Z1815,Z1815⟩,⟨Z2837,(R Z7035 u6 6),Z2837,Z2837⟩⟩,⟨⟨Z480,Z3833,Z480,Z480⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4845 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6166,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),Z7271,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z663 77),Z4120,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1505,Z5100,Z1505,Z1505⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6624,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨Z3199,(R (R Z7737 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u82 Z911 82),Z4556,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1621,Z5444,Z1621,Z1621⟩,⟨Z2633,Z6855,Z2633,Z2633⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R (R Z4779 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z1859 108),(R Z5954 u6 6),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2863,Z7110,Z2863,Z2863⟩⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,⟨(R u27 Z1377 27),(R (R Z4871 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2106 121),Z6223,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z705 77),Z4288,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1526,Z5139,Z1526,Z1526⟩,⟨(R u47 (R Z2403 u45 45) 47),(R Z6723 u6 6),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,⟨Z3259,Z7794,Z3259,Z3259⟩⟩,⟨⟨(R u82 Z932 82),Z4620,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1642,Z5504,Z1642,Z1642⟩,⟨(R u101 Z2732 101),(R Z6902 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3384⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3746,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,(R (R Z4797 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6029 u6 6),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2899,Z7150,Z2899,Z2899⟩⟩,⟨⟨Z565,(R (R Z3984 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1395 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2188 47),Z6452,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u108 Z3090 108),Z7486,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u77 Z764 77),Z4384,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1543,Z5175,Z1543,Z1543⟩,⟨(R u108 Z2480 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3276⟩,⟨⟨(R u91 Z982 91),Z4688,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5661,Z1658,Z1658⟩,⟨Z2783,(R Z6943 u6 6),Z2783,Z2783⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36736 ok36736)
