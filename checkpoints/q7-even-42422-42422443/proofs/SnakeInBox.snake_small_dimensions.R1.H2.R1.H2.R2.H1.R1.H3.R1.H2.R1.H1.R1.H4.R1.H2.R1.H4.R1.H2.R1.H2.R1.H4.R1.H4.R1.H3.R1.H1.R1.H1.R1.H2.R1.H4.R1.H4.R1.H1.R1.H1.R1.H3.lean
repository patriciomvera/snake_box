import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s24776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318682636312) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 9298194924635115274264) (lf 7315365933) (lf 7315365933)) (node (lf 131955422773452) (lf 120955406614536) (lf 131955422773452) (lf 131955422773452)) (lf 17249018041)) (node (node (lf 147337511141389) (lf 954855489308098600) (lf 147337511141389) (lf 147337511141389)) (node (lf 4362543129) (lf 9297969747952281223198) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703500) (lf 8191237152325639897102) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9445881521099733975230)) (node (node (lf 12416393365) (lf 1116999922052169780) (lf 12416393365) (lf 12416393365)) (node (lf 139100905906333) (lf 9297996777246626889772) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098343) (lf 8781587012478017601562) (lf 8121098343) (lf 8121098343)) (lf 3522841)) (node (node (lf 10671579279) (lf 131948912312387) (lf 10671579279) (lf 10671579279)) (node (lf 8486466157489704943750) (lf 12013633548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372022478413690945710) (lf 9445615774628938547260) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375457))) (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 8486258964412544385052) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 7674512144379207122956) (lf 16443416773) (lf 16443416773)) (lf 9372081034554964132026)) (node (node (lf 1155209) (lf 1144021519011135528) (lf 1155209) (lf 1155209)) (node (lf 1531963) (lf 6420241649148895789096) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 882786895388770324) (lf 140202699612375) (lf 140202699612375)) (lf 70926889525345)) (node (node (lf 8043618172539944263818) (lf 1135009370007896122) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 8486529190285791756334) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 999906875724562468) (lf 7449976939) (lf 7449976939)) (lf 3195179)) (node (node (lf 12953297049) (lf 1135032463510175844) (lf 12953297049) (lf 12953297049)) (node (lf 1679555) (lf 135802839924772) (lf 1679555) (lf 1679555)) (node (lf 140753663541484) (lf 8707854109065387671632) (lf 140753663541484) (lf 140753663541484)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 1144000076588236828) (lf 4630618117) (lf 4630618117)) (node (lf 33538661720085) (lf 6862999529118679597084) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150809) (lf 108861046964236) (lf 14430150809) (lf 14430150809)) (lf 141304224719085)) (node (node (lf 46732801187861) (lf 1116987274916986924) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504365) (lf 9150395800859894513704) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 8117450179329202356244) (lf 15772459235) (lf 15772459235)) (lf 141304224686273)) (node (node (lf 10478164998020038606860) (lf 1116999922857476160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601592) (lf 8412670162993851039802) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314407980) (lf 129754989428796) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3350935)) (node (node (lf 3154452519) (lf 1144046256076603504) (lf 3154452519) (lf 3154452519)) (node (lf 15906513101) (lf 17181335680) (lf 15906513101) (lf 15906513101)) (lf 1859763) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1080950781316562974) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 9150620974244193681436) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 81373390077966) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 14429659287) (lf 1116988374428614702) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187765) (lf 1144006672785342504) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156740) (lf 107762474844186) (lf 134156258156740) (lf 134156258156740)) (lf 3178765)) (node (node (lf 14832345229) (lf 1144030866671910996) (lf 14832345229) (lf 14832345229)) (node (lf 1859779) (lf 1117018059967332448) (lf 1859779) (lf 1859779)) (node (lf 62129856897071) (lf 120960238452816) (lf 62129856897071) (lf 62129856897071)) (lf 3342667)) (node (node (lf 12349415590) (lf 9150341748868272947224) (lf 12349415590) (lf 12349415590)) (node (lf 7449731087) (lf 5682263782215928414216) (lf 7449731087) (lf 7449731087)) (lf 16980549813) (lf 810731505138958360)))) (node (node (node (node (lf 155655) (lf 756690508633669660) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 7895918118056491204636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (lf 8389615675)) (node (node (lf 7527046286980775231620) (lf 107213658783784) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 8486340030305348829214) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 693635708891643924) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841401)) (node (node (lf 1515673) (lf 1144021519816441908) (lf 1515673) (lf 1515673)) (node (lf 9298023808194401632412) (lf 8855392013067104190508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 843817) (lf 13288128548) (lf 843817) (lf 843817)) (lf 3293467)) (node (node (lf 12819095695) (lf 138547794247776) (lf 12819095695) (lf 12819095695)) (node (lf 663623) (lf 12013649934) (lf 663623) (lf 663623)) (node (lf 62129856946257) (lf 8191291225207982391364) (lf 62129856946257) (lf 62129856946257)) (lf 3539297))) (node (node (node (lf 1335435) (lf 85768349966364) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 6420241642551826022428) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330671253) (lf 6936669403027247153164) (lf 121510330671253) (lf 121510330671253)) (lf 70926889492541)) (node (node (lf 114358739894408) (lf 878304193461829676) (lf 114358739894408) (lf 114358739894408)) (node (lf 138001528627387) (lf 774711501327269928) (lf 138001528627387) (lf 138001528627387)) (node (lf 1004422578034032798) (lf 103364025614356) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926621089857)) (node (node (lf 15944730714125) (lf 954870336271843392) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 7084387492795500675124) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 990900775847247908) (lf 15906726115) (lf 15906726115)) (lf 3375413)) (node (node (lf 303139) (lf 1080990367493259366) (lf 303139) (lf 303139)) (node (lf 1695939) (lf 13154803780) (lf 1695939) (lf 1695939)) (node (lf 140753663525072) (lf 9445795929609149972560) (lf 140753663525072) (lf 140753663525072)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 878296495940796446) (lf 9463472261) (lf 9463472261)) (node (lf 93091568007182266614972436) (lf 7084387479601361141788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14363033752) (lf 129751768203276) (lf 14363033752) (lf 14363033752)) (lf 141304224653501)) (node (node (lf 117110136316053) (lf 1144008872681259052) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570860077) (lf 8486340035802906968104) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 8781587009179482718228) (lf 1876069) (lf 1876069)) (lf 1157564759124345024)) (node (node (lf 12684861595) (lf 1144021520621748288) (lf 12684861595) (lf 12684861595)) (node (lf 17248559295) (lf 8486529196882861523002) (lf 17248559295) (lf 17248559295)) (node (lf 139104127639781) (lf 114362363281476) (lf 139104127639781) (lf 139104127639781)) (lf 3506497)) (node (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1112497972765573188) (lf 15906611405) (lf 15906611405)) (lf 8121131093) (lf 3211649))) (node (node (node (lf 1122313) (lf 1135014319085289502) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 6862945487022662680606) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 882783596853886990) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747966)) (node (node (lf 7895918115861830975622) (lf 864790093830291508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 9150666016837537234984) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526599) (lf 122056126218266) (lf 131407143526599) (lf 131407143526599)) (lf 3293453)) (node (node (lf 121508719730837) (lf 1080981567642140758) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276964839618) (lf 1135039055815114848) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361578709332567638062) (lf 140751448047696) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342673)) (node (node (lf 3959808045) (lf 8486313005409049673752) (lf 3959808045) (lf 3959808045)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (lf 991351) (lf 864774700667502616)))) (node (node (node (node (lf 548899) (lf 878296495806578716) (lf 548899) (lf 548899)) (node (lf 15839232173) (lf 6346436651858344083484) (lf 15839232173) (lf 15839232173)) (node (lf 51132995510293) (lf 8117504215927661133832) (lf 51132995510293) (lf 51132995510293)) (lf 16980599019)) (node (node (lf 1216014782356905990) (lf 1035935127954047016) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711622837) (lf 1080950779504492574) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 7674539170375017906196) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808609)) (node (node (lf 50031738724379) (lf 963872584167505978) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 8855464070661142249516) (lf 4362592315) (lf 4362592315)) (node (lf 991333) (lf 15838576676) (lf 991333) (lf 991333)) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 139651063988320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436383241) (lf 1071955127537877012) (lf 5436383241) (lf 5436383241)) (node (lf 8657969261) (lf 8707854102468317904964) (lf 8657969261) (lf 8657969261)) (lf 3244397))) (node (node (node (lf 1597603) (lf 1035913685531148316) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 7822194192156302082076) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8707556834106585333772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672658419772)) (node (node (lf 10403094675) (lf 94567328907308) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 9297933724652820332584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 120956211920916) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 51129237069837) (lf 1026926277485690944) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 9150422829054728552500) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 1071971067906097188) (lf 1941613) (lf 1941613)) (lf 3359031)) (node (node (lf 55528894308389) (lf 1135033563021803622) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 16577593424) (lf 1794243) (lf 1794243)) (lf 2007251) (lf 3539321))) (node (node (node (lf 13221601413) (lf 864777999202385950) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759956) (lf 9297996768450533867548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 8117414146134136815628) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 7822230220957885309074) (lf 864786795295408174) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311925) (lf 864783493874843688) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930162274341) (lf 8781641052375011262484) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 121506572230805) (lf 1026937276360065108) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 1080969471202164800) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057627309) (lf 130855037943876) (lf 132507057627309) (lf 132507057627309)) (lf 3260741)) (node (node (lf 11745419399) (lf 6862891440528599253016) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 990906279244038224) (lf 6376005711) (lf 6376005711)) (lf 7852564533) (lf 105562444947520))) (node (node (node (lf 756688309476966532) (lf 774711499381112872) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023591) (lf 9150341752166807830558) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 114358739402766) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985951)) (node (node (lf 1261038683667218452) (lf 107214464090164) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115557138589) (lf 8486285994806401679404) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108016365720846502) (lf 8117414153830718210074) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260687)) (node (node (lf 17044242358287) (lf 1135024766928781398) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 140752253354076) (lf 132507192058031) (lf 132507192058031)) (lf 3178845)) (node (node (lf 1342130966160048162) (lf 9150422813661565763608) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14966972559) (lf 84671522357256) (lf 14966972559) (lf 14966972559)) (lf 2040055) (lf 107212585041944)))) (node (node (node (node (lf 1204357) (lf 878300893853155356) (lf 1204357) (lf 1204357)) (node (lf 129754989961356) (lf 7822176177757792567324) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330785989) (lf 666609713080860684) (lf 121510330785989) (lf 121510330785989)) (lf 17114816731)) (node (node (lf 7600842271574514024582) (lf 1116999921246863400) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416524441) (lf 9150611968144450551838) (lf 12416524441) (lf 12416524441)) (node (lf 52232909938719) (lf 8781343814799604269076) (lf 52232909938719) (lf 52232909938719)) (lf 70927023611969)) (node (node (lf 10404369013426501156891) (lf 1035930178205564986) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341807) (lf 8412553062806469427246) (lf 4228341807) (lf 4228341807)) (node (lf 8121098281) (lf 990895278289027108) (lf 8121098281) (lf 8121098281)) (lf 3227941)) (node (node (lf 1302681) (lf 1080989267981631588) (lf 1302681) (lf 1302681)) (node (lf 876611) (lf 1112496870435356698) (lf 876611) (lf 876611)) (node (lf 141303419363565) (lf 8117504250012521594950) (lf 141303419363565) (lf 141303419363565)) (lf 3211631))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 1532083) (lf 9150359765465805717532) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 882782497342259212) (lf 14967038103) (lf 14967038103)) (lf 141304224768189)) (node (node (lf 1220629) (lf 1035922481624170540) (lf 1220629) (lf 1220629)) (node (lf 35738222026805) (lf 9150368779262130241576) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088922204) (lf 140747421515796) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358969537)) (node (node (lf 51131384569877) (lf 1080969473014235200) (lf 51131384569877) (lf 51131384569877)) (node (lf 9371810785588751483038) (lf 1080962874132398132) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129722662957) (lf 108864268189756) (lf 62129722662957) (lf 62129722662957)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 1117024657037197379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925259) (lf 15973376110) (lf 1925259) (lf 1925259)) (lf 2056419) (lf 3391869))) (node (node (node (lf 2617368583) (lf 86870747512862) (lf 2617368583) (lf 2617368583)) (node (lf 516119) (lf 1080949679992864796) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 7674737324360576057356) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 1026916381881040942) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 9298113868637915480104) (lf 33538661785629) (lf 33538661785629)) (node (lf 134156258156770) (lf 846761396367818778) (lf 134156258156770) (lf 134156258156770)) (lf 3514795)) (node (node (lf 10537312397) (lf 1117009268907638868) (lf 10537312397) (lf 10537312397)) (node (lf 811075) (lf 9150666030031676768320) (lf 811075) (lf 811075)) (node (lf 9298240007368015970476) (lf 122059079008326) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162443)) (node (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8117197971152999383048) (lf 7449731143) (lf 7449731143)) (lf 16712114389) (lf 878288798956634136))) (node (node (node (lf 1155085) (lf 878300894658461736) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 6862999530218191224862) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 130851414065166) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 10268893333) (lf 1035935128759353396) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472861) (lf 9150395803058917769260) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584145509) (lf 8707745992987516633114) (lf 7584145509) (lf 7584145509)) (lf 3375385)) (node (node (lf 10551816850382935736334) (lf 125357412614240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035945575865442498) (lf 9372063014101892137072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140203773452463) (lf 130857722298476) (lf 140203773452463) (lf 140203773452463)) (lf 3342685)) (node (node (lf 4094009381) (lf 1116976278525444120) (lf 4094009381) (lf 4094009381)) (node (lf 7584096337) (lf 103363220307976) (lf 7584096337) (lf 7584096337)) (lf 2039929) (lf 1080947480969371672))))) (node (node (node (node (node (lf 155653) (lf 1143997877564981272) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 6198817663272125448220) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 122054918258696) (lf 5839167571) (lf 5839167571)) (lf 1153058410315284664)) (node (node (lf 1206988891270258692) (lf 954870334661230632) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8120705081) (lf 7822257243650597011486) (lf 8120705081) (lf 8120705081)) (node (lf 995415378645057692) (lf 9445615749340171108366) (lf 995415378645057692) (lf 995415378645057692)) (lf 9445881518900173848766)) (node (node (lf 1253525) (lf 1135006071473012788) (lf 1253525) (lf 1253525)) (node (lf 7084401006900703232156) (lf 9150449846254446313516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584145449) (lf 9445669799132769419290) (lf 7584145449) (lf 7584145449)) (lf 3162395)) (node (node (lf 12819095707) (lf 131954482479200) (lf 12819095707) (lf 12819095707)) (node (lf 5436399685) (lf 16577036300) (lf 5436399685) (lf 5436399685)) (node (lf 1974385) (lf 7674737355146901635140) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 1335431) (lf 954870333855924252) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 8855193845887406506012) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295802005) (lf 8117234002149041668108) (lf 14295802005) (lf 14295802005)) (lf 2072701)) (node (node (lf 14026907785) (lf 810742500255236140) (lf 14026907785) (lf 14026907785)) (node (lf 4094124059) (lf 6641602578033813061672) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579599) (lf 936830091722522644) (lf 140202699579599) (lf 140202699579599)) (lf 70926889525313)) (node (node (lf 8043618171440365453450) (lf 1144016569262653498) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341855) (lf 9150611976940543574062) (lf 8523341855) (lf 8523341855)) (node (lf 893035) (lf 1062957271447273508) (lf 893035) (lf 893035)) (lf 3244331)) (node (node (lf 1581213) (lf 1144039659006836836) (lf 1581213) (lf 1581213)) (node (lf 1794253) (lf 114361222430756) (lf 1794253) (lf 1794253)) (node (lf 132507124990160) (lf 8781641085360360095824) (lf 132507124990160) (lf 132507124990160)) (lf 3539315))) (node (node (node (lf 2483200005) (lf 1144021518205829148) (lf 2483200005) (lf 2483200005)) (node (lf 93089501971846011145191444) (lf 7084360458003596869660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711868569) (lf 114358605185036) (lf 16711868569) (lf 16711868569)) (lf 141304224719069)) (node (node (lf 83417800140907063963435012) (lf 1116999921515298860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504349) (lf 9371756729744811786280) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 7674737328758622568468) (lf 15772475619) (lf 15772475619)) (lf 141303956250817)) (node (node (lf 10478164998020038557708) (lf 1135012668542779456) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441222253865320508) (lf 8486457139288823463994) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429788191944845590572) (lf 130854501072956) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375425)) (node (node (lf 6912548903) (lf 1144046259834699888) (lf 6912548903) (lf 6912548903)) (node (lf 14832738501) (lf 17180917879) (lf 14832738501) (lf 14832738501)) (lf 9224480056518695862450) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1116979578335592478) (lf 13355835527) (lf 13355835527)) (node (lf 1515671) (lf 9298194926834138529820) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 7231790287708884205582) (lf 16846151899) (lf 16846151899)) (lf 70927023824991)) (node (node (lf 14429642899) (lf 1135002772938129454) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187757) (lf 8486529186987256873000) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 108861986488346) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 14832607389) (lf 117657073090646) (lf 14832607389) (lf 14832607389)) (node (lf 1613893) (lf 1080990361923141728) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 122059750096976) (lf 69826572574767) (lf 69826572574767)) (lf 3178833)) (node (node (lf 11342758024) (lf 8855220865286147522584) (lf 11342758024) (lf 11342758024)) (node (lf 14027448519) (lf 666607514057605128) (lf 14027448519) (lf 14027448519)) (lf 16443547861) (lf 878300893584719896)))) (node (node (node (node (lf 286727) (lf 756690503801831452) (lf 286727) (lf 286727)) (node (lf 59927477723149) (lf 711654509474201628) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 7305793433487435923464) (lf 14698569875) (lf 14698569875)) (lf 8523833403)) (node (node (lf 1171471) (lf 1026913083346157608) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 9150422816960100646942) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616360984732) (lf 84672327663636) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 70927023841377)) (node (node (lf 1269787) (lf 864793392365174842) (lf 1269787) (lf 1269787)) (node (lf 9298010295745849426076) (lf 9298113870836938735660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121098341) (lf 13959299108) (lf 8121098341) (lf 8121098341)) (lf 3326235)) (node (node (lf 14966579343) (lf 138546787385411) (lf 14966579343) (lf 14966579343)) (node (lf 5436399625) (lf 12013699092) (lf 5436399625) (lf 5436399625)) (node (lf 8657969263) (lf 8781587035567761784900) (lf 8657969263) (lf 8657969263)) (lf 3359079))) (node (node (node (lf 1597579) (lf 107212853477404) (lf 1597579) (lf 1597579)) (node (lf 130854635823246) (lf 6641602571436743295004) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002017000365523092) (lf 7231817308207136849932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926889361469)) (node (node (lf 1204243) (lf 864785695783780396) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 8412490009113151242280) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144036915530088606) (lf 107762072190996) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926620958785)) (node (node (lf 33537051025429) (lf 963875882702389312) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114341567) (lf 837768493180338228) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 990906273405468708) (lf 16846266603) (lf 16846266603)) (lf 3391797)) (node (node (lf 124256760676515) (lf 1117019160754192486) (lf 124256760676515) (lf 124256760676515)) (node (lf 1794255) (lf 16577495108) (lf 1794255) (lf 1794255)) (lf 111830139851395718072385586) (lf 3424633))) (node (node (node (lf 10000343173) (lf 783713205909569566) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447573) (lf 837755299040804892) (lf 103916265447573) (lf 103916265447573)) (node (lf 136353804877976) (lf 130851279847436) (lf 136353804877976) (lf 136353804877976)) (lf 141304224522429)) (node (node (lf 117110136348821) (lf 1144021519279570988) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570860061) (lf 8855274917277769089064) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 9445669795834234535956) (lf 7315693637) (lf 7315693637)) (lf 1157564758855909568)) (node (node (lf 14832345243) (lf 116557561462868) (lf 14832345243) (lf 14832345243)) (node (lf 12953559225) (lf 9150620990736868098106) (lf 12953559225) (lf 12953559225)) (node (lf 139104396091621) (lf 120959433146436) (lf 139104396091621) (lf 139104396091621)) (lf 3522881)) (node (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 14832738445) (lf 1062957276212330564) (lf 14832738445) (lf 14832738445)) (lf 8121131061) (lf 83572212391960))) (node (node (node (lf 2751668233) (lf 1144001176099864606) (lf 2751668233) (lf 2751668233)) (node (lf 1564823) (lf 756691605259616286) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 103363622961166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 9298239969427482083368) (lf 139100906021037) (lf 139100906021037)) (node (lf 127008828350631) (lf 129752707727386) (lf 127008828350631) (lf 127008828350631)) (lf 3326221)) (node (node (lf 121508719730829) (lf 1117010364661170262) (lf 121508719730829) (lf 121508719730829)) (node (lf 954875284410613892) (lf 1144046255204073568) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192090855) (lf 122060555403356) (lf 132507192090855) (lf 132507192090855)) (lf 3359063)) (node (node (lf 7181131821) (lf 7822257240352062128152) (lf 7181131821) (lf 7181131821)) (node (lf 16040714439) (lf 7674512142180183867400) (lf 16040714439) (lf 16040714439)) (lf 1040503) (lf 954846693215076376)))) (node (node (node (node (lf 9518817198302440767492) (lf 783712106397941788) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15839109260) (lf 6641584557038233780252) (lf 15839109260) (lf 15839109260)) (node (lf 14832804051) (lf 78074720927756) (lf 14832804051) (lf 14832804051)) (lf 16980599003)) (node (node (lf 1216014783430647814) (lf 1080956278874701864) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526441) (lf 1116979577060327454) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8117261028144852451348) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 50031738740763) (lf 102263910301754) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592303) (lf 9372026947921477763116) (lf 4362592303) (lf 4362592303)) (node (lf 8120999977) (lf 15972810788) (lf 8120999977) (lf 8120999977)) (lf 3440927)) (node (node (lf 10671595673) (lf 1035953267949748324) (lf 10671595673) (lf 10671595673)) (node (lf 565257) (lf 12013748250) (lf 565257) (lf 565257)) (node (lf 7584194641) (lf 8707863109667572662340) (lf 7584194641) (lf 7584194641)) (lf 3260781))) (node (node (node (lf 7158066364012550996100) (lf 1035935127148740636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434227) (lf 774704904257503260) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 9445426597056309575692) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658288700)) (node (node (lf 14161191059) (lf 107213927219244) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 9371720700947792756776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 122055723565076) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002353)) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 9297996781644673400884) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930667) (lf 1153035862406725668) (lf 68727060930667) (lf 68727060930667)) (lf 3424567)) (node (node (lf 55528894341157) (lf 1144040758518464614) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 15839158380) (lf 1925315) (lf 1925315)) (lf 2007219) (lf 3187075))) (node (node (node (lf 13221666949) (lf 954849991749959710) (lf 13221666949) (lf 13221666949)) (node (lf 1098979476296319124) (lf 963856088607408156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376104027) (lf 8781496932788888633356) (lf 6376104027) (lf 6376104027)) (lf 139104127525053)) (node (node (lf 7822230218758660702340) (lf 963865987097739310) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221912093) (lf 8412580081105698816040) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681093) (lf 8781650059574266019860) (lf 130307497681093) (lf 130307497681093)) (lf 3326211)) (node (node (lf 103914386186381) (lf 1035944471856726100) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1116998268757999680) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 140750642741316) (lf 139104127590573) (lf 139104127590573)) (lf 3342661)) (node (node (lf 15503581351) (lf 702645111196188696) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 1062963873282097232) (lf 7449747535) (lf 7449747535)) (lf 7852433461) (lf 702645114081869848))) (node (node (node (lf 1155211) (lf 878296496611885096) (lf 1155211) (lf 1155211)) (node (lf 9076653869361316282518) (lf 9297915704756752678942) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 120955809267726) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 10330428896601853558792) (lf 1026919680415924276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472885) (lf 9150368781461153497132) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108012517094375590) (lf 8191201130125690634266) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293455)) (node (node (lf 34636696870927) (lf 1144031962425442390) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 9150666049822886068324) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 129757271130206) (lf 140203907735759) (lf 140203907735759)) (lf 3195229)) (node (node (lf 1342130966965370924) (lf 9297996766251510611992) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040714383) (lf 8117261021547782684680) (lf 16040714383) (lf 16040714383)) (lf 2089207) (lf 1026904287253135384)))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 81373255860236) (lf 14832804037) (lf 14832804037)) (lf 17114816699)) (node (node (lf 1171597) (lf 1134999474403246120) (lf 1171597) (lf 1171597)) (node (lf 16711622825) (lf 9150620975343705309214) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 9445426601454356086804) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590897)) (node (node (lf 10404369013426366930962) (lf 1080966174479351866) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341791) (lf 9150422825756193669166) (lf 4228341791) (lf 4228341791)) (node (lf 925737) (lf 999902477677985828) (lf 925737) (lf 925737)) (lf 3309861)) (node (node (lf 12953313433) (lf 1117018061242564708) (lf 12953313433) (lf 12953313433)) (node (lf 876635) (lf 1112511164086730778) (lf 876635) (lf 876635)) (node (lf 132507192107217) (lf 8707800060372300988486) (lf 132507192107217) (lf 132507192107217)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1116999920441557020) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 9297933718055750565916) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 1152998479011020812) (lf 14430036119) (lf 14430036119)) (lf 139105067180253)) (node (node (lf 29139004497941) (lf 1035935128222482476) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026797) (lf 8412526037910170271784) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088922192) (lf 7231970434992514236436) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304358904001)) (node (node (lf 51131384569869) (lf 1080969471201927232) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 1135006070466150452) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 114361826410556) (lf 68727060930605) (lf 68727060930605)) (lf 3440955)) (node (node (lf 88255274414894044026257412) (lf 1117024662070427760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058124478226382986) (lf 15972884590) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056403) (lf 3416479))) (node (node (node (lf 4764852231) (lf 107212987695134) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123072213014) (lf 1144000075715575836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 8117504218126684389388) (lf 14832853203) (lf 14832853203)) (lf 9445872513899808129212)) (node (node (lf 2080579607) (lf 1035923581135798318) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810925) (lf 1080956277062631464) (lf 68723570810925) (lf 68723570810925)) (node (lf 129757741859012) (lf 882790193923653658) (lf 129757741859012) (lf 129757741859012)) (lf 3547567)) (node (node (lf 12684861589) (lf 1135023663659057236) (lf 12684861589) (lf 12684861589)) (node (lf 1614019) (lf 9372026958916594040896) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 129755660517446) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195211)) (node (node (lf 2751782921) (lf 6641584554839210524696) (lf 2751782921) (lf 2751782921)) (node (lf 5302181903) (lf 5460875831733246869512) (lf 5302181903) (lf 5302181903)) (lf 16712114357) (lf 756688309610414104))) (node (node (node (lf 1206988891270258692) (lf 837761898996252712) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3825639449) (lf 810734800788160542) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 140747018862606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 84122774184073) (lf 1080962875944468532) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996946589) (lf 9297969755648862617644) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121016421) (lf 9445615755937240875034) (lf 8121016421) (lf 8121016421)) (lf 3408153)) (node (node (lf 10551960965571011592206) (lf 126453166162016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 963883583311200390) (lf 9372081028500401651824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9372026984762366017742) (lf 140753327095916) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162463)) (node (node (lf 3020201997) (lf 1134990677303361560) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756686) (lf 107761266884616) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13872528070710259515448) (lf 1116976279800709144))))) (node (node (node (node (node (lf 286725) (lf 711654512359882780) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 6641539521041959993372) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 129751499767816) (lf 14430150867) (lf 14430150867)) (lf 2056315)) (node (node (lf 11611119757) (lf 963862688562855976) (lf 11611119757) (lf 11611119757)) (node (lf 3825541145) (lf 837756398552432670) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763703452) (lf 8117504219226196017166) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9408965512754617893054)) (node (node (lf 10268876937) (lf 1135014320561684532) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808194401697964) (lf 9298023798844391161900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 991335) (lf 12616957988) (lf 991335) (lf 991335)) (lf 3195163)) (node (node (lf 14966579355) (lf 136348770959456) (lf 14966579355) (lf 14966579355)) (node (lf 581701) (lf 882803942651101196) (lf 581701) (lf 581701)) (node (lf 7584211053) (lf 9445624786226239815748) (lf 7584211053) (lf 7584211053)) (lf 3490145))) (node (node (node (lf 1597575) (lf 963856091493089308) (lf 1597575) (lf 1597575)) (node (lf 104465350049934) (lf 9150341751067296202780) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443416725) (lf 8781316788803793485836) (lf 16443416725) (lf 16443416725)) (lf 68727732019293)) (node (node (lf 1712269) (lf 878300894926897196) (lf 1712269) (lf 1712269)) (node (lf 94905178124558541550665754) (lf 6862963506918730334248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 990873288056274964) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 8043618172539877081226) (lf 1144021520219095098) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 9150620984139798331438) (lf 12953575611) (lf 12953575611)) (node (lf 909419) (lf 1153029265336860708) (lf 909419) (lf 909419)) (lf 3309867)) (node (node (lf 1581209) (lf 1144039662764933220) (lf 1581209) (lf 1581209)) (node (lf 1925325) (lf 12617932860) (lf 1925325) (lf 1925325)) (node (lf 1153054011731837136) (lf 8707863116264642429008) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 756691608145297438) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 810733701276532764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852185) (lf 120955675049996) (lf 16711852185) (lf 16711852185)) (lf 141304224719037)) (node (node (lf 83418980840616371454885892) (lf 1135001673426501676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860085) (lf 837761896110571560) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772442787) (lf 8781541973183208931348) (lf 15772442787) (lf 15772442787)) (lf 1157564759124410608)) (node (node (lf 10537361557) (lf 1135014321366990912) (lf 10537361557) (lf 10537361557)) (node (lf 1441222253865320504) (lf 1035930175722487866) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13429788193594314358828) (lf 140750105870396) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408193)) (node (node (lf 6912598055) (lf 1135043454868357240) (lf 6912598055) (lf 6912598055)) (node (lf 15906480325) (lf 17181892736) (lf 15906480325) (lf 15906480325)) (lf 2007157) (lf 3408255))) (node (node (node (lf 13355901063) (lf 1116999920575774750) (lf 13355901063) (lf 13355901063)) (node (lf 1564851) (lf 6346436652957855711262) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 7674539167076483022862) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 14429708439) (lf 1144009972192886830) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472891) (lf 8855464068462118993960) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449927751) (lf 114359544709146) (lf 7449927751) (lf 7449927751)) (lf 3244301)) (node (node (lf 103914386137229) (lf 1026938372113596502) (lf 103914386137229) (lf 103914386137229)) (node (lf 6778691653) (lf 1117019159478976608) (lf 6778691653) (lf 6778691653)) (node (lf 110621361578709332567834702) (lf 129756331606096) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211601)) (node (node (lf 101166412513416) (lf 6862999526919656341528) (lf 101166412513416) (lf 101166412513416)) (node (lf 14966989007) (lf 81372987424776) (lf 14966989007) (lf 14966989007)) (lf 16443547829) (lf 837753102903230488)))) (node (node (node (node (lf 548871) (lf 878294296783290396) (lf 548871) (lf 548871)) (node (lf 130304812884109) (lf 9150296715071022415900) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 7674728314962298044424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255266875)) (node (node (lf 43433863667727) (lf 1026927928699289640) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 9297996769550045495326) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 6936669407425293664276) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 32437673631771) (lf 878307492936286266) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808193998979228) (lf 1080958476085887020) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 925797) (lf 14764703780) (lf 925797) (lf 925797)) (lf 3440925)) (node (node (lf 14966841503) (lf 138551552344160) (lf 14966841503) (lf 14966841503)) (node (lf 581641) (lf 9933086740) (lf 581641) (lf 581641)) (node (lf 7584211025) (lf 9445669822222513602628) (lf 7584211025) (lf 7584211025)) (lf 3178861))) (node (node (node (lf 1335443) (lf 1026906486276390940) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 6862963500321660567580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 7674539165976971395084) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 1812111379) (lf 878307491996762156) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221082) (lf 8486276985408123666472) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530023070) (lf 108861583835156) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 70926084087873)) (node (node (lf 51129237069845) (lf 105562445185088) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 8412553066105004310580) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 999913472794427428) (lf 16040943843) (lf 16040943843)) (lf 3424565)) (node (node (lf 29140078370853) (lf 1117019164512288870) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925327) (lf 13289021510) (lf 1925327) (lf 1925327)) (lf 2056437) (lf 3449251))) (node (node (node (lf 13221568645) (lf 810734803673841694) (lf 13221568645) (lf 13221568645)) (node (lf 846777897163571348) (lf 8486340029205837201436) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16644751512) (lf 140746884644876) (lf 16644751512) (lf 16644751512)) (lf 139104664527069)) (node (node (lf 6641530511650192507012) (lf 810743599766863918) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738221977645) (lf 9150422822457658785832) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 8191345242015231868948) (lf 7315693605) (lf 7315693605)) (lf 1157563659344281792)) (node (node (lf 86322065875085) (lf 116561319559252) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559293) (lf 9298194943326812946490) (lf 17248559293) (lf 17248559293)) (node (lf 132507057823917) (lf 122058944790596) (lf 132507057823917) (lf 132507057823917)) (lf 3547567)) (node (node (lf 15503532199) (lf 1144052853146370172) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 1112519962998456388) (lf 15906480269) (lf 15906480269)) (lf 8389566549) (lf 85771235647516))) (node (node (node (lf 9740061028098481635332) (lf 1144021518340046878) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023615) (lf 8412471989217083588638) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 107761669537806) (lf 1810525) (lf 1810525)) (lf 115457138711701987074490430)) (node (node (lf 10330428896601853558792) (lf 954870335466537012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 9372026945722454507560) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143297191) (lf 130852219371546) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)) (node (node (lf 8117414155484147122316) (lf 1117010368419266646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 1135043453861691488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735787) (lf 129757136912476) (lf 140203907735787) (lf 140203907735787)) (lf 3408215)) (node (node (lf 7181131823) (lf 837753100017549336) (lf 7181131823) (lf 7181131823)) (node (lf 13893165199) (lf 8117233999950018412552) (lf 13893165199) (lf 13893165199)) (lf 974951) (lf 963853892469833752)))) (node (node (node (node (lf 1106053) (lf 878297595318222876) (lf 1106053) (lf 1106053)) (node (lf 129754989961356) (lf 6862945485923151052828) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916741) (lf 8190993956846249820172) (lf 14295916741) (lf 14295916741)) (lf 16980598971)) (node (node (lf 1216014783430770703) (lf 1080971124227833896) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526425) (lf 1134993975838244894) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 8191048004439824875540) (lf 69825498701903) (lf 69825498701903)) (lf 70927023743073)) (node (node (lf 10404224882845128286226) (lf 107214866743354) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 8486313017503677579310) (lf 4362592287) (lf 4362592287)) (node (lf 827433) (lf 17180917796) (lf 827433) (lf 827433)) (lf 3490079)) (node (node (lf 1302685) (lf 1035953271707844708) (lf 1302685) (lf 1302685)) (node (lf 663561) (lf 846761400327438362) (lf 663561) (lf 663561)) (node (lf 70926084186193) (lf 8781650085962545086532) (lf 70926084186193) (lf 70926084186193)) (lf 3309933))) (node (node (node (lf 1089541) (lf 1080949681804935196) (lf 1089541) (lf 1089541)) (node (lf 483379) (lf 8486276978811053899804) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 9395535884) (lf 14430134471) (lf 14430134471)) (lf 141304224768237)) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 6641611585233067819048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 129752305074196) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 33537050976269) (lf 1035933476740448320) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 9298023803242437673012) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478821) (lf 999920069864292388) (lf 68726792478821) (lf 68726792478821)) (lf 3506487)) (node (node (lf 88253503491431971867082756) (lf 1144040762276560998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925339) (lf 16577822828) (lf 1925339) (lf 1925339)) (lf 2056439) (lf 3219847))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 1098981675319574676) (lf 9371909845535072895004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241869851) (lf 7674728317161321299980) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131228)) (node (node (lf 7822230220957683957892) (lf 95666840535086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311917) (lf 8855301938875533361192) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079493) (lf 8781713109969049321492) (lf 134706081079493) (lf 134706081079493)) (lf 3416479)) (node (node (lf 121506572230797) (lf 1080980471888609364) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1135012667535917120) (lf 581699) (lf 581699)) (node (lf 9298240007368016167116) (lf 114362497499206) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162439)) (node (node (lf 15503515783) (lf 711652310450946072) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 76974940848136) (lf 5436465167) (lf 5436465167)) (lf 16980582645) (lf 878287699444989976))) (node (node (node (lf 1171595) (lf 783718703467708456) (lf 1171595) (lf 1171595)) (node (lf 1515577) (lf 8855211861385427648542) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 122055320911886) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 1261038683667218440) (lf 1026927929504596020) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557073053) (lf 6862999537914772619308) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720617126) (lf 7674728324857902694426) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326223)) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 6912925767) (lf 9298276031209849946212) (lf 6912925767) (lf 6912925767)) (node (lf 140203907735727) (lf 130856782774366) (lf 140203907735727) (lf 140203907735727)) (lf 3277149)) (node (node (lf 1342130966965354530) (lf 963853889584152600) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8781650092566125265038) (lf 9127100424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023655) (lf 1035911486507892760)))) (node (node (node (node (lf 1597573) (lf 864776899690758172) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 756690505747988508) (lf 3154436111) (lf 3154436111)) (node (lf 16443482325) (lf 6936642381429482881036) (lf 16443482325) (lf 16443482325)) (lf 16846250171)) (node (node (lf 1171593) (lf 1135014319756378152) (lf 1171593) (lf 1171593)) (node (lf 16711622809) (lf 9298194927933650157598) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 9932406804) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889590881)) (node (node (lf 6862900449933387776138) (lf 1116994971498381370) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 8855301942174068244526) (lf 8523341883) (lf 8523341883)) (node (lf 991273) (lf 936856480001851428) (lf 991273) (lf 991273)) (lf 3326245)) (node (node (lf 1581215) (lf 1117018065000661092) (lf 1581215) (lf 1581215)) (node (lf 1486246157188972610) (lf 1466404) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 141303419363537) (lf 8781587036667273412678) (lf 141303419363537) (lf 141303419363537)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 1134992877333479452) (lf 1409392645) (lf 1409392645)) (node (lf 1466515) (lf 6862972507520915324956) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 103363488743436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067180221)) (node (node (lf 46731190542357) (lf 1080958477897957420) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026781) (lf 8486313014205142695976) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8117414150532183326740) (lf 6913040483) (lf 6913040483)) (lf 141304224751857)) (node (node (lf 10478020865789331144716) (lf 1080971125838446656) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 9150620987438333214772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68726792429613) (lf 120958896275516) (lf 68726792429613) (lf 68726792429613)) (lf 3506491)) (node (node (lf 88255274414894044227608580) (lf 1135039056821846128) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027432133) (lf 16577839214) (lf 14027432133) (lf 14027432133)) (lf 2056371) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1026907585788018718) (lf 13355786375) (lf 13355786375)) (node (lf 1515699) (lf 8486529180390187106332) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 9445669791436188024844) (lf 16846135515) (lf 16846135515)) (lf 9335178535360133824700)) (node (node (lf 5838675991) (lf 1080959577409585198) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 1116985074618466344) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155788370116) (lf 936833390257405978) (lf 134155788370116) (lf 134155788370116)) (lf 3383707)) (node (node (lf 14832345237) (lf 1135023667417153620) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (node (lf 9298240007367613317292) (lf 130855172161606) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260747)) (node (node (lf 2751766537) (lf 6862945483724127797272) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 78074452492296) (lf 7449862223) (lf 7449862223)) (lf 16980549861) (lf 774702708119928856))) (node (node (node (lf 147336437276676) (lf 864783496760524840) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120639541) (lf 8412526032412612132894) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 7231970431693979353102) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106334)) (node (node (lf 1253527) (lf 1080971125033140276) (lf 1253527) (lf 1253527)) (node (lf 139100905971885) (lf 7084387488397454164012) (lf 139100905971885) (lf 139100905971885)) (node (lf 843877) (lf 8117504225823265783834) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 10551960982613777399830) (lf 126456924258400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035941177349128326) (lf 12013600776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 140753461313646) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211615)) (node (node (lf 7315234853) (lf 8486529178191163850776) (lf 7315234853) (lf 7315234853)) (node (lf 16174948559) (lf 108860778528776) (lf 16174948559) (lf 16174948559)) (lf 17249018101) (lf 1116999920173121560))))) (node (node (node (node (node (lf 548869) (lf 878288799225069596) (lf 548869) (lf 548869)) (node (lf 59927477723173) (lf 6862900449926877265948) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698586323) (lf 130851011411976) (lf 14698586323) (lf 14698586323)) (lf 8523849851)) (node (node (lf 13758734477) (lf 92368305651752) (lf 13758734477) (lf 13758734477)) (node (lf 8120639529) (lf 8412553054010376405022) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763637916) (lf 8781650056275731136526) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2105473)) (node (node (lf 1253513) (lf 1144013270727770164) (lf 1253513) (lf 1253513)) (node (lf 9298023808194401697948) (lf 954857685445673004) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016361) (lf 13153894436) (lf 8121016361) (lf 8121016361)) (lf 3277083)) (node (node (lf 14966579351) (lf 136352529055840) (lf 14966579351) (lf 14966579351)) (node (lf 4765294601) (lf 936847138179645452) (lf 4765294601) (lf 4765294601)) (node (lf 70926084202605) (lf 8117504248913009967172) (lf 70926084202605) (lf 70926084202605)) (lf 3514795))) (node (node (node (lf 1204363) (lf 85771235885084) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 9297915703657241051164) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206597) (lf 84671790792716) (lf 134705007206597) (lf 134705007206597)) (lf 70926889492573)) (node (node (lf 1712265) (lf 837764098019508268) (lf 1712265) (lf 1712265)) (node (lf 105016045559963) (lf 7822194198753371848744) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088654) (lf 1071938082556903444) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 70926621089889)) (node (node (lf 1286173) (lf 954868683447631936) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9298194936729743179822) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 936857579513495588) (lf 16040960235) (lf 16040960235)) (lf 3326251)) (node (node (lf 105563720745112) (lf 1080990363735162982) (lf 105563720745112) (lf 105563720745112)) (node (lf 1679499) (lf 16577429564) (lf 1679499) (lf 1679499)) (node (lf 140753663541456) (lf 8781650092559614853200) (lf 140753663541456) (lf 140753663541456)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 774706006654812190) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 8486313007608072929308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16644751572) (lf 122055186694156) (lf 16644751572) (lf 16644751572)) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 1135014320024813612) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064438813) (lf 8412553059507934543912) (lf 33539064438813) (lf 33539064438813)) (node (lf 8634112179769926238370) (lf 8117504222524730900500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 10537361549) (lf 1144019867797536832) (lf 10537361549) (lf 10537361549)) (node (lf 12953575613) (lf 1080966172667281466) (lf 12953575613) (lf 12953575613)) (node (lf 132507057873125) (lf 108864805060676) (lf 132507057873125) (lf 132507057873125)) (lf 3440961)) (node (node (lf 11342766243) (lf 1135043458626453624) (lf 11342766243) (lf 11342766243)) (node (lf 13758931085) (lf 1112511166368432188) (lf 13758931085) (lf 13758931085)) (lf 8389599349) (lf 3441023))) (node (node (node (lf 13356032135) (lf 1134993976845107230) (lf 13356032135) (lf 13356032135)) (node (lf 1466535) (lf 6641584558137745408030) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 9529753614) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634747998)) (node (node (lf 14429642887) (lf 837768496066019380) (lf 14429642887) (lf 14429642887)) (node (lf 103916399665325) (lf 9150611973642008690728) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 120956614574106) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260685)) (node (node (lf 121506572181645) (lf 1035945571368353878) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 1117024657037197408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110620845065368920025317422) (lf 130855843250256) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293521)) (node (node (lf 12349415560) (lf 810731502253277208) (lf 12349415560) (lf 12349415560)) (node (lf 16040730831) (lf 7231790284410349322248) (lf 16040730831) (lf 16040730831)) (lf 16443416757) (lf 878304192119652376)))) (node (node (node (node (lf 286739) (lf 774704907143184412) (lf 286739) (lf 286739)) (node (lf 12617883788) (lf 9371657643955939688476) (lf 12617883788) (lf 12617883788)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (lf 17114833147)) (node (node (lf 1215997190170861574) (lf 1035920282600914984) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622745) (lf 1035914782559698974) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 7231817312605183361044) (lf 69825498701915) (lf 69825498701915)) (lf 70927023808625)) (node (node (lf 50029859676187) (lf 954865384912748602) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1135001672419639340) (lf 1564735) (lf 1564735)) (node (lf 7584129065) (lf 14898937892) (lf 7584129065) (lf 7584129065)) (lf 3490077)) (node (node (lf 122608365592719) (lf 139647305891936) (lf 122608365592719) (lf 122608365592719)) (node (lf 663621) (lf 936847138716516372) (lf 663621) (lf 663621)) (node (lf 70926084202577) (lf 8191345268403510935620) (lf 70926084202577) (lf 70926084202577)) (lf 3195245))) (node (node (node (lf 1597587) (lf 1026927927893983260) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 8117261023746805940236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68726792364093)) (node (node (lf 10134659219) (lf 954857688331354156) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065261234) (lf 8855211866882985787432) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915261587614) (lf 114359142055956) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 116061638510497148659695712)) (node (node (lf 33537051025421) (lf 107215269396544) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 8486340042399976734772) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 1062963868517138468) (lf 16846282987) (lf 16846282987)) (lf 3506485)) (node (node (lf 55528357437477) (lf 1135033559263707238) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695883) (lf 13960110160) (lf 1695883) (lf 1695883)) (lf 2007267) (lf 3506553))) (node (node (node (lf 10000375941) (lf 837756401438113822) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675520925874) (lf 9150422815860589019164) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16644735128) (lf 7231970430594467725324) (lf 16644735128) (lf 16644735128)) (lf 139104664527037)) (node (node (lf 7822122132367603810436) (lf 837765197531136046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221977629) (lf 9297996775047603634216) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 8707854076080038838292) (lf 6778560549) (lf 6778560549)) (lf 3227907)) (node (node (lf 103914386186389) (lf 1026937272601968724) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559289) (lf 9298276008120105762874) (lf 17248559289) (lf 17248559289)) (node (lf 139104396091565) (lf 129755526299716) (lf 139104396091565) (lf 139104396091565)) (lf 3195205)) (node (node (lf 11745419427) (lf 1144052856904466556) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898083468) (lf 936857586157355078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566517) (lf 102263910064186))) (node (node (node (lf 11342520453) (lf 774711504212951080) (lf 11342520453) (lf 11342520453)) (node (lf 1368215) (lf 8486258965512056012830) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 108861181181966) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985967)) (node (node (lf 1261021641035644936) (lf 98965375418420) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557138605) (lf 6641611587432091074604) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108016365720846534) (lf 140747824168986) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211535)) (node (node (lf 1302559) (lf 1135024763170685014) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 1144050653250650208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735783) (lf 130856648556636) (lf 140203907735783) (lf 140203907735783)) (lf 3490135)) (node (node (lf 1342104577880981538) (lf 8486340027006813945880) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040845519) (lf 8191020976244990836744) (lf 16040845519) (lf 16040845519)) (lf 974935) (lf 83572212629528)))) (node (node (node (node (lf 1138821) (lf 810733704162213916) (lf 1138821) (lf 1138821)) (node (lf 129754989961356) (lf 7084306414808068325404) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916693) (lf 5682263784414951669772) (lf 14295916693) (lf 14295916693)) (lf 17114816747)) (node (node (lf 9961593105864873598982) (lf 1116985075893731368) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711688377) (lf 8486529181489698734110) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 8707556838504631844884) (lf 69825498701855) (lf 69825498701855)) (lf 70927023743041)) (node (node (lf 10404368998033204142098) (lf 1026922978950807610) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523358271) (lf 837765194645454894) (lf 8523358271) (lf 8523358271)) (node (lf 991345) (lf 882808885621522468) (lf 991345) (lf 991345)) (lf 3178789)) (node (node (lf 12953313437) (lf 1080989264223535204) (lf 12953313437) (lf 12953313437)) (node (lf 745551) (lf 882803943590625306) (lf 745551) (lf 745551)) (node (lf 8657969233) (lf 9445732872617296904260) (lf 8657969233) (lf 8657969233)) (lf 3342701))) (node (node (node (lf 872488965) (lf 1080971123422527516) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 8855211860285916020764) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 846753699786424332) (lf 14967038151) (lf 14967038151)) (lf 141304224768221)) (node (node (lf 7748434236364146507923) (lf 1026927928967725100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 8486285992607378423848) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 130851816718356) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969585)) (node (node (lf 51129237020685) (lf 1035935129564659776) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 954862083492184116) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930661) (lf 107764756545596) (lf 68727060930661) (lf 68727060930661)) (lf 3359035)) (node (node (lf 88255274414894044227608610) (lf 1117024658312331376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1794187) (lf 15972810803) (lf 1794187) (lf 1794187)) (lf 2023603) (lf 3375485))) (node (node (node (lf 1543626759) (lf 963857191004717086) (lf 1543626759) (lf 1543626759)) (node (lf 466967) (lf 1035913683048071196) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 8117450174931155845132) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131196)) (node (node (lf 7822230220957885309060) (lf 107214061436974) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311901) (lf 954855486422417448) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820260036) (lf 10335059994) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251)) (node (node (lf 121508719730843) (lf 1117009265149542484) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 1144019866924875840) (lf 680003) (lf 680003)) (node (lf 8855504637150434525356) (lf 120959567364166) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 9150296712871999160344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 7674476113383164837896) (lf 6375989319) (lf 6375989319)) (lf 16712114405) (lf 711652313336627224))) (node (node (node (lf 1269899) (lf 810740301231980584) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 6862972508620426952734) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 129751902421006) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358756543)) (node (node (lf 1261038683667202056) (lf 1035926879670681652) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139101174472877) (lf 7084360466799689891884) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870067985174806694) (lf 8117450182627737239578) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227925)) (node (node (lf 52231030431759) (lf 125353654517856) (lf 52231030431759) (lf 52231030431759)) (node (lf 98531217821735768159698950) (lf 9298276032309361573990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994799) (lf 140752387571806) (lf 131407411994799) (lf 131407411994799)) (lf 3293533)) (node (node (lf 1417261) (lf 1080947480969609240) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 882780298319003656) (lf 1712209) (lf 1712209)) (lf 2023639) (lf 1080947482781679640)))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 8412471988117571960860) (lf 7449468943) (lf 7449468943)) (node (lf 14832803989) (lf 7231790286609372577804) (lf 14832803989) (lf 14832803989)) (lf 16846119099)) (node (node (lf 1712271) (lf 1144006673658003496) (lf 1712271) (lf 1712271)) (node (lf 9150449853405299277976) (lf 9298275992726942973982) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 846758097832935444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590849)) (node (node (lf 8043492070650799079562) (lf 1116999922454822970) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 1080959575597514798) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 990899676335603748) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 1286297) (lf 1135032459752079460) (lf 1286297) (lf 1286297)) (node (lf 1695949) (lf 107764152565796) (lf 1695949) (lf 1695949)) (node (lf 141303419347153) (lf 8191345275000580702288) (lf 141303419347153) (lf 141303419347153)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 1135014318951071772) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 783712103512260636) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 107761535320076) (lf 16711868629) (lf 16711868629)) (lf 139105067049149)) (node (node (lf 46732801155093) (lf 1080971124496269356) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 8855247895680004816936) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 7674728321559367811092) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 10478164998020038606868) (lf 1116998270033264704) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429734148749317144620) (lf 122058407919676) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522875)) (node (node (lf 1368103) (lf 1135039060579942512) (lf 1368103) (lf 1368103)) (node (lf 14832771277) (lf 17180917811) (lf 14832771277) (lf 14832771277)) (lf 1859795) (lf 3539325))) (node (node (node (lf 10134610055) (lf 1035914785042776094) (lf 10134610055) (lf 10134610055)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 8781641047976964751372) (lf 14832853147) (lf 14832853147)) (lf 9445872510601273245884)) (node (node (lf 5838725143) (lf 1080971124630487086) (lf 5838725143) (lf 5838725143)) (node (lf 68723570745373) (lf 1134999473396383784) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260036) (lf 103364428267546) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227913)) (node (node (lf 12684861581) (lf 1144030862913814612) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 1135023662652194900) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 140750776959046) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 101166412513416) (lf 8486258962213521129496) (lf 101166412513416) (lf 101166412513416)) (node (lf 6375989263) (lf 7305550239107557474312) (lf 6375989263) (lf 6375989263)) (lf 16980549845) (lf 783709907374686232))) (node (node (node (lf 147337511018500) (lf 878307491728326696) (lf 147337511018500) (lf 147337511018500)) (node (lf 4362543145) (lf 9150395795362336374814) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 8117450176030667472910) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 10268876937) (lf 1116991672963498036) (lf 10268876937) (lf 10268876937)) (node (lf 139100905971869) (lf 9150422824656682041388) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040425) (lf 8707800036183045177370) (lf 6913040425) (lf 6913040425)) (lf 3490073)) (node (node (lf 10551960982613777367054) (lf 131950724382816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1035945575395639430) (lf 16577003528) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9372026984762365821102) (lf 8117450201319434911804) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3318163)) (node (node (lf 4094009357) (lf 9150620972045170425880) (lf 4094009357) (lf 4094009357)) (node (lf 16174948557) (lf 114358336749576) (lf 16174948557) (lf 16174948557)) (lf 16712114361) (lf 1134990678310223896))))))
set_option maxRecDepth 524288 in
private def p24776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c12f807700ea1fac3f688e90fc21a6406d89071c3221323f6c017074e00ac1b580270be2180c148829d01a60a5c131825f00ee01d43f689270fd202fc06d806b10c22142218c43103211fb600b83a700560dac01385f10c060a4414e80d304c6097c03b80750d5a1a6442280db0fda214c70c895e908b1424422478b8f861e2a3f6c07700ea036c05f87ed10d601ac430c19117ce10c621b84308fdb183c33f8681094a2184284856f10bd1fae013801701a60edc1d3807700ea382c24080db0eda1fac05f87ed1286219c34c8191094a27323f5c95b0d4a249a3b6c9030d4a23a2115c0d90bae176c115851511e508ae2ed80170bae17642ea80d9076e0e9c013801f0eda110c038848101a608ac3f58515129d1fae3f581b10fe6267c05f87ed88de01ac5f647eb8fd614543f947eb817e01ac5f1476f8052007c33f86810aea15bc21c8e1e8edb175c2ea85ad0be203644b2896f12c61a94350868b125625a44b9832b09fe19fc2b7896686eb036413a8297053a1db41ba843f12561fb43b7806b06220ae471680f486eb03643b6829d052e09d412f825d00ee0dd43f58927129601ac352869912b6257c07a860f0dfa0ad436b890f0e8e0c4415c833c8edb0a4414e829704ea097c12e85f100ee1f8447488ef00d61ab4352869911f6240c48380f50c1e1be415a867f0dba239c2ba856f0e6208d418888cd11ee070436cc5ed04b50dd6013801705220a7406983750bda211405f8b8c89c31cac36a86fb01e10dd614b826104be036403a84e10db224ac3b783750382234c11785710af225a434b89728db3036427080170bfe0a5c1d3802b06d61b6428a89310e6b12fc26e46d9802e007c14e807101b213842848845017e174c013829101a609d4131826104be17c41d7807700ea00ac44085b909e613c46f381910e6a1ab435286d90c1e15bc4de47358e6a216236cc6a50d321b6430a89cc89c31424013801705220a74069826304be01dc03a84e103221db2440c25f04ba01dc15a80d90a12211405f85d304ea098403a88810db2263c489869706ea25fc0e088d50ae208ba36cc2330d32248c07882b90dfe091c36c872e9103097c12e8077056a005c00f829d00e20a442ff85f101b219fc340856f0af210cc2e184bf04561ab448d88dd03820dd2422c29d052e097c2f887e90fea1fbc70586ad0d321fdc401860f0ade19fa3b7c25f04ba01dc48882b50c3618544b9868d12dd1db600f80170fea217c05f80710e6b01ac5ed44e1804e005c148829d01a60e9c015801f0a121fd44b380bf086e01c41b5806b17ce10c61c28be886eb174c119829d0bfe0a5c13a83a70056005c18882b904b61cc436e8729048e091405f81ad03621f743f9836b1c16154c27040d980ee225c2f88e291126221c06c887d1c1a1a642ea889f0c06183c12e825f04ea0a7414886810cfe0ad43ed8877091a15d42b7887b046621d444783110bda07141ba8885087e12944408845017e036c078840384b6372c37c43758bda037412d87350db21dbc1ba843081b3221c71488930be201dc014801f052e180c2d685b30b8a175c2ea85d90bb6222c44d888110ee1a2c119889f06561a0433f82b5091a15d42b7887b111e075c30485ed097a09cc06c8439110a100c3b6842e9c5b0cf4715c6fd0f5a1d1a714c8870be21ab4350887d11360a5c472c5d50c05061e47288c903d2248a074c027003e10e40c380e89c4f183c2e14e25876e0ebc0cd84a897c317941294bdb80ee01d45ed8bef02ea2f82711c10700e108ae1d3801700560db43f7894b12ee23bc1b281b10455388649f86ad1309387e0eb82729c3b1b6437f4e1b938a37dc48e4e19894a064270bc985076e0ebc49f8ddd0d4a17cc70b4db5847236d270bc9c50c1e19f433f83370951385611c85f30c36170a709ce13035e06b44794e13916a06c44514e11926206bc4554e0f846e093a129c23704a5383644d887d0d4a221a705c7ef0ffe1a943f44e099a9e189c6a54e07820a01c2701c0731c0638160fd81fd189136d630d8db49c0701cc700cd11040630d26ffc073042537f603a8073020e02a26fdc2030a4615023b5c7c30ed52fde307867e845701ac5fb4229845209a41154df988be047a126c2370499197e32f85ad0cb537de11c8615056537d62ee865d1be716e426c4df184720ab26f7c5df0cb937b6189834504b6372c3a144db89b616bc2704dc79b8e1d626f5cb5716d61aa45b74de982ba10a42414de7886e0dea6f2c29303ca378e13483509b6301446d84de18f5a1cca6efc35d06f937764e489850d3224fa0f1c1e304c2079a45cc8b90a0e21ba38fc7b30e3d376e265853e9bb311ec6ebc6e71bab1e6c3ba46d18da21c926e9c52707751c6e3bf871a8e431ed43904dd1812636ee6dd87208f4311941dd4785807e1e1403f476d8b561db43dd87a08eab1ecc3aa4dcf8a4614fa6e6c25b0e52372e3e187309b7300c400d8db89b931c7c6e3c7b30dc1371602d80929b871b846e0c7b30dd936fe3d987029b7b1c146ddc7b50ddd36e61de836c9b6f1e543bf86e88f0b06e438cc6e50f4a1c6212cc25704b20d022e6c46f0b9a18ca3a4cdaf09761d243c38784885f100c2174db586620ad2158c3310c360ac26d9c3f3013136c61e3836c9b5f0c541a24dad839a13c2070c43d01c2113a6d5c0850431) (q (ReplayFast.packedGroup 6 0x1dc039892d104e244c15d8ca919be04a461e47dd8fba2fa44584bd9925a1aa45ed897e8fbb0edc1d386a70d3a1a441218b9b17b2049c24380771bee2f9c307865717d221bc3ee88a7117a228c05d82c30a96384c64f4be980e6083a5f3c07313822f6c4644b9b846e0a2c12842439736090a5ecc07317b211fc41a880f17b7153c10a4bd980e62f1e10788c497371a9c34886ab128e22ac49c860f0a9e195a4d5c60f134f152c32b496b85b20b0440d496785e60bf44a1c8ab0d5622c239ac50712f51cae28389348db307a446846d58456174e443869d11350a16477869d120509e612189890d3e24b2121c69d0d56250a115c5070a2608ac34e89770e6a25ea115c99f0e6a26ba06cc0d904560a1447f82430db2067c4c287fb04f202fc4ab847f0ba509e64c282790ba7271435281a3127d09e63fd816304f208cc03b807308fe37dc4ab844b123a174c4b5886301b603c437d86d50e56091c12482c1036223044cd8553042d1b6612183a7076e120c20e841b04561b6406c476d804e005c20f80d48db3142428a89ab0e6a266a19ec1e911c1090e11580d9074e00ac00b89850486041c081833d08820dac36c876d0dae26dc0d28e208edb2714352893f0342269c4b346d78bba152c26b85b90ca90cf6121822b01b206947108ddd1c2e1db44db424384560364142824310720cf422581a3130a24fc7108ddd1c2e1a944db856f138a26ac30785df0caa152c27f899a867b08ac06c8285048620e43fd898511fe01dc0398027002e25ac43180db1736068c49f86a5062a2714307833d02da196421280d2867b09e415b833d0e8e1b5c37e806b01e92e6e0d18ddc92d7065c5e342438ff623fc13c812701762e6c121872b0daa1bec07880dd01b625ac431819d178f37744afc33712bd090e15b8279046601cc1218247035a06c42e788c1133627142a98212973720e447f807717360b741618e1a973720e447f807700e6009c00b87fb019a02ec60e8b8d991a04c465e41db867a1d0c3a386dd0dae1cc437e825b03b603d236dc6db0e9524ae08180ce850b08ac06c8285125526ce2f08252934f20e400b83a700560dac4ab83b700ee01cc4e2848908ea0e4c67b8c57025233024b9c9c512d31a944c249679072255c1db83a700ee01cc4e2848908ea2fcc5ec812917d924ae00b83a700560dac28a899b0bca142439a89aa921f38ac07a48dd8f5a1bf246dc32505591b6628a899a850b179c11b822b01b2261446d896b0bee1014142893f1bba1a944e2860f0b86142428a89ab097e266a142c0d90456236c4b584410ff60a1403585f711ba26dc4c285e7046e0a2c49589c50d162724195876f0c3624744af886301b603d437c86dd0e621b64341856f0aea26ac47085ed121d1b6630d891d12be218c18d82350b7217dc21b84390cf213bc13989ab037e1b624afc07700ea039470c492b8516179c11b892a91b708ac46e89b7130a08dc1db83af00ee10b446d826d0b6a17cc15a84a71392377448e868b092227145cd82f305462f1a46ec9850bce08dc35086951c4227144e4828b05e6183c128841f0cb1236e11589850bce08dc06c88db051623744e4868b138a24ae179824e91bb17bc2f38075065623743fd80dd125619fc30d891d121e08a4470490f846a0a14145823703820c6412d87310dba1be44878251017203c2495c32b0aea238449582ef05c223040f4891c92570a2c1a8490f85de07a446048dd865610b4712876d0d05236e2168ddd1c2e1db62b7850913550a760ca8838845703641d7802b003e17c4115842d053a223c3b685d906f6180c4778261052e142447488f70d5a1a6427a88fb0ade241a3b6c88f053a08ac2f880d911de236c2eb8603052e23a43b686ad0d3223ec483854b0c1e1954430865691b7223c477842d0056009c1db840d0be20ee401488f311b6180c12e825f052e23a43b686ad0d3223ec483860f0b8619fc2b784c691b717c42d685d50eda240c350868b11f6241c195867f0ade13fc47b48cd8be2175c44282610c05223e2f885db0522180a14ec0d9045617c414e86030bae17542ec8029119a223c2d985ad085a007c28a899f0d421a2c4cb89a3065619fc340856f0aea38940eb80e904e5234e2b787f4911f223c466c51512ed225e05f80f0911f223c3528515133d223e1d383b7090200ac00b8371124e24b44988943036211bc1b28d1e90c30edc1d388609103195c430c163090521463f086fa8fdb098412f867f0b7213c214ec29d052e098412f822b0bde10b42f880d9075e00ac00f837b0fda03742848851126a221428a893090a301ac1d7801f00560dec130886110a22204442897b0d3226ca442c4bf09e5220628a89a30d3225da430c51b134e13cc25f8515132d2146130825f04ba09e41198077108a25ec35280f5135e1be430786dd056a19fc39889190aea0c4446d81c104b521162b784f48fdb1fa470587ef0d5a1a643fb88030c1e19fc2b785090fe91fae3a287e18f761caa218c61b0d010dd636e873104b508ae2f8822b0c060dd414e829704be036400f801700e210c421f892b12c61a94356869912de25a44b9860f0cfe15bc2848966886317c43018291053a098c12f83a700ee01d40158027002e034c224836b0fc223bc4a587ef017e036c0358be7086221623f0c5f10c060a742248291052e) (ReplayFast.packedGroup 6 0x90a0c3c0d90bbe076c14980771bee01cc43d860f0c76061c4898351042a0c9c36a88b0830f0a4c039869106a20854193818690f7177c0ed865710f6090e44f824311de1a44483424380ee37dc12186a70d222704491854b05862f9c0eb89a2848701dc6fb8913131e0b0c347824290f703643fbc2930edf0cac1a841db852a183c32c876d03b623bc35588e883b70a54307865700ee37dc0ed8913104e24b415c86a9048725fc2a5854f12ee075c45841db80ee37dc35386ab048624e440e896b0a9624c40ebc1b3191903660eb80d903b60a54307876f110e24b4354897f0be6141c289897b11ee25da3b7c0d90d56076c0eb82950d4e24e4307887c8ba705f412d8de10e250a565f989bc83b706940ed422b827230ba0ebc1db01b209e42e987f711a60a5419581d703361dbc11541d7865617cc14a80fd10ee389434086830b7a075c1394877874e00ac00b844106d5215e413869d10791dbe2f983b7075e16b42d986810ede12a2407c3310509091e11982468e5717cc307867c8dbb01a4054465b8bea221218cc07101510a1603b82318472186c15a421781ba036c42b41db81b201cc0ed82170462221c3f788b1050e1b74473865b0fee200c46a81c1041e26242e382790bd20adc17782f505c60a144138913046602ec18c8dcd048d196e45886dd0fde221c01380170c1e203c49686a912fe153c32d865512ce1cac2ee88ef104e03344bb80bb036221ea407c2f717d11b76469898f0d1e2fcc36e897e8463085c0ed80d90d4e1a7434888ab101e08c443b88c905ee2f9a407c89b10de224c36ec2f70a9e197a118c8ab0656036434e82170bd201dc143880f118a1fdc3ff880311c60704451806b046203d437c86dd0e62096c18c892104720b8c156423180ee08c41198235050a248417782ac9147037406d896f12be219a407c8ab01b21a9c10b81db00ee01cc307880f117a0bdc46d865f128619640b6891b0aa6178441a899711f60b0c0d88bd8901f22ac19585f30c1e19fc10b81db01b217e42b7880f0896177c32c82f71171203e455832b0be6183c33f856f042e076c06c807500e6007c00b895f1146203c2ef865500e2166c05448a3865617cc11b828b0edd203e013801701a6203c32f854f1171203e03b872b05ca0bdc457880f114e211c4518927818211c40868c929157036435586910d4e085c0ed85f904f222ac49c89470a9e183c32d86550602177c225895f034d085e06c821717e6249c4dec9470d56263a493c0d9042e249c28e888693571d1c4b1c7ad0f55249e06c82790c1e1a9c355893910fb21f42f985070a2624d449888f78ade12fc27882690cfd085e06c82170a3a174a473c0dd01b6258c4af885891a721dc4c78689131121de34e86911399200e03a89aa83af00a400f856f0aea075a3fbc7f712fe1a744de47f78d361a9c4c4421781b2076c10b82f905e621dc3fb8017004e033444f88030d221fbc46988ee9007200c48388d3817606b443d489f904e1a4442047f7802e009c06685f30656183c33f889f0fee146428388350ade20c244fc8ef0d4e23ec2b7850711ed1fde0d685190a0e21ec05d88d30fed21ee03b8073194a32240988c1890ef03640ed821705ca221c3538691113e0cac30788e6842f07dc03b807311b6085c353869d0d22249c5f6889b10f6227c32f860f1286152c32c816d111617844048877058e06cc5ec4bed83ee085c353869d0d22249c46d8bed1242248c1958c3697db07dc10b86a70d3a1a4449381a317da0cac61b883d058e0d441458285035a2f6603b807317b130de2f9865f0c1e152c33f856f0a0e144c4c94bed80ee01cc42089cd058e197c2a589a3035e2f6668c8cd9026230da4a1c027002e183c32c85df0bc2034a493c3b9074e27044de865f0c1e155c3f4c5dd0cb1085e0d182168fbb25fc347898e842f236c4898827058e085c1458351064e1b560f488d4842f209c4438027002e23bc06681ad1919076e1db83a70daa120c0ae80d90daa0e9c1db84810906076c39581a300e6085c5ec88b0842f01cc35582431156193410b472b85f20c044a141db81b217e436a844b074e0edc24181db03462fca0edc077074e0edc24088611bee120c2f4872b110e1fbc4c78913050e257c11a885901b60c6c3ee892d0576076a3eec3a7076e068c24147359c3a1eba395c6a70d561cac30781a3128d1cae03b8df70e6a19340d189390a961cac12ac23704a91cd603b8df70cae17842ee81a30e5707dc493887d0fd2242c4748e11017e0b0464f46d581b2107c20d841d0fba058c36a863f0ca62fb40d38bf30e6a1a9c355887d1272251c2f983370cfe15bc395473581b22fcc443892d131e1aa42f9833712fe19fc2b7873497e71a44349892c97db036417b83471c0622c43538691117a23242f9867f0ade22e24d5c5750451239e43d8893113e17cc33f857503d221d23eec7dd17da2e6c46d8bf30d4e1a7434889ab113621dc449889f08fe239c30788090cae32342a581b3111526ae11589ab11ce341246dc0770472236a473c07708fe37dc4b58817058e239a4d5c1f7035a384c47d89ab120d32f63078656991b01dc0398c9f19b204a461b4bf3910e1fbc48988ef035a0b0464f822b017611fc4134bed80ee09e423f8df717da1a9c34886ab128e21f449c860f0cae152c289893097db))) (q (ReplayFast.packedGroup 6 0x35140b184868f5701cc626807719de01d463d816f0eda203c0ca81ea8edb1d643ad875d0f661ed43cd86e10dde1c1c04a80910002002403d81e9022907ae03b8cef00e631341db83a7090e35c409884550102206c0f5839c8e9301dc6778073189a0edc1d388130db3121c1bec1311ae10d166e18090853b01cc03a819f0fbe235407a84bb00d208be1fb80a8842f08bc06c807700ea31ec677829d032a0d140b8821710cd0d1611780d9053a06540cf807719de01d463d880300e60d1446a88750fbe212c13f8daf02ea1d1c3a487ad07ee1bf4054806901e90d1611780d9053a067c5e1807518f62efc10e83451bda0a043ed429d80ee08bc06c8cef00e6313440183b7074e121c6b8813110120d144094217845e036403b8cef00ea31ec401825702e2085c425829d11aa1fd406e87de868b09fc11780d9178601dc677807518f62efc0e08ded02e2085c451886703321ffa10bc22f01b201d463d807719de05c4407829d0eda239c06e87f5109e0afc10b429d876e0e9c0cf8199090e20141be8858842f08bc06c81e90c12351403a8c7b00ee33bc0b8880f10061b641a2874b0e9a1efc3a387ad0f562f0c19d876d11ce03742e687f5034e085c429884705f610fc426829d0b9e17ea3fac3b7074e06544af848706fa20923b6c3b7074e1f5c3f781950fa6121c1bec4731ae108be3b6802b045e17cc14d86030bb20e9c00b85d706e2223c00f83af004e21146fe85a701a615bc1be87f50ff60d943f988f3017e0e3c66547fb9b1a0e246c247f5929e13f44a9472d8f5a1cb23b6c22f0eda17cc14d86030bae029c0f281cd10ee25ec27e89768edb08bc2f9829b0c06175c2ec85c5111e203c03a80731bfa02a42d380690ade1fd443082bf0ed91fd63fa87fb10ef1a944cf84fd135d218648b84fd12311fd63fa84fd0fe51fee14088e701ea1bfc3c3872f129623bc36ac0bf048d08be40786d5123a271415f8969045d1cde3e18736845f01d463d8075045e238440786d9053b01dc0398075043e313467783431afa1d1c2b787ad0dfa21846fe80a90ff601a414080f501ee036c094829d10c52186015801f075e029c1be8c09071a357a36ac6d5108b029c0f1476d80e60adc15d8bc68db30c4418988ce8dab1b54141880f00e601d46fe80a900d21b643d587af0f5a1e1c3a386ff0eda1f943ff8311057e0d023b6c80f01ea037412c88a301b60afc488895f109d1b662f485fb0b8e169c2b78505135d1b5619d82788ba70724112825f03c10c0e0988c8e85db07342794243804e005c49541e78176065e2708246830f03640c3819710fa1db20cbc18701b20a4c0cb81e083b717c4472419787720ebc1348271039207342be8bf7048623944db89c90d2a26120c3c0d9032e0a4c0c385a7014e079a0c3c187032e036414983b9076e0ebc015802903b618f4327854b03c2099c1348271039207342c084c70d02170c219819d0951076e0c3819705f20b9406c829303b60ee41d785a9068e029c0f281bf04e207240e685810c1e1a0424681a5033a0c0c176850510610c0e282891885db0bb4127850510bd093e11a831b021a093a176c5050fe9093e2f4828901b6174a0cbc1db01b221f40c38075032e08bc407824f05da09a419b86d5060617cc1db83af0ade211439586d7886e12a236ac9670db21aac36a433d820e069a176c0d910fa065c30785f303b6061c1dc83b7074e00ac01480270cfe15bc1768303051a0cf4206841713650c0e43e8197101e183c039889306050bb606c887d032e183c2f9867f0ade076c0c3895f1126069c220887710c21b5c176489382c60a64176433d8c1e17cc11b85e1067a170c2a584c6867b183c2f982370bc20bfc2e18655098e120c20d84da85db0bb4355893109f624d2176c97709f625ea142c4130b85076e06c887d00ea0cf40cb822f11c2061c0ed82fd05d2224a0edc0d910fa0cf403a8197045e2384307818700e60bb40ed8337050a0c0e181854f04250bb618082ed112723040f4824e853317742a5865483b7218c47f81970be6261406c83b7075e0e9c03b883903b6069c14c810703ca099c13482b50d02093c25484410906249c4ab433d81b221f40c382e505ee0be4179891d11820cf40d288ff1072009c00b87fb019a02ec0ce89c9130a0edc1d78077095a218c24b810d19290cf643e8075045e0cf20edc027002e076a117c3350aea0724117424f923a242c3558912830f061c06c8237051a1784127488782ba120a0c3c0d9030e21f62f8829b11c91f7619a857c8edb1db44bf89b70d5624e23b6ce210eda1a9c496476d8d521aac4bf42958bba269a0ebc07317b5061e06c818703c6041c2274197852a37720c3c0d90bbe061c23f86590cbe16d430781d7032e0a54149835104d20782121c7dd0d4e1a444e041d790fa03620cbc0771bee0edc1d78985123a23fc4e48ddd0d2a065c4db8863095a152c2a78497133623040d982c11a35061e2ef80771bee03640c382430c1e196432b876d110e247447f88390586224c2a5854f1336075c4604893936e1fdc71048878be621f2121c0d904863774442c5f110fb0a6c301424381b20a4c121887b8be2180a121c293076e0ebc03b8985123a23fc41c89c905860d441948863095a125c0868cf2830f009c00b818703b7040c06641878bbe061c32c865f0c1e) (q (ReplayFast.packedGroup 6 0x25ca18cc26304be0642137c26f04d20642170c6eb0a461d04156c76107390a7637587410ed1079619782ac81d30edc1d380730346121c07481e5053a0b84099813118790b86622812f1a790a7603b80730631079607488db033a06940d18075107a1f4c402881b01b608d418d829d00520d241a782e10d7220e42f485c7051217ec3d387af0f861e1c39886ff04b603d40df8069044a204c0e081e510110b864028827076e01dc1d784ad1082125c69f82a319d10a7641e868706fa0a7414b876e81d30e9c1db81a3090e069400b8027069a0d2c01480e9104e20f442b87d3107221ec2ec85db019e208440b846f017e32c2074c2e1069a00a41a3834b074e0edc0d18487033a069403b83af0b6a17cc30186df08e212cc239895b0ffe219c490810d172633a407484a904e610fc0df824f13891b7e03b8073002e009c6228ce7025232c406682ef1a1a07ec453810d108d180e03b8073002e009c42c8913021a309c6738137191603341778cd703f622c22dac2e1069a00a41d383b70346121c0ce81a500ee01cc00b802711a616d43018859130a244c0868c2719ce04dc64586d9911e0332301c0770d1611cc4358923021a339a2dac3af076e067425680771312219c49089cd021a125c67442e1869a00a41a3834b074e0edc0d18487033a069403b8017075e009c11c880f056a0b8425688d30b6a16b406686d90c06262441e87ff120612cc05d8cb28c0700a414e84730c06261236cc07700e601d46398c4519ce35ac658817502522012333c7a50dbd0df642b88388633337c613813b19cd0c4e11281d30af50a963da878e830f1a1c0c3429d904e1a2c42041eb8d6e11320b8c235021a0a92089c2350549043e3e187c0811b1fac19f407b84f224fa02bc45702ea045a014c3b700ee01cc1d78075189a33bc63d805703d605d46bb84ad101e05c41898029024e067c0d1816302ba044c6a28cb903fe0a8c056807b0dd21b843bf87b30e4a1c0c0f9839b023500a60b8831300ae0ebc1db807719de01d463d81eb02ea35dc256880f00e631341d3848700520434097810f0f9e35143298d7b0406148c03f86e90dd61dfc3a087250ec207cc046839c80532f141db8057075e01dc677807518f607ac0ba8d7709520e9c0b88483080a2f0425684870c1e177c2e186230626203c0398c4d077200ac014881b00fa0a8c3748d450efe194c3ca8d7b0406148c2a186d9099208a42bc84c682e335c40398c4d00ee33bc0988170843b02b408b417380b201fa0b8c05700ea31ec03b8cef076e0e9c0398017003e0ebc0b882290cce07ac4138175033e35dc256867b1006089420081c9063105c602b807518f601dc6778073189a0edc1d781eb02ea35dc256880f02e2067c36c417180ae0ebc1db807719de01d463d81eb02ea35dc256880f00e6313436c807719de01d463d817502e205cc0d18113119e23443ef82a305020d0c3a3874b0f5a1d3437e87890539044e03a8c7b00ee33bc0b88bc300e631345df821d011a1bb41518d4502b632e401e837d00fa371c089437d8fa20df43e546ed8fca0df4485411382261eaa36cc7cd1026206c04681ed03d2044c1ce8dc70101199e02b807518f601dc67783b7074e01cc00b801f075e08a40f581751aee12b433d8803044a10040e48d6901520fe4038819f1069125619a822486fb0a046f641eb80e631341d3802b002e0df46b4838f1aa60dac21181eb007a32e20f5c07719de01cc62683a70056005c0f5437d80ee33bc0398c4d074e00ac00b80a7181200dc1c98d5303d70dac0f5841b06f907ae20d84231ae232e422a80ad00fa046608b8dbf0dc1045620f848280b31bac3a0875280af01dc6778073189a005c0138057024e04a40988cb91ae2066420f80ce80af05bc03a8c7b17862efc0ce819503321f4c40e828103d61ed4377805707c20f546be8d69022a0464409895f043a209406e8dec80af024404a805900ae37b2189c073189a0edc1d38041007a354c6f48cb883d701dc6778073189a0edc1d386e30e0a01f40018041007a045c6a98cb908aa37a46b841158332065408a816f00ea005c00f821b066608940e481eb00e230220f5c07518f601dc6778073189a0edc1d38017004e00dc02a808f0dde1ed4371874f00fa04bc09481311a8a32e46b88de9019e194c6a9840f1af60d4c1b384d11a2904560ca8114823301cc62683b9074e00ac00b83af0afe160c2cd8d7b0406148c04086e90efe1e546ed853f1aa613241b641158db2045403a8c7b10821bb4072849502320f6c21b8d5e82331b6408a88410dda039424a848d00ee33bc1d383b7090e35c422a8073189a20f430387cd02de01d463d8bc317821db41ce85250cce1f043e1874303d6206c08c832f0e0e0ab43cd82b7033a1bc440e809506260d0a0f5c6d90f9a01cc62683a7076e121c6b8807719de115403a8c7b0eda0e7415081ed03d6370c04a449580ee33bc1d383b7090e35c422a8073189a1b6441387cd02de01d463d8d770322125419783330eda206c3a487ab83da0e72376c82710820edc1d784a7104a12446bb46d980ee33bc0398c4d076e0e9c09386d8822b257c03a8c7b0056007c1d7811507b60dec6af411582de01cc62681150f661b843d5800700f9045603a8c7b00ee33bc1db83a70dda1c0c0488009022e045422a82a31ae2) (ReplayFast.packedGroup 6 0x13243c24dcb809a0d6c1e2885706d6134c4d38dcb131d37a629185429bcf177426c4de187ba1b4a6eec221044609ca6e5c4690775371e0a880b1024537161f883ba8c3b0eec091861d055d1cfe22c84808b571cfc2d5406180be01841394db3991a0eea6d8c3c512fd36be02983c512f51e8643087a09b5b148c10181f51b92020204acdbb0129327e1ae8c9e9b0b05bc0484d818096381a6bfc06704e5087610e80909a3702c4025841f020a033a68cc433081933de0488dc300f933ce29387a180ee1e82674c48902463366197874099972f9c3774ca5896611da64fc527120d325602c8892823305d408c4c8d8a56322629485c28bcb179412a4c37815a04a402b4c1983f624fa5fbc1fb125524fe29281a9127d2fce46485c30a560eea5f6c35b078a0eea5f3c5250eb11da61ef87b881af014c3b440d181ae00640684bdb830202625ecc4670b852306326863b119223042e14bc782de1f023b6c0530ed92f0e1b6836b0776134c26a840708c6170a5dfc29b03c1190632085c280171ba437086d11b82002a4e6c6e101051a16307868493930cc430d8684938312fc27849bd811602a24dbc3e10f7526ce383839c934f14ac294898f882a10842e149858dd601f24bfc04d12f7108c1b549738ce6129a4b7c0ad025a045a04bc0971b7607c24b5c1a903e11e861f787a092d3178c26c496780ba00ca4afc3b50ef5255e21b83788027148c0d480130559254e369878c928f07c439382ac928705143f6493f843e07c249cc6e1010124d62c084ab09c610b41bb492d88a60ab2495c137007a020a3d9c1450f6522be232877a912710441b3484f8bae12fc26c484d8efe159a41ac45511251fb6058811e8fbf00dc03e47db8a461b4a3e1c4570231040602a809081f303e408082728f7f0fac1bd47bb80aa087c04947b980aa024a24cc4990da51ed61f6806301311ece05880ce8f5b186c19882ae801305d402b80090121002e049800b03e11e961f787de81c317dc0704119807a04623d1c3f3115d1e1e1f7884c8ef70fbc3df475f87de213a335c5f30fd917be1f48de6895f0f9425744e78bda139a1b3c35306cd10be2f7842e8bf717a42fd45eb8bd619aa336c5eb0cd919a62f5866886ef0d541bb424584660912124c23304911d360a287da8e8308e441a473f8e9a1cfa380c74d0e01096e3d6825a80271d0400947278e821c9a38ec7410e391c2e3a0870a8deb1d0437a47598f6a1d62387c7870e1d1d763dd87b88e731eec39c47118f861c42367c7a50d9d1b4e3d986d28eb71ecc3bd45ab8f4616aa1cec75d07391d663ad839c8e671d7c1ce46d38eb20e7212dc73304b5004e36980128d9f1b3c009492787b63712301c35b0c051bf603986fc85db17d417649238be62fda3fbc6bb0fed246e03b8df8824301dc090411d80ee0472091c0770245049603b812487030d741c0437986ba0de248cc0751b65026603a80988cfb17cc33e42b584720ad2159c23905651a162f986848cff17cc33f411f80ee047a206c35f08190226039808886d70d6c1b546838be61a0a05bc23d016d094611b825089e717d427944f78bea13da277c5f509dd1f362fa8dac89e317d427844f58bea13d21bfc35d06fd0dee1ae837a898f0d84263436986b60da21b8c35b06e10dbe1ad836e86db0d6c1b641ab847606aa21ec5f7087916de2db87cc92231af443e40d98d0e0362485c35b1b61046609480ad0232020a483c3eb0775232622e88c88e4b0d7439247f587861fd2481c45911ff0fa436b47db80ea1f6a3cec39f0756120a3bfc77f0f3923ee26488f78a46080c38145698cca15a2474c04d11cf0f0c1ad841b06d52396101807e91c313242a248db8406020a46ac40f085a03ac22448d38bba195a467c62f08f5232622d85c290831b2442086ca8e0b1ed438248c586b60ef41b546e38f6a1b8a460c35f07751e6e6bf86271b010ac611c82b08eeb24bc4a4869112811d463ba879b0ea122f622c84828fb706043ed48b98c321a02458c62f0a8122be33a82230afd101620285c29157046c00781f4914f013c0a680b101a91c563c38714914711e444fc7730ec9226e20d84808def1e9437b4893815a046a3c1c9630f0521de0e48226855f08e4157487588b2121a435c3bb10c314bc29685c290b310fc363485786b601341b647df88b21f7c65e84ac90a700bc1dd484f8cf612b2426c59d109719cc2bf4847900e067440f4845842a28da420c5d50cb920d630a82ae904b0d842e1481d896611ea404c29306a108761cb821c8dd71d0437547fb825e02023fac41b09051dce3da87728fd70a8c0f947df88b21efa3edc0b11bf11f4601b807e8f9f17dc2f984a68f9b099c2e084f08f9717cc30087ec8f8304a410e47078f361c1a3dfc6730959191602680708c7318e432285c28f5701746ef4795844a16023c7c60108991d263a4807e8edb040c3b4c423019d1d86317820b027615046db80808ea70d241a782728e9f08f411d80328e9701f43a4cdb70a811cc60c584a88e4b014c1e1842906d51c0e01e80831b6e14fa37fc77f0f291bf61e38088895712bc1d584aa8de30eb41da84a88ddb15cc2b683ba886317cc19884308d0317cc34046df85d6185432b4603809a0dba2dac237018e0a3c12841e580ee08e40f2437d84960404066427983521e1203dc07b04f2)))) (q (q (ReplayFast.packedGroup 6 0xdb420080dd07f2360c07a425783ca203c48b8311057e26ac4cd4217932e25dc1d383af08020fe469d41e5842e24c40f282d5121e22d20f2c187042e188c36389771262268c303868703ca095c14087f3088a110c4a789650b9a10bc3b587b683cb079410b89311ca2268a0f2c187042e188c3638977134624c418b874303ca043c4a78345087e12444b2490f856e2fa20f2c9a3042e24c418b8607030e1a1c3a18745021e1d741a285cd092e0adc15f885d03ca245a189c3b9075e01d41898228842f188c07441878052061c4cf821713461a2c4bb42178052061c0748029030e267c49886a3042e265a18ac0db0502243c18a4ed5888a0332769c7370e513b462e782469d9f1b6c1a043218e86043c190866911b2157c1144ecd8516383e2f08e0e91a3058c4684ecb8b963a7a720c10d10590c862b186970c160c823d4c609022517ae19a8682868b1a3430385ea83e70d143ef41ef80ee0bac6fb40138086004a046c3170119046e38f8dbf03e607bc1cd800f02351c662fd86330eba1ea204ac3e1012a24fa268c0411c82016426841bb8e3206ea4d5c5c7135523463258486902723440d188129737100c07a49898b3208a24a5c2fd091106d638c81b48197179c0658b9a904320844c48475129507b60f686d292b7199c036400d801a024a41ec13711ed2086410847108e6256a410c82108de20f23b7c2970d721dba764c5d7110905560aa80889d7b190c75e4ec78ca2170a762c43b09da09ca080c3df02013b0e05285a89d83170c43083611c893afe1d985809d7b18dc2e1424d851e09324abc3e912ad3aee21b8e949d7303f4226489f913e11ea75bc32b07e21a0a75acdc30fa11d5e3ab86f5136d1e7e393879e9d670f8c3d54eb18dd21b4460c4dc983f630646e4892a9d5f00fc756c1fb00fd3aae6e089b69d531bbc3718e6481f70a3412640af815e03ec0694ea79bae020274bc5251d2d3a9614e8e649d4712c41e883fa9ccf0d342d34d9587a60f446ca466d8c5e14843a54323864619b2429c3f300c613a46ef473387a616241fd470780ee11a41558852873b148c10082a3073a1ccc38386d10236003c7334ea1877a0da24c2c3bf08011de623d89850ef139d603185ee9c6339d404040f7879238c2077c0f704ae03ba74fc27d0bf535fe0328d7e9d3b176c1488e0e9d370f1c1b54e9980121b8274bc6650ac93a5622c83e9094d3a4e09780089d0701441b84b01820a113a070c0e1088d241e1ae890695fb018c1f6837a90a7214c0914afb809a0dc2080c17502012bde09a807c945f08140414a2b87860da216cc5c90bf5096e2f4828901b6096a169c2d305b20b1c59442cf859e2bd451582b9145d2bd616782bd05862bda516c23716023a0c57d82cb14550b3e5168af5059e2bf2741cb01058a0b0c51d4b8b971609045ce4b01847208dc5808af505ba28b2582ce83160a2bec15c8b009d073a0c57e82c515ed3a0e15f82d115e903260648e829d23010403f4e8f87aa024a605cc0b1b063032746c1631d17192c2424e898ec60fea004cdbf1b820f7c0044e878b323922742c0e300653a0e2f3825296e72dcc61e4d119a820814688442f892210ba6c1c393071a360a605c38f07120e546054e81876a0eac73fc5f50be615ea73ec05b00aa2ff25b9c20718692ba673e8ae90a3614345734ae99cfa2ba428a8b729cfb145c28e851115c939ee1f3859d080120a629083d30da514ce41485330da50d1602a83449cf3056c1a681a69cef04dc7328e759bae11e2739c45508f51d6622983d10eb1122e21f837a890b12141d1848a9cd31b8c6e08e6900f9127e332849e9237052c48d4e7188ca06142544e6f87ba14942b44e6d8c5e11f24b7c45512dd0a7614e83fa9cd7092c0664e6980020242733c52303e9399601e813700f9398e0988e61808201f2079c24910a203ca72fc1d309e107260e481e08e0303d425d87010f11397623281209cb700cc3a781cf04e5396606d80f48c27184430983ba9caf13746d784d886430c843344e5586b60f0c1dd4e2b807e13347154e538c16044a728c68d062e0d02727c56f0d050c5618a83409c9b1bb433f4e4b877a215a2dac5e10b69225e06d889693571a7c14185fb13560d02724c5270ab1391e1e08400903b114c40e4e1f82ea115c70f80909c8b11641f783ba8c77232431d84809c8700fc720c20900fd1fb6369878d0a810cbe19787ec9c5f11647174e3f8296117c2414e3d809e059c0444e3b882610746464e39829a1fb207ec10901fa09ca4b9c3ef12e5044639086e30a46080c3ac808100fe044400281f49c6f0e746ea8476991305140c287ec8abb15742ab86111911370e6e189b6802702b422a80129c6b07f42c98523099a14fc70d871d8e3a1e5a719c673095509e60fd82788f0b07740fd87849c63191c2404e2f87e212a2716c2a50a7d38ae29f8e299b6e01fa712c03d00fd21ae1ae886a9c4300840384e1f8dea0ab270dc1a90371213642687329c3326cc08d4be787b22f9a70bc02101a5384e23184611bf1254e4a9853e89a3011c26883669c23016c1ed80909c1b10ec1bd486b87d621aa705c52303e133660918cd9023d381e02e85ef86ba17ba6fec21f124d186e24384830bbe18442e143318c360cc433f432f865e048a233c46908ce37e626984d50b851bce3bf86f29bdb) (q (ReplayFast.packedGroup 6 0x222c09d89cc873b115c097839c80b324ac02c80449dbf061447f4edd843e15a276dc627132d38a631189979c52265a76cc3df0da5268e31389a29daf086c0054ecf9baa11f24d9c457136630da766c05d06fd3b16206802106f53b061df84869d3f114c23b4bf38206057420f8bf31c31268e2c389a29d3704d40414e978be217cc3654e8b84061f42714c0411c513a0e1f586cd0d92180433a8d7f06f63b146ef4e6d9afe17ba735c6eb1d21394e1f08e51843e002e005807e8cdb04ec3364e4182de23fa08dc2a3025e046c4e6408f843605bc0474285883a0a1271ec3bf0e7d360e0948d83139938e6151811a9c6b05a47454e2b871e027448c4ddb8a4216146ed497b829625ea711c41108a639b270fc34d0292069a70cc41f0909380e0ae84849bff040c0ae8485034e1bf406848d98296117c46c4df7826e3786313874a8acb074c27a448f8a42162403f86e90dc21b8c3bf88290eca159424783fa89bf177426f4dd782c612126e3c58d1af1360e1ee88928ebf11643af4d1b87e2062c04c4d198bee17cc255484d8a4a2132674c063086e062c25583810af2026264ac181123532261938350981f17c42264bf39c1e03425ecc1dd1c352bd63118484882f0cac34140b3882e02ca321c6370c863b023b5c481087e1b12059c0b30ed526ae2198972934714842a0499f88aa20a24cdc7211c15265e2658544932719cc36541e988ae02b40f44989829e048a4b2c32d044d252e11187b491e70fb4479491987262ffa453c38f12c91ce62918e1b0e3a150a0b3c8a7029a0f2c22f87391296059a062c00f018905561e58154831f088c0c7891892f7117c0904977870a0e4c6074965870a316235ac3cb0d6919464a384830ca223224a7c9470c8623224a3c487090a1074464493188be371a48bcdd70105243e1d183b50ab123ce2fa85f700c60e0246cc181024122d62fa8380915f0f245f94897879215541da84809127115c369488b88a614946f0485d847a08e4091415782ae20d622f8486905b11a45ec482587460ed42ad48218eca3a8a407c29d00f91fee1e4865302c621d22b4c3dd0ad11fce2ee84dc811b1a2c046466d841619b2079c27b01e51f761ef8e1e812b087c04a47c787ba3a5a169c2d315e9046622b81188f8b09ec44b47b7841238aa3d8c12710411e1610587fa808b011444940af809602ba18ec31d1ca51dae2308d188ebb014c4bd4747830a22ba3a2c12d10691d0e1f8818f066a026239cc3cb1c791bf61798ecc8d83014474d428f878e3a0a064c28f01911ad622f89068d67054468d466988be052c2434631864e08b2305c05d1b020d740258077016200cc0e385cc8c0f07ec4a34183828a060c0f28325034d173602580b101fe051403880cd051a07822e4c04b01fe1eca2dac7dd0af5158e25f87cc81f303e4735453b80823254732449580a21bf2217c149054e060c08e43f9830a11940a4811e874f114c73b434587ca26121a1c05d1c450d061f1837a867f0f7c10d87b8864306a42678784862f0d7c41241678796059c058845f19d238e2189c03b03ba38d216cc46519110b1e22f814b0fe90afe229847c850f01341b5428380a2106c74d427f886e112212bc3df0121013e027808884a3114c6f042178a42161429f41ef879a02220f4c2a30a4a38620f2c0b10239075e26e83c509b1061e2e88246819701dc0c3868703ca267c0eb82b71bee245c0f788b505760b04163893111e620b435f81e9019616d44cd87c7129e1fcc4b1828905b107be48781d683d301dc0f2899f03ae0adc6fb827f122d075e0f2899f030e075c325828712621a1c039807503de245c18882570e861cdc08782171346182c72986690abe08a446c81e9043e22d46098c73060204c4416421783ae07bc48b818703ca267c32480750d621acc4cd89971bfe146428088b51116264c0f481cd092a23620ebc287126207944cf81870d0e01dc6fb89170622075c4d186b104a2266c3d882831d9d075e143893100ee07944cf8df7122e0c440c3868700ea182c0eb89970642085a0ebc1e5133e075c45a80771bee245c0c3807300ea30f410181e91a82262446c425183ca267c0c3868707720e9c35886b30c1e266c4cb82830bf617142e585c90a3223cc4a7888b051a09445f4841f0aae37ba143c18703ca267c35a89a3050e245c18e827f0f8a1ce4729819d0346390442e428780ee0b946fb427f830e07944cf86b513461b044cb8687063a182c1a486690626158c46c41ef83ca267c0c3807703de37dc45a86491c05095e0c3868706220d0a10bc07703ca267c6fb8917030e1a1c188833f04fe0a0c445899b1222085a0f2c1870d0e07942f9825712620cac35c86bb1336265c2e38317057e1ef44b185fb1d3e0a24143850111e61fcc4458993046e073407e43178772188c1d381e5030e095c49886bb0aaa203c48b8073056e0b2410a88b4857f07940c3825712621ae44cd85c70772188c1d386bb0aaa265c4bb880f122e182434380730c6618c4239853b105a22d417a821484af25dc0f28623030e0edc1d38017003e0ebc12b86b7132e0afc3f984450886041c1b8894f09020dec200846f07f2361c6cc838718210afe4bb83a703ca061c12b86b7132e203c48b8311057e18243438017003e0ebc14083410e8e1d1446e875d0b9a253c21f896506f6) (ReplayFast.packedGroup 6 0x3c65c8e51005235dc0078cb91ad20e247a48d5e8707149c1f78bec8053003c65c856b1ad200a41c18c09072210ba1c1c0a1005315ac6b480291ae2313468a83830dd21b8c38d87651d4600fc0fd8ef48e670f14143456b8ad6029c604456b801e32e41c98e511aa500a60078cb9005235a40538c091bce0e4c6a940298052357c0078cb9072a302407f841f1dca386443e844e8a9320a4399442f9cd2354a1c3c88f089d0e0e7578d14867f0e146a94029805235a40538c09001e32e472883871aa500a601483831aa500a60078cb9067e31ec081805308461ecc67781751c2237043b18029001e32e44bf88e9078a35c46bd838b8b263a8a19fc09d00530e2c604400f9652354c0078f53001e00a46bb8e071abe029c1c48d68805300a4626800f1652354c0538d691cca1b8c3b2804d074e3cec75140298142003e0078d711652354c20d8f571652354c0078d710786027c63d8c0906b600a43608a2b1c7e313467780911aee0f9422c8e3d1caa15242ee86131101024661b8dbd0201003e2368c091652354c7ab809f18f601547ac8d5f014a313409b8e650dc237046df80910ad6003c3e0825719de11946bb400f813e31ec604816f1e8e33bc7208d77067e2ca46a9809f18f630242b58d7d1652354c1de809f18f63d1c677846902de39046bb83b5014a3134776858307c62f045e2859b1af6003c47d898f09d2377c2c08021085e22e247dcb291aa623ec750456b877a3bb41f1835b178200a45e283bb1afa14bc296856b131e3d546ef4d7d936e35f2720c46511fd02461cb845108a602447208d769eb30e346044edf88ca3b7a7abcd69072a30227a3cb291aa62f045e2816f02ea35dc2f788ff12ae00547a34f55802a23127a9c8e91ae13cee207836b078a164c6bd4f3983fa24fa711c3e508012ca65948e0587263022594c0a7071e35a2061c41d0e7d004e02d8012801f35ec6b88453007a351479c862f12561ba437286e70dfe1c6c37b8dd51c4611f46a9840f06d23cec2648c091a2a06ec120800f037a01ac061404f879a083402746858e4e04c474c4335866a1a1216dc6b71e650b2616d82c9165138067028e009ea30aec16a82cd166531461e18c509e9f013402e80708fe70d6c3f94ce987d233a26ffc41f1bfd25de1c789768d6b01dc35a4be786aa2f9a521c29714850cbe058832e9de70104779475f831a1d7a70cc15d1c312f4e7888bd2926b0fbc49a461d80ee18727a6c61707753d2e0538d3a9e93040c211827e9e8f0e8c231836b1e3a0db27a2c0530206108c3d94f4382de246a7a0c4931a7d3cfe2df84d89e7b15ec2da88b89e77215c02684c906d6150c2078f089e57167c7234e5180a63caa6f3c42900a6231230dc2031ca1130e2a58de6816b0f8c1df807706ba117c1dd8021016a377c261861a9e73082c6bd4dd9826e37644954f379a9e16446a945678b0a139429083d90acd3cd66708d4d02ea31b2799c575066a19fa798c5210fb932261498c889e5f08246834f2d82ea25bc6de8e109e57108c4624f2988be054424145778aee074c7804f27921e121a792c4e912d13c8e25f8dde9e43130426c4f1f87de16042be86730b513c7625f898e9e3738ac0544bc386b6005400f8bc29b9701dc6e54c2980820d4c22a8c2898a310a44434c298da61b84393476b802a019c4e0836c8c8711644b986730866190c3b54b6f8bde00544734b5d820609fa3efc1310fbd2926123813f0e1e1cba521c6c310f50b4e69b82051a0d0b3e16782d31492290415d8a4294930b341608a4896af2d5c5ae8b530d2e2dba5aec6950d5a2d725abc6a90d4e1a3c5ab4c1d98a230740968c288a5314a4263499b93361bba743c2031ca522ae1e486471d0d1c9e098807c81c7102407180b684af015412b470b8e161c9c45541118dc6239400381109e33018c1f68dde847b0574081823c822f1c1408b4f11871e3c445d4423d883e0342092c465047208f4092484b87de212a78bc1dd16f93c160a58f049e233c4478ac39516f93c4e0ec82789e23099c12e81e107122eb402e81070c8904960c28124823b08e411e818102920472787c1fb17393c361c68bac874f12c41d34f0b8a461eda784c39b08f9012603980489cd3108c360423b8eca39a43b14049809208ea399c7630e653c1e0ff8e5292cf0f2464f423b847608f41ae896683df08340f74f0588be21724e6c1ff13993c0e264840f06dd3c0626184f09dff1bac0404e3b8c8e0f2444b8e3b0aa9055e1e48156931302c44c44efd8bc2095277dc71d0a7d3be62648e1a8e9f0d6c026874e9a5313346944ef7825e28be01f8a2e8c0f14940d486069deb143428d8e1a987307f41018c38916f22940d888b68e0713343814ef3807e00f465041bb826a09040dd80828fe70d841d083b30ab21fcc2ab4ef1825233c25c6cb8d025e04ec64940f7883e03da0abc65302ad1c0e10485210b0a1c0a763c64b02ad18fe31f8ec6853b0a7403f4d11840634425c7c059171d3bbe0ad86531c31396e17d80d29c6b107c71a4115877e117c08a434180ba0d020e8ce5b03a209ca776c3e30801221e22c88869dd7010409d89171dd318ac40e4c8787a6321a729c5251ca51b5e1f186d69dcf194c1e4855a893f0f8422b8175093d3b9602e8d809dc70cac2bf4e538082394a4c2c3e313093b8623583ba939b))) (q (ReplayFast.packedGroup 6 0x22c2556c2090fa12aae2c287b692d70b844724735817603c439a8eca8e330a242e3871891731f1442886d48b830a5c43d4561865622e22abc5cf05a2091228fc463094d146e2ed829104a5039e0738e8489b32f64395855887b314941ec82ac847314841f082ac83bf07ec7294049970e01245e741d788a612c43bc414d8ce62102051cb9d155a028c2d985c11e222ebc0eb8b7d045a3bb478640a384ce09740ef8b7d045a16cc05184cf099a2ea47888bb3078a2ebc574887b178a3c32051c4d917663c445d783c11e2e08b4133825d03be2b945be80a303ee06ac38b871f029a083c11c85550a3e149c780896b177215845714239845a2b942d9825d0c920bdc43d800f15a61aa4573414d846e2aec11c8ac7014608345d282a317160b0c5c9814d143d13665be80a30a62084c1c9890b1751028e2e085b304ce09740f085571766136426680a31e2e07f455540a38aae2ecc26685b30b82136412e826703c208b457880a317020824588851b15552bc62ab8bb3099a16cc2e084d9045a2ebc2c981fd1621155e2ab8aad9e22029c5d7455795e22e047878f11175e0f040d4825d04ce078478b8ded045a2abc13385571556149c78084f915592bc678880a5175d08b61168f0f1e222ebc0528b80956f080c5c245b7983236ec4db422d9816027c60e8bb917122bc41168b7d0b6e3ad45c045b796fa17042d9839317521364485422d983a2c8c60e8af115e6099c132822d1816160c5dc8bb30a4216dc7598bad186e159c55b85151c5a1e62578cc1d04ce09941168c0b0b6609742cf85b710f62c8c5784c4d88820daa61bcbb909ca2eb2591cbb9043e2e22579c25d04ce0782578caf109fa1414579854d16452bc65788b250a9a14445904c1d983a313461b4c1d814a3072626c0a1183930f66dd8e8e986f3c545d74c238c4e37ea60ec5831816166c5d98b810a461edc5ce4c0b9e222eba57ac5051339004e1aa83db0025129637481730dfe103c57a854481cb129419b80e50d0216ec21e4375863e036c1ba442f89aa10ba1b3cc0117aa04dc5f24173808205cc1b34b0f86be0d6c1d084870855151e2a38f209617188418b498988ca2622583cc4503f6343256cc32b0d012b5e6158c57025a307a4bbc977181506f60de8ad716162c3a56bc47508e62c1a50ccad915ae11cc2378a1895b32b6456f8471144d2b5e56b8a1c961711c458549b387be26ca52fcbd503ba30d23c1c3a10766156a0b8c31b02e112e63c184b8941330745048a5e983b307450f84fb14413076283851314b9305e1d48ebe98132e347114bf99a7604e40998c90974f02d409d8133184d2b5e56b847515bd2dbe1658b6e971b0e7c1d184ac823707fc08d4b6f8d3a3512529c3a10762120a115c22b14a62e3409b8ef094a708ac60e461b87c2148430d4a3b8be217cc3624a3394661e6c6a04a338c5618a46c84a3186b6135a287c5051499126e264850f093508ae518822b182e04cc611422b825608aa518c1351719282653084ff1449143e289850b1129126e44c89bb0a1e2672249c47508e62532248c20b0c5e28ea1c5c38b0922294c24d8a5a8923125c2498a548717282c5048491141d072e6a885891a91071e2908760837b28cc51d846f146104460e581c6816b06f47a58c37037a3d2c0de8ba716de31ac1ea80b51a7a06f41c587650dc639946548daf084635042e4811119bd0e2e0de80b51a7a029c69d8c09078a35045fc838b1a7d30260de80a1187a029c69d804d016a34f44bf836b1952103c1d38d3f17f306f40538d3b1c0e0e2469c4b6f813a06f65fc81bd072a34ea0decbf9013e31ac02a8cef1a6e0ef405a8d3d16de30f47288ca9026e399437086e71b8237546268d39181234fc1ef81bd1a8223546a28e7b1aa52356313881c837b02d469e845307c62dbc61e8cef1a6e39446548e650dca199c370875b077a2fe45e288871a8a34146a184b30cca077473b849d11aa06f2626c38d17f12dbe0528c4c816b2dbc69b80b5050630f25d3c0a118791fd622c81610fe92dbe05a8c3d01422dbc69d839117f12dbe05a80a5187902d605a88e9197102d65fc80b5071a34e205acc7b1a2a31ac6778d3717f22e9c5d28de719522dbc69f809119be117c0a58ec1016a33625b7ccef16de34da6a9c9b71a85345604f8c7b80f231ec78d8d3699df0e4c5fc4cb9814e34dc1c78d3a98f723a4626cd3b072a2fe261bc38f1a6d302661b83e31c0e2fe45d38ba50802029461e8c4d1a82221c5e18c08989b381c5fc8037086e39c466f89570bde07545d38ba50a62313474a84ab094e34f40c6819908a21c9c0988d7f04fe1134373840f0c02375423e86271a8931362b785a10cee1adc75c4c379c0e2fe41de8c09872634da3cbc45f0f2d071e0e38032830f0b0c05d818697b3185c33e4bc58b3e3bb25e1c3e90bde2f0c0338f0112ad2c062118b0097830d4c4454b29882239da47dc4b31ced221e2cd8e46910309040db482991d235823e0c07507e6374a0dec03b00d906de0de8005036d1ece68681dd180116fe2d68df2898b16fc2dc846a835700ec5ec4031806206ac2df85b9098a3b823cbc35d07c60eea027c165009d18766f882af016211a430e456b8e161e5a217c35b1c2636ca19fc13305462852014c41f110d003e0148d77001e354c19f8d5f1c0e381219fc33f001f) (q (ReplayFast.packedGroup 6 0x7401780cd037e20cc4118b0f0bb2178c41d84fb105d06fe1d08487003a00bc066810d191606fc400847319cd06fe05d890511da1824587844b0bb224020c3c2350fe225f442d88f11056263446b80db0bda071418d827b0176373476840e38aa216a2037c19d02860bdc17a82e3056e0cac35d8bb3030e01bc0718b31123e2a2c5278b4f123a08cc13d80db01763b44394872f1c3a03b403481bf0b72186430b81e7163604445a5856f1c9e070c55d81d50b4a346c10680a883cf1aec2ba8417157616942a88dc5045106fe799867f163615bc5a581118bda06fa071c06f06561aec0a182f505c60adc5d980e3022217142d685d90bae3ccc33f855f03ce092427e8b2c8493050c17182b709fa09ec11985ed16822c6436a81c509c1079e2ec85d70b8a29e45038a87150629dc13d80bb097a1b540e287290e5e1e2c70e84e7071a03ba088c6bb0b81038e35d832b0b8217142d685d90cfe15bc5978a89168609ec45c406f830e0cac35d81a502860b8c4f8806f13de15bc35c85ad0b8101be35d814305c606940c389f100de123456c85ad110a14244ee406f82860b8c19586bb034a2ecc0c389f105ea0bdc14b85f303a627cc4e889ed08e61f943f389e5045a121406889eb018233342248e5d0872038c139850913ba044403781e283a71764521418786561aec0d2814305ee0bd41718bb3030e1a0433f848d0ade074c28289ee83a70adc28781d301b6141454441d38512079c5998b2b0b8e1a7423984b90bf506fe0e28374830f050c171832b0d762ecc0c3827d051227920c3c143056e0b8c17a82f70c0a06fc19586bb1766061c0e98b2b14962a1413a89ec83a70adc0e98a4114a22744503869d1d961ebc70e8e5900d2078a0e9c605063e27944f985cb0d3a11cc31987bd12c63b2a0dfc9130fca2484225881a830f185c30c85b90bd2050c17b82f505c60adc19586bb1766061c1248b451656292c54289ed038608cc2e580bb037e074c1238b1709c30dd439442498c0a0adc124831f13e61a74007431f88962a34599827581b6079e2e581e68493185c30c85b90bd2290452889d1149a281c119869d03863b2c0df81d313b61e9a0c3c6050bf2050c17b82f505c60adc19586bb1766061c18f82750492141c4ee424981b60924599844b8d3a11cc38c431f82860b8c2838ac484eb141c50a4187830e29a2124c7350d3a141c56741c181b6044a0a1c32b0d762ecc5f483510286186430b860f0b5a068c0d282630ede092413a83ff038109d613a83fd0b4d09d61dd802f003a0334587844e8493183c30b86190b5a16ec2b987e10cf20eec483802f003a10f40668b0f0895070e2b78e4f09ee0d741f483bb157607062a885a482870cac35d8bb30fee068c0d2819d0f5a0d4413a876f0d023ccc33f848d1cba15bc3f0814304920704264854d052a21d40e184e116ca2cf453089ff15362ddc239831f0b9e043405d8a4889c3138437d82cb058a291a37dcd451a82189c34e8cf1151e043452b44e194c62a7459386fb14010c7e16182c514c5070e2708abc82870cac35d8bb30fee06940ce87ad1e660d4413a876f0286070c2828acc838717b40e181870a0e2cc44f88b1b00d608cc06d831f1735276e1ba8a3c830f141c545414386561aec5d987f7034606940ce8f330cfe1f842b78681091a0d4413a876f0286061c4ed854f0a9a21d44ef87b30142083a4efc4ff1412141c5ba847316c1276e35d89d79d8608523f0c0870aa208520c3c31b046a17b43f084e109f6289455c89e1038a036c6e681868fc3284c4ed8ac10fc22ad2270c4e101691f860e2824e89c30b0c1628a27052a287a0a1c143140629c45338a6b0586351434e84fb14e60a54536414389fe13842838a9313ae2a6450680bb0a9a0a541618a9f08e63b44397870f028601e410a44e194fe29ec53e8a05052a2dbc54041c18cfe15bc3408e5d091a3ccc12481c1153629bc2898a96838307045108abd13be2b8c05d818701b613820e0c7e103822dc44fe8b210df629720e0c31b046a144c5928a6113fe0704161810d030e036c5ca8dcc8fc32c5459e8a4713d21bee0e0824e84932ee459789ef169629345648b4501b6172c05d873501e21a7437d8b4d0fc2183c14a824903622d225dcc7ad15112ece14582ef06a12ebe2bd81d30afd05461e2836a822b054408a4bad9e16341a5d2c04d11892e762fb8c0e9727103c0b9429d87aa0a725c5cb6716d21a7c5a84b858836375a094cb8502522fc45c58129172633925ccc4e90f552e5e2b786c6972704a4591838f11d233825c5c129170a029c5f84b85872a04a45c28ce497132e5c5cc8651928e1944209863e970b2c8c0948135024e2e141c68ce2970b2e041df83e3080208b45be80b50836239c5158651002a3c8a5c0c39319c12df62fb85f506f12c8e094813719cd232625a8cfa8833232420c88611ca92c461828b0501692bce72d80ce8707384c1c14af18a4607f429f4ae98c9e08343c147158a262502327c63d0c9e0c5a126c4530c4e329204ac1fb0129031e063824c82270c6c089817d0e2a1cf2573c45911a12b962298ed8801714841ea8203043e002c0028001187a382a555c52115552b4e2588ea48d731ae433f4ac78c1205c255dc3e507fe0eea458c10102ea115c0568117822e1bba276c06709da377a100c5230402) (ReplayFast.packedGroup 6 0x1a8c4468553113916d627c89990aa626fc352898289f313e427f88948b2f139c2b984fb09f226ea2b9c33b001e15cc2cb45a5853611ea2cbc40d133a154c3f94573801e1aa435589828adb17cc30783168ac3250427d89328abb268435289788aaf09dc2ab455189fa268228cc4fd15e9143e1668d168a0f02fc65044f7938e272c345898683df057c0f744e786b60d742738d4685a70b4c61f44e789c2166c1c4835b1a9113861ad835d1aa213946a344d7918e230c34e88b2897b0d841ad85d709b912e61ae836109de0d6c5e48bcd09ca162c4d444a38a0e2252250c3a106c20d6c1af84dd0ab911ee1d983a103b621ec2eb8554889709742d9887a80570ecc1d0836100560ea4460860f0fd1103620689bf13761a7c49e4447888e261c4c6869b1305111e22389bf0d4e271a223c6a10d3a26ea21cc8f10d322422217c42f0d2e1aa44e5442f92921a3c4a0406b80d62002206c40d128a1a6c4a0440d8d521a8c4e344038d52261a1ffc91708f50ff6280850311310e0e28c889086eb0bb443f42bb857622b416088ea85770aec15c88a484e317d413682710be61e5218fc1fd0e710c0e1e2842e84fb30b4610812d18b509d609a8a2e849f0f0c20d8368849301dc22f89668467061472e41e79c2e36020eac597001d074e59183031981070e5d7865b0af506fe00a8019086a10341d5837a832f12cc3bc41878be2111a0bec26909e616d20bcc383078a0db20a1c0d315e63a7209fc05d03aa13ca09ec60f0baa1ac432b41138c2a197207ac5d709ad03c613d80bb0b9e0b740cb40e9995e05746b040e38d7e1702065c5d71485021e20d8484804f1aec013856109420694226844900df17642e04027804e200c0e140278d76050c1958bb3056e0b8c17a82f700de06740c380870696009c06580a907fe0ff40748f4d1c99032e35d832b0be608b403085731d6d021e10680a5010e1692013c0ef01c60cac35d8bb302860adc17182f505ee01bc0ce81870242069405380a11cce16a42b7854d0aa2121c3768027002e032c06680f1027a043407a8473027e26bc47181c5022504fe25984b11a0504f643188670fae18242254113821a03d423989c5049e1ffa078c5c10bb21ec4078810d01eb324c0948c2e81e313f442f40ef86561aec5d98143056e0b8c17a82f700de06740c3834b034a0cec077856f0aea15b407885ad0d0204f407a87d3022503d611685f30aea15cc030808704f603d4054859b042503d62b685750ade08d403480a71e3e15443768813100a20c406d81110df203d2030c061013104f62b685750ade205c089cabb0dda154478f40f186561aec5d98143056e0b8c17a82f700de06740c380ef010e03c4109408780e6021c37640f18ade1aec2a685510dda1704065883109f620e2077c32b0d7619fc30b84171766050c15b82e305ea0bdc037819d030e03a455d85a681c70cac35d8bb302860bd4037819d046a0694071882713a6282c52281c301b609ec51f80ef00d2029c07a86f90222295c2b785a681df050c17a80e3104e0bdc19586bb17660adc171806f033a061c07784170cfe185c55d85a50aa208341dd83f1015103be41386ed010e154410940e38286067419586bb034a0bdc15b8bb301c602e407889d514f62a5413d80ee81e30cac35d81a51766050c17a80e301a2103c05c806f05ee0adc18d810d022627ec59d898b01b603c438687130e7604fc0bc817d02e20f7c229860d1c6d03c613d88dd01e1044e037810d06561aec0d28bb302860bd407180d101720adc563873b0e7a1cb4387813d027e01e4236811313ce3b4413e81d313f1044e396806f0c120cac35d81a51766050c17a80d101720adc17182f7033a061c06d8113091a105c0a088ef0dda0ffc2a88423079d050613d8ed081c701bc0a182f7056e0cac35d8bb3037e079c0a080e3166e2d7c13d80bb0b9e2b1c7698246828301bc0f3810d06561aec5d98143056e0b8c17a82f7033a061c09081a513f61824563873d0e1e09d42a881410252326c09f8627192d050604381410466092213ac7ef0d760cac3768e4d082e185c24683bb0226128c06f89f48493021c2a88c3081c701bc0f3810d02860b8c17a819d0242322c35d832b1766050c15b82f505ee01bc0ce82e30242079c07180db021a061c09480bb167623bc3048ac702261cf4246870f15b2105c0a085bb0b5a185c2b986ed08562fb40438c310467189c61940e39d82038c24341e786561aec5d98143056e0bdc0ce81a513aa29ec54a827b017603be768872f1c3a03bc034806b03c629aa0e1c32b0d762ecc0a182b705c60bd417b806f033a061c0e141bf86561aec5d9814305c60bd417b806f033a04840d2840f090a06fc4ea8a95017a11d465841c39e66185c0f341bf821a06fc4f389fb018211d464941bf817a322a0c3c12106561aec0d2833b005e00741d080cd090e061c33f85ad161e06fc3f8885b105626344a680bd021a124c64941bf837e070a0e0c10d038106fe1d08487003a00bc0668121046606fc42a41c38faa211c40c883f104609ec3e280bf10a23b420c3c3a1090e007401780cd024208d42b78575030e070c11988330faa211c40c88150bda071418d80db04f6100c3e2423388e232c406080bd0fc5070e0c3801d005e03340e18869100e1f6442a8609161e112c2ec88648387))))) (q (q (q (ReplayFast.packedGroup 6 0x26920a9c02b06b6136c012836106ba24cc0a981ad128a059443f82ed1222158449b4165804a24cc0d6894500560d6c0a98d4f045a01ac251836106be091418081650c7e06bc5d04245804a1c541ad8025035a2514251892f048a23ac0d88d170056175432b8615121a36ac15d4245804a00ac00785e11d3a195c4a0860f04171a444a441ad80560d6c6a780250a7a22b403584a3005606b40b58212835b128c0158daa82a701ac25180250056003c49e81ad128a00940a941ad86c20d6c1af892f0d2a1a9c4a489410be604f431f816b06022f2c55b88ac832722142ec848082cb0bfc17d89450a7a22b20a9c00f127a1a84497406b894601ac0128153128a00ac32f830109ee22b2035c06b02a7003c015835b1c1101ae251806b02a600ac32f8301001e0d6c0b284e711861aac45941658056057c32f415380d612840074143810a084a035c4a302a6059403582fb1d3901ae035802b01ea2684079c36106ba0bb427e89b080d7241401580f5134217441ad889d0362347c035800f07620d6c1d4898d088612cc6908193095101ae1ad835f1002050c21f85d9085625c405c80dd00d603ca0a1c80106b60074017895d0286141a07ac36106b603d20b2c153118e128c015836106b6059407a81ac82cb0d6c74e851b02ca139a0d6c1531342231c251802b06b6241416681b309ee345a0a9c4a30056003c32f85d50caa185427981ad02a625e417f830106b6082c26b88a484171a5c17f83010baa06b415b835b04ee174410584f7117e22a44888873035e347c12285230e52150439b8793063a375473944f786b6135a105c35b1a9d054e251802b0cbe0bfc18085d5035a1954307835b119624240a989a50a72082a0d6c3611461054e2ea802b0caa183c251865f05fe242418088cb0bf2003c1ad86af13861f246a789110ee6228461c81ad02a6336c7398d1e89e7175401586550cbe0c04307800f06b61a6446584d79a9e057c61c44a3804a00ac007881f0946135c41d882b0d4a1a6441f88430baa183c32a44d7804a207c26b800e8947009440f800f094620ec26bc6ab1055128e012881f07fa00ac007836106be17c441586ad0d3220dc421849b845a18fc09e43fd87620e8424343278762176458742f7801e007401780cd01aa111422342ef864e3b8a105c1b31a45074e1d0801d094503be1b0835d093500961ad835d03a6135c0778025005608520e9c36106ba03bc012826109e600ac1ad8f3713ae26a40538de509f20ff44cc85d70b810096077802b06c20d6c1ae80250416353c13085a9014a13cc17781d3187d0bbe43985091175082e077802b07420d6c00e8f37034622fc0448c3f1a9e074e1058d36804b03bc015836106b60d741768c8910123cdc6f2832b004a029c60b85a905c6237a086c89d0a2a2682077c02b001e0ec41d0835b003a00bc1ae81a3033a069479b811f021a0bbc17b80cd090e03bc0e980a509af02844bb40ef876220dc415883f01de1a2c421410d80560d6c1d0801d0112135c086881109cf30e46a7410d87420074044802f0762047c1ad810d03a7074c56b44d787420074044800f005e0334179888f1c02135a086c3a1003a022401783b1023e0d841ad848705ca380442488a9021a2e2225cc4f709722644344898c89731a4434e89ce8383216c415891503821fc2251c1a3011106be45b81ad035e23d20bec17d139e1a644c640cb819612864e386ab131910be19b892285c7354410f8c6c83931a7449740cb8d3e1a944c34025804a0ea40ce80988057072401580cb05c6153c2a584a10a2210ba250c36106b60d744d6899d11860bb444c81af1a0d126e2b784ee84c309846f1437586c20d741ba8936885f152c116800f06c20d744ca85f509de13cc2b7864f04c209a44d283510d2624ca171c02b06ba0d840e480cb05c613bc2cd840d86b6351c1c48d488707027463642e3801e26b44d8869d12f9038e1b0835d132a0bb444640cb805608b400783b307620e841b0835b003a00bc1ae85f1111e032c27782ed09e615bc466826104d2076c43d855b0bb2038c13383511bae2ba417182f502460354206851510f2220c1c1880c881b007401780d506b6254447a882f0707074c0608c1e84cf25144a4868b125d038e447800f06b6038c13389a11a0e06c44824267801e05f6352868d1321038e44e868d1141032e44785f1005608b40e4835b11f2032c2a7887d0baa193c45d889101c606b428789368197072400789b1019626d4345897c819707244d8802b07660e840be89370196009c2ad417d801e1a944be402b8392003c1d9836106b60ea41ae84a304ce162c5d48d51005611ec13082970bfe13cc18b857b126e183c35189b080570d6c00782671752128c0e4836106ba05f4206842f0c9e00ac1c182ed093615cc4994383935a142c4ca417d86b6003c133858b1aa205f425181c906c20d742508261052613cc1c189ac82fb0ecc1b083a906ba05f2250c35b175212840074267801e128c0e4836106ba26a417684f304ce0984134847b093615cc49e84a186a2193c22341c989ce128428183fd09c60ecc1d484b90a0213844a0857d0526072225cc4e70942140c28289ba89470ecc1d48e7f09710ff61fe84a31375140e23d85a5052e24f4281887e8943139c00785970be2112c23d85a50bfe128427c85b50a06) (q (ReplayFast.packedGroup 6 0x147428489ac804f009c44c41af807e33da0c3c5f7030d06b60be835d06b6351c1c4835b07420ea4200817d1a9106864d284fd136905c61238ed302e1066e7888ba283270d34366417d86ba054e1c2838f072635540538bfc803b08b435b8153003905961518ce482a717542b6414383fe02d20a0cd5509ca359a09ece2b0396353a071c21f18e1030628c80e30a2226b200ec0c1003a2512017c043005d048e1aa83d8823f0f045e2410d85aa0b22079c3eb173103c61f18dde81cb0f9c44340dd877e22f206ac3eb09d90076311801c81973a5c7414089807a360a035c3a3129d00be10281ba805700f46fb40278a0a224200ec0c101ba007425e8933004a009c1b28928804f12f449985d9110a145443f401d81ba01ac1d8835f07520d7400e826b04ca0cac194832501e60d1c4c8892510da12b42ed843d121225d41628f40803b037414b8351003a00bc015808905ea2ecc06a82f501ba0c9c25e806b004a009c0654089834601ac06e84bd0f060224447830a8113074c0178e01119606c4072402b8056074c007808907660e842ac8e00811322cc35088be8057037414b835107620e8417a8bb3090e0bdc1938297004a003c2e0847b0bae022435088370056266424984cb199d02264c1882b011225e42498537199d037600780dd0d3a0304497800f01ba1a741d8802f01e2049c25c84470656009c0ce81a51166216c08f87f105be039448a82350c120c6c56381c10e76123412d84171c9e15d44be81c511ad03c60d1882a81bb01ac060894113960cac06e828b17660d4446181d305e220ec1d883a1130e121c2398b0681bb2404060894101ba0b7408640dd8182250448080dd01e21ff40a080bb021b068c41d40f1818206944a040e5865608c206ec0c1128201ac4e5832b076200bc394873701ba1ff40cd81a110ca047c41d8ac70462247a06ec06b13960d7407880db01ba2194072896c81e303044a08901034603c441d406b801e198403584b881e70ecc1d8826d064a2c2a035c4bd021a12f4007868b12f2003c345806b01e601bc4a640f386ca0092035c66100d6003a060c0f3097a0304086c9a1004a0d944ae85d9110a0432077c5091329032e4d2836512c10306079800f0d4a05f409e80c1019612f44bc40cb911203bc27f897c8183003c35280251d9222144bc85d906ca2532044c8f101822532015c955018223f2012c00f004a050c015806b82fa099a015c153019617c4035812700560ec41d0836106b600741af802f0baa059405183170c7e18540918169042202220b4c1690252313c0958c2a82d332ec647812f183d059606585d502a601ac093802b07660e841ad83a90cbe195438381af1955054e0a980cb00d6049c00e802f01a9050e065888f019601ac093801d005e050c06aced501a9050e012816902ca23ac4a280cb00d6049c015800f06c20d6c1af83fd14660c1c70a85d9125211d40a1416981961754225856c82cb032c035812700560ec41d0835b003a00bc0a98165088a122406a816900d6049c00e8153005e032c0b2844501aa24144ae80c1032505960b2806b024e054c00e802f019a0ff4015835b02d3353c007862700d60b5c1ad8cc103661e6a0b2c06b024e054c00e802f019a200448280bb0325054e44780ca827b06b44df86ad1319032e00781c901960724035813d02a6003a09ec1c9027a082c0b48165046e17842b6420b81e60726012800f128207240128941027a028c2b685dd1266144c27d837482d301ac093801d005e05a4105413d801e009409e8774839307244a24169804a003c11b85e10ada05a411b85e10ada04f2105c0d5083e01ac093801d005e03542ef80250056003c32a860f027a05a6105892e82cb003c1b0835b06be1aac34986a902ca177c215813d130617cc307822d05090596035802b02d2197c0c98165036701ac09383b1005e06bc09181b187f210c20d7c35b1a960d6c0968ce083270d6c655416980d6049c529416592c203044844153824e0ec41d0835b003a00bc09e89870be6183c0c9822d062e177c2f0848301aa256448084710287030466040f38196003a035c06b094603cc0a18e9d02d2146a0a1c0f302a6128c015800f02861a7c250800f05fe06ba0a1c0f302a601ac251802b001e05940a181af8bc232f409e416586b605ac17d84e71185050e007802b06b6353c4e386290946345c0a181fd118503ce0798165001e032c0a9416581e6054c00781650326100c4c141938d5a1aac4dd4165801e054c07984a300d604f42f9847f02ca00ac1b0835f045a18fc0c986ab120206bc0d988c302c208620d7c13d07420d6c68b82b9123e38fc1584193930e064c289888883270d841ae82ed09f625f209ec13d13221a4c4c3413d8d561a644e540f382a600ac00780f30baa064c0d7813d110a222434c88a0835f17c4035836106be112c31f419381e61754251806b02ca13240a9802b001e0d6c0c985bd173e195c18081ae832717542f8836106b60d7c31f8317027a185421c81b11a2e0ae448a8699124903ce0b284c9032603cc086419382ca14540c941ad8d4a1a8c4c1419382a6003c352806b11120ec41d0819282cb054c035802b001e05940d680f50ab906b61ad84db13421a7c4ce416586c20d6c0b284df12f21aac4ce416586c20d7c2f880f512f21ab434c89990936) (ReplayFast.packedGroup 6 0x1efc21a843b01aa03cc0b4807b03da34ec6a480490416310c6858e07040a003c6b08eeb1ac5012612e8bd10092066c78781e1099e3b945c7416982d201ec25c4169832212841e48f1102d20b4e0b183eb01e62df432841698322128412483c900f6102c703830109360e3c77982d302d201fc37081d5053a353400488c8894301ec25084b9871e31b218cce07063112861c784a0894704c474c8e62894312842518f110322017403d8e0701e61efc06a843b086a082c25c83199dca056c30581e106960c6419e44b99a9607541ea84ad1a422b4c65044ad9d5e1b8c4108d4c89470e3c03d8191094212b4636838f1e2201741698e0701e61efc21d84350416352c0ea84a3007e345c66d8d211a4a04ec14944ad871e1284788819100ba01ec70380f30c161efc21d8435041612b463f8c6918fa32046318c83040a12c4229862b1bb112b677982d31a960754251c07f0dc61d9414e8ea3096e365a250c07b09370e3c61f420b87d62df406a85990ea6082c065449383f63422149c3d5096a0024744419183da35540f6807b027f0e3c6a3407b91d204fc02e85ef027e0f14143805d0f7e215c26984d507d62df406a87ab009a149c2208f4f177e0784131825d04be0a4c05b81bb0322395c0d3816d0c7a0234249807b001d124e1f585270062241a241c4b108a6228c751413f83da35540f68d571e220134293848307de041c1bc815109a604fc5ce898f02f219e400f85810ba61912241c1ed009a0f14241897f02a2103c244cd59074e32b2241c1ed188111fe026841502a1046e6a48c430236339223dc65317090b460a282d1065506d669d8c43195e07ec12081a9036a24aa23ac8a718a9046e020811a8087010c09b80c488e70f1412a85e709aa2bea062c24104ea00bc06286e480af04cc02b44479b3e331c1228cfc888b00fc01e8ca28887081408c4439879200a2218c129025e3242206c03d1d35102e10788aa83db10340f68389080b0e144748d4888070e4c6a443f9883e386411e81030c8e0e1a195c18103a50b3616c8ce483db0e246b0840d03da36c420141ed87f2102c201807907b6022c1c48355195e39943708dc1124e07b467282cd015107b66df845503da1d12166c04d176201e405183c5059a358c229840509660de4007815109a60cac4c743f987f20284206c3890819102e1c4840b081b0e345ff440b871202746384405809a39dc207815088070e241c28d4887fb01440f740bf817e27621fcc3f9071a2f521fcc0a707f102de03b8467051900ce1fe8bfe806300c4019840b016d0ff60ee8d0a87f30e2462143d98136310a1ddc409087907460e88060876716ac3d443b1882a0daa1d4c13b01690d6e09a835b02510416211810501a10e8631b84808733263c33c851e838b12c474f413f838a04fc32242ab82920aac09042f78a560bda1bdcdf906d10de61e2885686eb04c464e8f4519ad0d961e4841f1e520c021b0cce119562fec3598d4a822f045c70840ab8156246a1afc4b70b2a0a721aec75910410946128827686b7055c05a43518d660f24777809d06010d1e3178f090ec10d063708e64866b257c425432b8b3218d433786c91c920ca61a6820e85af016c6e0875501260b5c7084327896a353218ec4530962227c75141b78e3606da142c52d0509053617a814c862f164c6e343138a461f72180c02905ff37fc18c8bf285f713246e741c387de070a17ac3ef05e90bde231828c85eb118c297828c85e3191c51d8e3a85db1e7c2b440c38c9a030a173c3ef1d021f3a16fc0191c410b762ca84b7101d0b5e0b7821b1269007600e8aba83a300740e840e7803a039a16ac01d0f810b4600e861c859b007467942c9803a22ba162c01d0c250aee00e8e44856300743d04297803a1bb2146c01d077500ce00e803284ef1d8c751426d83f63a42135c1f9127d099e0ec81b680d7251c0358637050a120a063c2551d3a031c20e844e837300441cc8efb03710996208847884b7187c15942478e16048a122c12b1161070e33981c2846f0ee41d28642846b04ec467420b8c6a1902103c44f03761132058c01d0162014c01941e58af20cd20e9c14503c9073615b82b3059d072e2f3828d04a5072617e8e0e838b073432d40c58dee03120e0c17507be04c467b41bb8bc610120d9c3411d66392c5d2856308823d3a0d6c3131a1d0686358892282fb175c210860281eb00f4094808281df093400740c1877a39ea046cb970d99009e1f183bd06f61dac1bc4025840e02d200ec35b035a05f401281b30b3e00741b0835d0b3a13bc01381d909b6030200ec36106ba06b40be802503661674277859f01ea007428a80ee803b06b40d9817d004a1674270817d004a06b435e83b307621b0c00e822d0be202340dd85db062e18840e081b30b3e03d41b0835d0b3a13bc1ad8d4f132a14f445d82e71d3902360d6817d004a1b0c0d9859f01ea06840e082d1011907060d6817d004a06cc2cf80f50d7a0d841ae859d09de15444d841bb835a06cc0be80250b3e03d41b0835d0b3a13bc47a84fd11f102360d6817d004a1b0c0d9859f01ea068413b808c83430dd427e8932811b06b40be80250366167427081ad02fa0094361801d06c20d740d9859d09de167c07a81a106b6353c4be8375132a02342668556836705f41ae840c83630e246a34027804e))) (q (ReplayFast.packedGroup 6 0x9ac04b872302de05d436780ab19c90c061a98d6108a631c41ee80a117fe01540718ccb01250b561288d0b188631c416a826c85db038c30342d583be3522136c2510062359a128c26d04a2353405083911805094613680a104a231b41c88bdc84a309b412882d505de02d4050858f07a212d41fd87631b820bb43dd8bf485df05841e68653041a3c9a128c2d505de31b41288c7285db149410f82ed04d50bbe13682d50602163c1e884b507f61d9439082ef04d602d2177c6650b1e12d41e686870062083417743019a1a341c128c3530b1e094216ac26d00623544050830a84db00c41368d751a9a343c63a81df188d09b601882d506420f241368c130cca163c1e884b50d0e0fec3b1875b093e309c5b5872b0cd109b6192803105aa0c84332858f07a212d41808c6d07f61d94371826c860300fc2c783c90d0e0c02192c03105aa0c84332858f096a0f243438d07186a319c020830186020a72190c38f1aa10946292825085ab0e3c16a430b8722301a16acd4d05aa00c46a8858f1b2a0fec3b3877f00620b8c737430183ee0bbe26c8b6a810b2d5c04282ef0d561a645bc42ef810a2d5c5ad869116b10b2e0ea82ca8243052409042d5896e12d46c742cb8b16359a12fc6830cfa097c2d6887a858310cc16042c387563cf2160c3f10e61039e00c80e6821b17cc08642bd88ba0e820ddc5f70375030e1e480c2816301dc05842b987a2123a0c8c19117850a4e2988e0081a704ec24840af889202bc1dd80d2840f067c103428b8b5e16e432c427398820ea46ab42719aaa31042448d5681cf1024073843c84bb0bbc095425b80ba05ac105425587d603545be820a844b2dac5b4868d16a1082e6bf8e0d04e507be5818aff05722be20f6cd4b027630fa0e4c39517f506d65c581b516da1aa45aa41b58d461a8434d8b5282f309746b084b31ac505ae2fb88b482d30c9c007412b975e08942bf411d866e0ccc2bf410d8bbe389a05bc0b718b604e461040b7827604d4663408596ae37ac5b3869316a101160228b05021a2cd41608b3e808b0cec7a88b04806302dc0f68d55023a00c403983cd193e117429386b5008a013c106816b0ca63b9c032c065056a019412f832517c20c32032c30b06120a2c5f04045816e011408e80310a4e1ad403983cd193e06d412d8d3b02560214032412b9a7600cc0f1816102ca2852042c3cd06010196657812b19c900c605b804517fe047401880b703de01442014031816e342c08e829300a206d403983eb0a4e09c401880a302f100c608e8073079a327c0b4825b052601440da82c3016e34ec1f584c51216135412a80d50d8200c4203806508d616f430c82c50416021424a81a303f22c12042c4d5016e34ec022803303c6047429381f7057a15340428447039215fc28b8bf9044a289412f887a857b021415e42c39b5e0a4a15ecc85067e31920b4c1b50526028c29383eb023a09c403983cd02d2327a149c403016f047405b8045072a0e3c1418bfa840b187c157416988ce242a05bc045023a02dc1ca83fd05a902de0b481b5016e0c841f58f110a4e09c40c841c9955e2b2c0428a2305860af41658abf15aa2bac14581c8816f06d41ca811d008a02dc1908073079a327c78884c50d82101c6d78051006201941058c01016a2f945f8800f17ba300c0ea8139052502de788811d0642081405b4321808a0c661ca82d5871e2fea169c18d0cf612aa12ec4b5096e35aa018c3eb006108161028223828e1252102c54d121506d604d811d840a342c10281ed1aaa0114054811d05a60f2416a845b08ba23cc051825c823b04741028c42823b011408e80a881f3056c07c411d808a08140fd8bff040a358408e82d3008a078c1028033036a00fc03f86e90e360f1416a845119ca04c418c8599001e088c6b184b31c62103c1e28e1b09920da218cc131007e01fc3738dd50dd21c6c1e285270446358c18c800f103a188c2aa84c903550c6629386491df21552111c0a311e606420dac2051a7604ec1078a111b5e05b208ec04505a6081401981b5023a088c05b42d180c62f6a111c06307d62f6c2b88f18836b00fc1e2806307d608145ed822305a206d2169c20505a6352205bc3c507d6149c73f8077016e2fb42aa836d06d200542ef8ddf09d220b2169c20518860814022832117fd081602281ed072a08145fe4265872a2f52102c045015201d41f58b7d040a3c441e4852710a6230416a845d1e320b4c18c82650aa90c6657e8b7d1e2206ec6eb42d380ea0fac5be82051e220f24293885311823c64107855904cb23cc2b887b5032a251a12ecdf9049d0816022820504930e546004205808a02a41028169008a09241ca84b107a20e3c4298afd1e222fec6d7825d17ca0754752425d886a10ec105424982d201141ca8ce9180508161ca804517a9066e09c8ee8832317bc00a801f02f104ce099800882d301140f6807b872a2ff2022c09d008900c63df80d5087600c2024c1fb18810116050852700f606440b48e0701e601141e4824906a2012432982d30b6608b426e8554809334ec6858c711886358c657844319c901160c8805d0f7e10d421d80d501e6381c0b481ed03360814024820b0632310c0228d2b1a6634b4651845309662ca2022c00f1ac2358c65784b3099e114c09b80450ea20992102c16900f635220cdc19100ba) (q (ReplayFast.packedGroup 6 0x69c78d80a903022fec6a58ce1006e114c25887df0262075c40785330dc106c6005807b012d002e0768097021a028c007800b0396081c4748c4508a612c42c98b83069a06c4132c9810a92312a103c00b0935072e076800f021a025c00580d787123102005c00b11d206d40c48e8d03260174245400b8396028c04e80d7040e0d340838b9d0362164c1218c73001635ba121c3d108a612c47528287196d081e1c483d11aae32b425885931d49035e088802d82b603fc21180d7048600b422441cb8146064c1a68e970362164c1c78d511a96114c258828683270e2409f4097821a003c07681930396081c04b8d60840f114c054834d1886028c1328d55035a081a132cbff006e0d541eb896a83973c6c6a44193821a003c0768c43032620a462181cb069a2ec405181b1040f359c5558d0a8397310c6aa81c9820e02746388d0b00b6390c01f86e1038237046728e1102de387a0c9cd4903263a340c482ad00ba122c0dac39f075623420c9cd491c5631c46b081931aaa35247158c71069a2ec405181b105a9064e020805b038233940838e1f02de384437786e31c86342a086c00f01da0a240da810d03260724051807b00d70f0c20d824f030e0af40548f19097e213c103806a80f70e2403d41b5821a23a404e8c3f0326043405a8c6d04f633840a58c3f040601a423680b506c204d42c98844832704346a48c4311d22ffc10180b50fa21ba438d81931aaa1c941278caf0992342c01988808327310c05a835507ae0b1c1ce8ce4821b06d405183d1016a043462284530c5e12c42c983fb063a1d945d381390ee6306c23b840f0b920992086c0b50326352c1ca8c01013a31cc05a819304f6339c10183891aae01742c9860b196200f4712829d0dd2043437f8d6f042e132427e851110ae180c15c839f091626e20dacd491886080c05a8d61027602043708dbf08a62ec405182af013a2ffc01b838d1aaa0fb40318f1915fa10ec15f8d67036a0354657875303962f6c3da8bc719c9072e6ee860103950afe2c2866c855f310c05a8d61027618bc10180810dce375415f840f0dd21bfc0548603099237a2144c38f01da003c1448919016a38ac6388c4304f633940a58203055e0ab216ace871acd0abe02e8e910dd21bfc5d880a30996376c0b98d67081e1efc242843501e63af2156c3851aa90a2e2528e90851303b41c782888327080c22984b1032509ce1c480b51aae09cc317831c851338ac1a980b51ac2310c63884530276010410183df05c2020a143c9810a9109ee74986e10f09091e1098db50611031620780c4821b041c02e87bf01e6091c21a834f0c02113c08680ca836301743df80f3086a06c2130c00706b904462118110848f041c5ce805d11d20fac07987bf04aa10d41a486750362032c42082150c222c4c08e849714e906b674b81ac844b04e424141e58c5e04e418e41cb8d9a0794365410d821a1b2a0dac3eb0eba108c08180d5074a113c3d18601041506c631c80ca835b032c57e8853086a18e20c9c13b1d4e08d20c4c64b032505c62d88f3e8223032458040e79a76031609a80c481930134143836f073e213c3d540718192072c038402d805a039a076cd6301da35cc0d68c0281db35cc0508c471a1e164c78540bb88761d4a04bc64b1709021603780470d0e00c416580bb012e1994042872b11d2078c0198aec810b00c434382cb0312011c1e280850cfa186444d40bb80621a1c16580970cca05e40c44097806201bc6b340858d0e2dec352869d16b608945bc406f8062091c25a81890cca01bc01880a103c62b6c60381dd1a2501be01884b5048e0624332804700de23a404b406f8062011c25a824700de1a1c39581890cc619940b8828b012e01a404e8bb703622d9c04281a3033a069413086310dfa296454889f709e22c7c59c80bb01b60a245b181110df203b20d8c04d0712188c1e8887d03620d0c24981b482e33c4431e81710be2025c136c47f1bf20de20b8c2b716ce021417c82f305ca06740d28a5916722d1c54889f7017609ec2e5817084a319940c44097872a301a037c247096a011c01883c50d0e2da40c480970d122d9c03785c109aa0da2123c68700620b2a112c06f0b82135444b41898d0e062204bc687012d06d61fd87650dc601fc712803f1b5e329a04bc097044906c662f8c53063a04e46d78c2483132dac20b872b012f097c0da4047812e011c6b14165872e1de2023c047012e35341c8809d1805025e0c4804707b206240188687008e025c332824703623524128804106a609b40b28d3a84db0f24329816304da1144243426d9aaa00c45f3879902821f1a128c26d0792194c0b18251106a3392128c3dd08ae094468541b18312011c1ec81891ac2025c6a48bc10dc206c2123c58b012d05966aa83dd00ea14940ff8165029632540c0874d11b200b40738caf066204d40418a55141e1264370416583fe1494672816508ae04bc123426d87da34ec1e4835307ba01d429281ff1d221b84369889308a2339414688d90a560abc19682d084a307ec29283531cd60ab20d8c04100fe07ec6854189871e1a1c02380970cca12d42c7803116d61a0c2f581890f6a06c2055cea51955025e0188d6700620c82023c2511ac609b416a82511a9231c41a98d0b008e0c0405082ef17fe02d402a8c7107ba038c0fc81a90a4a) (ReplayFast.packedGroup 6 0x319c687862707aa0c747528374827f082401f8e43053a1b8c639882118e9047608d81ad0236035c04e804b0236082401f838918de0d7c6ab411b80f623a402585911a16310c72186e90dfe012c6118d6081a70f541e88c14819f041c026842302b6041430180cf047e132413382de80f70284069807b023630fc683803f1e5e034c02585950d0e0e0c14e838902d2381c6a3411b871e034e0508d65009616446b28c43040635946a4811d0236012c6218caf027e35840b180d2827f16442088203026704dc313892b00561b9c1cd8ece823b012c6a48c431aca080c2c88edb1ac238a470c411b809635942c8804b1aca34ec3148c430406265c6a440d389960a2a055c45311f5012e050800f01a6012c78880ab02360472095ce651a95046e1e2804d06da134c0a88107173a263c33886350d8a1b2421f819d0955012e06980ab0266012c06980ab0712046c7038c4082370e24007809d00d2041c7038cad18de00f41ea811b11d2355c73286e11b7e04fc6ae85890cda02d407f834d0256338a09fce0711d2355c73286e11b7e00f404e8c6f0e8e338c4b7816f0406148c76b83348257267c4b787f9062a24ea073c40f08de2384301404b81a602ac08e8c5100960e247038d568097034c055811d00960e24095859301cd012e05580d3026602ac069811d016a0e24703804b188235742c981c682670e24095ce071ab5047605580d302370e24703813e81cf056c211821305262c2451b84711619034e05080ab01a6039c007411981c6046a073cc4302320f140268bb1014609b41bc897f0ce218d468584450992054465786c9081e0d3407341199c0e04ca08bc13702620b3465740ff830a041c70f4003813a31c416c8ce508aa0f6c02d80ff02b6069c0b78117000633da069c0ab1c0e034c6b084051aa9034e06980ab020e027424680690452003c6b28c431ace038c08c82b7069a161408e41199a7604ec08c411d963e2c744f184bb05021e2438086db04b104666b38d651a760464657803d057d04661018e071aaa0d5404e8c7105b2339422a8eff0471034e055809d07de0b9c069800f014619cc6b0875f046e04aa069c0ab05ce0fbc703809d0232003c33980d3069a264c2fe80a3029a04ac0e1811d171a215c23a8e650dc2355463883db05ad05361da89ab10c1034e055800f0e8e046405c846d02da085469d846d015605346d48c5d0cbe034a0a6c2151a7611b417383ef013a19cc0b9852f0a5a05341d2804d06d6263c6f78b8703fe28b20a6c09d07de19cc0b983b50ef60ee423683cf033a05320b9c12b04ba047419e4119995e02ac70381330097012c703810712fe108c580836f074a04640be81c310f5046602582910536079a055c0a1015504361ea8c868157002c055800f013a041c0188b9d023201340a8840f078a25fc474810d027b0e241384119820e2e74026815106f21354269847f078a3d3c02e856306fe1eac21f83ad075e1d3c2e186350ab20ca4366410d878a25fc474803107ea028c6aa8d6118e232bc6b18dcb1e5a3392055c00f027a002c086849b001604f40868f11020e2e7405583c90c8e0fe41788669013a13240eb840f08261074646855903ee05cc6a68cab18da046467040ab821a00c4055834d0c921b3430081b7071e36546a68d511a9632ac2c68ad28157043401880b503d236540f68d4d1aa2352c2c684b114b202ac04e860b032a3cd454841e9871e04320ebc64707922e74240844f07560edc22d85fd0f5612fc164410d8062359c6a48c431ac60d4c0eb834d0c921b3436485fd0c0227240db810d195e02740a4852518e226cc67241d78062359c6b183dd18860d4c69d81d70792191c1fc8669195e10c40f48ce483af34ec621804106a6359c4e68d6080d7182c03541b7869a041c772815b013a182c0f0826f034d04f60c98133855a3522086c253060d032e638817519c901ae73086e100123392005c00b00d6359405080ca817735941c88d4e80d7002c00780bb1aca028c1c48d5b021a23a403540ed9aca0e246ad40bb81da002c0868d651ada312405180bb01970e5460240bb8712356c0078bb50176044465a40bb820e12c422983d1007a04dc1d38ea50ef2103c18b86230892035405d80ca821b359403dc38f1a9d002e005800f01da04f40288133014201ec473824880f704cc03d8395021906c6262886a821b0284360890b0962114c0868c0703c625a42c98adb09d214245b1407b8266028403d413d81da003c005813d063204ca0d6c3891a1104f6050800a8267028409e813302be2ffc685803b092a07dc04d8c71069a028c48584c900660e340d5831f1aaa1c5c311871f019624fc6b34189899a09040db870882670a0c09941398a1a150a099c0b51ac218bc229809b18e2242c3608e690992103c657813908fa1ddc3b886ff0266339411181f71bd104f6050840317fd04362c48286812f148c13088e4801706c400580ed012e04340078189027a062462284b108a60d3405180a90b2606b413241b587262f520c4ce8d031206d42458063015104f60d8800b01da025c086813d03960924007834d014602a40d685930485072e0ad875d00a6040c211876d073e0dbc2278021109e377a09ec00f0362002c086834d01da025c1e880a3039602a47158d4b195612c475281ad0279072e1e8815b0206)))) (q (q (ReplayFast.packedGroup 6 0x11402d400d9d461d8c6e0821f001a222a01fc4b11d4a203c01f8be280d716241e98549000e203a02ec98f037e0ec202dc3e90bde10dc4ab8b7d002a019c4e084f106da16e41d188ff094e063433f8e6d01fa1e3a024c3c5009101366fa828e80930fa45be8190808b0fbc5be8044808f12dc313816505b9011606a83eb086e255c16984e901fa0e6413f404387d60f1c039890b0d822df40b885e312d206c4017c6c112160f1c039895705ea3c72016c03f1d623ab2001c045000600bc02e802d0086011c025834d009a0d0c02480310c921ccc1bc80710a9a158c02d83048093011c02580430092168a016c02d008b381c001c0450142035c001402d808600bc01680599b5e072a022c02f11d2011c02285a30096010c017805900f60164023804b008601142d18649005e0f141a6804d00fa0174399885700e21534269806a80fb016402380450b46000c01780a1009a0544207813c80f719241a6804d045a041c1bc8b9d04da05442a686710d8e10fc28d84ab032a0c3202cc02f008e02bc022c07b005e010c0508047009600c402c80490b0601f46ad8d571a120114656407d8712000a03dc02f0086011c02580310092000c1c48d5b1a12082472186e90e36033a02cc34d00b1000e0508c430006011c017804d1aaa01ec2d183c510ae342c2648f13068501ee0018d55008e012c024804280d70d0c18287cd00b7272442c8ecc80b30f0c0b1864b0cd2025403540038142310c04e835506e6010c023804b005e160c02c805b18e2358c67283db00f6358422a80031ace0504071884c800700bc021807b1ac20d34001407b87862b9a001c0311aca0f6c1aa8043026211540018caf007a01be3ed86e111b5016e02c80470096010c07f8d6280b3342c02c806f1ac233940988c7100b6032c1eb81ae80df23a4017406b848e084c363851b061901660178043008e012c02c83d706aa3584685845300d6359401882ed1acd01ae0e4804280b30f0c7634045899a20f2021c02f11d200bc02180a1016a01340238583009601ac2d183c50e66215c20784c90a9a134c2a580591b5e11cc1a18e0703b21f34766843f008a068c0378c4518360894623406f83fe01bc13c8d0c80df04ec03e406b808e012c0178043006201bc08880a1016a160c703806b188a312460d81e5188d01ae11680d500ba0fac0b587bf08761d4c0268343020e1eac2b780a106e6160c05a821903c203ec6888601089e1b1c210862302260b3c0f7812701021ba437186ff0eca0214035406f806200bc05080b5009a011c2c18d611aca310c3178203027601bc657803d081a1d2c37486e707361bfc6ea85451e0611f2037c0b5005e010c0508c43027600c46b28203008e035402e85830b9a01bc6724043805e23a405080b500f6023401780470b4602dc1e280b5009a0de41b584c9081e0e246ab8c41195a010c68440b780f600bc02380af9b62168a046c0470b46016602c802f078a01341bc897f06d6342c22284c9018a32ba03dc02f11d2011c0258031005e160c03d80af0e8e023405080b504560e246ad8d571882338c101806f88aa01ba046c07b016a35846b2808d19ca115405080b5005e011c2c18c43040601ba057c047009601ec2c180a1015e02d401780470b06310c6b08d651ac60234101845300dd01ee017804716021adc74e807a815f0e246ad82731ab102562148e02811b028405b40858a22151203eca350a0a28e2022c6c71392011203dc42312fe041c0268105015e06545c6406f81021b9c6ea86e90dfe0d1c0738234805f0274017406b9ada356c7518e071ae500be035802f014230fa035c38f005e01660508c42805f011c2c1802f1a92016403580311aa231b4683806f02ae1fec79a809480df352c1c48d471c0e12b2035cd49008e012c2d183890092351a02cc02f1a92011c02580b500b200c403583c90c8e0b8c33481ff00de3382035c3891a8e01e42c18d4b03da381c63683d51a9a12c475184831d4a08ec2078cab0b923cd202cc0471a9e160c5d6402f871e011c0258d0b099e07ec02c802f17263a32017c0470096016403c80b5005e00c41e486471ace19a408c402f808e012c02c846d1a1606a426780b5005e03a40fd85830516359202ccc711a160e146aa80c91a16358402c8049008d016626780b503f604ec02c8caf070a3554703806b1ac501be0978e391271012611683eb0f5615bc2b88048809716a401885a6809301743df85f7087603543a9843507d6377c0798639011a17f430085c304b607841548ee50672146c0ca8306808f011c474804700f601241e2885709a6135404e80a1009601f401886870596381c72b806f021a05e46238d6b1d4a32ca03ec07b0096011c02483c501462ec40c88084808f012403d804b1c0e011a024c09d0142034c474807d00f600c40258687059603b46378d091882355c01f84b700920a72076c38900fb342c04e8c710142034c4748c43007e01ec0188d670096358404281171d6201f2042c0851ac5034e0c98d490142310c03d8d0b013a31c401880c983be359a03dc07b11d2032403d80d3009635946b684b70d0e027463b83d50142312408881d51d4a32d2069c0ed0193028403d88e900f6047404e804b023616540838e0702f204fc62280d3188e189c1fd87650ee6071420780c9089d04fe2ca813f1a1a) (q (ReplayFast.packedGroup 6 0x352c0e08ce08307057400f815102a6089407c810301aa060c74586e11b82353412b816f03a608144a1415d82a2029c07c8bfa82a303e4112807901161b740a840f9803e040c0a983eb01f202cc21b821d028b05745be8b5d12ae11341d18463084a13a473d844b0b8503e61c9801f044a054c10e80f9011603740538c0317e2128c60040f981ca029c11c8c0481ab040c0c183eb028a06e45be825501aa029c07c834b049603440f1848b053d06e611681b910b908e60818183028a029c051825517ea134420780d1089e092c74e421d844a01e40018f1a83af075c6a7415382a606c46a3838d17f5037620f80dd077e3ca410e82fe845f1644005415d8bde00540108103086e113436b8973032a1b6206ec15d083e0372112c141014a30fc0a080a7014a06d210ec103047a107c71a8386828305cc090c0030726032a06cc0031379009601280b6811f0d4c496402b81b2003a00fc0e50472353c11c8cab044a091c09082390282007c09586e11b8201542918203011e352c015800e803f007c0f6c38d1a8d050602a806903da1b846e08dbf047e053c09b823b086e3b7c088821d02de38cc1178140847f36fc6e089771dbe240c088812902de08720f6c03911c9048611c8cab047235341128239047e091c1ef81ed00f230e43e886e90dc21b9c6a586ff1b823754229813704ae23540b7824900f230e400785230fb639ec0fe8011074602d46d682a1024107b60f68129049207ca0f6cf05175607b2124c08b1e69091e11f82390487029461f423f847205ca09cc1391bf508ee034897683db0efc1f380770cd238fc0f682c5050908e61c9822583622fec0d88225046f0e145fe422f8a46080c0154225845e085411a8bfb180a2f9411284cb003e14ec600401f8bde007c1df89851d76116414b422597ca300c1a98523040626cc5f88225099630044c2814b0b060a2a11ac0a7042908be10a822b814e02945ea4225899614ea0efc4e903bd085e18980f681f3005401080f91afd085600180ca83ab3c140ea420b8a46080c3a441d5878601dc71f81ed0a5a0752103c3bf057507f631781390ec100ae2c8802a83df0d4c3ee41ed80ee117c14641e980ee1e5a047ce7b074a16743398787011e30220d5c4cd03fa06aa0f3cd57195a372468441e5800232d2042c3e5010907760008d4e830b00040ba40c58b6e061202dc5b7018900166db821680030f8410f861b04060014000805a82a3000c0a8403b899a00ec0ee831e83c330a45f841df876a0b0a0ecc46105810396072803083af166c01841d5884e10620e7cce10397370c39341c9858a19520e3c469055506b61f081ac838b3aa44db41b987461002003c0070371070e6868aab1ad906de3e8892b17c506c60538002835f07fc10f85250fd506b610f8dd11e7106a63798566834f3744135403382c6194c7604009801200ca071c00901c50676004827c8327002469d419180122f5a0c3c009097506160048d2e82fb00246cd4179801236920bac0091ac905ce0048d4882db00246b3416b801235820b4c009176105960048da082b700246cf4151801230320a7c0091b0d05360048d88828300246c6413f801232fa09ec009199104be0048cc6824f00245f5411d801232ba08dc0091b1504660048da6822f00246d141138012358a088c00919e904360048c90820f002467f41058012340207fc00919b903ee0048cfc81ef002467240f380123672076c009198503a60048d2681cf002462c40d780123662069c0091aa9033e0048c10819700245ff40c980123472062c0091a5902de0048d0a8163002469540af8012328a050c0091a61025e0048c42812b002463840938e3a2bc2004c00907ee000a046c5a300150216232828c80cf17bc033801500420fa45be8989029e0a9c1be820a80fb3b643c640519dbe2fc2017c45907923aec48180f7083e00ba004c38f001100be217873e80130e545fd802f00a200244738c00805f0e545ea83f7005e00c460285930a461edc5fa402f872a0e245fe8bfb001230040518bf500fa00bc602407d872a301c5558bd480f716dc683407382c622f2035c5251db9016e4cd8092808f04a447b403f82c6061c328879d1e4500be20d88e7049e06fc006c4d309aa106c1e281870c7637e2004c39517f60034004809b007e2dfc0518389005e2ff201fcc0309620fdc0188c0500f62f741ea83c707f61d94382803f17e205d44b7875d17c900fe1fb8031180a01ec5ee83d5180612c41fd8765054a088c0fb8c0500f60bec4854009872a00345fd804717aa00fc5f8813107ee00c45ee806b180a300c03d800904ed011e5ea83f7006230141c48bfd0b26016c042403f87ee00c45ea803f180a11b416c874706ce2f94007803d008d00fe6028c0300f6016a006c39517f600fc04d800c80d7028c1c4804517f900361c48bfd180e01cc5ee83d3001900fe1ca8c0717f62f54117803f180a01f45f8845502620e240358bfd0962021203ec22f07122ff4042822f07122ff41f682d100c6301c5ea846d0962114c035807d06cd00fe1ca8bfb045e0e245fe803f010b39d4601403f980e36bc5ea83d308da0d9c2c6803e80e701cc6014081878a14ac4d3837a80fb0cac05881cf12c901ee1fb85830b2a002a039c0a3008901c62db8c9c801b1634006405b9d461d943718096808b) (ReplayFast.packedGroup 6 0x1de036801d000a07140e1404d807e0ef4711822d008e01b41f2801d026e04a403b8e71010a10cc04081c2807f01b4026800701160b8c01f406d809a001c002806d00f30e346ae406d814601146a84057838a001201fc01d000a0f843dc86ef0dc604aa00ec03f002e015c02681ed0009005e1a28459077e106c51588c50e7e005c2ee8547003900fe02b803f000a0e346ac405780ae001c1df8eed07c62df4028803f1aea2aac6874057800e0efc77683e316fa0144116804d007e35346b9841b1456007c0064051845a240c4ab8ebb00a206343358e6c80a3240c75d8437033207aa01fc04d077e00fc71f8413083a0b1c7828007000a35445d581dd191a07a40f6404d8726001201fc005012200fc20d8b80807f04a40028091000e33b401f8dc31cc100fe0038005012233b400080a319d6338451588c5001a0e340df8ce2803f10d422d8ec4800b08540538033000a2fd403c820f0286022c2af8229017202d409a8241043e37245148aef018e3002002c01f17f60014003847b1802301c6e48bf4800b08540038005014e301a002c005014e3012002c0a7000a00fc6004005803e00f46028bfb058e04a4002403f826e00f4002c00517e900ce0038c06803f06c40198c01003e0f842928353007e300c4458340807f0e14614805117f900ce01f835b007e085400f83e106a6398437085251e0e1b4c05a8451006500fe0d88c051d0e007e11a8363003e301a002c209099a0014041403b826e04c4086403580ea0742009c12503fa18943168dc1006e015457281c104ae00441ac835702ee0ecc0fa4007803e001c1f383bd018210040728013007608b40538c05006a01141c68d5a806b39440528c491c02084c01a840f1ae6003c0558cb48077004c003801f014a03941098d6d077a0f9c200822d01ca030472882c7083628ac02688c5008616fc0b88015021206940cf8be1039a12146a081db004b00fc0704013803e001c05383e7077a10042c180a501823944149803b0026015c37486ff1846003a009c03b000e007c1f380a501ca084c1498013009a029c0f18047077a100411680450b06030472887b3196221bc438803d1c4a1b8437286671802015403680eb0152105421080d510c20724012801d156234a429a845107b61b4a054c3bd07ce1004116858301ca3944750844f099205c42eb80d50049013607283bd083638f445e8073145617740ca87a48077001c00f83e7014a03941098293014e078c1de84010026030452f886f15520134622803b084207245588627001d0136103841b1c7a28ac29684c2808f2e740cc8d18804b011c65840138026001c00f83bd07ce10042c180a501ca029c0608e510526084c0128035081e015c02680370272003a02bce43036d0136373800f1baa04cc1268bee806b11b475080430b7e067c14c81bc804b001c00f83e7014a03941098293014e078c00983bd080208b42c180c11ca2009402a80370fa21b843728667006a1ecc036887110de03ac5ce8043082a1084430828d08a2148c76c87b71a69010e4628ea1089e112400a81710bae21ec427826301e210f201ac2930fa21ba437f8213058e106c51584c90b7e15143118dd7090a179415981a3162100960538c01083628ac46284c9006a01fc37486ff1b9d004e003801f07ce029407280a70182004c0f18a5f077a10042c18293042631144378aa90076103c21080250086189c0e48ab08087133461d403b9d422a9c2df846f05322ac2012c5230a7e1e4c6ea80ef188d004e003801f077a0f9c20080a5014e0304728841b118a078c52f80350026015460d80e5083628ac2df8583004a2dcc14a82190bca12145538aa3033e02fa012c41b145613240728b8502c6188c14982130a8a2a9c5088791017a256a009c22b000f00c40ba8031003e000c00380d90fea004c211810302b2125406881e3001205ac50c82fd0099004e00380d9003e00c406e87f502d603ec08e80b70026034a003c01f01b20f1c3ae8003000e007c141803b0326009405480f7023a000c00480ad022602dc0c480568077000c0f18009003e0a0c003803102be05ac07d803b045a010c08e812d1016044c73e82168077078c004800b045e288c313812d007503ee00380f6815303ec097815b048a033a003c08b000e01e400180a88273189c10541258a4604e203ec1370c4e065a003c01f058e00c400383ef024a39c42198003012e0f1c0a3822301aa08cc00481e3042210841758a1902d5001e01881750276025c01881450d0e002c1168583003e0f1c001822303ee01dc360890b082a108426480d307d62df4435800908a2148c05b853f000e01f40894145803e1b0420a8421003e0f1c06983eb16fa028c03b886b105a012c0ef413b806205d400f803102760514343800b0b06025c0898223121613240fb83db06aa114c2918952828b04ec00f8031012e012c005822f0226189c11181f707b60d5422985230fd904ee00f80f9858e05aa06ec9570d823c9448540d587de11943e782b0816705bc0f9403b815e00ec093408f8dea023a00fc01f02a60fac08180d5016610dc0a2815081ab03e40a983eb044a007c045815101ca03740ae8055006e060c0eb8d931b2210041ef81c1074633e44a180d502de350409d81f2830703e46a68183044a057401b80550116007c0a880dd01f2))) (q (ReplayFast.packedGroup 6 0x401580970032311c00b8385187d00ae0158001188a029402b4019807a00bc02a8019007e001c0158001012e31146258e51022a148461f81ef184d00f6052802b02d600bc02a8019007e001c20f8167007a011a017c215014a00bc000804c80330104052804100ae0064023c28302e5006610a8055003200fc003803d86a605b479880f680330104023803f07be14c4015821502d6003c02a83cb1c7e19a420e803d00321b7c6c2897a8033055400c8f4304ad00f601f800702da161c01e4047891a1a1c01f80070a620232020c0d900920104000803f008e3102024c049007e001c298804f130a16840d8800117aa016461f841b058e3a346138245016901660d880010369013e0158001188901260008c1b014a047201fc03f014a013a01fc0011892000402780a717aa00ac622803f08f6012201fc001009e029c01f81e314be01646238bd5005631140038c4b0782022c1b280b5183609041228c270cd2191c3958efd001e19945614059800200ac62280071896013c053803f01161fec52f81e3016a087c11481f9041e2a82027c0d9007e05d4015816b02c20f3402c81930ca6013c1068157090e1174032882480b3001c0b6808b07c2038c10a8055034d015e015816a809300041c98c3e807f02dc0528001186900ae01f80a5005500fe01580a70092000401f8c48809301040008bd50002012461a403f800e000401f8005188d00fe0d8848d007e000402b800f0cca12cc0f18a5f15c2097c395841715ba2b7c34f8ad080af06c40008bd500561a1c1c6800f023e3102029c0590325004e2908012805700040158096809b000c0c8404980aa06b2015c049032600ac1f0808b042a015405b80e3034d012605b8215009a057c024404d82ea01540d6802a8093083424a839302e5011e10f81a91bf9001602381210009011e0528005072600ba020c007007f0004625402f814e00045ea4005800200bc05380a517aa001401780a5007e08b40228001071a3102017c005042a00b6051804500530e34069400582e6090c000c04d005e001472881b1005a00041e080410052352a020c1b1005a001416c804d005e00147288041006e073c0234005809a00040d8802d0082001465580a300920e34656404d8726010600281b117ca00040d8802d005e011c2af8041086e047c2f7895716ba040c0108015084a1134447887b019a1f2c0ca84ae808301040d88236808300bc72881b117f500be00081b1005a0104026802f0872033a017c041036200b400080470abe0134029802f1b5e016a029c1b1005a0134000843900ee01060d8802d000a0104029810d024e3b7c1c680ec80a706c4002804100a6049a020c1b10082032a029c0370e4e1b847558046808300dc0238041039603da020c1b105b200b2000c00102ea000402081b1005a00141df802919690106023818500a6394402080010726353a029c047000a0792020c1b1000a2f9410a8e51036200b402383e117f6028c6028c01008214841c282bf17fa02d403381e080030004023c007008e06c46034047872600ac0028d511ca232da01ec6f300d500ce1018174805b00f40168033000a011c7288070808f011c1c9802c808f00b403d8032807b011c016803d02021bbc3908057006601b402981af0325014e00280af02021bbc3718eef00a501b6023802d007a040437786e300ae00cc77b819300da11ec029406d800a014c1c98eef027d00f601e802d00da00ca02bc03d005a00cc02b806d8b6e03fa02bc02d007a011c02b803702021a1437780b10dc62ab40b28daf00d901de1c680d680db011c01680370d0a016e1c9814e80af00dc002810d0d0a04ba023c03300b600b201ec02d0066016c023803c80a73a2c0624047809a052c22f8931047a386419782e90e8100f60168033007a00cc0168047009b001408e40479e8a16dc02380c8805b00cc0168bf4808f0f84292808f136d00ce0198047000e0e4c6a840478066001c01b8055000a011c02681c119a6394408c404d8066001c0268e5100a6239c08b404d808e001409e8cd317223344080841b0dde329c4628ea10dc6390c66a800d037e0e346624047800a011c0828e511931011e0028f45196d00fe1de8e22803b030c64640138b0e15a2002c0050026001c10f816c800b00fc0008047003a004c05d8004808f001401f83e10f721bbc3718e65003a004c000816517a60b1c1c6810702fa02440228178807f004c015c00702d9007600980050062028c015801d0dc23704493876901e6046402283930235007600980311cca045c00e819304ea0282015c013000a0f843dc86ef0dc63994015803d8b6e02c2015c00507c21ee437786e3002600f400e8af7032500763fd8013000a055c23d81291cc20444048814c8027001c01f8005005635d41ef801d1ade39943708dc10f721b9c6ea86e90da21bfc09b81f302de0244676845317762ef45db80a30116004c6bc8047001e066c25980b508f22ca40a481c7081e0b8c33e8ea1071a0e2c6fc84351ab9004e29182030025011e003811f00f100fe02b801d000a16dc686402b800a01b41f0804d016601b401f83bd1c4608b4022804707c20f9400e8007000a015405c80771e5600ac2318e131d4236e44c7852909c613d4134867f095610b40f3875706ed00ae03481e3095210cc040802b17d9) (q (ReplayFast.packedGroup 6 0x2342598250800b001401a801f002601dc04b800b021600040898215003604743e1816f071a034c012803d007e15dc72f84c50075004e01a801f02d2028c1e1801302ea005c012802109a6135400a85bb00b900861278034802f007c0148214800b01dc00f8005012d004e00f8077012e004c10480b68027007c005816d0a4214c408580010226006c08e80890f8603d41aa816f0dd2034c3bf803d0436004c046400b806a007c0b4800b02d6008400b80f6804300bc0ea4017803e00c40ba8077012e012410a801b023a042c07a86e90e3606ac05b400b803e00c40ba802f0036047410a80390002044c00b80f7025a01dc04b802101a6008c003803f00921f0c0b7802d006e15c40054021803e01dc04b801b023a005c07b812d006205d4000811308a6085401c8020802f007c000811308a600c40ba801b023a085401c8077012e04dc00b802101a5005e00f801b023a01dc04b8137004e00c40ba8001042a05a4051803d0082001c01580330a46005c3b080fd1c3e064a01ac01f02e5006e02680450002000c00d8007008e05f401a80e8808f01dc025804d008e05047a2803302d605d407b813100ce014a003c583000e002a026cdaf0281012e0a080450e4a034a024c0310065011e03b8096808b000c02b400d95fa0032021c2d1001901064a5800c807f3c640064015802a0b2201ec7b5001900ee00a8bec806f0264006402f87e60032015c2210019009e0c0800c804b0fb4006402380c6003200fc09f0019007601b83fe802b01d4006c045001a00ac7288040801b0004015800d07ce0294053804d00360074015800d0b3a007c00a8055026e39943738dd5072600f40eb88d5008d00760158393004d003600680590362007200ac03f002a007c011803b0056114c1de8e7b014a0134072803700b6003c03e8054804700ac00e80690366014200fc00d00b10056011802a801b0004025800d00560efc05180c1083628ac46280e5008616fc0b88015033e042404381db004a234a006c04900be012c0158283009a106c05183bf009e00bc55583e3003e003402d405f809623a402bc38d0035012e0208045872600ee01580a7003500d62668093035500b6101805e804f01b4200401d80360124038804d003a0e4c01580411ca201ec02a401d803a006c1c98040803b006c0248071009a016c016802b1ca2007408f8027085a003c1ee84530966199424e877d0dc6013c5fb8054805b000401f402186aa01ba00dc08501950006000801b00420104053839300ad008e053838d0109008600d80a70002028c0228057003b0e34017401b8056000604f809d003a00044bb400583f602da000c001003600140c5802c803b0014000801d07e2006c010861700ea118c5f6809b013a032c0198097006e01fc37486ff02ea003c4d1816c8043000473a801b0136076404e80050be6028c0c583f100ea19fc1348743002a008c01a803b078a008201dc4f500760c0c010403b80960dc201ac3a50de20db41d284c103760daa00ec01b0be6001400083f100ea022c0b584591caa185c33f8743002a0f0c22c83f100ea3954051800503b2106c39f801d06e201cc469402d80c61d0c33f846311fd006e0c584ab086e0274065801b005a05ca00dc38501a50016051809d013e00d40028437031625dc06584211a320fc404d81d9000201d4030803b00f20c0c04085c306da005400d8d1b0aca131a01ac005086e076404f818b1a32000404e809b12ee0fc403a806106d20c0c01a4061878a00d601d80ca800b00040c584ab0cee00143da806307e20e0472f84eb044d001601a818b095619dc1f88d19000a1e3c030404b898e263a002c18b07e200d404d84ab0cee12a42318001013e027402580050196113401d81a105b6083c487404b831634641f88035013612ac33b84a908c2118c1d18001013e38bc04e80cb0de201d422685fd03420b6c224842b00760c0c2aa403b871a03cc07380e9155605f201ac001013e062c71784ab0cee0fc425484631ce23464343809d091a040c0848061056a21dc04d819f034a00ec0048a17143a285450d8a03030e0c4406f87810e220192000c09b0001005e0ba8097001e00dc00b805e804300cc109800903c6012c0074001811e00d42af818b091a027c01880210001023e04f808b9c5605ca02fc5231bc100ee0ce8129007604ba019c033012d00d6246818b0abe026c04f80311a32028c0c78d1b044203f4000c2131c020002010c05f002a00840c58d1907e2042404580a30069022e33d82d3171a3132000c0030012078c5328aa913b2036c02581870f02043c388832300ca0004559831b02162a94187823080971a1c00b804b155d021604f8056801b106c006836880f704dc381804e80df0f5c0374051814e014202ec4d300ba37e2033c2a300cd01e61f882f680ef026c038c0a5005501b61de804080d707fc04b40678a46080422a856a800300040bd4065800205fa02dc00118ed01660008c7280af00045ee405580023182028c00117bd013e0008c66809b00046094049800231e2023c001190501060008c6c807f000463a403d80023202017c00118dd00ae0008094803305d4555816c802f0b2c01880078b2205d2002c18b020639e2000c019000a00040528112800300ac00c80070002025c5c18c47002e31040288984802f) (ReplayFast.packedGroup 3 0x3e048401a801f000a03dc07c801f000e05d400280f7004e08540018013001e00040a48e1f0c920e3400481e301a62864220800c8003007c00280f700ee025c00d811d026e00040898453001605b410a80390326005404186e90dd61b4429289cd0246004406981f1004a086c0214015803e064c03b806a8027007c03b80970036047409b80010226114c10a84b30026064c31581ff0039004e00f8001022612cc005816d0cca1a1c00280f700ee025c00d811d026e009c0a481c70cfa296a003c01f00ee025c298800b003202da002c01f001605b40008113002605ac00285a3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24776 : (runProg 6 (evenMask 217) (s24776,get4 s24776 0) p24776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s24776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z5049,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2058 u100 100) u112 112),(R (R Z6823 u24 24) u88 88),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4278,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1400 27),Z5245,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2376 u112 112),Z7132,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3260⟩,⟨⟨(R u80 Z603 80),Z4460,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1546,Z5452,Z1546,Z1546⟩,⟨(R u52 Z2652 52),Z7375,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3439⟩,⟨⟨(R u80 Z752 80),(R Z4659 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1817,(R (R Z6054 u24 24) u88 88),Z1817,Z1817⟩,⟨Z2858,Z7696,Z2858,Z2858⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5083,Z1193,Z1193⟩,⟨(R u108 Z2157 108),Z6909,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3155⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4312,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1447,Z5313,Z1447,Z1447⟩,⟨Z2420,(R Z7205 u82 82),Z2420,Z2420⟩,Z3278⟩,⟨⟨Z668,Z4506,Z668,Z668⟩,⟨(R u27 Z1571 27),Z5572,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),(R Z7526 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3519⟩,⟨⟨(R u80 Z815 80),Z4688,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1890 101),(R Z6364 u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7805,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4186,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,Z5115,Z1324,Z1324⟩,⟨(R u108 Z2253 108),(R (R Z6973 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3195⟩,⟨⟨Z478,Z4358,Z478,Z478⟩,⟨Z1505,Z5349,Z1505,Z1505⟩,⟨(R u121 Z2519 121),Z7251,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3305⟩,⟨⟨(R Z695 u16 16),Z4544,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1629 u16 16),Z5674,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2777 u38 38),(R (R Z7640 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3613⟩,⟨⟨(R u27 Z941 27),Z4718,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1934 101),(R (R Z6490 u24 24) u88 88),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2943 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4238,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1380 91),Z5184,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R (R Z7041 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z4410,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1527,(R Z5402 u112 112),Z1527,Z1527⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7333 u24 24) u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3372⟩,⟨⟨(R u80 Z712 80),Z4620,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5840 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2813,(R (R Z7661 u24 24) u88 88),Z2813,Z2813⟩,Z3670⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),Z4949,(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u37 Z1974 37),Z6748,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2979 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z5065,Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R (R Z6828 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z298,(R Z4288 u112 112),Z298,Z298⟩,⟨(R u27 Z1404 27),Z5253,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z7174 u82 82),Z2380,Z2380⟩,Z3265⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4468,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1550,Z5477,Z1550,Z1550⟩,⟨(R u52 (R u36 Z2657 36) 52),(R (R (R Z7503 u24 24) u82 82) u88 88),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3447⟩,⟨⟨(R u80 Z758 80),(R Z4666 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z6122 u24 24) u88 88),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2862,Z7743,Z2862,Z2862⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4163 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5088,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2161,Z6921,Z2161,Z2161⟩,Z3173⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4324,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1477,(R Z5320 u112 112),Z1477,Z1477⟩,⟨(R Z2430 u112 112),(R (R Z7227 u24 24) u88 88),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3282⟩,⟨⟨Z676,Z4520,Z676,Z676⟩,⟨(R u91 Z1585 91),Z5587,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),(R Z7533 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3563⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4696,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1894 101),(R (R Z6454 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7816,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1331,Z5127,Z1331,Z1331⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R Z6979 u24 24) u88 88),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3199⟩,⟨⟨Z501,Z4366,Z501,Z501⟩,⟨Z1509,Z5358,Z1509,Z1509⟩,⟨Z2541,Z7270,Z2541,Z2541⟩,(R Z3314 u112 112)⟩,⟨⟨(R u80 Z700 80),Z4552,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1642 80),Z5693,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2784,(R (R Z7644 u24 24) u88 88),Z2784,Z2784⟩,Z3618⟩,⟨⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z6536,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2949 57),Z3888⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u91 Z1387 91),Z5196,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z7085 u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3233⟩,⟨⟨Z560,Z4426,Z560,Z560⟩,⟨Z1533,Z5412,Z1533,Z1533⟩,⟨Z2632,(R (R Z7338 u24 24) u88 88),Z2632,Z2632⟩,Z3378⟩,⟨⟨Z716,Z4634,Z716,Z716⟩,⟨(R Z1759 u100 100),(R Z5848 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2830,(R (R Z7666 u24 24) u88 88),Z2830,Z2830⟩,Z3696⟩,⟨⟨(R u21 Z1044 21),Z4986,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1995 101),Z6755,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4132,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z5073,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨Z2135,Z6857,Z2135,Z2135⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4296,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),(R Z5294 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z7180,Z2388,Z2388⟩,Z3270⟩,⟨⟨Z628,Z4482,Z628,Z628⟩,⟨(R u27 Z1554 27),Z5495,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R (R (R Z7509 u24 24) u82 82) u88 88),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3460⟩,⟨⟨Z776,(R Z4672 u112 112),Z776,Z776⟩,⟨(R u36 Z1831 36),Z6226,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2870 52),Z7756,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4170,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1254,Z5093,Z1254,Z1254⟩,⟨(R Z2195 u44 44),Z6929,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3180⟩,⟨⟨(R u65 Z437 65),(R Z4342 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,Z5325,Z1496,Z1496⟩,⟨Z2437,(R (R Z7232 u24 24) u88 88),Z2437,Z2437⟩,Z3291⟩,⟨⟨Z680,Z4530,Z680,Z680⟩,⟨(R u91 Z1592 91),Z5595,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,(R Z7544 u82 82),Z2753,Z2753⟩,Z3572⟩,⟨⟨Z898,Z4704,Z898,Z898⟩,⟨(R u101 Z1898 101),(R (R Z6464 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2933 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨Z2276,Z6986,Z2276,Z2276⟩,Z3203⟩,⟨⟨Z508,Z4378,Z508,Z508⟩,⟨Z1513,(R Z5366 u112 112),Z1513,Z1513⟩,⟨Z2560,Z7281,Z2560,Z2560⟩,Z3326⟩,⟨⟨Z704,Z4600,Z704,Z704⟩,⟨(R Z1654 u88 88),(R Z5734 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2795,(R (R Z7650 u24 24) u88 88),Z2795,Z2795⟩,Z3637⟩,⟨⟨(R u91 Z979 91),Z4909,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),Z6606,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2955 57),Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4255,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1391 91),Z5205,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R (R Z7110 u24 24) u88 88),Z2342,Z2342⟩,Z3240⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4444 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1538,Z5426,Z1538,Z1538⟩,⟨(R Z2642 u116 116),Z7347,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3386⟩,⟨⟨Z735,Z4644,Z735,Z735⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨Z2839,(R (R Z7677 u24 24) u88 88),Z2839,Z2839⟩,Z3742⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4999,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1999 101),(R (R Z6767 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1147 u82 82) u88 88),Z5079,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z2148,(R Z6903 u82 82),Z2148,Z2148⟩,(R u121 Z3143 121)⟩,⟨⟨Z352,Z4304,Z352,Z352⟩,⟨(R u91 Z1428 91),Z5300,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2395,Z7186,Z2395,Z2395⟩,Z3274⟩,⟨⟨(R Z642 u5 5),Z4494,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1564 27),Z5526,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2665 52),(R Z7516 u82 82),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3491⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4680,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1883 37),Z6256,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2887,Z7770,Z2887,Z2887⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4178,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5099,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R Z6949 u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3188⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1501,Z5337,Z1501,Z1501⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7237 u24 24) u88 88),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3297⟩,⟨⟨Z690,Z4538,Z690,Z690⟩,⟨Z1603,(R Z5634 u112 112),Z1603,Z1603⟩,⟨Z2766,(R (R Z7634 u24 24) u88 88),Z2766,Z2766⟩,Z3591⟩,⟨⟨Z906,Z4711,Z906,Z906⟩,⟨(R u101 Z1903 101),(R (R Z6486 u24 24) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2939 121),Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4226 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1372 27),(R Z5174 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),Z7001,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3207⟩,⟨⟨Z512,Z4398,Z512,Z512⟩,⟨Z1517,Z5388,Z1517,Z1517⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7309 u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3337⟩,⟨⟨(R u80 Z708 80),Z4612,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5747,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2803,(R (R Z7655 u24 24) u88 88),Z2803,Z2803⟩,Z3661⟩,⟨⟨Z989,Z4937,Z989,Z989⟩,⟨(R u37 Z1970 37),Z6725,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2975 121),Z4056⟩⟩,⟨⟨⟨Z247,Z4264,Z247,Z247⟩,⟨(R u27 Z1396 27),Z5235,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R (R Z7116 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨(R u80 Z592 80),Z4452,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1542,Z5440,Z1542,Z1542⟩,⟨(R u52 Z2648 52),Z7359,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3432⟩,⟨⟨(R Z745 u16 16),(R Z4652 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1812 u100 100),Z5870,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2850,(R (R Z7685 u24 24) u88 88),Z2850,Z2850⟩,Z3749⟩,⟨⟨(R u21 Z1100 21),(R Z5039 u112 112),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u36 Z2028 36),(R (R Z6818 u24 24) u88 88),(R u36 Z2028 36),(R u36 Z2028 36)⟩,Z3052,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z5057,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2067 57),(R (R Z6824 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3100 u116 116)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4280,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1401 27),Z5249,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u112 112),Z7136,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3262⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4462,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1547,Z5461,Z1547,Z1547⟩,⟨(R u52 Z2654 52),Z7376,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3441⟩,⟨⟨(R u80 Z753 80),(R Z4660 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u36 Z1819 36),(R (R Z6056 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2859,Z7733,Z2859,Z2859⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5084,Z1194,Z1194⟩,⟨(R u108 Z2158 108),Z6911,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3158⟩,⟨⟨(R u72 Z392 72),Z4318,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u21 Z1455 21),Z5314,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2425,(R Z7207 u82 82),Z2425,Z2425⟩,Z3279⟩,⟨⟨Z669,Z4510,Z669,Z669⟩,⟨(R u27 Z1572 27),Z5574,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7528 u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3521⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4690,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1891 101),(R Z6370 u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7806,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1328,Z5116,Z1328,Z1328⟩,⟨(R u108 Z2259 108),(R (R Z6974 u24 24) u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3196⟩,⟨⟨Z480,Z4360,Z480,Z480⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u121 Z2525 121),Z7257,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3308⟩,⟨⟨(R Z697 u16 16),Z4546,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5675,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2778 u38 38),(R (R Z7641 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3614⟩,⟨⟨(R u27 Z945 27),Z4720,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1936 101),(R (R Z6491 u24 24) u88 88),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2945 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4242,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1381 91),Z5185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z7043,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3214⟩,⟨⟨(R u91 Z554 91),Z4414,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1528,Z5403,Z1528,Z1528⟩,⟨Z2594,(R (R Z7334 u24 24) u88 88),Z2594,Z2594⟩,Z3373⟩,⟨⟨(R u80 Z713 80),(R Z4622 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1712,(R Z5843 u112 112),Z1712,Z1712⟩,⟨Z2815,(R (R Z7662 u24 24) u88 88),Z2815,Z2815⟩,Z3689⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),Z4975,(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1985 101),(R Z6750 u82 82),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2980 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4127,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1115,(R Z5066 u112 112),Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z6839,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3118 57)⟩,⟨⟨Z300,Z4290,Z300,Z300⟩,⟨(R u91 Z1421 91),Z5255,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u112 112),(R (R Z7176 u24 24) u88 88),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3267⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨Z1551,Z5479,Z1551,Z1551⟩,⟨(R u52 Z2658 52),(R (R (R Z7504 u24 24) u82 82) u88 88),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3449⟩,⟨⟨(R u80 Z759 80),(R Z4667 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u36 Z1825 36),(R (R Z6186 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2864 52),Z7746,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5089,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2168,Z6922,Z2168,Z2168⟩,Z3174⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨Z1483,Z5321,Z1483,Z1483⟩,⟨(R Z2431 u112 112),(R (R Z7228 u24 24) u88 88),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3283⟩,⟨⟨Z677,Z4522,Z677,Z677⟩,⟨(R u91 Z1586 91),(R Z5591 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),(R Z7540 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3564⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4698,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1895 101),(R (R Z6456 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2929 57),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4198,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,(R Z5131 u112 112),Z1345,Z1345⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6980 u24 24) u88 88),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3200⟩,⟨⟨Z504,Z4368,Z504,Z504⟩,⟨Z1510,Z5359,Z1510,Z1510⟩,⟨(R u52 Z2553 52),Z7271,(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u80 Z701 80),(R Z4594 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1644 80),Z5699,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2790,(R (R Z7646 u24 24) u88 88),Z2790,Z2790⟩,Z3619⟩,⟨⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1940 101),Z6558,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2950 57),Z3899⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4250,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u91 Z1388 91),(R Z5201 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z7107 u24 24) u88 88),Z2325,Z2325⟩,Z3234⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨Z1535,Z5413,Z1535,Z1535⟩,⟨Z2636,(R (R Z7340 u24 24) u88 88),Z2636,Z2636⟩,Z3380⟩,⟨⟨Z717,Z4638,Z717,Z717⟩,⟨(R Z1760 u100 100),(R Z5849 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2833,(R (R Z7673 u24 24) u88 88),Z2833,Z2833⟩,Z3716⟩,⟨⟨(R u21 Z1051 21),Z4993,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1996 101),Z6756,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z5075,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R u108 Z2144 108),(R (R Z6889 u24 24) u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4298,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1425 91),(R Z5295 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z7182,Z2389,Z2389⟩,Z3271⟩,⟨⟨Z634,(R Z4486 u112 112),Z634,Z634⟩,⟨(R u27 Z1558 27),Z5505,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2662 52),(R (R (R Z7510 u24 24) u82 82) u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3463⟩,⟨⟨(R u80 Z804 80),Z4674,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z6246 u24 24) u88 88),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2871 52),Z7760,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4172,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5095 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z6931,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3181⟩,⟨⟨(R u65 Z441 65),(R Z4344 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1498 u85 85),Z5326,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,(R (R Z7233 u24 24) u88 88),Z2438,Z2438⟩,Z3292⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨(R u91 Z1596 91),Z5596,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2755,(R Z7545 u82 82),Z2755,Z2755⟩,Z3575⟩,⟨⟨Z901,Z4706,Z901,Z901⟩,⟨(R u101 Z1899 101),(R (R Z6482 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1357 u82 82),(R Z5165 u112 112),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2278 37),Z6990,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3204⟩,⟨⟨Z509,Z4390,Z509,Z509⟩,⟨Z1514,Z5367,Z1514,Z1514⟩,⟨Z2573,Z7285,Z2573,Z2573⟩,Z3327⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5735 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2797,(R (R Z7651 u24 24) u88 88),Z2797,Z2797⟩,Z3641⟩,⟨⟨(R u91 Z980 91),(R Z4914 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z6618,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2956 57),Z4050⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4256,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1393 91),Z5206,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R (R Z7112 u24 24) u88 88),Z2345,Z2345⟩,Z3245⟩,⟨⟨(R Z589 u44 44),Z4446,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1539,Z5428,Z1539,Z1539⟩,⟨(R Z2644 u116 116),Z7348,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3388⟩,⟨⟨Z738,Z4646,Z738,Z738⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨Z2840,(R (R Z7679 u24 24) u88 88),Z2840,Z2840⟩,Z3743⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5000,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2000 101),Z6773,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z5080,Z1148,Z1148⟩,⟨(R u108 Z2154 108),(R (R Z6905 u24 24) u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4306,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1429 91),Z5304,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z7187,Z2401,Z2401⟩,Z3275⟩,⟨⟨(R Z643 u5 5),Z4498,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1565 27),Z5529,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z7517 u82 82),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,Z3495⟩,⟨⟨(R u80 Z809 80),Z4682,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1885 37),Z6276,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2888,Z7773,Z2888,Z2888⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4180,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5100,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),(R Z6958 u82 82),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3192⟩,⟨⟨Z471,Z4352,Z471,Z471⟩,⟨Z1502,Z5346,Z1502,Z1502⟩,⟨(R (R Z2460 u16 16) u44 44),Z7238,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3299⟩,⟨⟨Z691,Z4539,Z691,Z691⟩,⟨Z1606,(R Z5636 u112 112),Z1606,Z1606⟩,⟨Z2768,(R (R Z7635 u24 24) u88 88),Z2768,Z2768⟩,Z3593⟩,⟨⟨Z908,Z4712,Z908,Z908⟩,⟨(R u101 Z1904 101),(R (R Z6487 u24 24) u88 88),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2940 121),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4228 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1377 27),(R Z5177 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z7010,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3208⟩,⟨⟨(R u27 Z518 27),Z4402,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1518,(R Z5399 u112 112),Z1518,Z1518⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z7310 u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3339⟩,⟨⟨(R u80 Z709 80),Z4614,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5749,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R (R Z7657 u24 24) u88 88),Z2804,Z2804⟩,Z3663⟩,⟨⟨(R u52 Z999 52),Z4939,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1971 37),Z6731,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2976 121),Z4058⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4266,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R Z5240 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),(R (R Z7117 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨Z593,Z4454,Z593,Z593⟩,⟨Z1543,Z5441,Z1543,Z1543⟩,⟨(R u52 Z2649 52),Z7361,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3433⟩,⟨⟨(R Z746 u16 16),(R Z4654 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1813 u100 100),Z5871,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2853,(R (R Z7686 u24 24) u88 88),Z2853,Z2853⟩,Z3750⟩,⟨⟨(R u21 Z1101 21),(R Z5040 u112 112),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6819 u24 24) u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z3075 u44 44),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,Z5060,Z1112,Z1112⟩,⟨(R u121 Z2093 121),(R (R Z6826 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3105⟩,⟨⟨(R u72 Z287 72),Z4282,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1402 27),(R Z5251 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2378 u112 112),Z7146,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3263⟩,⟨⟨(R u108 Z606 108),Z4464,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1548,Z5462,Z1548,Z1548⟩,⟨(R u52 (R u36 Z2655 36) 52),(R (R (R Z7501 u24 24) u82 82) u88 88),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3443⟩,⟨⟨(R u80 Z754 80),(R Z4662 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6062,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2860 52),Z7740,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5085,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2159 108),Z6915,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3166⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4320,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1470,Z5315,Z1470,Z1470⟩,⟨Z2427,(R Z7209 u82 82),Z2427,Z2427⟩,Z3280⟩,⟨⟨Z670,Z4512,Z670,Z670⟩,⟨(R u91 Z1580 91),Z5578,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7530 u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3524⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4692,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1892 101),(R (R Z6450 u24 24) u88 88),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2909 u88 88),Z7809,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4190,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1329,(R Z5120 u112 112),Z1329,Z1329⟩,⟨(R u108 Z2265 108),(R (R Z6976 u24 24) u88 88),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3197⟩,⟨⟨Z484,Z4362,Z484,Z484⟩,⟨Z1507,(R Z5356 u112 112),Z1507,Z1507⟩,⟨(R u121 Z2532 121),Z7263,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u80 Z698 80),Z4548,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5688 u112 112),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2779 u38 38),(R (R Z7642 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3615⟩,⟨⟨(R u27 Z954 27),Z4722,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1937 101),(R (R Z6492 u24 24) u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2946,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4244,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1383 91),Z5193,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z7060,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨(R u91 Z557 91),Z4418,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1530,Z5404,Z1530,Z1530⟩,⟨(R u52 Z2600 52),(R (R Z7335 u24 24) u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3375⟩,⟨⟨Z714,Z4626,Z714,Z714⟩,⟨(R u36 Z1726 36),(R Z5844 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2827,(R (R Z7664 u24 24) u88 88),Z2827,Z2827⟩,Z3690⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4979,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1986 101),(R (R Z6752 u24 24) u88 88),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2981 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4128,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1141,Z5070,Z1141,Z1141⟩,⟨Z2112,Z6840,Z2112,Z2112⟩,(R u57 Z3123 57)⟩,⟨⟨Z320,Z4292,Z320,Z320⟩,⟨(R u91 Z1422 91),Z5256,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z7177,Z2382,Z2382⟩,Z3268⟩,⟨⟨Z621,Z4472,Z621,Z621⟩,⟨Z1552,(R Z5490 u112 112),Z1552,Z1552⟩,⟨(R u52 (R u36 Z2659 36) 52),(R (R (R Z7506 u24 24) u82 82) u88 88),(R u52 (R u36 Z2659 36) 52),(R u52 (R u36 Z2659 36) 52)⟩,Z3454⟩,⟨⟨(R u80 Z760 80),(R Z4668 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z6187 u24 24) u88 88),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2865 52),Z7747,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z6924,Z2170,Z2170⟩,Z3175⟩,⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1494 u85 85),Z5322,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2432 u112 112),(R (R Z7229 u24 24) u88 88),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3284⟩,⟨⟨Z678,(R Z4526 u112 112),Z678,Z678⟩,⟨(R u91 Z1590 91),Z5592,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),(R Z7541 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3566⟩,⟨⟨Z894,Z4700,Z894,Z894⟩,⟨(R u101 Z1896 101),(R (R Z6458 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1354 u82 82),Z5133,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R Z6981 u24 24) u88 88),(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,Z3201⟩,⟨⟨Z506,Z4370,Z506,Z506⟩,⟨Z1511,Z5360,Z1511,Z1511⟩,⟨(R u52 Z2554 52),Z7278,(R u52 Z2554 52),(R u52 Z2554 52)⟩,(R Z3316 u112 112)⟩,⟨⟨Z702,(R Z4596 u112 112),Z702,Z702⟩,⟨(R u80 Z1648 80),Z5700,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2792,(R (R Z7647 u24 24) u88 88),Z2792,Z2792⟩,Z3620⟩,⟨⟨(R u91 Z971 91),Z4730,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),Z6564,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2952 57),Z3903⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4252,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1389 91),Z5202,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R (R Z7108 u24 24) u88 88),Z2329,Z2329⟩,Z3236⟩,⟨⟨(R Z586 u16 16),Z4436,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1536,Z5414,Z1536,Z1536⟩,⟨Z2639,(R (R Z7341 u24 24) u88 88),Z2639,Z2639⟩,Z3382⟩,⟨⟨Z722,Z4640,Z722,Z722⟩,⟨(R Z1761 u100 100),(R Z5850 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2834,(R (R Z7675 u24 24) u88 88),Z2834,Z2834⟩,Z3718⟩,⟨⟨(R u21 Z1057 21),(R Z4995 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1997 101),Z6758,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5076,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),Z6896,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4300,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),(R Z5296 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2390,Z7183,Z2390,Z2390⟩,Z3272⟩,⟨⟨(R Z639 u5 5),(R Z4488 u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1559 27),Z5516,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R (R (R Z7511 u24 24) u82 82) u88 88),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,Z3465⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4676,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6251,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2873,Z7761,Z2873,Z2873⟩,Z3816⟩⟩,⟨⟨⟨Z35,Z4174,Z35,Z35⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5097,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),(R (R (R Z6947 u24 24) u82 82) u88 88),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3186⟩,⟨⟨(R u65 Z450 65),Z4346,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),Z5327,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,(R (R Z7235 u24 24) u88 88),Z2443,Z2443⟩,Z3294⟩,⟨⟨Z688,Z4534,Z688,Z688⟩,⟨(R u91 Z1597 91),Z5606,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2758,(R Z7552 u82 82),Z2758,Z2758⟩,Z3578⟩,⟨⟨Z904,Z4708,Z904,Z904⟩,⟨(R u101 Z1901 101),(R (R Z6484 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1358 u82 82),Z5171,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u37 Z2285 37),Z6993,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3205⟩,⟨⟨Z510,(R Z4394 u112 112),Z510,Z510⟩,⟨Z1515,Z5369,Z1515,Z1515⟩,⟨Z2584,Z7290,Z2584,Z2584⟩,Z3331⟩,⟨⟨Z706,Z4608,Z706,Z706⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5736 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2800,(R (R Z7652 u24 24) u88 88),Z2800,Z2800⟩,Z3642⟩,⟨⟨(R u91 Z982 91),(R Z4930 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),(R (R Z6719 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2973 121),Z4052⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4258,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨Z2348,(R (R Z7113 u24 24) u88 88),Z2348,Z2348⟩,Z3246⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4448,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1540,Z5431,Z1540,Z1540⟩,⟨(R Z2645 u116 116),Z7354,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3390⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨(R u36 Z1773 36),Z5860,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2841,(R (R Z7680 u24 24) u88 88),Z2841,Z2841⟩,Z3746⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5029 u112 112),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2009,(R (R (R Z6794 u24 24) u82 82) u88 88),Z2009,Z2009⟩,(R u121 (R u91 Z3040 91) 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1160 21),(R Z5081 u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2155 108),Z6906,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4308,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1430 91),Z5305,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2403,Z2403⟩,Z3276⟩,⟨⟨Z665,Z4502,Z665,Z665⟩,⟨(R u27 Z1566 27),Z5538,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z7523 u82 82),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3496⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4684,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6354 u24 24) u82 82) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2893,Z7774,Z2893,Z2893⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4182,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5103,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R (R Z6971 u24 24) u88 88),Z2222,Z2222⟩,Z3193⟩,⟨⟨Z472,Z4354,Z472,Z472⟩,⟨Z1503,Z5347,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z7242,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3301⟩,⟨⟨(R Z692 u16 16),Z4540,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5644,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2771,(R (R Z7637 u24 24) u88 88),Z2771,Z2771⟩,Z3595⟩,⟨⟨Z909,Z4714,Z909,Z909⟩,⟨(R u101 Z1932 101),(R (R Z6488 u24 24) u88 88),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2941 121),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4230,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1378 91),Z5178,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z7015,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3209⟩,⟨⟨(R u27 Z522 27),Z4406,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1519,(R Z5400 u112 112),Z1519,Z1519⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z7312 u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3341⟩,⟨⟨(R u80 Z710 80),Z4616,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5751,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2805,(R (R Z7658 u24 24) u88 88),Z2805,Z2805⟩,Z3666⟩,⟨⟨(R u52 Z1005 52),Z4940,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1972 37),(R (R Z6736 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2977 121),Z4062⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4270,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1398 27),Z5241,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z7118,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3258⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4456,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1544,Z5443,Z1544,Z1544⟩,⟨(R u52 (R u36 Z2650 36) 52),Z7371,(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,Z3434⟩,⟨⟨(R Z747 u16 16),(R Z4656 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1814 u100 100),(R (R Z5982 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,(R (R Z7687 u24 24) u88 88),Z2855,Z2855⟩,Z3752⟩,⟨⟨(R u21 Z1102 21),Z5042,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u72 Z2047 72),(R (R Z6820 u24 24) u88 88),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u108 Z3090 108),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4124,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨(R u121 Z2096 121),(R (R Z6827 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z289 72),(R Z4286 u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1403 27),Z5252,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u112 112),Z7165,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3264⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4466,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1549,(R Z5474 u112 112),Z1549,Z1549⟩,⟨(R u52 Z2656 52),(R (R (R Z7502 u24 24) u82 82) u88 88),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩,⟨⟨(R u80 Z757 80),(R Z4664 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u36 Z1822 36),Z6070,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2861,Z7742,Z2861,Z2861⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5086,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2160,(R (R Z6920 u24 24) u88 88),Z2160,Z2160⟩,Z3172⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4322,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1476,Z5318,Z1476,Z1476⟩,⟨(R Z2429 u112 112),(R Z7213 u82 82),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3281⟩,⟨⟨Z671,Z4518,Z671,Z671⟩,⟨(R u91 Z1584 91),Z5579,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),(R Z7531 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3525⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4694,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1893 101),(R (R Z6452 u24 24) u88 88),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7810,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R Z6977 u24 24) u88 88),(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,Z3198⟩,⟨⟨Z497,Z4364,Z497,Z497⟩,⟨Z1508,Z5357,Z1508,Z1508⟩,⟨Z2537,Z7266,Z2537,Z2537⟩,(R Z3313 u112 112)⟩,⟨⟨(R u80 Z699 80),Z4550,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u80 Z1635 80),(R Z5689 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2780,(R (R Z7643 u24 24) u88 88),Z2780,Z2780⟩,Z3616⟩,⟨⟨(R u91 Z964 91),Z4724,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1938 101),Z6516,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2947 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1384 91),Z5195,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z7083 u24 24) u82 82) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3232⟩,⟨⟨(R u91 Z558 91),Z4422,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1531,Z5405,Z1531,Z1531⟩,⟨Z2620,(R (R Z7337 u24 24) u88 88),Z2620,Z2620⟩,Z3376⟩,⟨⟨Z715,Z4630,Z715,Z715⟩,⟨(R Z1737 u38 38),(R Z5847 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2829,(R (R Z7665 u24 24) u88 88),Z2829,Z2829⟩,Z3694⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R Z4984 u112 112),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1987 101),Z6754,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2982 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4130,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z5072,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z2117,Z6848,Z2117,Z2117⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4294,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),(R Z5293 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,Z7178,Z2385,Z2385⟩,Z3269⟩,⟨⟨Z622,Z4478,Z622,Z622⟩,⟨Z1553,(R Z5492 u112 112),Z1553,Z1553⟩,⟨(R u52 Z2660 52),(R (R (R Z7507 u24 24) u82 82) u88 88),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3456⟩,⟨⟨Z770,(R Z4670 u112 112),Z770,Z770⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6202,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2867,Z7754,Z2867,Z2867⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1200 u85 85),Z5091,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2193 u44 44),Z6926,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3178⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u85 85),Z5323,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u112 112),(R (R Z7230 u24 24) u88 88),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3285⟩,⟨⟨Z679,(R Z4528 u112 112),Z679,Z679⟩,⟨(R u91 Z1591 91),Z5593,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R Z7543 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3569⟩,⟨⟨Z896,Z4702,Z896,Z896⟩,⟨(R u101 Z1897 101),(R (R Z6462 u24 24) u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2932 121),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1355 u82 82),Z5135,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z6982,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,Z3202⟩,⟨⟨Z507,Z4374,Z507,Z507⟩,⟨Z1512,Z5361,Z1512,Z1512⟩,⟨(R u52 Z2557 52),Z7280,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3321⟩,⟨⟨Z703,Z4598,Z703,Z703⟩,⟨(R u80 Z1651 80),Z5705,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2794,(R (R Z7649 u24 24) u88 88),Z2794,Z2794⟩,Z3633⟩,⟨⟨(R u91 Z973 91),Z4732,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1957,Z6570,Z1957,Z1957⟩,(R u57 Z2953 57),Z3927⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4254,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u91 Z1390 91),Z5203,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R (R Z7109 u24 24) u88 88),Z2341,Z2341⟩,Z3239⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4442 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1537,Z5418,Z1537,Z1537⟩,⟨(R Z2641 u116 116),(R (R Z7342 u24 24) u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3384⟩,⟨⟨Z724,Z4642,Z724,Z724⟩,⟨(R Z1762 u100 100),(R Z5851 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2837,(R (R Z7676 u24 24) u88 88),Z2837,Z2837⟩,Z3722⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4997,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6759,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5077,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z2147 108),Z6901,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z326 u5 5),Z4302,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1427 91),Z5298,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z7185,Z2392,Z2392⟩,Z3273⟩,⟨⟨(R Z640 u5 5),Z4490,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1560 27),(R Z5525 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z7512 u82 82),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,Z3488⟩,⟨⟨(R u80 Z806 80),Z4678,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1879 37),Z6254,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2876 52),Z7762,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4176,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5098,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R Z6948 u82 82),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3187⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨Z2449,(R (R Z7236 u24 24) u88 88),Z2449,Z2449⟩,Z3295⟩,⟨⟨Z689,Z4536,Z689,Z689⟩,⟨(R u91 Z1598 91),(R Z5618 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2764,(R (R Z7633 u24 24) u88 88),Z2764,Z2764⟩,Z3589⟩,⟨⟨Z905,Z4710,Z905,Z905⟩,⟨(R u101 Z1902 101),(R (R Z6485 u24 24) u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2938 121),Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4222,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1365 27),(R Z5173 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),Z6995,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3206⟩,⟨⟨Z511,(R Z4396 u112 112),Z511,Z511⟩,⟨Z1516,(R Z5383 u112 112),Z1516,Z1516⟩,⟨(R Z2588 u116 116),(R (R (R Z7308 u24 24) u82 82) u88 88),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3333⟩,⟨⟨Z707,Z4610,Z707,Z707⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5737 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2802,(R (R Z7654 u24 24) u88 88),Z2802,Z2802⟩,Z3651⟩,⟨⟨Z985,Z4934,Z985,Z985⟩,⟨(R u37 Z1969 37),Z6723,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2974 121),Z4054⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4262,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1395 27),Z5223,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),(R (R Z7115 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3247⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4450,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1541,Z5432,Z1541,Z1541⟩,⟨Z2646,Z7356,Z2646,Z2646⟩,Z3415⟩,⟨⟨Z744,(R Z4650 u112 112),Z744,Z744⟩,⟨Z1791,Z5866,Z1791,Z1791⟩,⟨Z2845,(R (R Z7681 u24 24) u88 88),Z2845,Z2845⟩,Z3747⟩,⟨⟨Z1095,(R Z5038 u112 112),Z1095,Z1095⟩,⟨Z2011,(R Z6796 u82 82),Z2011,Z2011⟩,(R u121 (R u91 Z3041 91) 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),Z5082,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2156 108),Z6907,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4310,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1446,Z5310,Z1446,Z1446⟩,⟨Z2406,(R Z7204 u82 82),Z2406,Z2406⟩,Z3277⟩,⟨⟨Z666,Z4504,Z666,Z666⟩,⟨(R u27 Z1570 27),(R Z5568 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R Z7525 u82 82),Z2700,Z2700⟩,Z3517⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4686,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1889 101),(R Z6362 u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2899,Z7803,Z2899,Z2899⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R Z5108 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2252 108),(R (R Z6972 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3194⟩,⟨⟨Z475,Z4356,Z475,Z475⟩,⟨Z1504,Z5348,Z1504,Z1504⟩,⟨(R u121 Z2516 121),Z7249,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R Z694 u16 16),Z4542,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1628 u24 24),Z5661,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2776 u38 38),(R (R Z7638 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3596⟩,⟨⟨Z936,Z4716,Z936,Z936⟩,⟨(R u101 Z1933 101),(R (R Z6489 u24 24) u88 88),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2942 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4234,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z7025,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3210⟩,⟨⟨(R u27 Z531 27),Z4408,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1520,(R Z5401 u112 112),Z1520,Z1520⟩,⟨(R Z2592 u82 82),(R (R Z7332 u24 24) u88 88),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3353⟩,⟨⟨(R u80 Z711 80),Z4618,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5800 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R (R Z7659 u24 24) u88 88),Z2806,Z2806⟩,Z3668⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z4947,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u37 Z1973 37),Z6739,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2978 121),Z4066⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4272,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1399 27),Z5244,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z7131,Z2374,Z2374⟩,Z3259⟩,⟨⟨(R u80 Z602 80),Z4458,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1545,Z5451,Z1545,Z1545⟩,⟨(R u52 Z2651 52),Z7374,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3437⟩,⟨⟨(R Z749 u16 16),(R Z4658 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1815 u100 100),(R (R Z5984 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2856,Z7691,Z2856,Z2856⟩,Z3756⟩,⟨⟨(R u21 Z1103 21),Z5048,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u72 Z2053 72),(R (R Z6821 u24 24) u88 88),(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u108 Z3094 108),Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24776 ok24776)
