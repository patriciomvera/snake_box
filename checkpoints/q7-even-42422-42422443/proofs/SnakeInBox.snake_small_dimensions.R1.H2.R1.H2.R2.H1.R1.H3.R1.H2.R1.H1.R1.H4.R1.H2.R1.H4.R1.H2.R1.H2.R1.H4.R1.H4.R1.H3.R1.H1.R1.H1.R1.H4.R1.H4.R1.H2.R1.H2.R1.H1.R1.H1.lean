import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s46568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816751) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 107212987695134) (lf 88521357615255) (lf 88521357615255)) (node (lf 1466535) (lf 9298239962830412316700) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 120955406614536) (lf 16443416773) (lf 16443416773))) (node (node (lf 9740205152083657170948) (lf 3522851) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 55528357437477) (lf 107215269199936) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 1080966172667084858) (lf 106115557187741) (lf 106115557187741)) (node (lf 139652339712158) (lf 87970459942926) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 114910844690577) (lf 3244369) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879653513) (lf 837761899331797032) (lf 11879653513) (lf 11879653513)) (node (lf 12953559217) (lf 882803943590625306) (lf 12953559217) (lf 12953559217)) (node (lf 62129856929839) (lf 8781532972581023940640) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 83570937561112) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925315) (lf 13288529990) (lf 1925315) (lf 1925315)) (node (lf 8389566565) (lf 130855843250256) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 7010483411371519295630) (lf 1080971124227833896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120705081) (lf 837756400163045406) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 8117261023746805940236) (lf 14430150809) (lf 14430150809))) (node (node (lf 1155085) (lf 3391797) (lf 1155085) (lf 1155085)) (node (lf 6641602578041397330052) (lf 139651063988296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 131949449314376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8634112179769926238370) (lf 8781541969884674048014) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1946361875) (lf 3342685) (lf 1946361875) (lf 1946361875)) (node (lf 33538393350157) (lf 98965710766132) (lf 33538393350157) (lf 33538393350157)) (node (lf 55530236715013) (lf 936847139521822752) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411994799) (lf 103365099356196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1286173) (lf 107214867136570) (lf 1286173) (lf 1286173)) (node (lf 97318390276241) (lf 6862963500321660567580) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731087) (lf 1071977669606621276) (lf 7449731087) (lf 7449731087)) (lf 974935))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 1144021519279570988) (lf 88521357631641) (lf 88521357631641)) (node (lf 12685107355) (lf 7084387486198430908456) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 7305703363693911605260) (lf 14832853147) (lf 14832853147))) (node (node (lf 9961593097067773902854) (lf 3195197) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503532199) (lf 1035953271707844708) (lf 15503532199) (lf 15503532199)) (node (lf 12953575611) (lf 990890333439754248) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 8117360110635189665818) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2080563219) (lf 3539303) (lf 2080563219) (lf 2080563219)) (node (lf 34637904994319) (lf 9664659528) (lf 34637904994319) (lf 34637904994319)) (node (lf 56629748359175) (lf 16577232932) (lf 56629748359175) (lf 56629748359175)) (node (lf 16175194289) (lf 8117459201921619902512) (lf 16175194289) (lf 16175194289))) (node (node (lf 51131384602653) (lf 878300893584719896) (lf 51131384602653) (lf 51131384602653)) (node (lf 417811) (lf 9297942725255005323292) (lf 417811) (lf 417811)) (node (lf 1513262256791076936) (lf 7231763262812585050120) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980599003))) (node (node (node (lf 11208302727) (lf 3162395) (lf 11208302727) (lf 11208302727)) (node (lf 2617548835) (lf 1035935128759353396) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 864786790799114286) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 8117504218126684389388) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 114908697059469) (lf 3211591) (lf 114908697059469) (lf 114908697059469)) (node (lf 10920724715757726105608) (lf 810733704497758236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35737953509409) (lf 9395658764) (lf 35737953509409) (lf 35737953509409)) (node (lf 131956832239784) (lf 120956614574106) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745419407) (lf 7084261376612771282968) (lf 11745419407) (lf 11745419407)) (node (lf 12101424440460528091144) (lf 1112497972765573188) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2007219) (lf 8117459212916736180292) (lf 2007219) (lf 2007219))) (node (node (lf 990879889489084556) (lf 878307490923020316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1098981675520925874) (lf 8412580074508629049372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698602707) (lf 7674638242969750470664) (lf 14698602707) (lf 14698602707)) (lf 139105067049149)))) (node (node (node (node (lf 286727) (lf 17114833089) (lf 286727) (lf 286727)) (node (lf 88521357582479) (lf 107212987891742) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023615) (lf 9372080982320913285148) (lf 2023615) (lf 2023615)) (node (lf 1540295949585891350) (lf 6493893502061884063756) (lf 1540295949585891350) (lf 1540295949585891350))) (node (node (lf 92918464454789) (lf 3309861) (lf 92918464454789) (lf 92918464454789)) (node (lf 88255274414894044227608610) (lf 1035935129564659776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399599773) (lf 105559559307328) (lf 103916399599773) (lf 103916399599773)) (node (lf 193520556802080) (lf 7231916388498450808846) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 7674638256168252850316) (lf 3391829) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550774947) (lf 1080956279210246184) (lf 12550774947) (lf 12550774947)) (node (lf 12953526433) (lf 936847139119169562) (lf 12953526433) (lf 12953526433)) (node (lf 61030076833839) (lf 8781541979780278698016) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897477251082) (lf 107213926793227) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11216124826914795126824) (lf 8855148809891132719132) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832771277) (lf 1112510068198965328) (lf 14832771277) (lf 14832771277)) (lf 7852564533))) (node (node (node (lf 73733) (lf 3178761) (lf 73733) (lf 73733)) (node (lf 53328528793629) (lf 878300894926897196) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526453) (lf 86867861635102) (lf 12953526453) (lf 12953526453)) (node (lf 14363033752) (lf 6936696424625011425292) (lf 14363033752) (lf 14363033752))) (node (node (lf 9887652997285959254020) (lf 3359031) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412526040113556504708) (lf 116561319755860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 806221308240166920) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1603345245797105732) (lf 120955809267726) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 3557007385) (lf 3490145) (lf 3557007385) (lf 3557007385)) (node (lf 11879686285) (lf 98965711159348) (lf 11879686285) (lf 11879686285)) (node (lf 11953940565910645915652) (lf 12013797408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 108862657576996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129505521691) (lf 117660831580246) (lf 51129505521691) (lf 51129505521691)) (node (lf 106114751733905) (lf 774704904257503260) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027448463) (lf 15972884590) (lf 14027448463) (lf 14027448463)) (lf 206716307161204))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 106113677910169) (lf 107214061240366) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845856923) (lf 864783495485456424) (lf 16845856923) (lf 16845856923)) (node (lf 14698569883) (lf 7231970430594467725324) (lf 14698569883) (lf 14698569883))) (node (node (lf 96216999387271) (lf 3375425) (lf 96216999387271) (lf 96216999387271)) (node (lf 15503581351) (lf 1144039662764933220) (lf 15503581351) (lf 15503581351)) (node (lf 12819325103) (lf 9127780360) (lf 12819325103) (lf 12819325103)) (node (lf 16040911075) (lf 103364428267546) (lf 16040911075) (lf 16040911075))) (node (node (lf 10671562903) (lf 3309935) (lf 10671562903) (lf 10671562903)) (node (lf 61027123585039) (lf 1080981567977685078) (lf 61027123585039) (lf 61027123585039)) (node (lf 98531217821732469624815622) (lf 12013928496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974481) (lf 120958090969136) (lf 1974481) (lf 1974481))) (node (node (lf 51131384569869) (lf 954870333587488792) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466515) (lf 810733701276532764) (lf 1466515) (lf 1466515)) (node (lf 132505178579089) (lf 8781289765007005958152) (lf 132505178579089) (lf 132505178579089)) (lf 17114816699))) (node (node (node (lf 13355835527) (lf 3326235) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 1144021519816441908) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 95665565270062) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703500) (lf 130851279847436) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 97317584773263) (lf 3424585) (lf 97317584773263) (lf 97317584773263)) (node (lf 11342766245) (lf 954848892573876252) (lf 11342766245) (lf 11342766245)) (node (lf 11806208975238511067168) (lf 1071955127001006092) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16107995304) (lf 90170691190816) (lf 16107995304) (lf 16107995304))) (node (node (lf 31338296188937) (lf 3506553) (lf 31338296188937) (lf 31338296188937)) (node (lf 16040452239) (lf 711652312061558808) (lf 16040452239) (lf 16040452239)) (node (lf 745551) (lf 1112510067393658948) (lf 745551) (lf 745551)) (node (lf 2056419) (lf 8781587035567761784900) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853224588) (lf 107212853477404) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466983) (lf 8412670146501176623132) (lf 466983) (lf 466983)) (node (lf 51132995625029) (lf 7231970428395444469768) (lf 51132995625029) (lf 51132995625029)) (lf 139104664395965)))) (node (node (node (node (lf 1204357) (lf 139654890127552) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 878297596123529256) (lf 12819112095) (lf 12819112095)) (node (lf 9076653869361316282518) (lf 756691606870229022) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 78074720927756) (lf 14430134471) (lf 14430134471))) (node (node (lf 684626317392527492) (lf 3457321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517145063587) (lf 1144021520621748288) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472885) (lf 105561169920064) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 8781442890692871716878) (lf 6913040483) (lf 6913040483))) (node (node (lf 188435) (lf 3424599) (lf 188435) (lf 188435)) (node (lf 102266259734690) (lf 94567664255020) (lf 102266259734690) (lf 102266259734690)) (node (lf 565315) (lf 12013748250) (lf 565315) (lf 565315)) (node (lf 110620845065368920025317422) (lf 8781641058972081029152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073885339) (lf 125357412614155) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751783085) (lf 756690504137375772) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738445) (lf 16577593424) (lf 14832738445) (lf 14832738445)) (lf 16980549813))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 35736342732825) (lf 954870334929666092) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526425) (lf 1026907583170740254) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 8117288045344570212364) (lf 6241869907) (lf 6241869907))) (node (node (lf 918820095555379332) (lf 3506487) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154452519) (lf 117660831383638) (lf 3154452519) (lf 3154452519)) (node (lf 4362592287) (lf 806234502379896840) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 7231844337501482516506) (lf 15369789605) (lf 15369789605))) (node (node (lf 10182836931263069306884) (lf 3391845) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 103915728511141) (lf 102264246042682) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026937276964839618) (lf 1071944680231256096) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974385) (lf 120957285662756) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 131954482741360) (lf 33537051025421) (lf 33537051025421)) (node (lf 8855301943827497320616) (lf 9371720694350722990108) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1958095) (lf 7231754255613330292744) (lf 1958095) (lf 1958095)) (lf 8523849851))) (node (node (node (lf 4764803079) (lf 3227925) (lf 4764803079) (lf 4764803079)) (node (lf 106113677893777) (lf 107214061633582) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026797) (lf 92367030583336) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057755) (lf 7305793435686459179020) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 783713206245908614) (lf 3522881) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26940786663461) (lf 1135039060579942512) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 1112467182681440268) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015))) (node (node (lf 14429642899) (lf 3539313) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 1080990364070707302) (lf 12819243183) (lf 12819243183)) (node (lf 1035941177349128326) (lf 1112496872717058108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 8117450201319434911804) (lf 1007715) (lf 1007715))) (node (node (lf 103914386186381) (lf 107212585238552) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074917) (lf 8412553052910864777244) (lf 4094074917) (lf 4094074917)) (node (lf 1080978823360118928) (lf 6936696422425988169736) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 68727329235005))) (node (node (node (lf 1122313) (lf 3522847) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 963877535123947578) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 864790089333997620) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298154428528259072156) (lf 84671925010446) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 97316510998665) (lf 3162443) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716705222821) (lf 85771571626012) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575613) (lf 1112497969141694478) (lf 12953575613) (lf 12953575613)) (node (lf 1630370142700265570) (lf 96767761055776) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 10268893321) (lf 3375485) (lf 10268893321) (lf 10268893321)) (node (lf 1450033) (lf 774702706844860440) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 16577495108) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 8117504250012521594950) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 107212853674012) (lf 18144022421519) (lf 18144022421519)) (node (lf 319511) (lf 1035913683048071196) (lf 319511) (lf 319511)) (node (lf 7852499029) (lf 8117450172732132589576) (lf 7852499029) (lf 7852499029)) (lf 14093884496544902529086)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 10671579279) (lf 107213658587176) (lf 10671579279) (lf 10671579279)) (node (lf 3825639449) (lf 774706005379743774) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 6936669403027247153164) (lf 14430036119) (lf 14430036119))) (node (node (lf 756688309946753156) (lf 3211569) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 125905692598437) (lf 126456924258376) (lf 125905692598437) (lf 125905692598437)) (node (lf 103915996946589) (lf 9298239982621621616704) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181459491) (lf 8117450176030667472910) (lf 7181459491) (lf 7181459491))) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (node (lf 128655344124066) (lf 810743600102408238) (lf 128655344124066) (lf 128655344124066)) (node (lf 1728707) (lf 1112479278651703328) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 7674638258362913259556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981871590655615122) (lf 107213659177000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132503030849705) (lf 9297915703657241051164) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449747535) (lf 14764703795) (lf 7449747535) (lf 7449747535)) (lf 1135041811574325428))) (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (node (lf 10625612834976808796184) (lf 1035935128222482476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11585104751533025091634) (lf 7084324435803647606824) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255135771) (lf 7305649320498383061004) (lf 8255135771) (lf 8255135771))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 6912598055) (lf 131954482479200) (lf 6912598055) (lf 6912598055)) (node (lf 8523341883) (lf 891811141637423112) (lf 8523341883) (lf 8523341883)) (node (lf 15369543845) (lf 7674584209669826576410) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981059645553180676) (lf 3408231) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 846773498580074636) (lf 9664462920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8412670172895966150788) (lf 1112503468176310308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657386792661942320) (lf 7305793455477668479024) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4093911069) (lf 878287699444989976) (lf 4093911069) (lf 4093911069)) (node (lf 8855301943827363070096) (lf 7822203199355556839452) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750412361) (lf 76974940848136) (lf 53331750412361) (lf 53331750412361)) (lf 8523833403))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (node (lf 864779649745649808) (lf 107214463893556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 33539064504349) (lf 864785691287486508) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 8781532961585907662860) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 927837191354310790) (lf 3227973) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26940786647049) (lf 756688309945958424) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 936847138179645452) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023721) (lf 8781541976481743814682) (lf 15504023721) (lf 15504023721))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221927) (lf 702645111196188696) (lf 131403519221927) (lf 131403519221927)) (node (lf 40136939708425) (lf 12617441340) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 114361826410556) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 878296495806578716) (lf 121506840682637) (lf 121506840682637)) (node (lf 134702591025317) (lf 9371783744745506291740) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 8781370829800298774536) (lf 6107619411) (lf 6107619411)) (lf 1711436586065559612))) (node (node (node (lf 9740205143286557491204) (lf 3277089) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140078338083) (lf 1080971125435793466) (lf 29140078338083) (lf 29140078338083)) (node (lf 95509714830349899919622172) (lf 98964100350004) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139652608213198) (lf 7231844330904412749838) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 114910844559501) (lf 3293515) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416524453) (lf 783713206245113886) (lf 12416524453) (lf 12416524453)) (node (lf 106115557171377) (lf 12013649934) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925347) (lf 7305793446681575456800) (lf 1925347) (lf 1925347))) (node (node (lf 12416393353) (lf 3539325) (lf 12416393353) (lf 12416393353)) (node (lf 35737416622121) (lf 864774697781821464) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695939) (lf 1112503470458011718) (lf 1695939) (lf 1695939)) (node (lf 8389599349) (lf 8781641079862801956934) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551681742394114621454) (lf 878300893987373086) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1515687) (lf 1144000075715575836) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 8781541966586139164680) (lf 14295916741) (lf 14295916741)) (lf 2089211))))) (node (node (node (node (node (lf 155653) (lf 140204578824383) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 1026927928028200990) (lf 88521357615247) (lf 88521357615247)) (node (lf 1466519) (lf 9372026939125384740892) (lf 1466519) (lf 1466519)) (node (lf 134705007206597) (lf 8781641045777941495816) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 84122371432583) (lf 3195173) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 954865383637680186) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144034166482518174) (lf 8781370833098833657870) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 6493974569610265067656) (lf 3260753) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524425) (lf 864783497096069160) (lf 12416524425) (lf 12416524425)) (node (lf 12953559201) (lf 1112496870435356698) (lf 12953559201) (lf 12953559201)) (node (lf 69826572574823) (lf 7674737335355692335136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (node (lf 62126769446957) (lf 6420178592157042720796) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925339) (lf 16577511494) (lf 1925339) (lf 1925339)) (node (lf 8389566549) (lf 130856648556636) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 107213658980392) (lf 1318945) (lf 1318945)) (node (lf 3825541145) (lf 864777994706092062) (lf 3825541145) (lf 3825541145)) (node (lf 1753300) (lf 84671790792716) (lf 1753300) (lf 1753300))) (node (node (lf 1206980094170578948) (lf 3424565) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8412526040113757855906) (lf 116561319559252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697948) (lf 1135039055815114824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 8117504219226196017166) (lf 1876069) (lf 1876069))) (node (node (lf 3556974611) (lf 3318163) (lf 3556974611) (lf 3556974611)) (node (lf 33538124849165) (lf 98965710962740) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953868501719538221060) (lf 1112503467907874848) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203773452495) (lf 8117450188125295378468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214830107) (lf 107215269789760) (lf 2214830107) (lf 2214830107)) (node (lf 132503030833321) (lf 7084324429206577840156) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448519) (lf 1112519964609069148) (lf 14027448519) (lf 14027448519)) (lf 2089207))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631633) (lf 878300895061114926) (lf 88521357631633) (lf 88521357631633)) (node (lf 16845873339) (lf 837761894499958824) (lf 16845873339) (lf 16845873339)) (node (lf 1794259) (lf 7674638245168773726220) (lf 1794259) (lf 1794259))) (node (node (lf 9961593105863866925062) (lf 3277117) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419427) (lf 1080989267981631588) (lf 11745419427) (lf 11745419427)) (node (lf 12953575599) (lf 1112510063367127048) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219142) (lf 96767358402586) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 2080563207) (lf 3441003) (lf 2080563207) (lf 2080563207)) (node (lf 61027123601455) (lf 116557897007188) (lf 61027123601455) (lf 61027123601455)) (node (lf 98531217821735768226848834) (lf 882803945067020336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194321) (lf 108863462883376) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093878285) (lf 878304192119652376) (lf 4093878285) (lf 4093878285)) (node (lf 1482931) (lf 9371729701549977747484) (lf 1482931) (lf 1482931)) (node (lf 1513271052884099144) (lf 7674485120582419595272) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980598971))) (node (node (node (lf 13355786375) (lf 3195163) (lf 13355786375) (lf 13355786375)) (node (lf 6644080675) (lf 1080971125033140276) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977645) (lf 864786792409727022) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441811996) (lf 114358605185036) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 88520417992841) (lf 3227975) (lf 88520417992841) (lf 88520417992841)) (node (lf 10920724719606218145800) (lf 837755302262030364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11806208975238779568176) (lf 12013633548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131956832239784) (lf 8781641055673546145818) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2214797321) (lf 3424633) (lf 2214797321) (lf 2214797321)) (node (lf 16040452263) (lf 711652308840333336) (lf 16040452263) (lf 16040452263)) (node (lf 1477224663142154248) (lf 936856486645727300) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853224602) (lf 107212853280796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1098979476296319140) (lf 8855301932278463594524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134419) (lf 8117360100739585015816) (lf 14430134419) (lf 14430134419)) (lf 16980549853)))) (node (node (node (node (lf 286739) (lf 17114734785) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 1135014319085289502) (lf 10805829783) (lf 10805829783)) (node (lf 1368215) (lf 756691603649003550) (lf 1368215) (lf 1368215)) (node (lf 12618104419007622332438) (lf 7231763265011608305676) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 92919001325701) (lf 3375401) (lf 92919001325701) (lf 92919001325701)) (node (lf 88255274378863047984037892) (lf 1080971125838446656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 1026926274868215872) (lf 139100906021021) (lf 139100906021021)) (node (lf 193520556703776) (lf 7305703364793423233038) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 7674638256168252850312) (lf 3424597) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 15772115117) (lf 810742500590780460) (lf 15772115117) (lf 15772115117)) (node (lf 12953460897) (lf 1112503467505221658) (lf 12953460897) (lf 12953460897)) (node (lf 69826438291503) (lf 8117504229121800667168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 107214463729675) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11216124835161333678124) (lf 9371657643955939688476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432077) (lf 13959299123) (lf 14027432077) (lf 14027432077)) (lf 112434676557187076642734132))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749209) (lf 878304193461829676) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416622761) (lf 1080950779504295966) (lf 12416622761) (lf 12416622761)) (node (lf 1753240) (lf 7231844329804901122060) (lf 1753240) (lf 1753240))) (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564735) (lf 806229004821676040) (lf 1564735) (lf 1564735)) (node (lf 1603345245797105700) (lf 8781641049076476379150) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 5704491033) (lf 3514795) (lf 5704491033) (lf 5704491033)) (node (lf 12684992677) (lf 1135006071808557108) (lf 12684992677) (lf 12684992677)) (node (lf 125908377247941) (lf 10738393120) (lf 125908377247941) (lf 125908377247941)) (node (lf 9372026984762365821102) (lf 8117504231320823922724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946378253) (lf 13087408224) (lf 1946378253) (lf 1946378253)) (node (lf 132503030800529) (lf 8412490002516081475612) (lf 132503030800529) (lf 132503030800529)) (node (lf 1695943) (lf 16577839214) (lf 1695943) (lf 1695943)) (lf 1693419988264583224))) (node (node (node (lf 1006706695) (lf 3326223) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910161) (lf 954870335063883822) (lf 106113677910161) (lf 106113677910161)) (node (lf 9224227824150620029082) (lf 92365419773992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846119067) (lf 7305757406889440149516) (lf 16846119067) (lf 16846119067))) (node (node (lf 96217938927759) (lf 3408193) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503515783) (lf 126456924405862) (lf 15503515783) (lf 15503515783)) (node (lf 12819325087) (lf 16577003528) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 7305793443383040573466) (lf 15504007367) (lf 15504007367))) (node (node (lf 10268893319) (lf 3441009) (lf 10268893319) (lf 10268893319)) (node (lf 11142328850567662002214) (lf 126453501706336) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 98531217821735768159698950) (lf 16577331248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974449) (lf 8781641067768174051376) (lf 1974449) (lf 1974449))) (node (node (lf 88521223397517) (lf 107212585041944) (lf 88521223397517) (lf 88521223397517)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 131955422773452) (lf 84671522357256) (lf 131955422773452) (lf 131955422773452)) (lf 16846119099))) (node (node (node (lf 13355901063) (lf 3359007) (lf 13355901063) (lf 13355901063)) (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311901) (lf 95665565466670) (lf 68723839311901) (lf 68723839311901)) (node (lf 995415378645057692) (lf 6493947546356924235790) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 114909770817679) (lf 3457353) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318121824393) (lf 85771571429404) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208974138999439392) (lf 1112477078420455438) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1925227) (lf 7231916398394055458848) (lf 1925227) (lf 1925227))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131403384938639) (lf 9297870665461944008728) (lf 131403384938639) (lf 131403384938639)) (node (lf 647179) (lf 13153894451) (lf 647179) (lf 647179)) (node (lf 2056403) (lf 120959433146436) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 466967) (lf 954848890963263516) (lf 466967) (lf 466967)) (node (lf 5704933445) (lf 7305757404690416893960) (lf 5704933445) (lf 5704933445)) (lf 1139548161054572732)))) (node (node (node (node (lf 1335429) (lf 17047716032) (lf 1335429) (lf 1335429)) (node (lf 87421577519247) (lf 878300894658461736) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 8781289767206029213708) (lf 14430134423) (lf 14430134423))) (node (node (lf 756683911430455428) (lf 3522857) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 99517413499043) (lf 116561319460936) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557073053) (lf 1135012667535720512) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778806307) (lf 8117414147233648443406) (lf 6778806307) (lf 6778806307))) (node (node (lf 221203) (lf 3473751) (lf 221203) (lf 221203)) (node (lf 128654538801314) (lf 94567664451628) (lf 128654538801314) (lf 128654538801314)) (node (lf 581699) (lf 16577151002) (lf 581699) (lf 581699)) (node (lf 110621361578709332567638062) (lf 130852622024736) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008776339) (lf 107212585435160) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318524526737) (lf 7822176177757792567324) (lf 97318524526737) (lf 97318524526737)) (node (lf 990906280989720716) (lf 1071971072536854608) (lf 990906280989720716) (lf 990906280989720716)) (lf 16443547861))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 963877534184423468) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416524441) (lf 86869472444446) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 87970325725196) (lf 8255152219) (lf 8255152219))) (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6912548903) (lf 1135024766928781398) (lf 6912548903) (lf 6912548903)) (node (lf 8523358271) (lf 1112479277041090568) (lf 8523358271) (lf 8523358271)) (node (lf 125909316706469) (lf 8117288053041151606810) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981046451145162756) (lf 3424613) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 97318390243469) (lf 1135009370343440442) (lf 97318390243469) (lf 97318390243469)) (node (lf 954875284410613892) (lf 1112519960582537248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856716849) (lf 8781641061171104284708) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129237069837) (lf 13087408248) (lf 51129237069837) (lf 51129237069837)) (node (lf 8855234388183685070992) (lf 6862972507520915324956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1695887) (lf 7305541231908302716936) (lf 1695887) (lf 1695887)) (lf 8389615723))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1543626759) (lf 1543626759)) (node (lf 106113677861009) (lf 1135014320159031342) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222026781) (lf 7084333445201925619756) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 7674728317161321299980) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 927828394321764486) (lf 3547567) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 22542605918217) (lf 138551552344184) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 882803942651101196) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 7674737332057157451802) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 11879702671) (lf 138548129792120) (lf 11879702671) (lf 11879702671)) (node (lf 1035945575395639430) (lf 990895284127760444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007699) (lf 107764756545596) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230797) (lf 1135014318682636312) (lf 121506572230797) (lf 121506572230797)) (node (lf 7852171301) (lf 8855274910680699322396) (lf 7852171301) (lf 7852171301)) (node (lf 131955422773392) (lf 7231844327605877866504) (lf 131955422773392) (lf 131955422773392)) (lf 1711436586065756252))) (node (node (node (lf 22541666164743) (lf 3178785) (lf 22541666164743) (lf 22541666164743)) (node (lf 24741763391523) (lf 107214866743354) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570745373) (lf 7896071253637961613364) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616360984732) (lf 8781343811501069385742) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 114908697043081) (lf 3195211) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318121808009) (lf 1134992877669023772) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691323553) (lf 936847138313863182) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943843) (lf 7305757417884556427296) (lf 16040943843) (lf 16040943843))) (node (node (lf 101715631349897) (lf 3391869) (lf 101715631349897) (lf 101715631349897)) (node (lf 26941189365801) (lf 783709902878392344) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679555) (lf 1071964475467087940) (lf 1679555) (lf 1679555)) (node (lf 1728691) (lf 114362497499206) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 1135014318951071772) (lf 34636831121423) (lf 34636831121423)) (node (lf 93696104730989123072213014) (lf 1080949679992864796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7852433477) (lf 107761266884616) (lf 7852433477) (lf 7852433477)) (lf 1720444884832141374)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 12819095707) (lf 954870334661230632) (lf 12819095707) (lf 12819095707)) (node (lf 8120639541) (lf 810734800788160542) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 7231817308207136849932) (lf 14430134471) (lf 14430134471))) (node (node (lf 106507) (lf 3244337) (lf 106507) (lf 106507)) (node (lf 125906229469349) (lf 131954482479176) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 1144019866925072448) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 107761669537806) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 864786795630952494) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 1112485875721568288) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 8117360116132747804708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983952629915) (lf 107213927612460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751783057) (lf 9371702679952213475356) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465167) (lf 14765416540) (lf 5436465167) (lf 5436465167)) (lf 991351))) (node (node (node (lf 9463472261) (lf 3260685) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 1080971124496269356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94905178124558541550665754) (lf 774711499716657192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810651) (lf 7674584201973245181964) (lf 1810651) (lf 1810651))) (node (node (lf 25840603750407) (lf 3506491) (lf 25840603750407) (lf 25840603750407)) (node (lf 6912532487) (lf 13087211616) (lf 6912532487) (lf 6912532487)) (node (lf 4228243487) (lf 1112497968739041288) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 90170288537626) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 125353990062152) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 990890335318802468) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 8117450194722365145136) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6241394717) (lf 878288798956634136) (lf 6241394717) (lf 6241394717)) (node (lf 434227) (lf 8412499009715336232988) (lf 434227) (lf 434227)) (node (lf 62128917192783) (lf 5682236760618164142088) (lf 62128917192783) (lf 62128917192783)) (lf 8255266875))) (node (node (node (lf 4765048839) (lf 3424537) (lf 4765048839) (lf 4765048839)) (node (lf 864779649745617040) (lf 954870335466537012) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 68723570860085) (lf 1080958476085690412) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 7674737324360576057356) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 79724190736521) (lf 3260741) (lf 79724190736521) (lf 79724190736521)) (node (lf 31338833158153) (lf 711654512695427100) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356162593) (lf 1112503466565697548) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128745) (lf 8117504225823265783834) (lf 16175128745) (lf 16175128745))) (node (node (lf 1253401) (lf 3228021) (lf 1253401) (lf 1253401)) (node (lf 105015240155279) (lf 8855139800492854706200) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453641) (lf 16577429564) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 120958896275516) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 878297595318222876) (lf 121508719763613) (lf 121508719763613)) (node (lf 134702859460773) (lf 864776895194464284) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (lf 1711436585662906428))) (node (node (node (lf 9740205152082650513412) (lf 3326241) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 55528357404707) (lf 107214866939962) (lf 55528357404707) (lf 55528357404707)) (node (lf 95509714830349899516968988) (lf 864793387868880954) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 119861130412190) (lf 7305631307199385174030) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 97317584773257) (lf 3342667) (lf 97317584773257) (lf 97317584773257)) (node (lf 11342749833) (lf 864777999537930270) (lf 11342749833) (lf 11342749833)) (node (lf 106115557171361) (lf 16577052686) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056427) (lf 7674728328156437577760) (lf 2056427) (lf 2056427))) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62125695688745) (lf 864774699392434200) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794255) (lf 1112510067527876678) (lf 1794255) (lf 1794255)) (node (lf 8121131109) (lf 130855172161606) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551816850933027127318) (lf 878307491057238046) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1515671) (lf 1026906485001322524) (lf 1515671) (lf 1515671)) (node (lf 121510330785989) (lf 8117504215927661133832) (lf 121510330785989) (lf 121510330785989)) (lf 2089199))))) (node (node (node (node (node (lf 286725) (lf 17114718399) (lf 286725) (lf 286725)) (node (lf 105014166282395) (lf 1035935127282958366) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564839) (lf 1134992876326813724) (lf 1564839) (lf 1564839)) (node (lf 1098999269653364932) (lf 130851011411976) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 92918464454791) (lf 3227941) (lf 92918464454791) (lf 92918464454791)) (node (lf 55528894341157) (lf 107215269396544) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 102262635233338) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 8117306060842591354894) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7674566190327676371080) (lf 3293521) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 6789194545579406164104) (lf 92368640999464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 891811142845382682) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897071) (lf 8117459193125526880288) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85231410240267290920763402) (lf 3506559) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62126769446953) (lf 7084261378811794538524) (lf 62126769446953) (lf 62126769446953)) (node (lf 1053962173398220994) (lf 1071965570952183878) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389566517))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 18144022470681) (lf 1135014319756378152) (lf 18144022470681) (lf 18144022470681)) (node (lf 8120639529) (lf 864777996316704798) (lf 8120639529) (lf 8120639529)) (node (lf 14363033752) (lf 6051252709085342334988) (lf 14363033752) (lf 14363033752))) (node (node (lf 1206988890263601156) (lf 3473717) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8412490009117514285188) (lf 1026937276360065108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 126451891093600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 55531981545509) (lf 114358739402766) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5704458259) (lf 3375457) (lf 5704458259) (lf 5704458259)) (node (lf 11879686309) (lf 1035926880006225972) (lf 11879686309) (lf 11879686309)) (node (lf 11953940559313576148996) (lf 1112510064977739808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773452463) (lf 107763145932836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 13087408200) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751766673) (lf 774704902646890524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712335) (lf 15972810803) (lf 1712335) (lf 1712335)) (lf 2023655))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 106113677910173) (lf 878304193596047406) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325083) (lf 7822257249148155150376) (lf 12819325083) (lf 12819325083)) (node (lf 2056411) (lf 8117360102938608271372) (lf 2056411) (lf 2056411))) (node (node (lf 9961593105864873598986) (lf 3309885) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15503515811) (lf 125357412778084) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 9127223304) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 8781442897289941483546) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5838725143) (lf 3539307) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060943) (lf 1135023663994601556) (lf 61026184060943) (lf 61026184060943)) (node (lf 98530627489893313900199942) (lf 1112496871911751728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194289) (lf 8117504237917893689392) (lf 16175194289) (lf 16175194289))) (node (node (lf 6241361933) (lf 878307490654584856) (lf 6241361933) (lf 6241361933)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 1513271053890756686) (lf 8117206978352254140424) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114816747))) (node (node (node (lf 10134610055) (lf 3244315) (lf 10134610055) (lf 10134610055)) (node (lf 10699552943005363372067) (lf 107214464286772) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738221977629) (lf 864786794020339758) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 120955675049996) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 97316511015049) (lf 3342663) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318121824421) (lf 864776900026302492) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779568160) (lf 9396215820) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15436906664) (lf 130852219371546) (lf 15436906664) (lf 15436906664))) (node (node (lf 3825475609) (lf 3449251) (lf 3825475609) (lf 3825475609)) (node (lf 12819226767) (lf 711652310450946072) (lf 12819226767) (lf 12819226767)) (node (lf 1477224663142137864) (lf 1112503470323793988) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023651) (lf 8781541999571487998020) (lf 2023651) (lf 2023651))) (node (node (lf 8117414157133615939724) (lf 954870333855924252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1098981675319574692) (lf 1080949679992668188) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8043744303020015894674) (lf 96766150443016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980517057) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 1144021518340046878) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023591) (lf 7822176178857304195102) (lf 2023591) (lf 2023591)) (node (lf 1540295949585793046) (lf 7305550241306580729868) (lf 1540295949585793046) (lf 1540295949585793046))) (node (node (lf 92919001391241) (lf 3408169) (lf 92919001391241) (lf 92919001391241)) (node (lf 88255274414894044026257412) (lf 107215269593152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 1035933474257174592) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401323032608) (lf 8117360104038119899150) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550791331) (lf 837764098355052588) (lf 12550791331) (lf 12550791331)) (node (lf 7121298999747529801888) (lf 990890334647713818) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808201775) (lf 114359947362336) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 102815008792731) (lf 107214866432011) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124835161333678120) (lf 6346436651858344083484) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832738501) (lf 13960110160) (lf 14832738501) (lf 14832738501)) (lf 16980549861))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793625) (lf 878307491996762156) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416622745) (lf 86869472247838) (lf 12416622745) (lf 12416622745)) (node (lf 1736856) (lf 7305631306099873546252) (lf 1736856) (lf 1736856))) (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 806232303356608520) (lf 4362592315) (lf 4362592315)) (node (lf 1603345245796859940) (lf 130851414065166) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 5704687641) (lf 3539297) (lf 5704687641) (lf 5704687641)) (node (lf 11611185293) (lf 954865385248292922) (lf 11611185293) (lf 11611185293)) (node (lf 117111747289221) (lf 16577200160) (lf 117111747289221) (lf 117111747289221)) (node (lf 9372026984762097385646) (lf 114360215797796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4093878299) (lf 125357412974692) (lf 4093878299) (lf 4093878299)) (node (lf 132504104607889) (lf 774704905868115996) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 5239505895649074839560) (lf 16040714439) (lf 16040714439)) (lf 206716307161144))) (node (node (node (lf 1543577607) (lf 3178773) (lf 1543577607) (lf 1543577607)) (node (lf 88521223381137) (lf 107214061436974) (lf 88521223381137) (lf 88521223381137)) (node (lf 1548349) (lf 1080956277062434856) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8117414146134136815628) (lf 1810525) (lf 1810525))) (node (node (lf 113811198713999) (lf 3440961) (lf 113811198713999) (lf 113811198713999)) (node (lf 8486285992611741450374) (lf 1135033563021803622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 1071955126732570632) (lf 17114325179) (lf 17114325179)) (node (lf 15504007335) (lf 8117450182627737239578) (lf 15504007335) (lf 15504007335))) (node (node (lf 14429659287) (lf 3457393) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567594819598) (lf 131951059927136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1035945575865442498) (lf 1071953475719815216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16174948529) (lf 130853695766576) (lf 16174948529) (lf 16174948529))) (node (node (lf 103914654638235) (lf 1026927927625547800) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538930286629) (lf 7822257242551085383708) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199888) (lf 8781343808202534502408) (lf 114912791199888) (lf 114912791199888)) (lf 9372081034554964132026))) (node (node (node (lf 13356032135) (lf 3440927) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 107214866546746) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 837768493180338228) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135028616763703452) (lf 7305604285601620901902) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 114910844559503) (lf 3490121) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653543) (lf 1026906486611935260) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421873) (lf 882803942785318926) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960547) (lf 7305703374689027883040) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520954929289) (lf 3187075) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458745999) (lf 756688306724732952) (lf 131404458745999) (lf 131404458745999)) (node (lf 876635) (lf 13154803780) (lf 876635) (lf 876635)) (node (lf 2056371) (lf 8781641078763290329156) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454295) (lf 1035935127148740636) (lf 18144022454295) (lf 18144022454295)) (node (lf 516135) (lf 9298113862040845713436) (lf 516135) (lf 516135)) (node (lf 64327672045637) (lf 103363220307976) (lf 64327672045637) (lf 64327672045637)) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 17047617728) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 878304193193394216) (lf 10671579287) (lf 10671579287)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 1761479) (lf 5903651734897633214476) (lf 1761479) (lf 1761479))) (node (node (lf 756688309476966532) (lf 3440943) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 13087014984) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 105561170116672) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 103363622961166) (lf 7181492323) (lf 7181492323))) (node (node (lf 679955) (lf 3490135) (lf 679955) (lf 679955)) (node (lf 128655344124076) (lf 1080958478233501740) (lf 128655344124076) (lf 128655344124076)) (node (lf 1614019) (lf 1071955127940530202) (lf 1614019) (lf 1614019)) (node (lf 110621361578709332299202606) (lf 7231916400593078714404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 107212853870620) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751783081) (lf 756690505747988508) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 1071971068510322768) (lf 1695823) (lf 1695823)) (lf 16443547829))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 53330676293661) (lf 107213927219244) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845361676440) (lf 1026907584512950302) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241869851) (lf 8781370831999322030092) (lf 6241869851) (lf 6241869851))) (node (node (lf 918828892453732493) (lf 3359035) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154436131) (lf 125357412614240) (lf 3154436131) (lf 3154436131)) (node (lf 4228341807) (lf 846775145363636232) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 87971265249306) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182981059645553180690) (lf 3457381) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 103915728511117) (lf 105562780532800) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026932878448541828) (lf 882803944261713956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723713616) (lf 130852890460196) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 51131384569883) (lf 138551552508028) (lf 51131384569883) (lf 51131384569883)) (node (lf 8855301943827497320592) (lf 7084333436405832597532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714383) (lf 7674476113383164837896) (lf 16040714383) (lf 16040714383)) (lf 8389615707))) (node (node (node (lf 2617368583) (lf 3293461) (lf 2617368583) (lf 2617368583)) (node (lf 725166411895472272) (lf 878304193998700596) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723839311931) (lf 783720897994670124) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 927837190414786694) (lf 3178821) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26940786663433) (lf 139651063988344) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588751483038) (lf 1112496869495832588) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 8117459189826991996954) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3391859) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 5829873772398985314328) (lf 16040468655) (lf 16040468655)) (node (lf 8486466157489704943750) (lf 12616958003) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 8117459208518689669180) (lf 811091) (lf 811091))) (node (node (lf 121508719730843) (lf 1144021517937393688) (lf 121508719730843) (lf 121508719730843)) (node (lf 93091568025198314593337380) (lf 837755300651417628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422757008) (lf 7305631303900850290696) (lf 131955422757008) (lf 131955422757008)) (lf 1711436586065756220))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 29139809902627) (lf 1026927929907249210) (lf 29139809902627) (lf 29139809902627)) (node (lf 95507501207548606221221916) (lf 8412580087702768582708) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17114554583) (lf 6493974567954688507918) (lf 17114554583) (lf 17114554583))) (node (node (lf 97317584773261) (lf 3244363) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879653541) (lf 1144000076923781148) (lf 11879653541) (lf 11879653541)) (node (lf 12953575601) (lf 990890333842407438) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 8117414157129253093408) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780617) (lf 3416479) (lf 10805780617) (lf 10805780617)) (node (lf 35737416622125) (lf 8855220865286147522584) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794253) (lf 1112519962998456388) (lf 1794253) (lf 1794253)) (node (lf 9224480056518695862450) (lf 8781587036667273412678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044242358287) (lf 878296495940796446) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515699) (lf 85769960816668) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879364) (lf 8781532959386884407304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1720444884563640382)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 10671546511) (lf 107213658783784) (lf 10671546511) (lf 10671546511)) (node (lf 4362543145) (lf 810734802398773278) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 7305604284502109274124) (lf 14430134423) (lf 14430134423))) (node (node (lf 122891) (lf 3309873) (lf 122891) (lf 122891)) (node (lf 125906229502117) (lf 13087211592) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 131948912312392) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 8781532962685419290638) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161240211) (lf 3244381) (lf 14161240211) (lf 14161240211)) (node (lf 33538393350181) (lf 837768496401563700) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 1112496870838009888) (lf 1613893) (lf 1613893)) (node (lf 140203907735727) (lf 96768029491236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981886983818403986) (lf 107214061830190) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030849681) (lf 6420241642551826022428) (lf 132503030849681) (lf 132503030849681)) (node (lf 7449731143) (lf 14764925020) (lf 7449731143) (lf 7449731143)) (lf 1040503))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 10625756967207516225564) (lf 107213927415852) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11585104751532957909018) (lf 783718698971414568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853203) (lf 90169349013516) (lf 14832853203) (lf 14832853203))) (node (node (lf 43433863667727) (lf 3522875) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745435815) (lf 138551552344160) (lf 11745435815) (lf 11745435815)) (node (lf 8523341871) (lf 936847137911209992) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 7231916395095520575514) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 26941189316623) (lf 126453501706312) (lf 26941189316623) (lf 26941189316623)) (node (lf 56630151028807) (lf 1112510065246175268) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974511) (lf 107763951239216) (lf 1974511) (lf 1974511))) (node (node (lf 33537319477261) (lf 878296495538143256) (lf 33537319477261) (lf 33537319477261)) (node (lf 483379) (lf 8855220867485170778140) (lf 483379) (lf 483379)) (node (lf 62128917192777) (lf 5903597689503081414664) (lf 62128917192777) (lf 62128917192777)) (lf 17114833147))) (node (node (node (lf 9597689991) (lf 3490073) (lf 9597689991) (lf 9597689991)) (node (lf 864779649611399312) (lf 107214464090164) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 33539064438813) (lf 94566053838892) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 8117459182130410602508) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 88520417992845) (lf 3342661) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339370061833) (lf 756690508969213980) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738222010417) (lf 990890333708189708) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175112361) (lf 114359544709146) (lf 16175112361) (lf 16175112361))) (node (node (lf 2214797335) (lf 3252619) (lf 2214797335) (lf 2214797335)) (node (lf 131404458762415) (lf 6198817661073102192664) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120437257) (lf 891820490371940420) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 130854501072956) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730829) (lf 878300893853155356) (lf 121508719730829) (lf 121508719730829)) (node (lf 846777897163571364) (lf 7822284264148849655836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698586323) (lf 8781388844198808289288) (lf 14698586323) (lf 14698586323)) (lf 16980599005))) (node (node (node (lf 79791760605869319544422404) (lf 3359011) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528894275619) (lf 1135014320964337722) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187765) (lf 864793389479493690) (lf 106115557187765) (lf 106115557187765)) (node (lf 139652608213150) (lf 7674566188674247294990) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 114909770817673) (lf 3178833) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716705222793) (lf 86871083253790) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559225) (lf 1071955127135223822) (lf 12953559225) (lf 12953559225)) (node (lf 1957999) (lf 8117450185926272122912) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 62126769446959) (lf 83569326751768) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925327) (lf 13288128563) (lf 1925327) (lf 1925327)) (node (lf 8121131093) (lf 120960238452816) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551816850933027127310) (lf 107212987498526) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2023609) (lf 9298185919634883772444) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 114358336749576) (lf 14832804037) (lf 14832804037)) (lf 17114718399))))) (node (node (node (node (node (lf 155655) (lf 17114833137) (lf 155655) (lf 155655)) (node (lf 10805829787) (lf 1080971123556745246) (lf 10805829787) (lf 10805829787)) (node (lf 1564823) (lf 1144000075715772444) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 5903597691702104670220) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432581) (lf 3260709) (lf 84122371432581) (lf 84122371432581)) (node (lf 88253503491431971867082756) (lf 1026927930309902400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665309) (lf 954868679756546112) (lf 103916399665309) (lf 103916399665309)) (node (lf 193520556802128) (lf 90169483231246) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7674638247921714299016) (lf 3342673) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12550791341) (lf 92368641196072) (lf 12550791341) (lf 12550791341)) (node (lf 12953526449) (lf 1112497969947000858) (lf 12953526449) (lf 12953526449)) (node (lf 69826572574767) (lf 108862389141536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11215908654132681343016) (lf 711654509474201628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432133) (lf 990906279244038224) (lf 14027432133) (lf 14027432133)) (lf 7852564565))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 35736342749213) (lf 1144021519011135528) (lf 35736342749213) (lf 35736342749213)) (node (lf 8120639513) (lf 864777997927317534) (lf 8120639513) (lf 8120639513)) (node (lf 14363033752) (lf 6493974566855176880140) (lf 14363033752) (lf 14363033752))) (node (node (lf 1206988891270258698) (lf 3522869) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412526037914533249156) (lf 1080980471888609364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 131949449314400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 8781587005880947834894) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5704491027) (lf 3440993) (lf 5704491027) (lf 5704491027)) (node (lf 12685025453) (lf 1080962876280012852) (lf 12685025453) (lf 12685025453)) (node (lf 97926681115941660810297348) (lf 10737836064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9372026984762366017742) (lf 7674737337554715590692) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537319477275) (lf 116561319952468) (lf 33537319477275) (lf 33537319477275)) (node (lf 132503030833297) (lf 7822194192156302082076) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730831) (lf 15973376110) (lf 16040730831) (lf 16040730831)) (lf 2023639))) (node (node (node (lf 882795696314450053) (lf 3260687) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 88521357598865) (lf 878307492130979886) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845889723) (lf 864783492264230952) (lf 16845889723) (lf 16845889723)) (node (lf 1794203) (lf 96766418878476) (lf 1794203) (lf 1794203))) (node (node (lf 81605370723245044522893318) (lf 3350935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419399) (lf 1135032463510175844) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 12013600776) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 8117414153830718210074) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10268893331) (lf 3285391) (lf 10268893331) (lf 10268893331)) (node (lf 61026049777679) (lf 117657408634966) (lf 61026049777679) (lf 61026049777679)) (node (lf 98531217785703672605851654) (lf 1112503468981616688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507191877809) (lf 114361021104176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241624093) (lf 107212584845336) (lf 6241624093) (lf 6241624093)) (node (lf 1466531) (lf 810733699665920028) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756680) (lf 78074452492296) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114816731))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (node (lf 11208532131) (lf 1135014320561684532) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 1080959575597318190) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 8781641047976964751372) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 114908697059465) (lf 3375433) (lf 114908697059465) (lf 114908697059465)) (node (lf 92919941079177) (lf 85771571232796) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779502624) (lf 16577036300) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16108011688) (lf 7231862355198526914592) (lf 16108011688) (lf 16108011688))) (node (node (lf 3825410057) (lf 3473785) (lf 3825410057) (lf 3825410057)) (node (lf 16040583343) (lf 8412426949922274918424) (lf 16040583343) (lf 16040583343)) (node (lf 647235) (lf 990899682174271556) (lf 647235) (lf 647235)) (node (lf 2023635) (lf 114362363281476) (lf 2023635) (lf 2023635))) (node (node (lf 990895282651873420) (lf 963877533110681628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516153) (lf 954848889352650780) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (lf 16980353213)))) (node (node (node (node (lf 1106053) (lf 17047716080) (lf 1106053) (lf 1106053)) (node (lf 10805829775) (lf 878296496611885096) (lf 10805829775) (lf 10805829775)) (node (lf 2023575) (lf 756691605259616286) (lf 2023575) (lf 2023575)) (node (lf 1761491) (lf 8117206980551277395980) (lf 1761491) (lf 1761491))) (node (node (lf 6198790635083801870468) (lf 3424553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88255274414894044227608580) (lf 1135014321366990912) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 1080969471201968192) (lf 106115557138589) (lf 106115557138589)) (node (lf 1859683) (lf 96766553096206) (lf 1859683) (lf 1859683))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 15772115119) (lf 864785696119324716) (lf 15772115119) (lf 15772115119)) (node (lf 1597507) (lf 1112510064575086618) (lf 1597507) (lf 1597507)) (node (lf 110621361578709332567834702) (lf 120957017227296) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 102814874558611) (lf 107215269134347) (lf 102814874558611) (lf 102814874558611)) (node (lf 11216124835161333661736) (lf 7084306414808068325404) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13758931085) (lf 13959618640) (lf 13758931085) (lf 13758931085)) (lf 16980549845))) (node (node (node (lf 106501) (lf 3260681) (lf 106501) (lf 106501)) (node (lf 53330676293663) (lf 107213927022636) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526441) (lf 954849990474891294) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 7674566187574735667212) (lf 1794139) (lf 1794139))) (node (node (lf 774704907479523460) (lf 3473719) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2751782947) (lf 117660831187030) (lf 2751782947) (lf 2751782947)) (node (lf 4362592303) (lf 1112477078017802248) (lf 4362592303) (lf 4362592303)) (node (lf 15369789637) (lf 6936696432321592819738) (lf 15369789637) (lf 15369789637))) (node (node (lf 5704687645) (lf 3375461) (lf 5704687645) (lf 5704687645)) (node (lf 12684992653) (lf 102264245846074) (lf 12684992653) (lf 12684992653)) (node (lf 125908377182341) (lf 1071944679626792992) (lf 125908377182341) (lf 125908377182341)) (node (lf 9372022478413690945710) (lf 8781587017975575740452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241361947) (lf 126456924602470) (lf 6241361947) (lf 6241361947)) (node (lf 7084346957107568115856) (lf 9297933718055750565916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13893165199) (lf 5903588682303826657288) (lf 13893165199) (lf 13893165199)) (lf 2056315))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 106113677893785) (lf 1026927929101942830) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 1134999473396187176) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 103363488743436) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 96217938911367) (lf 3506497) (lf 96217938911367) (lf 96217938911367)) (node (lf 1384489) (lf 131954482544752) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 806222408020246540) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 107762474844186) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 138548129792096) (lf 11879702695) (lf 11879702695)) (node (lf 963883583311200390) (lf 1112519961656279088) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1007733) (lf 7305793462074738245692) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682651) (lf 1080971123154092056) (lf 121506840682651) (lf 121506840682651)) (node (lf 7852204085) (lf 837755299040804892) (lf 7852204085) (lf 7852204085)) (node (lf 1080978823360118928) (lf 6493974564656153624584) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1859747) (lf 954870335869190202) (lf 1859747) (lf 1859747)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616763637916) (lf 8117261024846317568014) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 88520417976457) (lf 3539273) (lf 88520417976457) (lf 88520417976457)) (node (lf 11342766217) (lf 1080949682140479516) (lf 11342766217) (lf 11342766217)) (node (lf 106115691421857) (lf 891811142040076302) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255299691) (lf 8117360113933724549152) (lf 8255299691) (lf 8255299691))) (node (node (lf 10805780631) (lf 3219847) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715618958) (lf 774702705234247704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12175328519692063621130) (lf 13154312260) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1859795) (lf 130855037943876) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 1080971123422527516) (lf 18144022454287) (lf 18144022454287)) (node (lf 516119) (lf 9371900838335818137628) (lf 516119) (lf 516119)) (node (lf 6241820741) (lf 7674728314962298044424) (lf 6241820741) (lf 6241820741)) (lf 1720444884832141422)))) (node (node (node (node (lf 1204359) (lf 16913400000) (lf 1204359) (lf 1204359)) (node (lf 105014032031887) (lf 878307491728326696) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825639465) (lf 774706003769131038) (lf 3825639465) (lf 3825639465)) (node (lf 1761431) (lf 6493947545257412608012) (lf 1761431) (lf 1761431))) (node (node (lf 756688309946753158) (lf 3178801) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 99517413531813) (lf 125357412614216) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 1144019866924875840) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913024035) (lf 7305793436785970806798) (lf 6913024035) (lf 6913024035))) (node (node (lf 1812127763) (lf 3539287) (lf 1812127763) (lf 1812127763)) (node (lf 128655344107682) (lf 1135001673762045996) (lf 128655344107682) (lf 128655344107682)) (node (lf 1630403) (lf 1112519960179884058) (lf 1630403) (lf 1630403)) (node (lf 110621361574202983892762670) (lf 7305703376888051138596) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 837756402579759250) (lf 107212988088350) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 97318524493969) (lf 8855193845887406506012) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465223) (lf 1112519963803762768) (lf 5436465223) (lf 5436465223)) (lf 16443416757))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 53330676293657) (lf 1026927928967725100) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 1134993975838441502) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 7231862344203410636812) (lf 6107586587) (lf 6107586587))) (node (node (lf 918828892453707908) (lf 3391803) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6912532515) (lf 126456924258400) (lf 6912532515) (lf 6912532515)) (node (lf 4228341791) (lf 882803942382665736) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 8781370839695903424538) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981059645553131524) (lf 3359079) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 103915460010125) (lf 1026926277821235264) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026937276495052932) (lf 936847139790258212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 202317723713584) (lf 103365904662576) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214830093) (lf 139651064135806) (lf 2214830093) (lf 2214830093)) (node (lf 8855301943827497287824) (lf 783712101901647900) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1712209) (lf 8117197971152999383048) (lf 1712209) (lf 1712209)) (lf 8389615675))) (node (node (node (lf 4764852231) (lf 3326229) (lf 4764852231) (lf 4764852231)) (node (lf 864779649745649816) (lf 878307492533633076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 33539064504365) (lf 810742495758942252) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 107761535320076) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 927837191354318991) (lf 3195205) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339370061861) (lf 702645114417414168) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 891811141905858572) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 108861986488346) (lf 16175128805) (lf 16175128805))) (node (node (lf 14429642887) (lf 3473779) (lf 14429642887) (lf 14429642887)) (node (lf 97318524477583) (lf 7084252369413516525592) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120453701) (lf 12617932860) (lf 44535120453701) (lf 44535120453701)) (node (lf 111830139851395718072385586) (lf 108864268189756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638221) (lf 878294296783290396) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916265447589) (lf 9297996768450533867548) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 87970057289736) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675216444))) (node (node (node (lf 9740061028098481635332) (lf 3244321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 55528088969251) (lf 1035935129162006586) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714830349899919687708) (lf 1080962874132201524) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 17114521759) (lf 6936696425724523053070) (lf 17114521759) (lf 17114521759))) (node (node (lf 114909770817677) (lf 3260747) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716168319113) (lf 756691608480841758) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575585) (lf 1112510063769780238) (lf 12953575585) (lf 12953575585)) (node (lf 1958123) (lf 103364830920736) (lf 1958123) (lf 1958123))) (node (node (lf 12416458905) (lf 3441021) (lf 12416458905) (lf 12416458905)) (node (lf 62125695688749) (lf 864774696171208728) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925325) (lf 936857586157355078) (lf 1925325) (lf 1925325)) (node (lf 2007157) (lf 120959567364166) (lf 2007157) (lf 2007157))) (node (node (lf 86440483642843358226989070) (lf 878297595452440606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564857) (lf 1134992876326617116) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 108860778528776) (lf 14832804051) (lf 14832804051)) (lf 17114816751)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 12819095695) (lf 1026927928699289640) (lf 12819095695) (lf 12819095695)) (node (lf 4362543129) (lf 837756398552432670) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 7674539165976971395084) (lf 14430036119) (lf 14430036119))) (node (node (lf 221195) (lf 3375413) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 138551552344136) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 8053850184) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 108861181181966) (lf 15504007331) (lf 15504007331))) (node (node (lf 945853788618670227) (lf 3277149) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 26941055082509) (lf 864790094165835828) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042054213) (lf 1112497970349654048) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773485287) (lf 7231970443788607258660) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981886983952621714) (lf 107214464483380) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106114751766697) (lf 6641602571436743295004) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302181903) (lf 16577691740) (lf 5302181903) (lf 5302181903)) (lf 974951))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 10625756967207516209176) (lf 1135014320024813612) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819341499) (lf 7084360464600666636328) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 7231916387398939181068) (lf 16846135515) (lf 16846135515))) (node (node (lf 9961448981879698046982) (lf 3178813) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11342766215) (lf 139651063988320) (lf 11342766215) (lf 11342766215)) (node (lf 8523341855) (lf 1112503466297262088) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 7305703371390492999706) (lf 1892455) (lf 1892455))) (node (node (lf 5838675991) (lf 3506535) (lf 5838675991) (lf 5838675991)) (node (lf 61026184060967) (lf 131951059927112) (lf 61026184060967) (lf 61026184060967)) (node (lf 56630687899719) (lf 12013830180) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194321) (lf 7674737344151785357360) (lf 16175194321) (lf 16175194321))) (node (node (lf 51129505521677) (lf 878297595049787416) (lf 51129505521677) (lf 51129505521677)) (node (lf 417827) (lf 783712105122873372) (lf 417827) (lf 417827)) (node (lf 12396716473473078771784) (lf 6051171642093026263048) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599019))) (node (node (node (lf 10134560903) (lf 3522841) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 1026927929504596020) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 810743595270570030) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861148) (lf 108861046964236) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 97316511015053) (lf 3162439) (lf 97316511015053) (lf 97316511015053)) (node (lf 10920724719606218145828) (lf 774704907478728732) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738221944865) (lf 1112510063635562508) (lf 35738221944865) (lf 35738221944865)) (node (lf 16108011748) (lf 8781587012478017601562) (lf 16108011748) (lf 16108011748))) (node (node (lf 1677910025) (lf 3375481) (lf 1677910025) (lf 1677910025)) (node (lf 131403519221903) (lf 6641539518842936737816) (lf 131403519221903) (lf 131403519221903)) (node (lf 1477224663142154308) (lf 891820486345408580) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007251) (lf 7674737355146901635140) (lf 2007251) (lf 2007251))) (node (node (lf 846764701413228684) (lf 878304192388087836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9002857885867424759972) (lf 864776896805077020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 7305703361494888349704) (lf 14295916691) (lf 14295916691)) (lf 16980598973))) (node (node (node (lf 9740205152083657170950) (lf 3457315) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 29140078370853) (lf 1144021520219095098) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 864793391090106426) (lf 106115557187757) (lf 106115557187757)) (node (lf 139652608147614) (lf 8117288046444081840142) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 114910844559497) (lf 3211601) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416589993) (lf 810740301567524904) (lf 12416589993) (lf 12416589993)) (node (lf 106115557105825) (lf 1112519959374577678) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929895) (lf 107762877497376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 17044376608787) (lf 3408255) (lf 17044376608787) (lf 17044376608787)) (node (lf 35737416605737) (lf 1080947480969412632) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794243) (lf 13289021510) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 8781641085360360095824) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551816850933027094542) (lf 954870333990141982) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564851) (lf 9371972895929856196636) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 8781587002582412951560) (lf 16443482325) (lf 16443482325)) (lf 2089151))))))
set_option maxRecDepth 524288 in
private def p46568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc888c31900421612887c5991ef5440e2cd91031d3d443639e8814a21724ec4b28980a20716642ca8f7b0ff6440c33f5109a0660a82883c6f70b09441619682a0a207160c1b4873d0e55440606b90ff81b243f602e810ca1f718ec85a50f98c7619fa87bce9f1eae0c6c18e8f291ef643d61b490f38dee402a878c05d01b6034a877c5150b1e010c877490d828a2432877c6b90a6943b602e80e301a543ae21b90e98dee0c62873ce5f0b2a15ac41b90dd014e01740de80d301c63c1a872c1bd014d438e3238198a1c3164406e90df83b202c286ec8371bee397c86dc027014943663d387a30d05435e2ba857121ab1e9c3d18678a1a715dc1b0826d0625434610f84d101b1433e2b985711ff543361348022a197076c12e50c986be0352863c20f21493b56013807a9ca311040cd4cfd8b2e166c67e8e511d3e16342c785970b3215ac2b485750ae2431c76a8f78a18f165c2cc85750ae21a14783820f0cfe1fec7bd4ed59cba1fec33f81eb041e086478290c51da9394667e85970b32166c2b585690aea15c474b8f650ff619fc0f5820f04323be476586851ec2164472890c5834a425c089905c90cf251c43350c384d20ce21ecc3d9054d43063a2872aa17f09a418c50bd841e42d63fd867e99fb16642cd8cfd216942ee01f8094a1731f7c3f28774a16f018c2a850b58aea15cc2b886150cf21fec85a80691ff542d674e858d1d5533f62cc859b0aea15cc2b886850c2a19e42a6854f0f461fec3ff82cb00d201ac7418cfd082242ce0bb862aa1630cac857c269054942b627b8509082142ae2b990a987920f1c01150a78d9e1542852c36901b1428e40b871d102542861b480d4a13f248c44e509d8406066284dc20f0cf5426648389210b8215a432e50598066416284bc09b005e06dc0515095841208342084f8585663e12849c6850b8d42462c780b6a11f011429b467d8d0215ec33e508d8afa160c33d508b807e14da844c7b10f3a1c1c3f85087878610b41f0508580f2420e420896d105142063a485d0a0ff389c0d98eee91f723ec2b7507d91ae23fa83dc5c120f320fc4638906a0ef029441c807b20eb25744165073885e0252820d04112f541c60df8ec088770ef40c0843aa0df0ef421d506d87f60fdc110506b919241a64be897aa0cf044c0c35065a0aa0292831c84311af25bc46b5061812a041a82fc5fd0a6541760c3905b9f5a20d282cc0a320af148c82ac83f118e2372829c40b04414146471895d1089413e3cf8f8491a3234446989789147259445148b592fa22d21efc78d085e0f0c248829b07bd41360ba8090a097185433d504982ea095a823c5f70ee940be3cd841b205d41162688728921b1e6c3be8f9f0f5641044864fc185be0fcc7e0888a9fef07ec1f98ff710d9229e0e38e20904b2094453490992ea2422758c1af1d61410e1e1849108521e441f0504192fa257a81fc425206f1e6c81b503da06a0b8a448c94f112140ee466896392ca258a81cc82312d10f961e183e4a06f0b8c3d590359122253c4b35033878610a41f05031884a1e6c1dd877f04fe40be3d583d511422582816c4d3044140ae0d78e14a05325bc43a5027904a2342812c49d0cd1407e80f816a90b7259442d4953922624f64a7893c904f209c4a98756a047232c450c975114122a641388a907e54086466888f92ca223a49bc97d126d243e4878f9ea03f216c4b288cc929b253c4a6501d8f2a0f8a80dc175012921762ab8cb89047208c42e5019878a1e8c3e48774a01b1e7c348900ca02f0f0c1ef43e387860f8a80ac7b708730ef421c501385020b7a808c93712fa222a807c97d121936ce6da8db10aae36ca806c53f0d8d402e1348312a013099c1664c4191b6214e4a38852987f19040cc43dd87860f725c7cb8f187e116462050078f1e1faa802c4af09d20fcc7e088c8a0070764800c04301613ffe0208fa89ffb141c27a84109ff718542a748d992ba2362306c7a10c193e5e0218f969ff322547fbc9651159154628b85509feb010c2c780b29fe710bc219825a9fe30ccc0594fef80620c7c0528fed87123fae41b896f11313fa606980d5012602440aa84cf1fcf10cc7ce4fe586aa1ca240fc0a51072207c46c85249fc720ec7f0c947123d3f7e2ee87749113248c4444fdd8c861dd27edc3451f9d3f6632385849f4f00c47d380a49faf169c7eac73f0b9d029604d80a49f9b03e47e64fd380720b642ac8fd180a201ea7e7c09d01853f361948fa89f970d4c06a4fc98032004c7e3c30101253f16304890f8eae243c4ba895491bf25b446f4fc3910625bc4154fc192fa22a27dfc33b0e620eca7dec2f301253eee01080190d9e15427dcc16304753ede02b80c29f6b0bec0494fb38b4e173a7d8c8351f5f25b4420416d82da10427d6c96d10c13eae431896f10853ea62c580b29f4f0a2c442c83912ba22127d2c5a901a917562bb857d0b99174e2e985710ba93e8e1f583ef09c93e8632a87830fad24a649589289f3f175c304472d8b621cb27cec7a5058210427cdc4cd0f92112a7ccc5b501b1199e245866703d13e5e2c785349f2b12c411784e89f271e8c3928f9185921b5263ac41b084231d27c7c6910d553e36055824d03d13e2e1d080ab06713e2620a83bb050a118c1ea42ed85fe0bb42084f87882a113c2714f858d221b123d4c79b0f51) (q (ReplayFast.packedGroup 6 0x167c2ca85671d5a20fe2c480e10b99159e05e859d0b3e3ab42ca863b22fe162405e859d0ad6159c8c58f131cd2381426f8321004e029c41e883f1246231c44e88c511ba0e2c1c7833b059e0b6406c8f35001e006482b87cf08f60f2c15386a30d7247247b750578b3a19a42fe8f6f0ab2415a8e4c5590a49471e37d8774a38b0cb47fa51c38c8e42d28e0c32d237f09a418b493b92ca24ea8dec6f7062946ee0e181c71cc146e626b910d8ff644328dbc10f236b056c09951b38b3a3e028d8c5db0ee946be08791ad82b604c24aac9550ead45fe05e85970b3a3e043fd85970b3e3a942ce917f1f0146ae0ad8238a2df006415250e586d21bdc8b74ff986d244024c2c98510df24ac43744b58ad6029a1a6c1a709be15ac2b4832121ca20f441a8837124625b44b7889d10c221d41c5838f030e062411c82b1096a045c21183f31ff20d328d4d18f0ee9469e1b49112817b02f47ab519f8ff61d0c2ba8577216a38b4393820b059242b28cbc033014a41542b385230caa32728c0c5830e5545068a0872aa26b1f3c8ba40bd817a1f3c8c091351d3e16848cb8f7aa26b460489a919e909f20ac040c96f109d01fe040800100fd467e8c091a71ec646043a49181233e03ac2e9519f817a467c72f8f77039244a42b58033015220f4491889d0f9e3c1c26f838f101e1fec1678d8306e2203c40b86e70dd21ffc286869b07f21b528d3c595234b1d242c385caa347101c286482d905a257444d51a18c0617ec8b85057806615ac2b3866f0cd206842f390570151467e8c085892335467621b8474a33716548c35199907621e411f48e992ca23a28cbc7430ff6203a428c95d10a146564b18926a32721844b688d492232594488516581d645928c8c269054d463e28d86f90b09463637d9188a317017407380d2a3131be43ba51878e92172a8c0d1811ee546160b19067047221844b68872a307017406d80d4a303166c74f85991ef61fec8bfc73d0b2a45f61b49114a2f718ec337517980ba00ec06d8092a2ef1904337487b918e21ea8bac7fb22e71cf440751718dea1bcc3ba516f8632006406c516d886e0c628b5c515007e14d288bc7fb222d45a610c81dea2cf081c87140bd817a3d5a87bc5951de71d0c2e548c1822604c205ed0f7017a3bcc46051658b121732779c31b063a44a47b98f2901ee3ffa460c0bd22ca23042c580f71de63a7c2ca85d10e7e16847bd5165a1ee3dca8b1c437062d4586323819aa2bf09bc18c515d900a19fa8abc03d02e60bdc04c51518eba1da43f548c1a1ee3bcc7b988c11d3e16847bd90dd8e86174a460c0bd21ee3bcc7b980fd1d3e16847bd90dd12de22642ca88c122670e2c19d91118dee38b63a18c998ff61caa460d0f71de63dcc74f85a122a23dea05ec0bd03723c1a420c041223d11e628d877488ef1bdc8ad40bd9c5a3bcc87b85950ad615a405e831b063a3a7c7b98f071e5216842c584df00823ffc1348f7b016e03cc37b8df720160c5c025833b086e11e44b788c1123611dc1e582a1059e0e3444b896d108202fc0f78ed70c8e074c2c28f770a2a19842f78f6288f31bdc805833b1ffe03cc6fb804b04d20c5c2c58041016e210c44c80bf071a07bc1678ed7054a0a840e984490f2a40cc39f87eb193102f671680bd21ee44ca05ece2d1de643dc2ca8f0709be3dcc2c580f322ae0cec74f85a1017a457c8ae896f118211e47bd8ed7086e1bdc3239110a2bf45744b7886320cd457626f8899071e37dc7bd82d90dee3ca48adc32d201545661348310a2af137c2ca856b0716226444b896f12da230442084791d3e37dc21b85a100963dec05f86f703d607bc76b86470b0a007c0cf515582c601da8a9c2690541454626b914f8e8645363fd88149c5b38b48948ef306e23c1c26f914d12de22641c5833b1d3e397c2d090e51ef620f437b8923118a11e421b90c2a29b15ac41b80a71cbd439e0e590e70161452e44c914992de23028a3c4310a194516856825aa287083c06950e78aea0662779d0f721ce3bcc06e9133a2663dca873d0e71ead450619d84d70715439e77990f722523dcc0758595041e439c06b896f067622641c584d704b2420684080eb041e034c00b80d70aea162433f81e7033e0c1c58a8807162d44fe058800f214144f6008819ca277160c18c51398b12172a89bc0d3001e02c2779cef321ee3dcc89ac0e12267162c2ca85cca2630104882c269220944be323819ea25b0384893c58b21013bce8938e2d1de606dc7254e2d838606e471651279eae449c0f582191cbe3c1c2b58569218a3b5a895c05d01ce3e92893d129224d230e4a388c2a2530c8472f51278b2a439c4b788991e0e137c1c5833b01b201746fb8e5f21ce25bc44c838f05b216541c5833b01b2006c00c800f002e0b3c2b58567004e029c6c18d7f1e5220f441f8923118e231446e847b08f20f2c21b82a706321a8c35886b70d72160c37d87751ec614a42f3860f0bc94496463883ea1ef166c87b8e9ea247056c03c51038bfa19aa872c56b21c943de881820f21ee3d5a890c1a320cf15ac2b49066a23f0cb405b511d8e7a1fdc3954879928e21e288dc6f721870c648618314a23325bc48d50f7a20608642cd859921ee07ac88787fb0b2a15ac2b48f071dae137c0d39119113225bc4319066a2330e2c19d91178e7a445637b872aa227) (ReplayFast.packedGroup 6 0x24ac4764265929e0992498c94f126923ae4a788ea924725d44aa48f992ea25ca47bc975126122de4ba88b690fb25f443e486b92fa21aa462c92311891e2e4ae878a903b257440e48e392ba238a456c96d115920664b688188f17256c3c5475792b21d5a47ac9570ead1bc64a286f091e7250c378456f91ee15ba478c8f50add22c6479856e915f23e42b748ad91e215ba1f9c8b107e522ae45783f2910322b41f9487f91560fca132c87f04c921f643e826490372204132400d90360032410c8210019207640e800c903320640064fb78b3e02747db508b8a2a422a844c4bd2111423e28a908e8aab145c2aa454d8a2e15322f2c5190bc914ce28a8532823f0f2408f43e187860f827c8c7a51f211b563d286d49f131e247c445538a2e154a2a7c5170a9d1a8628d86a08a63145429845398a2a14e229bc5150a6d14d628a85349f7716b47dd51fb8a2a47ea89fc5b5227d462e2d4918a9f2f14547cb520f81d20d4c10180d70afa402a906c5e70cd5482e07480690b5e3f2a82ec09b0356044c82e80a886130074184819ca4130c94805520791ae20aa902c3250549480e3a58814a4030a843ca9032a3ff0bd415251fd8c82440a8fdc0450b1a180c35d8538a3f316b42c251338c7e44ca866c03d2199440e2c69102a3ef07ac8fac63b23e716ac82551f18ae215ec3354949924625228f7c3250545426e2d9909aa3db056c31351eb8d5e1ad43ba51e9864a0d4c1348311201615f437d844b01ad479e2d9863b2135479613a8130a19316d486451e3825601e28e9c0f50b22474a8e8c0fb23a1478628290dea3bf03ec8cb40c380ae0274289882b1086238403c807b0182030c2a2813f09760ac47e051dd8f860c5a8edc09d1056210c03c80c102b607ac12a50df80be437a8ecc35d076d475e289854500f2181c0ad85fd0c49475607a859103b2474e19480b4a393026c8e451cd81de47328e8c25504ba023c108820b0a0a437e0308410a00703d42c890de9f833b5403c84231f8122562c680f520050d2e1f988ad12ca22541a551cf8b6218ec33d5011a0220b7a8e6c59103b2472e01d80b0a33f155c019919f0b85472601391c89067231c41951c9a33e466a8d9c58d2005468e0e78c3ea33f23fc41b80a2a337156c2e1519782ea02661808097812e003c04c51658a2a16342fe80450a65457e37b83550625453e0288ed485570be420842a38556004c151513f80ce0dac06a51378f1a1faa109c213082144ce31e8774a21f45c439348b3860610422b3c3f311a622ca05ec0bd0e6216548998567221e46ca2b3c7310b2a159a899c0bd0e6216542cb85678ace443e3fd917c90c725bc43150f7865a43d282fc041054d40a6217850c9fcf1be48af4fd58822019c1b080d8923740a448d4f9b8c5a1ba47f386de9d5f1ba4373869b0da939ce12888169cdf14542c6803f20bd159e8878f72869b14542c38532817b02f42cf834d0ace3a5271ac647043243da601cc031c5238640d48e4c9807300c0d281bf1d8d300e77a81b31d5d25ee415883792de20da2b3c34d22fe02f42ca856712f52f8e2f3862c96b71454022853492f716747ae494782c601e21a6ce35069a45fc05e859d0b3e16544bd81a1128e162c07b80b1002200545ad8be30dee161432381c7035a39ba5adc1a1038e06b47558e73040e30fa4a3c97b1c6a45fc05e859d0b3e16544a38b5b17c6071c0e18e0e97c716247ea4b89878a3e6a5adc595017a167c8bf834d1c6a25ec2ce8947229e092c85a86471c2206c473849478386384a48fc91f128e236a4c2c63b0cd525ee4bd80bd0b3e16748bf834d1c6a3ab42ca8fd521ae453c67c919e92f70d348bf80bd0b3e167471a8ead0b2e088c3fd8743130a092c1218be318062fcc26c879d0fea25ec4be89250d1526163a187fb0446453c128825318062e245ad879d097e04f43fa898503fd43de0cc9081802e034a71ad17f069a03ac2ca91270b2a45fc1a680eb041e035c1b48e349d6f3fac1c54e358b2a45fc1a6916501d6083c069806500ce462c05e859d1cd23e0c6d38e051b560c848568259232e420270ac365082120fe3fe836d0e5512d621891a302f5112e1e284cb08950d368bf80bd0b3a167c2ca834d096a20fc70a8e350b163bca71ace35037a07047074e359cfe07247034e158342385444e858b01c244fa44ec89d037a069c0e08e209c2b191c10c8199002e36a61b48f98913b22740e481b51c29227671881b11d6520fe0d0883f113a36a474181c11d5536a62c580e1043244da44ec89d034e0704771489d9e2206d475b483f907e3c440e48e34907f06f40e08e66896b162477981b91d06070c41f8e34869b45fc25a858b21ee0d3225ac34d22fe02f42cf85951b5238447408321096a137c41e8923113a44ca6d4c34d1b5245fa888c3c50895415e1b486f7062536a62ca856786d244421a6d17f017a159c2cf859d069a162c8cd434d83d636947898ead1cd236a410c834c90c32184099896d10990d361a68ee48acf45fc2ca85670b16461a2b5c4df0715159e05e859d0b3e3ab42b3917f017a16742ca856b23163c4c7c18e691c0a137c19080a7107a248c44e88c507160e3c19d82cf05b2036479a800f0032019c8cb8dab08f60f2c82b51978b3a16543a491a51ede15648cb50578e920a9c37386b10da9159e8bf80bd0b3a))) (q (ReplayFast.packedGroup 6 0x4ca29aec06500ce10429adc445033d084e10b8212a6534ca40515011856640444ab53598c2a16ac323867a922f159c48b8609129e18c432e535783d619ea9aac63503de4a240c35353821e04ca9a8c019054d4d3e454888b05c54d368b88fd8a6971cac36b872ea69307ac060534790f2211a9a2c06d08214d0e0f7906701814d060898132a67f183c2f2533da65a210a99dc0570b3e07bc0d2933981823ec405153378c0e4cd62a593338d7e1b92902c26924094cc60258078a65f4c3c051532d906e425a995c6f71fb14ca641c9075128d4c9e1898317057a13241b753258626004c05b5323807603bc05853218d9e1b8a98fd05524614c76429883aa6371b4c2a95319863e029298bc26f0d4148469088136a61b4c347db529b807a4a6a98ac10f03314c4e1a78312a1db038c2da913f212a43b2988c0e300ba42862da90a0a61f4154292530d908620dc052530b840e0662984c54706761afc39452e98ab24ba2983c36906314c162f386110bc94c0e325844903394c0695e908300ed4bfe13586cb0d414bf600e82a4a5c70c7c16c92e3229d4bee17a86e8a5f3151c8288fb6a5ef18fc3209110a5eb0c7c16c92f3a1b625ec76a52f186360292970c51125c14bbe3248774841303a4909835f227e0834104909505da14141db52ed80a2009c41a883911be41d446c8547229e149429192eb8d220acc3628787127324e447b86aaa5d3144c97052e78356496a96ed2dd01454b9618f8fd325c725ec86d52e1838a17bc7c252df9086211441b88d720ea4ab695690daa5bb20e483a8078a5b70c7c86d8fb124994b662ee86450ee94b5e10790b4a5ab17bc09952d38c0e1892968c5b10ff648ea967cfb11f6d4a5601f9294a59b210c41b80a6a5971e5c1f052c98a2e01a44aa52c781aa090c06c52c58a2e255247ac6ab126223d2961c93d11554b06069806508214afe1378316a57b168492652bb8a2201442ac882111ba148a95cd2070a454ade0ba808ea56b16cc33f52b388560f820b9c5f90c021dd20b6c17302d94ac646e912501454abe29188df11a94ab60198559229e4aae1408524a553132488852a791c220dc05152a58bce04ca951c8df10514a862f78522a53f07ac4ae527ba4f64a3a94ec041066602ba94dc2fb011d4a663988814a52f15d433f529580c60242949c73d12ba1fec92552918ff619e2947c113035e061a946c7cb0895054e208814f02a6008a945cfaf01814a26433884701814a1e39882cf076d4a1642180c0a5070b3c1c452818f26181293fc0f5065249dc00980aea4fb15d44ae527ba32648c293cc76f0d7949de194915ea4eb1b3c2a6527391aa18d4456527184be43a2937c5350a6649b62fc87930d5e1dd27ecc5b11fb149ae2d88584a4d30cec7e75267806a0a3c09b86a30bce14e2932c0630045498e30a854ca2c7044c31a809d24c20cec7e7884310c60034912825f22c54986189831504be10dc40e88650315497e8e0900b067610dc7e78fab031545b612f916ca4bb481c292525b8226061a92cd1b504b5495e0ba8096a4a70104929525581ea493a929c32d015d40062c79000a4a3056c285825aa49f0ca47fa524d80963f6a925c5830e4d48561359214a493181c315524782ea18b2922c50b01f6096a921c6070c4549063e78816a47f03ec18083b6a47b139445b88caa4771cbc33e92398d7e48de303854aa46b18d40c45233917a261a35dc01306251ace35986bb0ee948c62f78528a45f059c03b522d8c8e2572915c6bf0a9548a64a48710a44f071405352258c6a488e089818aa3c313cc8f05221804e028a90fc7ed0c0e19f290dc33b243548763fd872ca14b01a4852521b8dee48662d686cf0e51485e02580c0a42b1ac436486a0a42703a41af85b501ad484613e8818a41f012c7e751c98afa0c4a8cdc5af00d242828c2c5af00d203628bec1750c55457636882cca23b00bc05250fb814a00047e750e585f60252867c3451f6d433600380c0a18b0bac17e8410a17b03a4853c20f214d42d62d7806901a5429e1a985b301ad41660f588d2a05f20d47d78fce9ff7083c2d990ec9fd3018c28b90cc9f8316d48724f9f804e3f027c3c05d1fd13e1604d90589c6b027c8624e2d8346461240fc033103d25f62cb91c892eb165c8cd49738efe40ba4b7c325241d20fe2da883e92db1bd488e49658b6238b24aec5b12169256e2da90bc92b316c48ae49578f3e3e124aac5ab1ff51a062d286808d8f1e7c36346c38f3e1b0a362c79f0d89148e28885228a4f144429345298a2214a2292c5110a4910f61de843c8c131e84304494f8f423e7a3d6c79b0f591eae3cd87aa8c171e8430547f38f3a1fca3fac79d0fe91fbe3ce87ee8fe31e743f8454b8a26152a0c2c09f0309062e04f818a8313027c0c445438a26150a2a4c5130a91151e2898546830f027c0c340c5813a03121eac3bb07a902fe04e80be818f027406340c1813a03022a2c5130a8925162568f868147026c05140a78136029a054c09b0151250e2da917c926b16cc71a493380c6433a495c5ad214d234e2d890fa9037234c40d48bd91a622f2449c8d3112521c6469887090bf234c42f488192ca2202485c9651265231e4b2890a9043231c4104869918e21a242bc8c710ad212e463884a916325bc458400d92de0032441c96f11052456495891491db) (q (ReplayFast.packedGroup 6 0x2bb2a81c5a901a554062c881d9016953fe3be87aaa9fb16440ee80b6a9f72c4c2de8b10a9f31acc0228538a9ef012ca00807aa98f044c01794c7031553d6a608e46a9e71f8c40b54f183b61292a77cb890e5553b692e8078a9d700b492e94e6828f052c0a38022a9d30ce418b54e78aba00b403c54e580660292a71c59b1f9d53862cd9085809642147e754df8e7a1ba2a6ec36306ce1042a6dc1db29b31f9c33654d78d5e1b2498b54d591fa170aa69c8671205534641b88ff0b85533e35b8338a07340e40b5532f80664cbaa66c6cf0dcd532e0a88022a99309a401e82a6a98f219c41d80a8a98b160c2bd87a50f461cbaa61c79707c55306a608f3706463c72a60c321063e3c82a5fc31d1c7952f689987e30bfe19b2a5dc4cf099643a2810c4af06f20ac481054b98bfe44caa5bc37905624012a5ac59b018952ce2cd85c2a96341f42e154af806e148a9d8c77f276152b64128978a95722d44b854a98066419429154a78b2e170aa52c59b1d15528e2c1857b29431e943d18726a93f00aca4ec04b00f5526e2c18575016e004c18b549980d6154240fc511103d525e03790a8a7bf0e2c8bf909f27bd525636f830505320c5aa49c38b27ae3edaa48cfaf1f6d523e67c8fb71afd523686f8094a91700440078158a913145c9d9895500d2040a779c5a71de54a2e025928b106943063fd90c0a90f140c12b548583d6096aa41c03b01de02427f1cfe30cb9429610790a4a90351842ab947f91fe51f646b92a08ce7015c2a3466d8cda15d4339538b83464e2aa3dc58b0b9d51e62bb8318a8ef00cca0354758122024c15e9376a8e716a42e6547186a613fc1da51d180ae1512063c1eb0422082c06390c50676474412283aea8df191c103867aa8db044c31a946ba44a04dca34c45b0cc1519e31a928e90d321a4490491f8a46247c32e5465a0f21712a31c0270096483c0608ed500f212ec09e837305623e7aa30c55727d9517e2bb857508820674a2ec01d062d516e01781c5014551660288544a8af41f429154558366514e01980a2a71b058c0d18113026621347d78fad27190c2e00780170c82074c2c2819d061602da810c41d20415146220819ca89f16d48c1544d8ef61ea281fc075207d0b0e01190a905861042810c2e3204213a2a25c13d045a05aa3e0c7bf0f821612a24c4bd0fe1511e1b6820d01ad5116031892aa887155c2e054418a2a16342c2543f8b220764335543d8dee4822a1dc4c1222150e603485af01a950de3d887f0a07340e43d5543589661392a19c4b109c950c62c3916a893b1274843542f831a112aa16c4b1285710843d59429a0761392a13c59b0b864fd47e7542581ea02d2a11d2df241d49ae31d926aa3ff011413486b923fd47a6169813f283925be4b791e8a8434f944ba541f866602da9f1c1bf27c64fb27f8c0411fe1507639b894b283724ec48886c50eaa18229dec0512779229644888a4911b0b7c44686aaa83303a4107825a84131d0410454178c764f82a0ac6410cd5504e19d8fb6911b23dc44654118b0619aaa07c0651ff950363d5903b09c5251e0148946a817502483c93eca813009ca03c1bf014550169f585c0a80705dc0b78410a52316c49485401a51620a29ffc1b30c6a19728a1c5b322854ff6285820704b14fee285825ca7f3142c1dc53f7a51623f29fac84b120d4fce45688fca7e323f47d79216a50b044c94253ef83de03029f6c6850b814fae4198906a7d31fec2d8863b0cf14f9e0289329804e4ca29f2c8e312014f8e83c80a2a7c316cc33d53df920a170a9eed07901494f6e31a88b0a7b3083c90952b5841e4ad29ebcfaf112d4f567d793c0a7a7005c04a53d181e24a729e7c8d70a454eee016859f0ab2485c8318524a60f1e549dd52298dee4c1a457d229115d4f360f582389f871f0c888428b9f860a2a9e3c0df278d4f2e16783b2a78f0ca49e353c9843a034a9e3c353016603542bb801906254f1646b8524a72319149c853c38c8a16129e0c0570b3e03029dfc6190a9d4ef63198631005a15642a28079027e148c29285450a8e17b43488fc4a7770a7480b53b98b6643c610f90f0a76f0d1406253b581560c4a9c1c03b27053f6e2d08fdaa767018c96253b188361eaa9d7c1791c294eb646d88dd10a620cc9d4d3a902654e7e01b80510ab24e7a9d5c66f0cd61e3c3df8774a753001c03c471f8c7618542aa871f0cf14e9e2f38522a74b16849ab9216a7471cc437453a1809600dc9cfc947240f481c950539d8c2a188a950c03725412d2e9ce81e2968f2ce45a3853f16954e762d9821921e14e6e47c87d4a73307ac11d53978df605ca9cac84b12414e4e0899354a7231bec2c2538f8e222524424538d80964d0a9c5c0290096251c415882910c63ebc9a1538983de485a9c3c58f10814e16021858f270703c49c0c32901654a1604f851300ae07bc0069284a6ff010c2c7937d8bfa14ca9bdc07707960b3c15040e580ba03929bcc15b012922ce17788b2a6ef05e40b88410a6eb05e40b88e14a6e70174048809302f205c41778e150822085c068537190ae24829b7c7c3033d4db628f8a86a6d70dac1b684109c2b0d8470a5369843a087c20853678c0e150a072c0e51f954d9631d8668a6c720ac41b92208c3b18742f24295852a008a9b0c6b9211d4d7e3e78668a3cb479440c5329836e) (ReplayFast.packedGroup 6 0x2d060208b409f731dd48b8851b24d538b67168239268e485a05fc0bf1ed61f9c0ee859122f502fe9c98eff0a06033c74d8fb90e963cf405f804b2bae3d9c07b874304ba3dbc0ad95d92499575e9c98eff0a06033c74d8fb90e963cf405f804b2bae056caec92bd01823f3c7b781eb0676257419786f70aea4c92aecc1af022600a442188450102218c83a8131244a01dc1e5843705b2128419b8f24abaf3ee4398825703d6485c7d788fd12ea3d8caeac6150c55568e2c580f7016154862c595211ecd4e4e0d480cf1d36012c7dc9392a0cf1a142e24fb98b42166c7b787431ecd02fe02581a103ae3bfc0f795a30052058c089886510ce4d5483a88471c5a01dc1bc80be96830cdc05b4b3d886e4562067c0cf01c203743988eff160a3d9c9648f63120241d459dc051160f156c4a34b059ece25d4add4903829a19e20c4c1bb1f71033e58280410e6235b46b88b070ae215cc2bb858b0b223d9c7b5832d22b6494c1b0836504d247041b481a1086e3dbc2cc8b3b03d606340678ecf004618d40c4814f10ce104448182f912ea0a947b186d70aa12cee3988d6d1ae242d40698f63009201942ad8975082223f417c88df054215142169248960f542c582cb071676164458295ba967703748338efe960b3c94015874b1e7a0b6458294731ecd2c1602885970ab62c1403d86dd10521b6c5a08b3b11be2cf43bd869128b21aa430388f70c56188c4b084330f56530c20d8b20a0cf2c1c792802b0e963cf416c873101c23d9c9648f6300a2165c2ad807b105620a483a886311be2404a2c860720cd449e21983049fe71f743ba4b079e4a00ac3a58f3d05b21cc458380e11ece569cadd4b07960e3d9c2d49126960f1d2c79e8ff31dfe3dac792802b05b21cc434295a71ec616bc03485510db62c1a56cc16315b1569e028855b2b4d3fce3a58ff2a5af102c1824ff381ba3cf479282d900e24b5c8a1820f1ec6019c7f9855b1ece574e2c595169fe72c147f98304ab4f569c4ba5067a0ce505aae8c32f1ea5419e0f582191d9e068c83385c2ab9f10b41ee555582c65552ae6c74b1e7a1cc418d95cd07120b6479255cd8e963cf4398831b066e15ac7a9532da65a23faae5c6f70e5d498e2d59262ab9303ec92b55c780c6024aae2c4450621570e0ad823eab83049400655bf8aee0c5aadec43723814fce2c080228b7f4fcc2df46bb86521aeaaddd2c91ec556e602981f1018156de12c804b02b607aca00d40100f156d60f5815b04ad56ce0f584d7047945be007916eab631674ab655af807a4812427c5a3216d01f603e884f026156b618895ab803a0672ad4c59b0096170cad3d3eb00f556962ad897527d6453aad1c1d11d9e07bc089957c9f4b01747d24fa980763ea2947c19f003a0c427f6d09501a117561a28fed014d031e0ba8d6d1ae20c6c0638e57063e0c847928f530baa3d9c2818ffb2766096c74d8f6303d6166c02b91578182432e4218cfd906e516a2eac03d04d205d404885d522ae0c5c21f90de926713fc86540c7863635b46b8803b239a03bc7d480b31ed602bc7b3857719fa06840eb81cb12663d4c7678f631ff6044c31a8e9b00ae031c79e831d24be3c92063c635248a07ac0638fab251d56860eb8335015d567e2c881d3239556760f7823d10ea21cc4318faf018a02fc2b48007030d080608c82010331566e21583dca4bf0cb492f5599865e565e0eb80aeab2b0cac805559380d224aaac8c2e704ce0a82ac7c5b301a55636a32945aab17083c30a80d90aaa19f419d86bf0fda1c52ac4c3bd096e159aac3c2b32b05561625f87f4ab071a44363558188820c528e8c59f23a14f1e2c38b5aa61316642e148f58dde23d28e4c0571f5e237c9848fce8d77037c1a986bb0166003c00991c901a91aee1a985710aee1aec9e344a7879610dc3e784a6aaff137c1c7557d8c6a06a40c3557b80765532abcc1bd015155de016855d0a45460e02e80db21e3460c8789474aaeb00cc29155058bfa54128e8c8df1f5e015c8e880c10c0e4d5aab9c04b28c60a0476a557184d2110418b556f8b461732ab6c0510a8d55ae123862aaad3068490655678b12461aab2c5e72a81558e069825b00ca019c85655618e92174aaafc75d0c0955760ad825caab704042e955598ede1d74aac85870c0955663b7875d0d3614d430255578c8e186c08e85e4aaab0b6403f555381ba4b5a7f1cfe3014d55460a2894e8fdf1ec43f7554f8b16472a98dc06d26354d160359344aa9b163c299554b805e028c83c94a6a82b074ca0a5549811a551e219817aaa8b08640cf55438c0e47b2a68c73129a155063168623029a3e6c37483f7011a05eaa9fc1c3036e3bdaa9ec63b0b5619e229cc0430a715016a028078aa7701442ac8078aa7316742a2553785be54d681a87aaaa67464419c5531a592397aa97c74d0b954bc641b92f0aa5b0e6c189507ba0f6028a8fcc51723f154ae0db81b91c9d54a6025859b242e420ca7355279ea606e477f5525834a514aa91c0690b5e153a93ac5ad24e92f861d486e897bb2f6c5ee851f17c154862cd85c4aa3f0eb4374551d91ee2582a8dc55d0b8154661e88ae0a6a3003c9a855178b4a1732a8ac74d0dd1544e2cc87330b8554462cf91d0aa1f166c2e0550d8386028aa85c0412a130cb40595507864602a2a82c58d0a612bb65738ae90a3e)))) (q (q (ReplayFast.packedGroup 6 0x23443ea56198efe0f52b0bc791202d58560a48220ac2706ac738561183b657fab07c2f3054958363db906eac171ec43f956098b364a2e9459220ac0f232483487f0ac0b41a43f956038f561f5cb00c8f912c12216442828ca8571de4a1555ff8fce19ba9b1c02700964d8c03d55fd8d464cbaafdc7b90fe557e60298055110147262cf91c8abef230c41d55f586760edaaf9c797206557c683a8076abcf26ac01150e78406072c87380b1002e15c40695475899e51d2aeec6f71edd3ea60798fa89fd70e3c7f580a6aba30b241b755278ffe084433f40bf8e9202faa27c43308214f5e1b48fa4a77303149eb838aa72706fc0535283a7663d8a8aac369289d231e0f781a5018a210c41b88630146000c0c240c7807a0f5c17b82a0817f1cf405f80c6908f0e2420e838a830f3d4c1908e56817f02fc9d98df2818f3d9c7b785990e9602fc6f98f3d0e623d8c0c38e9b00ae0d147e788491f5e427c47e80c7118e00ec0778eff108e3c942b58f5320ce3dac82ec32f29f915ae18e856a908f031c05f8df301de3bfc2cc80570e963cf41a28fcf1f5e23f44238879108a238c424909f0e6235b46b885c50d0a3dac2c8905d02b645545a0c1dd168145562c88eff017e37cc01d874b1e7a1cc47a9952709be08e41c581ef06363b3c884c1d3016d41762c8863b05f600ec04a862d0c5600642ff85f70c0e152c35f86e50d621dd43fc87dd102619bc05581dd2211231e7b38f6f0e963d8c0c38e9b018e166402b8f3d068a3f3c42288e3108620dc05f8df31ada35c472b810926323c9401e82fb02ea0254315862d00be018430385db215a152c35f86e50d6e1ac43ba87f910261f7c3ee8f531ed60c840e480a6818f166402b874b1e7a0d147e78faf11fa212484f8843106e02fc6f980c71cae4c6479282fb012e05d484b8efe818f1d2c79e83450b321cc40638eff118e0c6c1c584df2ba1231e05f8df300761cc405985c50b225772063c599017e37cc3a58f3d0e6247347b585c502ea031c9418096830f061c72b80bf1be600ec02e80db01260bbc0488d6d1ae24ee49bb487587a22c8a0c3c5990e624e4c43a889911fe17140c3883510723eb442891551e4a231c31695e720ba3bfaaf3c0bf1ff637ca82ec5e70e963cf418f8031017e37cc02e87311ade35ac3428f6b0b6606dcaf3816502ba08dc1c5833b06860cfc06c8881043222e47678113026e0f44116905d030a18e421c55e78c7604cc09c811307a23b3c7a981d5088208640cd48c78e963cf418f8031017e37cc02e8d6d1ae2056c0ba817902e23bfc34281b70b66385406c81eb043208e476784df09b6417408986370c720614098813308720f4c2fa88c7117145563a58f3d272621d405f8df300ba35b46b8803d05f6024c04a80e302b605e40b88eff005e06dc2d982691c2a03640f591550472137c7a941878e963cf498c81871e494e4e3a58f3d106e4e4c792931980624c629c9c837030f00bc05f8df305f600f402e80a3036e024c0718efe817f1d2c79e8731017e395c01381870e923d9caf38f6312ea25f447f81a1106e029418d832127263d4c76787e70c82517c33755ef814a57b618d90f4abcf1cf405f8e57030e1d2c79e8f6f2bce0c6c1908f530fce4b2474d92bd108620dc91081ab036e3b3c77f84410a0653c2af5c2e90da64022af4c64128a1579e7b7874b017e395c79e8027014a20d47d792bd2bcb4b2474d55e18fc63fcaae6c7e90ee9548631d85a50cfd4e4e05f81ab1cad394632081d51ca1455619581eb01960c4421b84411d9e069405188351f5a38b60898184960b104470a843f0621255616c831f071d061e05f8e571ed61d2c79e945b106a3ebc0c38e2d1d35061e05f8e5728b620dc47f87310e922c1208bc117027a061a026c04d00ed226e1eb82f90541033e0759472817f1d2c79e80cf1d36012c4aa8eff0e923d9c2cd95e11ede02fc44b889b1f5e41d47e795a31e4a0b640159154817f57847b780cf1d361d247b3859b0e962554038810b1dfe02fc767804b0e624e4c79280412b463f3cae68faf11fa54829c9d5e11ede255477f80bf1d9e1d2c79e873105b24e4c19d86f72bc63d4c1979580abc70c74abf53938e96033c74d87491ece166c4aa807102163bfc05f8ecf00963f3cae693931ea60744a2f80b4abc31d2c067895500e21d240858f671dfe02fc7678e9b00963cf439892bd068a21244228faf213e41d447e95cd2a4200940208f2502c60b6403b5521815e02cc0e995212bbb1a147b555a3867611da4aac0bf1d9e1d2c79e80cf1d361cc40e589550b1603dcad180b500820c6c79282d91fae3dbcaebd2bd068a4d1a9c9c74b1e7a0c74aeb4e2da57a4e4a4aacf67017e3b3c0e582070c8e066400b801f1c5a156c4aa8f629c5b02fc7678207019e3a6c3a58f3d1c5a4af49168f6e9c5b033c74d859b0e623ebca6a40bf819e3a6c39880bf1ea6044c0d68e2d1ece166caee88431f5e020447e85c31ece00a42ad8f630c2a18ac0ad92a50c4557760678e9b1c5a3d9c2cd874b1e7a00a40258731257a3f3c7b7833b0dee456c79282d92bb938b63a58f3d019e3a6c05f8f531c5a3bfcaefc58b01ee545a716c1ad03de137c0b18e2cabbb569caedcf632bb3185493a55d79092427c3a58f3d0e620b641c4834527271cf47b75347a7ae0e22926c32f0169) (q (ReplayFast.packedGroup 6 0xda402e8f9905f6526cb86c2fb007a338c02e821f2cb15c2e0ae8130ae1316cc880570785f600f402e970586c20d94b2c5703922a253a0a7c8fd11be23fc46b832b1136402c18882a5054216041e284cb0d460a54292814f000210442a386bf20115c0637286bf2486150ab7fc14908215bf619590f4adf700dc2925379920e21ec482909f09be55fc0d382cf26f208e2b7cc67710255bde10c8e50ad9313442618812997f5b24b7b96bb197732ec65f85591af132ee2ae855719755aee2d796baadef5b246c887a70f4a01742a985571b055bd639896f38ff6250a96ac1a9005a058c08992d4a10316cc10c9081033d496e0d1925aade34b246fb56e78c6a5b9ab64d6c91b1a15742ab96e5259232e2b72d3b31afd5b2696496c92dca5bb248dc91b0cc55bbe15592fcaddb3dcc2ac8dfca4e310dc93853258b2207741979324add7002c09b56e98b22074c42056e783521972b61d6c30fba1f8c823928ca213164488456e5ada65b2473156e386da087c7cc56e1916618b49bb915d84da4572b6ec5b32dba5b7e880836d06d64ddab6ec2fb00ba087c065949b26ed5b6e9bb862cadb30bbcb6bc6d10dcd53660ea94d8adab1a8c28f94c9079604e2b62c2692d895b4e2d990f0ad934b242ae85572d9237dab68c63b0b2216cc0208269065a2d0442080b32d9e505c33f96350c1e2e2408f91c10b020c440648022ad9f0cb413480cb22b60c4437d942ead9b164431d81dd0cd50aae17482aa815b191c10c85b306d2036406b8017003606640569106ad9704640cf56c98b66155c96490f11cbd5b1e3fd87e722e54dce06d9372ad8b11041958310a9371b44804513d865e11040e8945f293644f405b51aba35618b2b61c59103a652e2b60c4c50a1943c602e80db007643c2b5fd4b90cd61fa489954b98cde52e43364eb386b6035c26283b4853f06ac0db81c51d650a5614f8294a5fb004497e56bd82c601fa9e4c0652791197e31a81b30cbd5aee3d287a700d2155277ac1c503863bd2b5cc0e906b6083406856b7a542464ca3356b58a0a0bfc1dc5055a0aa4a82b59c0332d634f742e14f098b32165c78456af8f4a1552b56c59d28b15aae0ad82cf00fd5a561789694ad530f241e2819cad4f155c2e156a58aae529aafbc0a92bee11d2b51c1cf0406420461f42f785ee023ab50c795210d4bbe32592eead3f06ac051517783aa45da954c31725520c4a83ec52320fa171ab4ec01d032d5a6ea3280a2ad3316cc10780d6ad2f16cc06c569587ae0a8a960c795202d425684a92c0ad271e9c0aa8410ad231e94370568f83560612b46c0330aae59fca5354b7883a52daa11c59f28454a162cf9284a687068c9a152bb805a4aea9aac1a926a949ee01b927aa1f7166c87d501f8456407a185c591061551862cb9460a9d71574a7554c78356531aa16c77928591c7e2d5871ea52716c4949562b8f0258aaa86c0372a195a2e3bd87aaaaf3009cabc538d80524e324b7c0e912dd206e1df881a84cb0efc132487d877e21f2918c0372461469e2da91a692e70eec4b9561988365862ac8c03d2b21439e06e90e6ad1312ccb0555a181ea5682339c59f0ce555c61959570a9af1be4a6b51ff864a47faa23c5b5288d4cfe321933eabe7081c9165225835e4892868c5b321a12d062c88b40aa9b123caf954c38086553229cc58f0a714c5e37c9316a42b10b4a61449d8f221272379c6f324295a1e3ba83db05515a16b3f85c2ad0703ec27f83b8ad032064414807aacff41f4292567d81fe174a102c2051ca159ee261836eacf30bec04b5045a08a1c9ab07c03d2c1d59de01780a2aceb0f041dd802f038a04da98fc033263e516aab4d5752ad2514ab39c5111f0921de4288876ace3163c7f8566f8bde04da848c043212159b60b18130acd70144a735669a8fe4fb2b33c5970ab655b2a39c58928e519c632081d50ce1598e1039662accb0c9c21f83510621598e32381cd0331598621f83149f4b039c7d2492192424494a2d556f8b1255ba9ebc0e727ad3ef601e8fbcacbf169489c565d8d7e48dc33d565b868a3fba82ad055244d59669bb8094a727419c83c9392a09b0174071904cacaf00fc7e3565584021042b29c5ab0b09553e079954eaca300ec19480f1015d593e0cc857b01a54e9e9d391f0ac9b25ec03f564b8096476a84cc5e7295111e628c847890af1a142ae802d0bde058c0dd90991066215c9d4564982c64d060d19340ac8f01444a3564580560b64ad355a3ab463eda9cbd1c91051463e28a8585231e4e5a9e5c33b27953f9637b87411fc94f1e35c93c69f671d1c7d956438d4614c2b20c641039e440a9bec58d26f94fc62cd93f127d9505646a88dd11b23ebc41989011f9e01ec1bd85c2a51b1644a0a4195832a4a32312c6150c4958fe3a68102ac7b166c9f6563b8bce55d2b1cc5a50ba1574e07995d29f4b01748c594751f4948ce25c87b9087248cc3f85637889a2e7c1ee83e508521e445d18455175d58d630b867aa87b0d54a1e56338f6e1f5ab14c1ab035e3992601c7812c51227644e8c02ac631e5c843562f85721c14827562d884a1eaab15c46f050a0f52b14c7b708be1f52b13c42729fd589621287acabf712e4afd501f827a107c80f9432ac4722d480a540d8efe5032b10c07505c5587e3bc87aaac3b0ac416f561b88421de422a87b709ca) (ReplayFast.packedGroup 6 0x179c8d355558c0e179c31352eb815a3bc46f292eb264b564c7a152eb9a92352c975946112ea3d2439887fb2e62203a975c0510b2e00b447f88fd1202235c46f90750a4a55b403d92998d4620be35f82cf2a8510362cb951b05a301442cb802d11fe23f448088d711be41d4abb85252ada4bac03d40ad815a0b442068ee9105e544c78992992b263c1a94ccee9105e544c789802d0b2e3f4c415882911ae237cabb852528b255b42f386a30c0e1afcaa1862708660c14205817a905f0b64016890120ea3f4c03d8f07009220bc3999324905f240483a8fd31e0e16bc01682d900f60124004807f11fe235cabb8883105e4a84787482f85b200b4096812b050e0c7477b855103ba2f9436d8b90881b02b4168882f1e1e1034783947f2a263c4c30a87fb0cfa07ac10c96b71d6920be05682d1105e01a494c9513264b24ac789529980d2145c5a08591008234a4696802d11fe240446b90752aee14942f386a3065a09a4857884101660aa401182cf2d9e10ac03f918502b638540a88628905f3c1c206c40d2a2643dc789440d80a200b447f890111ae41d4292807b0d465caa056c2d1015a5aec3b28759081a0ff43d2802d0a3a360c41783050d7a350416c95a70e621b82417c02d04e25c6c4178d9f28c223fc47e890111ae237c83a95770a4a1e1c2f5482f8f4610241fe8b412e16143494c40ad85a220bc0569324aa871cf4370535f91be550a992d3252592424c398951326be5184aa3d6f31ef54d7eb798f82a127424c4ba8f76a64b240483a955510ae3cc2056c82f05a25cf496480aca2270b644b940adaa2602b401681632e6e20ac414914911ae237cabb85250bce1a8cb9d87312226243c7bd94592ada469e2d9863b0c0e1afc33d86270dc20874aa351138b2218ecb6691a709be06e41e8831d26be11ea056c5911e523cd44ba80ad06d21bdc2da863b0e62444c395932517115cf6964890120ea058cb9b471f8b221c7ab9dc5c32d9a02f2b9cc2d905aa3ca449c85972ad95cdeb35807f05b23ca2b9ac5eb1e515cce2bb915aae2f09ac350471f8a2e1c7ab85c0512e2d20be16890f7105e5ccca898f8328c25cda417cb4105a25cd4a898f5d09be058c0dc97392e7620a441788df10f208fc11c85bb03d65c2ca0b86151ef55cee0b189472cd601249628f7aae7325d4b9bd2c91ef55cd61689733805a23fc46b85250d46240483a81632e5601fab97c6432e4b183c94857238fc619a2b85d4592cd6181c417941710f24f328d3cd572e6245d22f5c59700a255b403d82d512710b466658dd72e4a469c702951311fe235cb918ddb0072544c47f88d70a46179c29286a70d4a241484f914901021ccc6648cc50bd65b346f6831d09be06e41e895e30ad611d423d82d705a20d0c3db892310fe0444b8551a7a34e331cb9791752e624fb470057318b2218ec948860f1f731f743f18fb8ae5f165caec8df6a34f23fc46b97230b22376c47f914910c60da437b93251bda0c7426f81b907a211d421b8fc1234e07ac317864124b6372ab96c6a3215d5cae16790af80820cb485757298c764d7ab93c0ab22dd5c9687b8e052a2623fc46b92a11c025b462c8884103a65b4238fc71f24d55c8e9508e00ae43049440c5719998e5184700863b0de65c6249cc69112721b12b8fc05116695c663fd929122e6578630795e0aa875164aa1966aa33701640868cbf1c6636e472397191c7a0b648cd8e692a26240483a96bca337391c6dc8e3d005a466c39883692872397c2cb8fd31052237cab686bf2439466e72382d92b4e466c72f571980b236e47238e33197e09c4b8c8e692e3654c2b8ec26906560f5c154571b805a544c47f88d70a4a148c3c3890120ea23f446f85992cd655b4a2c86c10d5605842eb892f201e1822b8cc5b500b236e4719810d197e0da406a94390092397cb7a971792ea2cd64809075128d016602c8d9100b232fcb8b8d4b0076036cb5d8d2d1b06165c59a832f29fa59a46cf4b359a5a10241fe8d5b0a1a137c59a571799ce0162ae5c5b50f461e941b495caada7126415350e5807a439202cc0591cc63634b69571583d65adab89c4c509261432b88c46712e55c3e08c8022ae1b40d4170570987860f1c153414f852e10ac24c83dc80b332fc02c85b3029d4de639989b0921f16642cb8f7a84cf40d43d6414f8076036c02e90f1134a42a202cd3b3197e397c723859700b2236448095132d4e5bd47344059a766397c0a78e3d197e0164133890ea43f0c741e88c56921f00e429185e70a4a1a8c671805d0b66036419d836106ca4ddc4878ce59166338630b8628921f391c734951311fa237c48289490e66165c37286bf0a86487c38a426780ba36a202cccbf029e38f49d98e5f1c66099c7238e692a2623fc47e88df10c607ac01c85230a4a1a9c35286a30b2e338c10e821f043222cc7118ce119ca1b9435f85eb24b6151c2a1863900b2243a133c3692766099c71953678c5238b635f936684cf01740f58ce3043a087c10c88b31c46457472f8ce311660174b7a85972d4e23fc4318267002643a421b81a31c59099e6719658829f053c1b2836105f600f4671805d2cb1053e7238cbf1c665c3c73493b31cbe5c2417d951311fa237c47f88d70e6600f42cb805d03d65c3413390090d7e151c000814f0a4a393c35182a506364de410c8e22ae1f))) (q (q (ReplayFast.packedGroup 6 0x4b24589512188521042589c27100b200cc4878b130e663c4c7bd8e0528164bb486d8f8301460c840d28f5d2dee3b92589c90f0066170c47f8901106e235c83a80a32aea2c4c9968f07212704acb354b13a12e375a2ddc08b00b202840869593212616ec0ad95ed0b6a1bf41388033014a52a441a8839107620dc46f907511b221e447f852522421e1c2f5807f29ce3c1c8e1838500923b5c06981a5279916eeaf6959321261cc437986fd04e200cc05294a9106a20e441b88df20ea236447f85250f0e44842f58f070ff645d4af088150b7602f424a8b12abc300cc052883711fe35fc6c194a90bce4fb47bb95e10c4d44866658df72e32375a849c6fd2dba37dc78395ed00660294b598835106e3eb447f90932386234c76b81eb22415b762cb809b2e92467c84cc1b71bad022e7fd808a9c5b4264316408ba7660164716808aa65b4cb42e14f87a1ca5b747da408b813614447788f431a92165c0db8f85265e467c2f386a30e6216cc37486df0c5a188c045808d1f0d550617d94de9c5b0164b708e2d1e0e3dec99695129c5b5b84487805900ba00cc71697152e861cc43998da71dca3cd498c831f107252a446c85e70a4a1a8c2d982192a82034aba1c09b294e467c47f8837263206dc7745715807a09a417d92f10e621ccc78981b72bfb57f437452f180665a34a5386a311fe4bc41524e2d80661444b8a87310e663c4c0d280a31f0a4cbc41a85e70d4638b2b8ac09b0356467a716c8df0c4638b436f56e1adc25c5476b91c38b6a08648e15715adc216d402c80a106d24404b8a83692b96017410c821f043a344475d88b3063e4574a54937717c55c562da805901420da4880803304325c527dac03d1f695b862da805900ba028428895cb06d24404ba18f071afe06947c285e7043e0874b70574382fa00ccb8a96f50b2e026ca53919f11fe069441b93191dd15c561b4826921ea43a418d832b171202944a188370e6223fca535597a946436293dc63524f502b6020959680b30164b8a97512b7a02b4aa996ec9fe73fcc302564f807a4132873d64f21cd5c5602c97512e2a0374ba15715815a0164ba880dd21ce438476e8f7d2e2a42d47b9972b1f025d4c6fe802d0b3a044c0d792a10bde5d5446d8f2d10a604dc1e895991eb15d5631a809f0a224a8446a8fad115a1c7c9125715815a0164ba890e11efa439cb8a8edcaea756f402c5751815a398aba2c5b3041e0362ba0d5710882448e0e6858303350f6603380650032083c37985b523ce18ec307867f12b2200420882ab0eea1adc1ec40ad80b202b489180dd2e865d02434d74d10d2519aba0c55d209a155cba2573dab2637da891c059015a5cf48919740ae9f5d3c95057419a92352c06e9740a2470374ba19122ac9f003c00880dd0406072cb275123ae56037489187331b4e36acba0c5b3041e450c9e4969900ce0d94a019144a2475cac01680dd2b32083caa991432d325d04487804906760c6c2e193df1202135c12d907522455d3e46d8fe12e9b18d42f781af0cb95d2e6bf8d830aa95d2601695a712ea0b64168573d80b25cf4056574791aa4a82ba2d5531bed565e19b9596ae87003c8a1574181ba02cc2b8959921ce083c8a18019016615d42bb867f062e1f24954573f8f4e1e8c33e573d81ba56f46638ccb041e450cb4c85b32792019cb9e81771c295cf66658cc722895cae06e947eab7b00ec826547f86d25a62056c0590a3a02b42ae947eab1722cc0b68096a8ff4b247fd8db2815b02b47234555841e1fec949867d102a1b44b9e40ad815a0164ade8554a303140c8864725ae62170a2aace650aaa01240348e5f0b2e00b4107872505b23f4cad388290e66237c734854712b71afc94947258b66165cb95947f0b86544c3988e6912b61fec8c04555ab1616542cc85971cd2397c30a820f0cfa155439280d8ab175cfc71e82d9005a16cc10780d906d239a439995132b4e2414ac58e5eae7f09c42d9820f01b25caca98558b9292562ab95c02d00a25cfc734951311fe23f448088d711be41d4abb85250a8e1e1cb958691122624c4355573f841e338c67386fd06d60b442e187310ff619f440a973d8c2e42b2adec0ad2b7a0162b9dd4030c595cc647e88ff11ae55dc2f3890126bf41d49af572ba8b259ac09f894eae3f1904100571b9712446a47ac6ed11e956f610791e70c0e185472f859728b2238c480951311a639a2863c5b3218d02b60568db88953080c8d144a389520c1c2515447ac620f843c8866ca5371f9c40b519b85de32feb49862a815b3fec02c407da88e44fc0b6929a80b332fc02c80ad233601f47a348c1834e058c1e888c08e3f1bacade418b886e062a03ecdfd1e1a00b403e871f1ef93f162f685e91f894eb648a86088e3f00b40b192a10bde06ec9d6407d9e1a058c38f8f812da23cb416c807f105620a404088df00fa3b7410c94170c0e1854b568f7280fb3c3403e805125923dca38fc5911b22363438f89471056020487b8f2d05b201f476e821903a64a3461f85ff0bee007c9a6407d82c6068c089807d02660f442f396cd1eb11c7e02480510e3e3dca8cdce63015b016465f80ad23355b3e19d872ca34f183c3ba40ad815a469c975d2c91e85469e05692eb1e9a16647788de500a25c7ca3089751e921cc40b1894729d620ac41486a311ae237cabb94592ada) (ReplayFast.packedGroup 6 0x4404069815d011a0c0c31586171c2905760458f731f0216746c88d8d26ea0164045805d212e20e446c8851107a252484f81b7067600cc8728f2d063e05747c08d8f1b161a8c28f86a70d4a1b9435f93a30e221c541c583890dde136c14187f3026e25fc08a892280b7017401981eb04323b740d280a31c6a044c41c883b0c6e18d431c885110f23df47f6815b00b53fb60f581330472179c26b84df1eb21f9c7c3d6f90c45016e01980a3107223646c78d8b21ca3cb402d815d97c614a202dc31f0066028c41c8851107a427c41a809b0a22147c35386a50266484409b892302ba059402d828310fe136c1a1838699cb16cc04580591e1a36446c6803301423e1c8808fed1e5a4c6418f8835107252a446f88d90bce1494351836106ca4ddc6728f810b3a4d9c3724fed811636446c697069f0f022c7c0859d00b236446c680330a22087410c821f1dba22cc0d280a31f0a4cbc41a85e70d46237cb80444b8c82067a1ecc5b500b2022c7868d911b1a02841ec8f2d263220ec43c91b90896056c0db823903d65b7a225c08b1e1a01640508d911b1a0f6479685b508963fe25cbc6172915112e98c88351f5a36446c6805d03d6087410c821f11663b7404b8095034a032c009811321d60612106c2190895022e045855d0aae08345cb92c91bbd2e5e9d9820d0116155c7a1420d8116155c2ae820d0e662e5cb9e8e04972f4ecc5cb4bbd8f1a1af25cbc08b0aae083439987312a8d243e3d690410fe10836964820c85a30f5c21a420d80b2022c2ab82d1041a15746fb420d80ba593c0718175012e0b3c48785af2d76153c85a94390c32083419d8fef1a7e22ca487c2cf01c601747948d7f1b063fbc177830306763fb2168c08b0aae1574b7880590116155c16893b3063e0c8418d805d1e0e35fc6c18f571e5200f487282fb04d20a840bc8171054a38545829009062206dc36b8487177a0dcc5cb42d1a592016401980a5106e23fc41d887910722364168808b0aae0284783890f1afe360c8338f770b664bb47c385290bce18b4311815b02f205c49754f8780b2022c2ab8f070066029441b88ff05a2243c8338f77014220f47c392ed0b8a20e442888c5213e147c8b452ed837a06947ab96f71dad45a67948f070b664bb47ab833909be55fc2b58283067611d488091692c6d4bb6b7b8ed7022604cc09b823705060e3a7c3c08b0aae3c1c02c8033014a20dc47f82d1121e16cc8338f771b0635fc41d88791072236402e80a121ca056c0bc8171036e3e1c29485e70c464bae70a910103d619dc11c84d709be204c3f38f569f0f0bec41c88512da92c4e1e594c885a3022c2ab855d00b200ccb9e82d106360c7cac990f51e510b46052883d107620dc84f887911fe564c2da8f0705a216e48dc8f0701420e2c19d910103d606dc11e43d980ba3e1a168cd831afe419c7bb88d30c761cf48ba9291043a087c3f187dd0c1e22cc3ba86c90dcd022e02c808b07b20b4458950a58c5a5aac3745011848e18b2254d3dd294d0b4616885950b32165c7a690a51e850b466f292eb05a21cc4019809b0a2240447a697310b824a649af84a90a4a4cbc46a88df2cce516437f8607115a194c976535f806620ac414883711ae237c051957528b2195c30392eda3ce3d22254c6a3063600cc8a782cf05021b8478e86bf2cce238441b88d7014612a4aba529980660294a5488351072179c9af501185a21cc401985b52532404429293cd11a9404637e90112bc220e497690750502453a808c8d511ba237c4199667229e59ac2118281202157862da95ed1e3a4ab441493cd86d21bdc46f8729264b1afcb3352998066029441a883911be41d446c9667229e4a6429242d180660b447a685990b865acc47f8901063620dc46b9075014655d429286a309523c74140812b00fd12a625492fda5c23d22254c12b035612a2168c6fd05a24c92254c07f09523b0a168c5972d1a529cad296b305020b42589c3d9011601647788de527ce4baa2ddc1db0cd90f6602c808b0b760f649648b13121e4f3497e96b32bc24cb618f8f28962700cc37e932d16265b7441e88351072222446f907511b25cdcaba85250f0e5cd4b9c831f1daa00240968286adbb02941bb838329820da42818c6096271bf4996873116254cb697e97491e520b6498c8fef10720cec83a8ed500925d1297ecdf71bb6529c83c931887b34b241ec44a9859e4bf4254440d8df60c4a1ecc2710b760164045803307b2243c99687310e663dec702840d00a24bb405280a306420e047ae8ed50a0620ac40b88d70fce55d432b8f82a65b243c01985c311fe20dc05280a306424cb4af08f57035617ac76b55e18b8623fc46b9575006620dc051890120ea424a996cded0356372c2f5c2032e810f662dd805901160f643988b132bda1bf41388033014a52a441a883911be41d446c85250f0e17acba54b13998e332c2aa43d9abda1bf40198b132e9235fc6c180a52d6620f405e909f041e0f64ba2833b06d60db41c584d7265a500c12b532d83b64cb21eccd7f1b06003c1ec932da0aa3dda589cdf7294e23fc41b95ee8b77016404585bb25924cb44878b13279b1ccc79a8f7b25ca3812589cb1326325d0c794532d8dfa5bd458993191bb65d247944b13907a20e441b909f20ea23fca5385c71bee3c1c7949737046e25522ddc08b0b76)) (q (ReplayFast.packedGroup 6 0x52cc39897011bda0c8c97d8ddaae03028c41c9075106a1e1c04d804b26c64cc42a482812e0155ceab981c31bd955ce2cd831b006606ac0e18ec91aaa356432097072ae6148ab83c04b0066144404d88dd11ae20ccb839331293a09cc0908820aae7012c0d080330a22026c2f3812b024e19ac99890850aee20ac19d800d04be0c4aa4cc5112ae65262b80c167055d55ce0ed831b09fe5c04be4957303b60c6c27f97012f8e166c0ed84ff063600cc0d595b50a4604acbe594011a265f360f58e50ab6b012c46a88dd1f5e20ccada57cb809613fcb8080330a22026c095812726625004842882b03d60cec00682570762097c0b7966505d95f1e66587e90356372aab9c0330e621d04be3932f014620d441c88371f5e41d447f94b31b1e362c6fe8f810b4255cabe3c1db063613fcb8097c72f9336440d587e91db95f1e39881db063613fcb808033296623fc48088d720ea148c0d5812b2662332c3f48dcaa313371c75297c52f56462474a81c306464cbc74386a325f51fa632081db0fd146269708ea90a22462473881ab293352647c2518983b613fc67d8cf9063619043f4c44129e206743f087e9003a04748c48316af8b4b847548cfb19f200cc47f8901106e235c83a950d0146148c74a81a10256179c2dd966b29ce3a7c02491f10aa21b2cb9857c3a3ba4aa2be0c5a30b954a660df81c91ced33c62cb929899df33bc678877487470e8c1cc8312adbf00cc052883911b2149441a88df1f5e52a4bd996deaf2b00cc052883911b2149435183012f295efe7d788df2f650abe157869311195ef62d285cb0aea4744bddd39d1bed412e2d1904aaf7309b418c57b7ab5e3cb2bced4a12f395ed68f89138af675e04bcf57b18d461ba2bd7d7ab0dd15eb6114823328015e1e7d79786a78b4f14b8353cba9661cc49e555b5a662166cada80c0a79752749e5920e9f7f012ca4e859b29663f3c1678fbeaf571cc43a093091d595ea67f0865eaf4f3ebc90757a5836639c2bd1cffd07715e8610d8958ad9f1afcb67579f8ce654449e08fb70572413c4a99550af3b10441ac83b72f37131c39557998d465d6a1aec79326cd0d661ac835caf2f1a8c180975aaf2b4e8cb6f579387860f1c15057918b66086406940e58b660392bc7c1eb27815e361a884ed075d5e2e3d286e6a537140494d578983d65e1e19d80c486bb0d7420857858e820d541d95079a0f251dabc1c2cf077157a60ea95e8af033edc3828672aeff168c89c577d83863742bbdc0ed2ac15de617683b2ab571104ac083110b0656aabbbc2ed0dd15dd62d185ceaee71f3c23d512187864482bb8c12b0a455dbe3f381deaedb1fec88a576b814a20dc47f88351f5e166c4bd9217045a543a88ac35522295da68af80191f315d9e192920922de15f406c5765836e02a2bb1c3272ec31d2cbac575f8e961b82baec3532309526e033949aaeb71d2c37451ef879647babacc50107611cb639685830da23ff430b9290aeaf166c47f88fd120220dc7d790752442485c1129330aeab1d2c28083b4aea7167c02b933d1f9d5a5616786e8a47f142c3a5923eaa6f0f141e383188a0b0cc4b4a435b81d25a641ad820f2e7e450c03385b30a09506621295368a0b500c84a850528315d46074896f09fe0d4c1d7574b840e47caba4c33107615d0e1aa832707615cf60038136ae730f445cf57378032004c04857358d625c82b98c7e10fd244cc3ba85f70c2247c42f280170a9d5c863659316ab5f0bccad75273a4e64a82b8cc113031550060259400ae2b1e8c39657079056210ca315703ae0624fab80c3c3078a1282b7bc327075d5bd630b820b0cf95bc601985250d4642c24bdd0db12f64cc2af6c4ff2bd95bb607d82f324ad5b863d18814adbf166cb5856dd840e073422091609f3f1684025883510723ebc83a80c11f9e3e7c03c56d5a68a4b12b55c6a3263d52662f394daa6eb1d2c2d686cf2d5652649ba82ecad571d2ca66564da80618aa977d2ef033d58de02492c4abeb179ca2bd4570b8557be0f58258abdb0cc41dc55e18a164432ad8c83528b5551e317948b83d647caa1cc5db0c094f769b3878d0dd14f360d99362a6eb0d743fe872ca6cf1ba4373869b0d793e7e09e84bb068e3e7a9afc33b064a0ec2976c5ad0d9e3f92975c83711ae55a2972c2cf2be9471e3a5955aa37315e42b985d0a2d31adc880c6b10ee9411e2ff9046a1f31d2437450eb89e243463ff8814a0ab1d248524ff980ba039c7da4d7bad7635ea7f6c3191fce471a69cc58926c934de17d90b099cb434487c492f85b2593498c487d841e4a4a03ec05d01c601f2045c3cb0545016604580591e8d1c4628181cd04ad016696480588aab1cf42aa46378ab2453a2ebc49504ad1526b90807880b70c4c244833880b3016c04580592dda37f47b992e51e5a15247c085d70c6e0c847ac85eb1dba1a9e0288033013614440d58113265e028c7c28787106a237c40c95b1056e1a4c31cc87d125e1aaa31bd0db106a415446f8f7d2d5a181c8f345d79bfa01449948f0c8a933dcc9728f2d00a200cc04d85110dfa57b4af794a9106a20e446f907511b2453c03c852505aa1e1c49c85490bae04fc304891312621aac349972080b73fec9d9805a87b3185c315415d9a6e34e4459405b81160f647c080591e1a3dcc6c88d8d00ba02842d98ce500b6) (ReplayFast.packedGroup 6 0x9ec40c47578aae33c21e9d7e707a63cb40728ddb0ab601443ab97d71c491d5ebf28ee887a75f9c5ee95792ffe0f4c719832306363bdc6948d2d06a61d5c8d38f0e8eaf156c028945b107241d4bfc8ed487a75ffc1e98e328dc70f4463b43d38ab600ac028859d0a26026c05290772d6220d441c8837224a0b3c16d873111be41d442888ff2cce5ab403c85c10d7e1e7c36086ff027e23ec2ec8609122a24444b489270f5a1a2432886330c9e59d43ab83d30f161a8c37157ffafca156c02897d7928e156c2ce907512024fb4732858d0bfa541429986b50d5e00446738ce32fad55e678695791cc55ff61a9832708820c42bfdc9632899469e2c685fd234d5fde35a86af00225f5e89986690fba4cfc3ba5579afce2f742ce957902c65fdc01580512fae0c6c7be8353281220e483a80772ff30b3cbb057d782c606dc04d802b00a2167428986fd015220d441c88df20ea214403b82cf23ca043c28a853b01ca1d2cbc586e90dce3abc35f840b07f2019c162854b02f6008c303852f0c5155e60b181b700563d6419183d12af220d441c88df20ea214409c85e72fad5fdebfb8f590bfa16346c68d912a0a1abc29980112fd95fde2fe802b0b3a0c8cabc88351072237c83a97d6afd71fe43ba57db87ca1e54bf54bddafce2f74bed57f580224cfa5e4c3d117915fae1f283dd08561b843ae83f90da92f7607297eb17ba36e2bf9c31121d715dc37d801324dd2f762ce80e517ba375c84c8e01212e1a1441d958d1fc21cc428090eb0bce490433150eb8a0203946638ccb102e43ac3168623029a183c7cd86af21715fc685c8816afdf1d2c40b4bdd81ca07a45ee8dd71bda38041e886852fde2f24ae7862cafdf18041f28bc8afdb4d9499f87e0afd703942c685fd1996331c8d3d50526ca1ad435786230fba469abf4c437033d5f9e77f80e51be63d9c72b97e58ab64f9abefc6bb2fbd5f8e2ac93e6afc3191c10c8198afbf3d9cbed97dd8ab2014478693291cc55f6e0728dfcafb30f4457095cf15ad5f5e028874b2fab188c316860702b6152c03b97d38d7e0b3c37357d1888207a2be7c42505bd526632081d529315d461929750aecb00bcbb257cd807e4132be5c515007e42a2a83c0312a0d5f269bb8090af8f28a41418a36af8b00d40dc83d102615bde27f96f6851b0f44146488583860f4444280a8af7b1fb433c57bb8afa48229e4c5b327915ede01e9792af63573c04b4ec783563b1ab7bc3532ded18e60e28638af5f369c6d58410af5734a46968410a0f341e4a30568f82265a3abccc7310b855736005828ca2ef1f9c8bb47e18fc25732bcad4fb16295e261938312a8cb51940525299833e079a749d2991cfe06f4749577d8096251ab83c64703394806179803d04d24804ad757018bee1792178d6a105410b9617882e5082157160f5904aaafb0d44ae250cd83de4334abe55fdabfa06f40e48f0eabfb3bdc0df8f5aa4b34a8446d88530bde5adc08981eb24b156d612f8818aad300ccab480a4a8870f445e353a78b2e510a9d1c11d033901ce143800700e604c25eec1b72ef9049e09392fb024e2f7418093a727465e5478681b72f324cbaab4c83911b25ec429253a3824e2f749d380330a224e8c78681b725c23e149978f7d0bce1a8cab48f5906465edaab4d097106a18ec9d98f732676474476e81d523e14e8e0938bdd274e144497093a32ad23c3c0db90971f0a4cbc41a88371f5e237c47f94b32f6656b69d98f76a7470c040199573107220dc46c88ff0a4a52cc35193a2aae7425ca868ef6aad3049c5ee93a7060256b4afe8bdd0b360c6c0d081b703563ad4ab4957311a955a6320831b2b6a20d4a2f9568ab6b166c18d95739f5e55caad6c59b063600cc39894b311fe23f441b8faf212e028c0d081ab1d6a55ce3208e512f12526622095aca74f477c0934bdd97ba3a9497dc74d2cf92f768ef8e81036e0c0484b8837265e23fc35197ae824f14440938bdd25f6375c0db9097265e3e1441a88370bce3ebc46f88ff274e37f43a697bca74f179ca5997b32f754bee0938bdd0066144404d837100964bec9d3897b21b652a441a883920ea236403d852508461e1ca4c53a78e9a012c019851106e24ca49708d271a563c3c89c95730b2a00cc0d09707274d4bee1b89701009600cc288837126523c34ab9859b00964ca49708f0f1a56349c01997070356070c2918eb51dee04acbe6940097bb371c7409329009201449628e9e87271d34bbf4127a38e049c97d80330a22026c1b880a5295220d441c907511b214943c383932b6a37f21c9c033014a20e446c85250d4652a42f3822306e25b7cb8082b51bee5eac1c9863b23e609043124393974a2b9c1d2839307422f745db902117215eae0d081c30cda1f9c6f6570180660294a54883911b214943c39075106a144404d95b592f6012ca4e842329331524157c277055d4bee0938dc71d4a5f14bd58033014a20e483a88d90a4a1a8c97d969500fd4beea5491898bce056c3164127a3124bec15a812725c23df2093c0330a220dc4ab9812709fe4b8431cc1c31eb50ad69708e00824f06842cd80330a22026c02595b50a4a148c3c3812b024e4cc4842882b001a1a4c13d82b50c714bee019851106e2526497d8dfd1eb2070cab9d32f2e023e1297dc0330a220dc4ab9932f1f0a028c351883711fe))))) (q (q (q (ReplayFast.packedGroup 6 0xf149568d7f00c65b9418897cb067634d406297019f62514ab72c31b078e0f1401880a3106a5e1c188502f8b3621cc66081ef27ce0c6c1ff840302fa088405085b70a76015c99d912f000600940189355205e4ab469a8e6f1a7540be2008403020a01bc81753e790e633040d280a70b3607bc41a8faf018201249e092dda58a35fa817c997215132e666081ef10e6069441a859b1f5e030402493c12c124b1465c4cc1a05e330402b88730b364b74682c8351f5e341406052dd9a22029c0d093e6a25f155c093502f9982015c439859b078e0f1418d8d531a22331c9f392ad034234fc1888031067640bc0514d538142166c2db8071004e156c082975725ba1704bd6922099833444b7288730b364f9c0d09097106a3ebc6a98cb92c6e33026a9c3c50792600cb044d0583d63412686c3c50792112a682c3c5079244bc6884c6dad565d6a439d70119c621cc636803b24ca341402b8d7e9a0b166c7d780c103d634441e283c9033e15d49c14c6d90e6166c6368d050096331a682cfaf19830f1c1e283c901823f3c0f5833b195744ec0cf4c6dae02338c6828cc110e63ebc2cd83c7078a32ac0258fcf0676078c19a831090e7341467197011052213443989192fa631b4660d3e71a2131b60d08c6d1a1a33040e8804b1aa6251c0b180290aba359ca6190ef0bce34ec1e8813898db344434281a1078a0f240e898092986179c32e86630c5e067c0f5823b047a31b40b18cb4b01335b442b8cc6afa723f46828ce3007649949c28d9b1afe51846b6428d806a0a32b85cff520020cd40f14d0599c65c041ff8403300e16441108d0510525c2c9c18caaae17601c025816329ce4dfc6804d05b00e166c7d788df0c765dbc655804b1f9e47cc682855b2cce5c2c8e887050b623452bb7c59127055c06bb7970119c55ede01d9264ae03366c2cd81132e024d546638057007649946bf576f99c61644b809383198d5c069c5938d0aba179ca618d6caaab155c7378ceca7cf191cb5453d5a7aa20d29e5c32525594b76013859b106a20e441b8faf20ea23fc9e552ad85e65eda5eecbdd1a51487641b88d710664ab283dc835107232a646f90750a8e5f4c76a4bdd9a92602c6548bdc999b516c41d88792e020622654d2c919523334674c55b1afd33362db9809199932de0ad81a125b932a66bf8ca90b6e0ad402893e719d2251c1af882920ea237c480966712ea1afc398921c995303942db8ca9199a32e40db859720f61a1466088d30b1a17f431d910304325dbc9b24bddb016352407292c910ba32dc5ee9555198d2f765ee8cd6aaab039420183f502f6165c0288947105620a446b88df2aee55542a24cb790ba32dc66993e71ab9217642e8cb70ab6357242ec55d10b92f760728d7f17ba331ac05c6bb1a9160261e383c5301133360728ccd056a32e2c04c35f21d141ee017907aa4cb0f1c1e4851724c9601e0e997dea103191c840580580ba5f2ac01c1eb225d60063c29632afff05f40f057f9878a0f0c5718ae1089e2b92bf3c11326a95f7e32096a8afbb07742c895fe98db0f141e1845508ce31b2bebc7ff1f355e8e17693dca733425c41d8879036e4e62430c86128cd5d9e3ca8774ae0307acbae568f83763952952c10f254955ce1a98219230948ae91586e6a9db181c2f25447859e5d7a8f6c5e72519394e2f394c28f171e7cab6475785da5e8a15ac6bb0f1603943ab8db5005201447178163056a47fc729855923da1a8ca7653e1823a5c028f6c2b5064a47b415a5325885a511a8f6c2f506a609a418892092ece1d2cbb086fb043250ec1d84def843219fa6b2c21901b11d5e3c580e51bfa1d5c3c597dc8eaf0ad43c580e50eae47fc6f74757856a1e2c3ab805105ea167437e80e5212e20d446f90770d72359429d874b0dce3abc35f840b07f2152c0bd9248a0ef0bd4bad478b8f16039483b8db886af0d5c7fe50778f1647b483b878b1c65424e323821927c11e2e8f682b5212616742ab878b20f20bd401980e50136144c0db9097233e4cbc7c28835107220ec39886a30bce3eb446f885110f2380494d85b30c761b846f686bf0a8e150c00386070c4e19ec0ad81eb043204c411c8dcb089e5a3a849c55700a24ca417a85570b3a4b8484985c30e623c3c94d953f2ae64cbc41a86a311be4c94370509391fe240441b88d720ea48848499576ad5b047499f51eda3da0ad48ff8e56aceb24044ba51ed856a1d5cbf291ecaaf31a14ac651ed81ca47fc6f950998e960f4a3abc2b523fe3bfa1e9c6b90dd10ad61e982b51c7a039477497e31bb50ad61e9851d2fbe1d5c15a909907a5469e3a5929aa13303946dc907780a2155c2ce8ce719c6058cb34894729d6399441490750d46237c48096672d5a25d435f86070e6216cc31d867b0dc2087c10e82ec99e301442ab88ff11fa240446b88df20ea1494b33807b0d462c6635f82cf0dc11d5e71982b587a61d5c5ee855701ca026c2ce8b1906460ad484c8ded233e1cc494d4b1997ba00e42ab80e50b3a14ec37e96b12952029439885e7106a20e446f885111b2149435182b525365f6c6f683d118ae0d4c58c85470a86001c30391ed2f892c6639886bf0e0a1b841d08b1897bb155c9f3475787a61d5c3c5c0e51bad1d5e0288557013600e4289875706360c8c77b835325c23c3ca4c8eb50356044c910932f106a) (q (ReplayFast.packedGroup 6 0x60e297937d19622cac68881830a5e366c31a8d0519c6516c41a8fad25ce07ac67885e70a6634d62ba91f299e3366c2978b2b1a2232c46828ce328b620e4428802f035e044c8da8cf09a0b163c9c04cf195b2060c6589295198e012c6cd859b105e516c41a8faf0182142ca424cb1996a32c46cd4cb58a5e4df2658c1831656344456c882f01ea338c0d980fb198e488441a859b00963ebc06081eb1f9e0cec1e383c50c2a423418c4b2b83062b642cd852f0a2a20bc1e383c50792008c0248cb1032e5f7c59581eb1b3603d406090cb19c532c62979265198e14541e383c9004601240be8ad90b3620bc0d081cb19c634149104b2b8a5e14541e383c90046012456c859b078a40040cb97df19c607ac8ab8d9a83072b6405c852f0a2a20bc20083c708060f0c1e48cf1196a008c03781831a222bfc6718b2b15c25f7c0e28d9a96570f0c1e28b1d0eda1d840e681cf1aae1fac59584550a162c7a57fc58f0396472a0c1c40108062b6405c852f0a2a0f1c1e4802300de060c9c28ce2830733c41e183c5196a2c74200840315b202e42978515078e0f24011806f279634fc6bf80570a26166c4178031030620d4052831b15fe32c20c1c09d1f5e3f3c060833b030622b4375953699e32b6405c852f0a2a20bc200840301f6525a65acad91afe02e4297851508020f1c20183c9004601bc65a83271aae32d41e883251a7d32d656c859b105e3fd49568ce31a7e34d457fc03100ae0f141e184ff0942068405188351f5e32d47e74ad995b233e42978515078e0f24011806900926014417840107ea0f0c6638d7f1a92156c6788d3f060a00ac16c807b105620dc98c8ce301ba400457f81d71a6b0f446ab4cf18a5e14541e383c9004601a46bf9805198e0124678831b1a6a0cb46714d35804e34d2678c3c7078633c256cc52f0a2a20bc1e383c3079233e407280e9004601240348cc71afe2b6469f967119c6009c69a831b05ea0a8256cc52f0a2a0f1c1e4802300d235fc0728cc7009200ac56c831b1a6a1aec6714d358b2e156c0528cf5906a20e446f90750a8a01e43038ce982b618aa56cc0e50a5e331c28a83c70792008c0348d7f0ab620bc0748873162114be2978cf915b2011401f882f078a0f0c2cd8ce9198e34fc65a920f108620dc98c911d2442352418d81a109fe128265ac3c7078a0cec65a8311068a0c9c6a44ce98086338a56cc04319c6011469f852f15b233e2039c00900e52b6656c8cb18646355a56ccd5715b2166c01280a5106a3ebc907833b1072214441e8889078e0f141e881c319620a1c147800b0d4604dc2f394790a6132c60e183d1004a029441c88511962002c09b9189026132c656c82d9059e009444286a32eb6352256cc03f198d14be01f852f198d24be10181968a5f003c417852f1a9203a48a14873878e0f1418d8353062114be0218ce3008a34fc0079319106e23fc439852f0e66056c6d3892f125633a2297c0451a7e010c6719319106e23fc1fa803f08020dc4182800f10e61cc4374852f0c5921ce4ba92dc905f16dc20083f5080621cc1b8882f196201646948d6d0a2a60140868cc719ea42a40228d3f060a05ec16c8ad899eb32c443983710b6e01646b69805198e34a467a80692fca35fa67ac82f19c533c635c82a899df0f1c1e29228996333e4658833b10e633061a28cb5878e0f148748da6996320bc439837118720c6c6718d2919f2166c65887331b4e32d442188372ec932d667c948f241e51146634cb18b3632c487d80c5107a20dc84f88ff071608bc2e24cb1908621247d78837213e23f4053838b046a1712656c9610f552e0e2da8f9921fa035a581cf930dcd247e0168cf0912f1a1401b96690bde15a448f482f970635b443983710b6e016467c87710ec22e0c4398b032f6e34a465682710d7a0dc42db8059078e0f1461c831b065e35fc2ab80571aae137c44b90e906763edc4248845213e238c1c3882f0ce532b61b885b700b2330469f4b378b2e5202581cb03065e2cda581cb03166f21cc1b8902f18712c0e4398b831a6a45fc59b837107fe0fd42868401060a0c6c6ab8cef078a0f0c57f8b01089e2c0a59bc37107fe0fd42868401060a1dc43b083c3195a32c465a84df19ea1af459b517f90e60dc42db810b205f21cc1b88b830b6e01646b64d35970635b443983710b6e0164660c32d187132e60598b8f8aee47025c1c5b710e60dc465c8b8e95f32e0c0558af8997332e41978cc100ba30e620083ff078e0f14188831717bf1bdc1b74b5796ae08b41128bde96af2de41148b56971f21cc694837107fe0fd42868cb9009210041e383c5171e1bdc6ab8c392f6e01741b7831106360cb444bc40107fe0fd42018d3f2f5e33e43998345112d30e643984df06e216dc20083f519820c6c1968c3899df0b6469f4cc199720f1c1e28ff5062203240854b8f90e634a41b883ff07ea14346ab83c7078a0c6418b831b23820dc420083f509be2e3c61cc305160634fc16c8cc6971f32e41b8840107fe0174886836e912f137c2db87710eda1d843b9856b27be45fc44b909f1f5e24147e79067198233ba581c3c5078630e45c780ab160533d65818283163d2f7608591c490e735245ee88731a513306aaa8cf490e721cc67c4cb98a2a010c85448738b3621cc66081ef034a4f9c8178d351972425a69ac31b078e) (ReplayFast.packedGroup 6 0x128474a859b2cd254aca588ec923123ebc47e85c3304260a2a95c5b709423a549d98f57305a166c04e8e4f2a56049cacfd829233d52c6c1685b709423a542cd96691eb600dc9d98f57251a567c2f380f10a4660a4a5858339f6e433c19d90f31eb960c6c1691cd305f4a847ad582d8aae60ae9d98f56b0533cdc2db84a11d2a1cc439993211eb9609e2db84a11d2a166c2e195130e623d74a2292f91ead4fde2cd804b27ee546ac12d8251bda03940788e952b3e166cb348f5ab04b058c42b8f5b0c821aec74a859b29165002c10cf5b0b2260847ab93b31bda15749c59823a5923a52c10c55730424e0c6f65821a716607e35d8e94a4b300dc020900301ea3d6c94e81a10396142c92c8ec8a6431bdc2ab859b25f14abe30385e7255e544297cc0570ff616c4925c72b0e4e0cec35f92f8a2b73cdc7ac80591d2a166c016855d22b6170ca8987311eba4c847ab981f2cce516435f86070ff64a442d8924aa6433cdc7ac80591d2a1574016915b2a263d742cd85c30e62012cc108843108a235c83a852500f61a8c1679320b043486ca71515b809623fc47e8901106e3ebc83a94e3257a01ec19d83731eba0b6405286f71e42456c727581f8096239447188331096240403d94e306f625d2c0ec74d2ef6049c74a855900963d5c2d1977f1eb6174c0808ef7281220d47d795d91eba172c2d0857529160302c0dc5750cf543062d890c0b0330da410c91c4b02f09a417856df8aae5b7ac0ac0330aae12a2c09c0631f69604607781752cf14f2e47f93cb11f947667fe91d8b01f2cd49f6580d80560b6403d4ff78976108c158815f1fed602e43681fab01316440ec8840aff3037c02c549f85b2527abf7c6850052058c47a57df8d7242babe9c5c327d64cc2be5c6f524dd5e1e28597eeaef30cec8ad576ba19201941af87411d665de2a07c55d25c14aae016907511b24aaca4e5405804e5daa145c02b051652720cac5b503294b962cd804b1f9e4b94a4e53bda19244fca074b1996323b5247ac5970ab650122f4c513005a156429185251fa64ef42f485ed11ea23eabb6c55923915d962d19186a4e30cec9384195a1421bdc1b480190036161406b819521d1033e2c480cea76f16849db56e581fa5582b69c03724b146fe19591bead3f4144a8856978926120418b5671ada60a92b29c011002e024ab1cc0190026024aaaac31f1e61525e26184cf04b5523e267836ea90f133cb4952b180664ac42945347a68e3f3aa42c32f2121416e01792e720b65a7a8d9c0dd23654c8e0e59322a9031aec02c547d8d3605caa3cc345071551b602c8106a88f07a48b054218c8e145cb29541f8e664f9e7d788fd20cd4f2e4318faf21994e0602e9790a5bb00cc288809b0c6a4b7296cc84311c223fc96c52dd915a20d482f4f9f906a3ebc95e8f9ea5b35e04a59524d83ba49328d1c20723453ee631d92910ff6183c7dc880ea55b4b14007937ca4cb009c41b905ea4a316c4bb65229886e48928d0d1a121f9484e39985990b89471602e9696a31307bc9e0517f81ca049a8abc0ef20010b861ea88a505c1052e0a4814b01a5386672681af1c3143f628a858d24d543ee06a84cf01a542d63dc8438a1530dfc271505f8366028a6a9c0270ab6354c18d976aa05f156c2cb940a8bc7162cb1c41518bc6054408f4da78082507a69fc1d323a5341619494248ba316a42e84cf1905e358a660d4212ccd32d6a01821125b247ca658c0690b5e154264cc59b241d2cae2d88c9895b31574a8993f5257921ce16c8fee8a5f073cbef43318bce491a0c1c183105e16dc6b68331198e128467c852f19c64734bdb8d9b1afe155c4398d491656523c497d47d108521ce1988cc723be20ba297c331198e20bc8ef81831ada00cc2db8331198e128467c859b1a922cac65880a5106a3ebc7e78fb700924b72250c0e500b10cc656c8ce3030635b4250882f0aba049c1078ad919c6060c6b684a1105e157409380e906620684a29883920ea4cbc35187710802484c85a86d51afe511c8a744a18b6e352402c852f19f220d42cd8b2b2f4d0cc656c8ce3030635b42ae882f078a0f240938331125e3442198c1831ada2b64671855d024e20bc4398d3f12de0f141e184ff06621282439c1831ada2b64671855d024e00b441783c5078621cc052883911b2149465a8d5709fe0c9c2504cb5878606c457097f915be0a0c1cf8adc95b32b646a48cb50d7633e265ac82f15b2352407a81831ada166c0258cb511aa23747d788330182539c0f59250996b20bc0c18d6d0aba55dc2f38cb503b24a846cd4cb5a542366c2c8898495b3060c6b6802d0aba16dc1e383c306e2016467c859b00962cac7e78843108a235c83a8525293a1a8c16782d920be34fa297cce31962436a0c1cad903063524595859b013a02e4297882f196a366c6608cc719e2338ca2d88351f5e4994a474cf1878a03bc2c791cb2f6e2bfc0d081d71afe523c6888d570a26210c08986351162020437591c11a7e0f4401a81370bce55ea660ccb51b362b640c18d491656166c297804b00523f3c421883722320204431945b19c6163c29985e7198206840e380b7065e355a660c82f078a0f246608cf11a22081c0cb4cf1905e044c31a9467244a04cc09b866103d6056c22d94871aad33060e581d71a2251b46ab4cb1863630e2595c33b1981))) (q (q (ReplayFast.packedGroup 6 0x17a43a68f368bd3355c7ac80fd0bd2213e07595608bd3355c7ac80fd0b52213cab385e8909f355c7ac80fd0e3316a489645e99eb63bdc07e8d571eb2393c04d884f01ce37b4a0488351072449446f907511b21c647ae8d571eb203f42d48d591aaa46947a992c91eae16742f4484f9aae55847ac471981fa355c7ac871927ae37b238ccd571eb203f42d495930e7e3d5c89c85131eb63bcc2e985870b1603ac7a98e4f1dee1564afe9409265e3e1441c86a30bce41d482a40fd9d2a4dcc7ab80fd0b42456a07ed3731eae1c646ab8f591d92162c72785871ea63a5407e8ded109e607479b484f8aee355c7ac858b1c9e16247ad80fd1bda012c6ab8f5928b620d47d78fcf1fb60cec7ae8749243103f66ab8f5901fa05d442780970db6174a9b9cd571eb21c6476485891eb6162c72785871ea64b846ab8f590ab25b946f64fa7906a514a38ccd571eb23b242c4858b1c9e161c7a985751d2a57f4a2988351f5e1c6409393731f4e07ac8258f570ab24bec6f653738b3e16847ab915babb23d7238ccd571eb215c42c4858b1c9e161c7a995fd28a620d42ba8f3722b6167c2d08f571eba185493194890ba61c6433c515b9aae3d6446f8faf0aee15d42b88fa703d6412c33d8f570c0e015c7db90cf0a960cec7ae86bf0e7e1ca27d3d217278260ac6f64f218b4a54ba764cd571eb2356e2d2918680130b6401393191f4e20e400495f09aaf3b246ab93b31bd9355e76498231d92456c7a992ad22b63d4c7648f211aae15d42c78e4f2bfa522cb044d579d92456c7a993730b5614546ad8d57272249baa95d1710fee1c9aa4bc50b102d3c869b98ec922b63d4c6ad8d571e42393c2c78615258a498c7cb853300da1a6c3008cb5996a18aa790cf211eb64dcc764915b1ea6356c6ab945b106a3ebc96292c924c6012474a859b018207ac8f985750c8a14cca3e8534a6e73b248edc00f25893c86764915b255a3d4a764d15b1ea6476c72780431eae356c6ab8f212af639bc2f38f5b292e3bdc3428ec92a564dcc74a552ba2b63d4c7ab91db1c9e3c842c78e6f2af6179c7ad94971dee1a147648f970d5e17e430080430a2a356c6ab934d1eba507c79b830101e2025c049862100c21b545a3541f8b2e507c8674ec99eb63bdc0dd8ec903c618d4800865d01b6246474a8faf2311525e021858f1ab6355c93780ef02ea520c04b973700be22cc22386fb25cb525c18c4f219eae37b48ad8f5323b6393c2c780430a2a356c6ab926f21de3c8401492e51e6e0b64ad387331eba1fdc8b985b10f814b968ad8f5323b6393c97292551ded4b967ab8ded00a2156c2cb980f22b63d4c8ed8e4f26fe3d6a8edcf5723b63bdc97297e51bd94b9677b80a10b2e456c7a98d5b1aae39bc0f49097106a20ec7d78fe125ca3b24a958e9500ae03040f591610c8e066408e895d1eba433c79b8301089247acbad552ba12e20ec7f0915b1ea639bc7ad859725ca3b24abc80e51e6e1ccc8e18f5ca5cb00bc2cb915b1ea639bc7ad95790d0a4cec32f8e950f9e039479b873322ea3d728edd1db1eae4b947ad915b1ea654ac6f680a11ab6355cbe681751d2a015c8ef8f3728b620d47d78fad29c63f6c19d8f5d2236535c21b92251d921124b34c1730c5954ae2cb855b004e014467a9220a5cb476c7ab859722b63d4c9728ded0ab6009c02894b1a4424fde41a883911be41d48eb52e5a2b639bc7a947bf8f7e5f0a8edd15b1ea6476c0d58ec8a3b706848fe8638a2b752c46f691db1c9e4b9477b915b2fc63d5a8add4b11bda15742db915b23b6393c9648126a5cb16dca588ded22b615748ed8e4f24b342f409351dba3b616649fb8ef7296237b42ae92591d2a54ac46c92e512025e62a95d4b11bda1574abb85e7305e50fe31d943ea4b316dca588ded0d76456a8edc5b7296237b48ad93f71dee356c6ab8f5d23b6082474a51dba96237b42ae85b722b63d7401691db0a4a1d0497251dba96237b4025859b0aba4fdc77b85b722b63d7492c8f2123b63b2404f802d0a221d0497295772cd254ac4229075293a09dcc0fc113001954ae025952b018159a62f3882b10862384998979f02b618947ab52e5a96237b42db915b27ee3bdc07a855d005a235446e8faf1066142c972559f9f5e237cbcf552b83d6234cc1753f78b6e52c46f6915b23b63b24a95981f03de4fdaa95d1db1d9216dca588ded22b61a14c1051db8b6e52c46f6915b0aba00b48ed8ef72a561a147ad928d0bce058cc1285231eae2374419966aaa5759a4a588ded23b63bdc2db915b0aba567c06f8e952a56543ab34d4b11bda476c77b855d0342074c44b8f5aab3f52c46f6855d2b3e543c49a8e94ab3f52c46f691db1dee16dc8ad855d005a240483a8947304a01447ab552b920241d4a588ded0aba5df22a4c07b04ee15228edd4b11bda439c74a804b0b36072c2db915b01ea157401691db11ae55dc2f3928d0bde3d6aa58d4b11dee05d4a958ec9040e567c07781cb04a9567e9d98f57305a16dc2508e950b36393c0938f373052170cc0a88fd063653047d79832aa574ecc7ab982d0b6e128474a859b013a54ac72781270356567aa95d4b11dee044c01b85b709423a549d98f5700ae60b42cd809d0a224734c188f5b11aa236431a81af24e63eb440c890124461bac12f8437304e3cdc1948316a9634ecc7ab982d0b6e) (ReplayFast.packedGroup 6 0x41a4844943717e61c2c5f886db17392e4e5f5983f17252e765fa8b95307e2fe25cccbb917662f0c5dd878730a22efa5c7d84d05263b1c89d98353076494c5d080fd173258c4c1e87870cda2e3c5ce86551e912e765eb8c0930a230125ccd253308a44ecc2682931d8e60ec07e8b9d2c6260f45d5832106ee0dcc5d7866d171e399432a8b9915e6094c046874902192ebe600845f17a52eae5d0963124a644ecc2682931d8e60d407e983d0f0e610c255932497432eac07e4b8d975e2e9c5d88ba1175a2e343c197bf12be58b25d5d84d05263b1c89d984524a610b470c8baa973b2ecc5e0845f1739614e3be878318094c965d78bb1175a582c820d0410f513b1e12781de85270a4c2c89325049e421c76387952b9e00f4c2a5013884a404a992d3250525610621294feb07f58b4b86c95f1bd341a4b05429185220a5c1884bfd9eb237a42ad8f4e979f613ca264b8f979e60fc5fb4293b09a0f0cc218409215a078c5fe913b308a494cae78b8f085a05ec03883e10eee573c020827130a602dc0588293010661044ed89f113ae0ac43d484252e196136c2184c524a658c4c2685770b06066c0cf824f093a421c00887952b9e19a40f49855a15e614e14b9549016561463d4984fa08257eac26d84524a642fcae741b5b09a03f40e081b51d69613607e8f0f034e3b82c24c08d0dc944ee89d9843098a60d4929842d2b9e05ec01e98490106068499295cf22c24a5c5fe88a7016e0a4c011984b8af215fc33f5849ab9e10b40bd803d03424c948b092970162229a89dc1a130861314c22925304a661240cb819b003a44eac24c1a1264a573c453982b808232e2afbc1a12bee60aac23c1c301f94a5e2b89296b08710b4c215845885a130cc21d1210eb20f82c20c42d0046573c01e817a97fb10b45fe5837849260dac1fc45f175160c649d86c49d8f10b4c184e19a2b24b02453c8a71c3207147634e19914e3862a0cc2b1283154d615897cf084a1df4a9a4dd5856a3752c1dc74b307560f65d38bcd08be2fb2c1dd0870f2a1d641e186e909ea0bb2c1cc32522b160de2629706b06b1e8c2639120b067130c3d282c922410a565678294ae0f5c1c1105831849e05eab77d08b02f5112e0f4844b03bd229e0e181ad114d2ff61f0875f023d2eae5fe8bd108be2eaa929d2532b9d583e32d8659154557de32d8659168540d6be78779206a1ea2929c42d0982494c2868269064a583aa81c0672a05494e1278253086e58c426b83cb264a410c92996ef063660c4afb80fcb06303f473281c7305f60ac575865515d160ae5798b450cae2d3a4bdc02912f557de01781c32bed5bbe260842d07c21d643ca83c32dde60aac16c705127160ae124824f085a0f843ad90e32875583e21683e102f61e54b07548f857a032ca4752d78866552404692d6a89f18eca275829a3a220a2af8c1b32be1609e2ab81b72bf95d5e0139756b04b07a457558239166526a977d3d708920074977582199fa23fa8d2c5a523495b4e2c58d5aa3db47b4291544f8c2a47cc108944ea6af02747d788ad018218bc9ab55cd8b4a559aae4c6ff2ad94c3e016930f21b5492e02b859f24954666a0481bf2331513e98d964ca27f00ec06d80b2a1f716d402e913f0122024c87d814b289d56d6ada8318a9f30d548de4c6f852e31ba8f0c707097a1eac82087f499730cb465c50c587a200d4ae68136997f0af41b74b97808a09a49048325081a15dc37c86b329f21dd43cb82a889e706bcb6942fd8c76185496291f32a7a01ac81642eb82ea572417e82eb09e6084465f44f3ab9205d407d973f04b647842798091172e4312a08c7ff099e19fa5efc57728211dfe3bf93b127362582147cb8906220c5c2688bde851300ac03b4005851e001414447cb8f964aa2c0ec75b0ed21af2c07c7b90fe1260e38387f10e7225344c15801880a0fdc18257f98b364f2cb1e55f18b2e00cc04d95f120bd5f2e9e093f5274d4a9e01392a70ce543f637b90fcaf7f22d47ad574b8c8e5d2abccc3d116415e362c39516aed3010cb89cf990b1e16c49e148f580a223d2b40d17121f9587e2c191c8ac3716942e5561780f24bac41555fd8b36026c01b80a32be359cc997919f2b2f5efc41a55938aea4f0aa97c319295700740cf549b812e024ca43c06126ed4f0e28a93c324dd3e662bb97ca8c970db47cc46498c9619248f553e183d6519a9efd4ab20dd40561419710a0270ac41b9901298df10acb0b47db857a521a3ecc7d90e9e1f6a5e5c3c3085610425e2c4b72029139e27583e709cd11b65e2845708de11b45eb4bc597962f142398c6e9797117c22e8bcaa7af11247f653ab8af615f43e653a980b23d747ff53738a2601442ad9680a4c30764085523b8b1e036c8e552198e66569a7e8c02b05b23f42908c03f23cb018c04a516388b660028aec2230569456e174949aa25b0da4bb450b5864e5e3282ac36322b93e1612297128bc712b4b0d430b80360c2a07bc0f70bc53d7607097f895ff03bc57f4f5b897242d27abc63d27c13d4e2d895969e6f1094b0f4d21905e34826c6c1831b193bde0d791628187167c0614ec98b6e4f7a74ac09f24c1393e01a92109bdb00d48f24d598b6248ea6abc029275117a62c193aa81fb03f42f48f3701ca37b46ab8f5901da16a46ac85cf0b0e162c7a9981d1c9d35666ab8d559eb2)) (q (ReplayFast.packedGroup 6 0xc04ae3416d82da018402f958a82db024404982ef02d9300607c8c00980b156409340f99b1a35245f5955b1a925dec2d28c051a922fac89c80f908020ffc1fa84031afe5eac9cf8d9a81f32fac89c840107fe0fd42018cf92f56366c07c8ce3281220d4aec86152c363ebcbd78575274903e607c858b2ee930166638bf797ee3632600cbf31ad92fde5fb8d4897ff3364bdb8d7697f703fc7d94bf98bce422a5f8cbf101ca2fdc8ef8e6f078a0f244178d2119e6361c0179407106a3ebc9d98d7726764f04c018d0897ef2facb3e4bf397e636325fac3c50792191caa249858bfa16340ed898497e3060c5f88cd917e7161c5f5961a97e3010c7e68d8c97df394c9c64beda36a18aa5dfc04b177d2fae3a48d8c97d30d142d0934697cf00a42ae95a897b313945ebc8cd12c61eb25ead43520d657ea5e9c0570b3e0d149a34bd18cb21f5a5e6c1d720012efe7d794e297770ceca7146f59256003c93a85770dea14cc29a85db23d52ee625d813d11512ebe2ae8b44969f012ca754083810610b45a7817a83db15dc37d926e810705d45dd81ed175e020c5dc8501091a11f45df4bc38d3a0c5a5dfc29b0d723ed45df91589783395c0db8efe977f60cc3738749173a02fa5ddc42d03da13c4247847d0786005c02e90df306e5cfa5dcc083085a40740f6848d091e00ec05b857708fa46fa5d9c03320ca14a25d8c5190a2a15cc3378604975f10b480e80829757145435e4ba79e6e109481e4b9b8e1648ca5c6c77d0f512cb65d5968f1c550a7e14f81971c42068c7184af78f8e3f72248c7a50dc9020e0f6842d165a07b4246808309221e5c57b4b2d8a0605ea576d0cf0f073ebc4264491810648540f6842d04a655240bd808721610f8e0dd8eb0832f06ec81540b5835e385a041c083032e2cb40f6848d091e11f424883e3015e2bb405a43e38f063992161c03b015d020e21681ed04a655240bd80870106123c2468b2d032e5bbc1f182c31c66399472b85ef03762e9a1f1c42d04a605ec04180872dde55240cb8b2d03da123c23e8491058638cc7328e570bde06ec5cd8be88587123424780b70aee15cc23e90b1062a0c5c1f1801d0eb20b0a1ded6012c65065e59681ed091a123c23e8491089a10b40cb8253077a55240bd96ef0dd20eb45c64bab838a06dc77e4b8d89ae1ba44058b8d038a1cc405081b71dfa3bbc5ce911d0e7e039c41e8f111cfe427ca3c4b9d821a128408443bd973a065c12981ed085a056c1e5954902f65bbc043951f216200bc5d5831f077a3cf25d5c02f1e4a0ef62f783bc974300bc1de4b9d832e094c59681ed085a55240bd808701421ba41d68f4921622d0a068c4c5098603420cbc1ed091e12443c1819697372fb45e68beb18065804a264b9996863c6a29bc2f315d1065e0f6847d091a2cb40cb8f6b0a6e14c4576c0132b7d065e59681ed091e2bb40cb8249165a06dc7874197891a123c23e8b990336065c2c1945c97333b840d285031e1d2e4eb148ee095ef10b457b83e2971f01c40bd4b538b1602da5a7c50303d92d162cd97d29667016479e42c7966609b41638310968755547324b3384da4fcc18b4b2f965e1ba2161c4c305852cc601d94fc965f3e7436f4b2d83da123c248866d242a123c248847d165a19bc2bb91be965b160c8df4b018212020c06c4afd82a2047c2ef862295ef0bec574d16f1f691e0eafb982e877b0714a2d931d02710a462ae96b283db494c0f683bd057a0a44ae743bda0860ef232dc9b1133a0dec4cc43bd885a60ec0f684050a1a094c9298ae90f062ccc216983b03da1014286825324a62cc41de842d307607b4202850d04a6494c580842d307607b4202850d04a6494c597983b085a07b4202850d0446196c57198408f072ba4216983b03da101428683bd0492094c596865b0f0611843db8af512ee25c44b188b508762bdcc1d842d03da1014286824904a62bf221dc4b708752bdec2094ff07ce41bc0c08af6965b10b4c1d81ed080a14341298b4f077a2ba4c1d842d03da1014286825304460f843bb865715e62d4a574c42d307607b4202850d04a658c45a2842d307607b4202850d2c62094c5a183bd085a60ec0f684050a1a092492996310cb22ba46178c83096e060423087b720de22f44bc83e10eee2bd2574c3bd0cb210b4c1d81ed080a143412492532c621de4574825316592e2e25f960a965b19643bc962d12c223e45968af588c258ca574cc0d188a12dc0c084610f6e4f7cb1943bd885a60ec0f684050a1a093c129963115d210b4c1d81ed080a143412783bd04a62bac3e79853044619545788af38f522b8e8ca8688877b60ec0f69253085a10142868253049e58c45798809077a2b8a4bfc9e300450ef6574877d15e107b682181ec81a3017406842938e0e51220f6d63124a660d489d984d05263b1c2168b8f260e07b45e88bff17d22fecc29985083db58c489d984d05263b1c0f6877b0f0e2faa0f6d63124a660ecc1a98430956131489d984d05263b1c5c79845085a4c1c5cc8b9d03da0a5c19c41edac6207b4b1883bd17262fb21dec3bd17aa30143db95fb0caa25fc47c87d2877b1ea4c28895f1bd22f5a0f6cc0717de2f646048b8b17361e6c3d484250caa0ef43db82b112be25a445a88a912521a240f6843c95c72b8c578985115e92e765f38bf517ee2fe43c387a912be) (ReplayFast.packedGroup 6 0xdc49d482c700820a3c95085251e1e1a8c2c890af01660bec085428f8636055c719815301fa0c7477481911e1a0dc40ea8eff27523a042cd82c711aa237446c8faf10662404a8985c31e260e041bb949d1f6e375ca228f0683ab054c07e831d1dd209a40ab8e3300820c6c35c90af0a720aa417c92ca832307547d48dd700523ffc0708e8100960b1c1b881911e264af4421884511ae41d4998807b02b60b3c85786a317c6149a0c8cfff01c201045a9858b04d21bdc23b873f0b4e0d9c1b191c1051e3c1c8fc92f70322078a147c6f71d02472492588d5051e4a840e98f0e858f0dc41638fa90b16375c9e38b051dfd0b1e16390ef1dfd0b1e78680412752155c1638f0705f6018c8579105012a1adc84342c79bae3c34085855d1fea3bfa0a9c1571c66054c774831b058e3a041748eff07b6375c3538f0d0b161c64582c5592eca3c1a38cc1571c66054c774831b227a3ad41638e8105d23bfc1ed8dd700960b6401c8511013e527441588d70a4a09ecc0f46a785b200e42ae932506ee56a21edc1531dd20c6c0ab8e3305d23bfc1638e81227a3ad47d48b311e1a0f6c78746718aae474446a43db8072144404f8113035e17bc9d98f0700ae155c95088d511b62064429831184f204da174cee9058e3a0489e8eb506e23fd484881dd1e1e00d41748f0d0216166c021858f1a5234b49d9926f1e0e1bec28980571ded0ba6021858f1a5234b493786fb0b4a4f0a163c3710e32016477f858f227e375c16c83710e32016477f8f0d0b1e44fc6eb80291fea34a469694c3058e15f4066818a858f34a4696918f0b06062c1b48f130e66569c9648f0683170c4c18a826f088605ca0a9c1571c660c6c13480410316226c0a9418b84d2010489e840b080a062c18b8311058e0d8411081512119062e5a08f0f04d2010489e8eb505d2062c154415387b6054c174c4370d462d04787913d1d6a1ae477f9225232648c20a9c3db04d201046948d2d06e20c5c188857d0b02160c37b815305d20dbc268867e85d309a418b85810622010465c93a51a5234b47ae82e90d663bfa1edcb411e1e4e941348041227a3ad46948d2d06e242bc15483cb07b6044c0d7847903160c5c65c86f70df23c4c3ba831105f6375c01482e91d02042c95e93c710863bfc040966e85d32c14064938c831706bc08983cb086e121c912909110ca3bfc42885ef006e04da0abc31f064203f4774818b02ae00f469b4157864203f418f8ee903160c6c6eb81571e0e19c477f855905d20cecb62900b1d6a1bdc3538f1285d33ba42ac92e11e1e00bc17480112bd23ad40d586a701463c4c41a90f51f5e3edc74042e98ab24b847878d291a5a5c7485882cf05d218dc4158829106e3ebca298fb703563a0475a82131ca119c66eb831b064203f418f8ee90316055c7838051008a4f1c8588f0d059e156cad2914f06ee1ccc4148f131f5e43d4a718e8082af375c1348d291a5a145c33891bf2ae2402c21b843f1d6a0cec0d58bc31dfe01145ad971d216215c49a282ab02ae153a5e1d453106a3ebc7d692230ad2483c9648e808ce3375c2be85770b061bdc7898b5b1dfe19c40088bc328a606840d594511d692f0e1b888351f5e4af4740918700b119c62bb8b5b1dfe1bdc78985832e42375c9d282691a5234b4b8e90b105520ba41ed87751eae514c41a8faf257a3a049ef8b0502363d5c982967283170c7c7748c09031607569e38efe831734ac19080fd063e3ba49d28d291a5a062c3c9910083170c6c19080fd063e3ba46048d2b031606849d28d291a5a075475a957128be1be40e287751e1e1e3433841d58356062e351803328a620e446c85290bce20d47d68d291a5a4c7c7878589031619ac5ef862f0c8246fcb8c8eb4831709a40ea8eb502262f0c33485830c5e062c8df4bc38fc2122c5e14d2b80663024351831f1dd209a419080fd063634ac01e82fb05424c7c787863d0b123d5ca29883911b214a42f390250cd53d5e0d081ab1d6a11049d14d2b80661a8c18f8ee90636375c69590f51e264f7c292932f11aa237c9e280512a72181c0e281ab1e1e3d5c75a53df8ab24f1678386112a4534ae6eb8c090d460c7c6938d2b01420dc47408103278a3c1cab7931f1e1d4f16019859f0ab24f12604c6a3063e3ba46938d2b06e23c3435c8eff00b2302474093df1bad302618f8ee9007a3c3435180a106e200cc02c8b9d1d020becae38f070aae5a3402b852506ee30229efc59b00660c7c2ae93c4a74b1bec22191bea71b046c01153478f220f82959d2b305514c962ae804b25562114a71525d805a4974a4e5253865a44fa919c73107a546d6a8989392ccd46567fc8058a283040cab0513b85321b7a88ec7fb0e4d2f4e3998bd2a113012ca4e90831fb53f5e079858b1fad41be2c38ef2a0cb1cf43fd91412219418e078970a9f7b018c7de503dab52509c2e18b4505a60b6c47e8faf018212ec09e834aa05716d4bb5501d88460d2a7eed47501a53acea1e8f128767035403283b31d660b927e6c7792c053f0e113943296032c040864fb3884208d4a1494fe9d8f0d4c02c4153899e054a758c4cf2dfd38ae3c2846707a938861f483ed1c3308dc2724de98c8a19e26b6d2d704e225ca0abc1572995320e0a38082988b122c7e1418f8bbe063c08f4c2f8ea61f5a606c0df1fe1302683194e2980f)))) (q (q (ReplayFast.packedGroup 6 0xa1479256a78ae60054b5356b3914e2652b53c0b704a202cab47c78f0c091c6e28d85170e363e42140d7c704fe0a0452f5687802a006c80d44838906125418b566f8306358ab21c4c1063158b63d187bd08f138ae20a8e2aac5328f45698469151909062bf801f04824a62961c793134d27b696186c493cf27b429f89e6ac471cccb58561f9f5e237cbc05085804e4212b0ec2c10da9582e4d78703136d580e3c882a6ac03122c18b55fd8f2e0f92afbca5708b629aa9b6d36d150557d6afa845108aa28faafaca2d08be2a3aae3c451089e28a222bc457145611bc53e445788ae116c51f55bfab9e267aadbc573002a02cc24980b0ab531a142e25591934626d4233899eab175de47db55898e665a9aaadd3c105622ee444582de850f002c14355558aae167c01985232952515c46a8377292155162ab95fcaa73500c21a548382ea520a7abc1ad006e3d5aa8fc9e114d6118454754f180c6153a88bc5b1222d532e70f81af1cc1180e31d85150c0617ec8045161840e4582718c3f907c25642714ce31037238a2490c9210cc1179600780110c2217942bd854ea8f3411c99f474f8e9e1fcaa3ac3670dee0c64189843f0671261622494ab27ad24ce2198932816b261405a8e4497a31de43d88bd0a8d70fdc1fc80cb06de1bf43f74245898a0914286546588425a2c81d93a8a8bf130c1cd8ef4a8bb0e1416f83ed09d13bd61299146818f09a419580c69c633bd471481c71c6139363e187ea82a7054c7784e299c5206dc0dd8e4c9c533bd4714545180be5c3aa14c6470b6637ba758c43109863ac4208814d0d054c9626284c301ad22963c2827f07aa22949925415857260b29f9c48f20650f6e1ca83daa7bf19543ec44eb870613ac468c8d10fb14f1eb11895ea5c74b8c8b153c588421eb2622c665200d132e0c684cb188931be24d8c6ea7570a5cacd424f849e451a1cfc42f073e14329d4c4af09c54e3e214848d0a194e368a3844d12e50e462618495072214329aec42109d240ecb45534f85660b8a992c3732c394c16459948c83ef4d7406c40bb8176050c0fb52f7825e04ac4e04181830208a475a4ecd93ae277414189ea8f130a7c7ae83e31dfa068c76642e18f120a0c17052eb8f3e0ae45dc52e392ee258c9d852cb827a5622959c03928ad47e63d282c90821477683696c0a3931c9c164872aa353323c65184551901464e0188323014940269c891a885cb10441729009058a0a822e2c59b27961712882c4af056210749a7472d8e821fec886872d2181440619080fca1eb4af41a285a1271d43ce841949ca1d34154b2c500b8532402a7f5c4df037a3faa765c7b70efd0d3601f834c9a23311418c4d078f4e18aa5a2c57b0aea173217ed2c905f9174607585d092670af4758463d841e095a29bc503102d04062cd9464819f06ac0678dcb130a06dc0d58eb50386068407e87e70a0605d431596f92091033e0db81ab1d6a26140808537019e39c229bc53703563b72080c53703563b740e180fd126604040d081ab005e261431e91650b123bcc5a28ecb1a0e34443f04d078f4e341c68b862b0b3e0d140ad90848fc352e4b5f85f70fc12d164c281ab126618f48b28b451d973b5c2ac8ece968b06ac4c2863d0d62162477991651d9e06ac4c2863d126604042c4804b168a5c5c35f8ecb0c764baa765c84311c23f6c3398ed8968b160c97588431fb63b92499c1a1130a16242d1854d2f822fac5a297350c79165619590f2820306840d5802f036e3ad44c2863d22ca30042ca8ecb0b1224cc080951692673af42ac8ebe8b2b1624765859512663b0a765c5890b461534b9a8b45ae6252e2499c10109fe56dc49945958b2a167c2e681011d7d18f64c281a1168a440c2fe863d0c7e5ed45f58d038b7634063d38622968b06ac0db8eb5130a2d140d58ebb035626142c48ef31a024c647614d01835620d47d78ee500963f6c7614b45820255bc05c8ecf180a3b5a2a6c7a70f4a15324c2c1c5130914de0e28537130b02845c94537838603f40db81ab1d6a261429b45bba3d65412004c31f001114de0db81ab1d6a14dc2ae855b1a02340ca278eca8a6f16ec0d5802f036e3ad487481a10a6e3b0c01781ab1d9e39c4353957702562d141bb94e08a6f16dc03880a121d2041c05288370a6e39c2874c5b700b23b3a2ddc1b703563ad4017837118020c9c3f384ff102e13fca78873121d21d047678ee50b3257d42dd50e98aba156c6818ecb0b7617fc2fb84430eea42a63659262a11319548b15025886618aa7ffc32d04d24acc8574e7d8982130c8744e7b8a2a39e428b8e7b0ae615e42ab8e7c9f7f47743ba4e7da30e39f27d4c2d9005642227abc1130c6a17bc95088d511b63eb44298fe128d534ae2cb855b27d934a60e88335212132e62c880b6985f0ac41bd97ce92130ae4385904e8beb242447c8c2f0be932ae257942a981318ecb084be38b3603049fa963c86170bf496285ab06152f0e46c890111ba20cc46a8faf1f7d14de2cd964a85e314dcb1c82f1012d2d4e2d888d52c3e19c2582c5e72c851c662ad92e28d4f012c2cd802d0aba505229cc44506a232aa293c41d215110ee3db843a87b710bc15e830485d3092c0658102858f16942e48584851f0114359968683ab19143fc93ab0cfd06460ea8eff006e0c6c0ab8e3302a603f418e8ee90322) (q (ReplayFast.packedGroup 6 0x26644d980b5136a267c81f89b10702266c32d8307126540fe05a8197133226c41c0899b0cb6267c4da845b060e268205ac3a3136a26cc4cf910b207e264c05a844d297e564422d824f0982268205ad4f5136626d40cb8999133e09fc79b896b204e266c21283a30a36145c07e86e7016a20444d18f932752267205ac57f0ae6007cadb849308fe26540ce95ff016940fe0cb8999136a3cdc4af9069286e40fc4d254f5832e26644da89b3133e4ec44af9069286e40d2a5fc9b5133e11c44ca52c3b05e289291ecac714be119c5434a3b9332267c14189ac917b26644d8838513451f6e51d846f14c513ae256923d1eb5134628d85152dfd0fa628d851907865d9a0cbc4d1089a61343ed89b5032e4b0c19d83a30b0215cc28a8021002a145c1f480b31362268c4cd8383062e11047a18f3d1c8e3d1c761843700b2155c2cb8e8f1366231caf8842109d50fa6268844d032e0fa44da92c3060e268c4d087b71eb622f44bc983b0fa9134626880fd032e0fa44da92c3074615cc00a842b26f20c1c05988f7145a119c51444d1b09a36342685379b06a57da268c01b25860af41d183e9060a1f6c0cb9379002a204426897c89cf739ec4d14197a5860e8c1f48197136924ce3bf87b71341065e21783db0986006c0cb95b7290614320cbc19706721134246847f133e26843db877f1365065e2c0802113360c5c47b847d133e065c4d948f781fa5304a5f94f4832f11bc9d880fd12c2140c0a98481088223e44ca87d9037e065a1f4c9b504e20fa414c829b1366266c4cf846f12e50fa64da92c30fb6146c28b893307d223dc7c98810a6f31e8c4084f8f8e662cca47bc2711326268c4d689af083e1e047c788f712c25a2c4d943e98fb6613496182bd074614541f4967b00b23cf47b793791ecd0fa69618271136a1f6c28d851707d124cec2687db04e226d496182bd0746146c00d85790a2e547449980d32cf60fa64d683e91f26203a1f4c7810dfa26bc7c789b3127223dc1f489610f5924ce6c685810af224cc3d287a3294236acb0589b0aa3b1f6c408851b2586145c7c982712a3961363ed91b8a5871f6c40787db136a46e43d1801b0042005400f899d1362579c4d98779309a60f44d787f90e0a1ea44af8969126e24a4b1789ad258616f44d252c38a3614646c986870eea1954961584d8ef226c437e87a9134a259c2de894d0e69610e2de8734b07b146c28b961cab7f15fc2bc82070cfd512621387aaa78f109c20f8a8ca2171e143bc8a649fbb3f7406a4cbf89022652385c70b28912f3e15e967a93572a347ad8a7a8fb726ac3ed880b136d1f6e4d589b50e7a2f3c26086dd0db60e8c3d887db197e26bc4d6899d12121c2c88594488fb726ac2178beb003615e406a80d30fb615fc2bc880b0cf12f3e4d586dd101626dc9e38ad3158e2f3c53e53c78dba26ac40589b70f6226cc4d689a1097260dca2649ab87461d2439e89ab0b02145401080bf00b24c9a4d5d83d003615e44d189ab01aa0c1c4da983b1cf53d6e3db84ad08aa10e273dc9b3134210843d584ad08aa4f1a4d5c9a3307a1cf436e86db0746008400a801b003e26ac4da89af134a26cc4d6983b08421eac4af8937116a3d6c4ce82b9095e413cac183450a7e26a4af396f9132e08bca158e7b089a119cadf825a9eb70af41cc836f099226dc7ad89a0935726941d1984313461b6c4d7983d0a7e26d44d989a930761084b7c87ab132e25ac8138f951355611621084e9119a258c3d587790ef62b1ac21c5171e853c5e28a85171e323c5c2ab8f149eb711547ad583d84e21b7436d951d936a26bc4d989ad13461de421086910f56547435543a3b07a0dc44da83a313661de43d48967129a26944d8873b0b7a26aa1d1c58100420e8aa1bc51b0a2e0fb415882b3307e26744d789b71f221bf4a1b583f8a36145c15882b3133a3e4c4d7583d936a1d2c010801f002a006caf38999136226cc4d285bd1e6e259c4a683710e7560ee28d85150eee1e043bc86bd158960deb02895eb06b119c22a8a54b06712b422a84e2b05f284c2338a16930712f44c1582d8f021f526a9c2231aa5221601a8884a33f026c8cf553b805a54ea05dc4bb01754656072919485d30e6c1744af78f462bdaaf5c0330a494bfe35892fea49b164492645518b46154221dc4610875523e1cb948ea2b70dac8ad4d4380da57aa38ec0f91a850e661cc871c8187009c0614f9f804e3e7a978c55725e1466e181919aa5f3167c97c4073800201ca6a9c0b91aa5221619188848fd314bc3f4415d85f605722f4c5770bd1607ebc58eaea33f165c8cf48978376225ab36c0292cd948061929200918300ac46056c3b00e5b0ac01c05902155f4e2c080212f8f0e9418942818502287c5098285141d229650d8a4b1462229452d57b7935a269428f89a6aecb5d9455148a5882e2292bdac57f0af2082cb1a57af8042005400d801f13d20944af357ab8c9a1812bcdcaab0a3e2b1a556caa11592147c5565779949e147c52557759406147c4ff576b95321b6c50c57658a3e2ad2561cac30a3e2a9ab98c5150a325c863cb8604a5ef29740978aa293934bdc52d812913915c66553812f14c55c3e00f81a10afe067453e8abd0302282a38ec4d10e3a32fab85c49f00425802b7fc7950d79580e01080150f1a580ab77c5810af25b06261979aad7f) (ReplayFast.packedGroup 6 0x1ce614c86bc848b1084227940c84830f0c3c88774811f09144d18241011e1f9433289a70a3614643f187dd0e72267c20a87f5089e26841e284cb0eea265c3d389a9121a26ca3fac08f04821f9c07e47e58482023c4ca87e70e72267c23280fc8e73023c12087dd0fc61f9c28d851907861dd41fe934689072b24c078a748483023c00a8573048202c42bf85790906201c3fa82410906023c2b98015016202cc40389b7048a268c24f89b30f22127423987eb1326269c3d789a52c4d120e010801f002a006caf38245011e120c4cf83c30f2258b440a4483848a268c241808f002a15cc05980b1093e22f438ec44f01f909061208021003e005400d95e7048a0dc40478483133e0f0c3c8962d2405120e12289a31366108404793b112d6409c7ca8945132e26842658995046a11942734241848a268c241808f0e3a127c07e84830e3a09043f282230e7222f4047849f13421f0c2659137132e26b4258935d136522f64d089b1060e0df44ce4739889e1ce4120808f09061c7424f87eb0f7a26c404784830e3a127c19c8271089e1f9411189b7133e57ec24e8c6f1302261c4c98999111e409c20f945c8e3b091412096e1011e146c28a851912061c7485c89f50f22393445e49f584821f9411184831206146412296e1011e146c28a871d217203f4ae38021002a2054b16878d055229a447b8a3713ea12c49ae49f59456132c4fa4a6994ca118c51e4a3b8cb64ec43d5877d14b51fd63fa8a1f899619fa4daca7f08a229024d7c4b3095a29fa120c4830482023c4d780210b0258024d7c4830fca023c40395bf03cd173e28d8baa8483023c3f28483093e173c3c68e4d048224ce239862c8b9f023c241849f0672173c40389332c061fac3d78473136610844d7968b134a26da4d7cac9143e2a94c2089a5896660da4cdc307149924ce0478c6f0906127c19c82710b9e201c3f289330f8650bcc2549338446266c210893314be29d4564844f286a408cb0c499b94ca2b5453d8415089e2f52499c42104465a2c4af896b20d2409c4998a550cb60904537812d138524ce25684e5089e57ec534490393360e0c4d848bd81fa266c22889a08fcb120c04781e90b025c2a39cc08f0f22267a2e7c2451345120e24185cf17d646e46c645cf8042007c00a801b2bce173c12289a3132a1134047962d136e26cc2598fb30812269a2e7c7e5011d120e047857f003e5accb549303132a120c4cf85cf0f1e04bc4d345cf8afe146c28c85791205120e047857f0a3614642bc8791120509fe4b587ac848b023c8218021003e005400d808f048a269c3c7827f0812579c326899f04462b8c2e744098a2a1464302427f811e09144d3878f0e7226544998573002a02c42c080210906146c28c88bd08121dd41fa827e88130ff4204850c926715cc00a873901620914047857f0a3614642bc83710a16140460089a7132a1e3c45e8903a1aa1dd245ec57f003e1f0c3ee819d11391fd64db899f1342613c2e747d38f1e58b239cc08f048a269c32dc78f08e5173e9d889b288e7145428c86650c09092697b89e8848b0914167808f0ae6146c28a80150a32203440489b1136e46e44d984250efa4784c28899d13420f143e183070166266c12483810eea1e343c89603135a28ec7928f1d1c7a147c7638126849315fc2bc90d4848b179c0478999085e11cc404983d0b9e26c4b0591b913661df43d4895f12ce24dc834894d0cb626b43c6808f0042007c00a801b2bce2024b05851b0a2a14644d285bd1b2e364c39c8f690c4618b485c877506e2612c0a680590f86131412482452e0d196ec1e89af011e20244db904f07da1fd22e7c80d011d11ce047880d133210bc2f385810afe15cc28a8021002a006c2bc801f13625bbc23987270db2173cbdb89a52bce16f46b18f9d120618b2239c809011d0e8e26281492e0d09fe1ff850c832f10941599036811f065c4cc827f011e26d432d899d0746268c1bf899b060e26cc3bc8e7a874726cc4da8779032e266421287ab12be41a404783a30042005400d801f101626dcaf38b8b132e57ec4d0830713361f4c239844d08de26541228429133d1f4e3d88779084a1eac4b088f920623e845e8899f134e55344ca465b86f2268c40589b7136612f421287792e1a1eaa23ec651116109fe4da81971332023c01080150036007c4d984250f5a257c4b0896b20d223e48139437206a579c13f880b136e2e2c4cb847d2bf6268223ec9b5011e202c4db847d01fa2f4465f447d84e2065c28a844d08c228eca5f981d285d118621483dc84ff008400f80150036579c1388197133226cc21289b50746268c4098f95132e60cc4d0827f2b2211a4230899a84ff03f427393a9046a26744ca8307090e266c13f899e88c315cc00a87c9090a50bc0588338811f023c40b40b5853a1342047c0b508c211f400f857f091e0674adb808f0746140c4ca8ef11c8e06947614461816a196c214808f07ba0f8423082710eee2674a0c89b28cb702d4214808f016a065c28d8517133226d440789b3307e3e4c81a86e104e24b02230c1971331023e0cb8999136a02d40cb88bd08520e8c2bf8573002a006c4d8865b0702130c4cd938f091a4c1c4d6830701fa1e044d084610f6e2654bd7954d1f0a093c4d38997011e264c3348655084638043e98d9d05aa4b2c4bc40b5832e))) (q (q (ReplayFast.packedGroup 6 0x107421093c7082a288c56989d114ca10ec53d87b708aa139c46588f91f422aa490a8297053628f46018ac488771e8c28d85190f9240641f487970fe90eae40383ab09ce3e54274844d095e12b421d8a5313ee291423587c9285e276a21dc293100e0eac27384e9095e12b421d87ad12d224a42558beb0f46023c1ce84538a2e1a2c2ab855d1dda377cbda88b32d0d10eeb148a51060e29ea1d5c293119a24ec4b1888f0f5a10ec1498ac50a36145c1d58acb0db63e4c511874b0e922944810855d1e8d0eae22985592b0e0eaa229d34f0757288c04783ab0e9201641cc8a510572560c2ab8f468877201c46689630f5a2b4c4678929111e145c36b8acb0876114c9a786dd1445114e2ae85590e923c0a21dc08f0dba288c159962105c627442ae824d0d1a19644f84293952a0a4c540843b08a62a74210874f08e6201c54f879d17ae008400a801b003e60cc2738f9514da113423589fd0f9250bc4bf479d953e2a0454e8421011e160401080150036007c1118235045e25fc4fe84d302921eb44b59027306629b43e48791831a50bc110848901960c4a3a7ca81152a2a742108021002a006c00f88130e9e08d4117823712fe27f44e3849d0996296451d8a6d207625123a7caa109662a7421084e9119241a44668963153a1d3c3d54453852610ec2298a81152a2a742108807153e11cc3c887ad12be25ac45a90270fde1e744fe9433089a119cb188a588f3b0a4c540843b08a62a744038a9f08e610843d6895f116a052404782470f391fbe0478223045e27f40a4879daa9228641bf8379145e29241838f5b14d91e4654e8a9f1502108454a8a930caa53fc4b489290f2208bc7c389fc8f231a2454a44738c5a2a044038a9f0a361464239846708aa29645368797203111ce54a8a9d1502201c54f8779138e51244b5902712ce224411b8421011e146c28c942d195613944fe8a49095a428c536948f20320c1c3c9890288a72a0454a8aa109662a74409842108a611cc4e3823717b111ce54a8aa10afe15e42398a930e3b188433c4473884212cc01080150036007ca7f8fb312be25ac4bf9027286a08bc4fe84cb2f7e29b2229cbeb0afe15e4239871d08a6127452c844f143e29b2229c44d0afe15cc01080150036007c4bf866b08ca114c52c8a6d0f22393238ec44d0042005400d801f0cb658c44bf846514b111ce28d8021002a146400d801f0c5a1e3c68387750f8629b4229847312fd10ee149881508760a4c40b443b88760a4c5408a9515362a7421096e10a36008400a85190036007cb1690b90f1a1e4454b8a59276225844b588a1204e3e24517871d14da0c1c524837d28ca3e5423289fd099625fa21dc29315022a6c54e851b0a2a145c1e183c50ec203e452c8a6d06fa113c5248f9312e609c435e86de852710ec404843b101a1fbc21d808f0ae6008400a801b0af2007c2e589a105260f0c1fa83ff14b23bd428689c704a2264a149c43b15422a6c54e85810af21e744c08a490e561c1c1bd8377143228bcc1e8c6f1532296415c93b112be24dc83486c50ea20a4a4c0c43b0fde15e42b985cb153626844ce8997085e26024d0c08f0ae6005424b84950a06267e05b8b9c932f2a6c4ce843b0af215cc2e587ef011e146c00a85190036267a3cec43b15422a6c2bc85730b961fbc047851b002a146400d879d133a265c4cfd78b21720164a2f8981012a1424085499d8a36145c37e87031f222a624cbc42f0b02146c28c8579130242e4a508d4e9303130c54e808f28be14344e3824b084e1eb44fe895f20d256123cec43b15422a6c2bc85730b961e743f785810a36145428c8a490e561c1c6a78d4d217201647488981059e60f436f86a30f1a497435e82fb1bcd260654e8a9b011e145428b8a19303e4f74158842507f21014138850d1dea30bc12589c711162ee44fe47ef8fde023a21dc08f08761fbe1cd899688771fbc3fd87ef0af215cc40585cb0876292428b851b1f26260415e86e693030164b3d443b953e1fbc54e87791016131c04789811dea271ca24895f116a10ec286842f13332664373443b811e15fc01080150036007c125825113fa25fc0cc843b171229b24ccc51b0a2e0fe44cac7fb0da9260654f87ef153a1de44058a9b0af215cc2e584c7152a11342818981138e51244ca8961145e23e40a983771e8e1a143ec498193022a7c3f78a9d10162a6c2bc85730b96131c54a857f0a2e056c310814d130e2a4c33480831432195452c837b05623d047a2938d05062e9c02894ea93032a7c3f78a9d10162a6c2bc85730b96023c28d851713022a647c98a490c56094c4c38a1906f60ac45d380713006265ebe9808e93031fbc40585790ae6172c4c089870c55265601080150036007c9c7849314b2264e094897e930f023c1d4808d04a6600a4c0c6bf0fde202c37347ef8fde286454f8aa10f62260454c8a9d101e109438d87ad1492257c25e960493032a7c55087b1152a023c01080150036007c54e880f0ef20eb43d4895f12c241a447c870b171629244fe96c9049651ac286844d2bf62f44536848112fd1fbe54f8aa1059e260454d976b153a1de482087b1011e1c2c5c587ef149227f437e948e93031cc4407490d8a2a0cb49b34903953a286454b8a2f2026292438d86e4917b10843bc87ab12be41a4b4447f595521f9654e851f1589) (ReplayFast.packedGroup 6 0x145c55a8a5d1f1228d405587d50f6e1ed45398fe30912392c2ab8d5488fb23e43ec43bd845e32aa1d5c18d052e442c1498141100e065c28d85190756147c23e87992eca1f9463a90190caa1eb41de845288fb065c0a0818d052e0eac047847d12ee258c255812d276227441268371011e1b743a48a2306fe28f40558b9c89574f14532447d8282063414b8197075617bc3ec43aba2162fac40383710f46023c00a801b155210843d5896111f20eac36e874914360dfc51880ab173a51b412680948757442c28d85190f321dd43d787d4852f06341498beb02820b8c1d582972eca12ac55484210ef21eac4af896b116a409c7ad84530f9211f2255c2930fca1df421087ab12be25844b588b511f2409c7ad8fa108a61ebc23ec487285e5dd4239c22f2865114e537851f14e90a5e3d1851b0a321e5c80c87752e621ebc326829708423f3214bd7310c9a2b143c087d7052e25c2225d3c71c310eae17188070afe15cc33783ab0fca5cc455443ab8282201c171818d08421de43d5896b204e10842bf85730cde0a4cb9883a71f860eaa1d3c9e50a3e27aa171c7a308950a5e45a89aa831b0a4c0a08807032e1e8c5698abd08421eb44b3896112d623ac4509027031a1b5c566829705c629f425684e5044608d4117823713e6282c4e996f9156614fc1d38a6708971fe41f443a786e2023cb0c827125ae28941bf82d9147e158c05585b717390b8e40383710f46023c28d85190f9240641f4879314ce2aac097812d13e6274c1268d6d144a0dfc1bc8a3f060e294a14bc80706e21e8c0478581089a0a5c53e87c907d2299c2318465147e27cc18380ab14a60ce41bc900b14490a5e22795f5016a299a0c6c29317d6201c5698abd08421eb44b5902712c222844af87a30a361464563851f1556063453382438f2e5faa0c6c421100e0dc47c48a3f031a58641418a250486139425784ad14a60c1c53e4243811e088c11b8d6d13a506361dd89370842023c00d8579089a137c232844f13e629f43e48307285e294c50580d906f2289436d8acd05724bac82789d3068a0934740414197d60a4c0a08a8f0fa61d3c9b64141950a0a4c546879b032e023c3e78779052e2a1c28f944d1506257c4b0896912d6228447c8823028229ac1718c030f2e114c516844d2a3e112c8438243138a4eac4fd93c728964b2c16a8a16828324dc543851f15061de44c787310a36143c28c87c9203213343cb8a57083658ac5168307148e0504b0c8283142e0e3c3ea87d90db622643d98a8908fa0ae4386904e8283291c52b8a870a42147c2268471222227840c689fb0976023c51689e10156295c20d83bb0f360dc439880152a660b3c36d838f1512226415c92eb0102159c0a08132852f2a143bc87cf06e21e8c047851b0a321ea44b088f908e61f2480c83e90f26295c5418655025e27843ec844d08de12ac516419797d60a4c2bf85730a36146428b8297150a2a341d386d715121d3c54787790f52258447c847320321e4c54186690caa1b743a58a171e8215640cb44ab8156533a239ca8f0ef229ac1718453016a57d2229c7b71f4258cc541864d2e610e9e14b8a8505262a345f5808f0a361464543851f0ef62a0c3e98a8f289a25844b488f910460e9c3cb879d203229ac6018a2d09561134a8f96310486053c4e289fb142e01d49e3944a874f2a145f5851f15061f4ca2689691252258447c88a1151e1e8c0478a5705c611cc20d962b099a28b41d384528f3b2fac3e98a8f151a1dec542851b0a321e5c80c8a6b180628b422584abac6603f432c849913c1112e047801f089a547cb1880ab08965be4315447397d61f4c5478a850afe15e452b82e30f921334239844d08e244444f0818d13f619ec1168621138911ce20d962b145a03f424487d90cb22782171ca5714d64de476542978526146c28c82970446201c1718abb157a10843bc8473156a1eac28f896112d62a8c4509027306629cc80c879714ba119cb1593a9133628d2239cabb100e2af43bc842117d61e8c04784730f562a8c4b59027306629cc3e484cd07d22974233812d09c64ea412489cb0962293450080cb031a5852171c293100e0a5c11187a3011e146c28b822f046e0b8c50489d109a65be40a48ab109561b5c565853f0e961d2402c8b9d1e7e0884b6186851e8112ae1718297045e282411b89d1029208d44f88223011e552404785810a36008428b874b0e921b945ce8f9327690b8e14b8237045e08d41498beb100e088c3d1808f0a36146421087ad12ce2244255879d0fde134c3fc87750f2e1e4c3a5874900b22e740858071011e008400a862b26ee023415682a705c63c5c4eb80ab0501240e0a4862a8fdf15fc2bc867a8f3b5be431089ba89570a4c21087ad12d6409c4b4892912c223e44af8937052e08bc40384ab0dae1e743ca86232df2282c4ff8a0513f21954233868709c63e842ab83ed0ea21b1a3cecbeb0f46146c28c97ea89570a4c4038297045e0eae7c39774852f2fac1498297157610841d5847315461df43d5896b204e12aa3a7c78d2c5912ae27384e9100e12bc2568abd149a29cc2348307146911ce55d84210a3614643e98793157a40643bc8a730f5640ecc1943ab957610845f58ab50a3e1dec55187d3308a1eac1f684b1095e257c5008a4d126e5be438d8aaf201a2ada14bc8070756)) (q (ReplayFast.packedGroup 6 0x3bd400a801b03f9050605d8817098e15e42b985cb02460a4c04780150036050455d824905020e9477a89cb048611c44f497af032d090e18d83cb0d46023c28b8f59025a155c1218bb30156392a140ca3508de03f2124c3cb089a090c2408ecb14e5090e0a782488283048c3c280bb102e15e42b985cb0796090c567841b0f5a258445088f902821134280850307aa09c4140849313de053cb8c4281811e15cc28d801517562e743c980b7154e12048448a78828302ec1218acf0246106c3d689691046205c1e5814105021f6c07e42818526157405d84c7011e0e9477a89cf2896281c125850d073e2662121c0bb102e131c2bc85730b96048c3518293011e005400d85bd04860a047ac847108b611bc4f88a7b147a094405587c9060e0e941cf810d285e2c0404a42818b7a205c2bf8573003e14042818281092611fc337819d13e2196478581a31db50a060478573002a01645ce94fd016e07447868f7d1dba3a940f7927a84870a4c2de80bb102e15e42b985cb011e00540a085010a06090c23f8481133d090e091878501760a4c9d889611142106c2de8141089a0f5413888f9102e15e42b985cb0466261c1218493029e0a0453789e50cb2458a140c12f2112277a121c44d0796146c28b8bab0f261b9c7c993df114908ce40b8581004206342498316831b0f2c0a789c913ca04b44dc414f8afe0ef20a0c0bb102e131c2bc85730b96048c047801500363d64238845b08de05041d28ef5029e07f44ef414f8a36146480c87930c59050604785810a36008428c845720321e4c1898a3128be04b44de412381760a4c2b9851b0a3215e40918141098e172c1718a632216297453285bd0f52259c4b08969129a23e4494814f1eb20634514845f0e76295418e90190d6e3cb20c6c08f002a006c1d28ef5138206344ee81fd84a2065e055839f012a04320c6c65904661a320a7c14f092611fc4ee8a550cb22bd20a7c5030a0211340478573002a2e7405b87d509021edc52a41418176205a091c0bb0f46146c28b8ad115a6299c1f48123151e1fdc2108141089a053c7c9983d14a628941be93a9207658920a0c141029f1e5428d8bab05361b9a0a0c7a307d21fdc3e48a7d0a36145c36a83f9260e57d407e41238f460fa43e48a7d0f2a02ec5688ad30a36145c2148123089a405c9838271053628fc51286e708ba0e047c989f314a65534a9a8aaa824702ec5688293011e15cc00a8579157a172c2de8f590a02140c246848f133d02ee4058141031a048c23384550176299421d8a7a81770a4c0c681410246119c22a846b050211a40cb84df09b211344038731029e60d451484ab0f922e24a17830712be05f44fc8a43126e21ac1bc80bb25861b6c53082b903fa413c36e923c83fb2fa40fe414f97d61e8c28d8519050a090c0a742858f4614541f487c9303a0a74515414f8ef20a4cbb28453029e1954579414f94620c1c5258379029e286a140c7a30a3614644ee89df0f9240641f48797074d048e0c6829302820a5c8858123050210841d589e914ba0aec142939b19590ef63c98bb0850b583c2108beb0f46146c28c87af0f6e1dd45398793156a1eacb88828512d606ec51a902709ca0c1c2578a4c85770aec9d843ab82820a4c0c6829702460a04210857f0ae6201c337910b0e62143c28b87ad12be25844b4893711f224a41d5898b13ba08d432c942b19561a343eb83ed1486155c2dc87510f661ed485186c7115e3de21d5c2930282065c0c6829702460a0421087ad12d6409c4b088a10afe201c1b8808f1c5609c41d586590caa27945d8879313d63b347c489d90efe1edc4ef830713b612bc655844b04464b5c4dc43ab8f5a0aee23e8960850315fc2b988070cde145c55d89f114ca08d432c841511a23f0c2728a09095e5be45288ab10e362b2c29f84a31ea9048e0c68297221605040cb83710f46023c28d85190756048c55d8a65077610541408a7b0f9240642668793158a0fc415d83bd119a23244518e2b1f120a0c51e8a230fb2122418386db0c9a50bc5288acb1f1a282497589d087e30504403808f096212bc5048a5121461c6ca4786e4877b023c2c0802109ca112c111822f13a228240a48790850312b43db8281158a1f5415dc415011e25dc4bc88a3204e38ac272844b04e20a0c11189d125ae288a140cbeb0a36145428c87930eea60741388e2b104a25e4bd596328247063414b910b028210843d583ab031a0a5c8858beb0f46146c28a851912c223e409187930eea1ebcbd587d6824725ac813896111f2259c498814108420eac2f3818d052e442c1498807032e023c23e85210246297c3ea87510f6e1aac52a82bb050228a41ba8a432146523c23989f885771f242448307285e290c1de89f8824719444b088f9114238ac091931f246223544c8808f0a1e145c3ea87b30f6e22b453a870d146e0a041ba86db149e2b041cc853d1eba397a091c961114238ac01c88f912be24dc28790151f1209f43ea87530f661edc15d870d131a285436d8a7707e214fc29e854114e223ec31088210246270a1f8c96b204e257c80789372b060fc4710860b1386188453842bb8d4a09f401c83710e62145c14086db14721decac186c305761d245f480591d3d1dee4c4850f0a7e14f42a08a3311e22074310812313791c3624480fc8a4323e445081a1011e) (ReplayFast.packedGroup 6 0x160428d85190af20a5c5118a2714421e54bc586e70eea0b84408839b0e562844383829a85c31ebc5108371011e1f0c50a82e10736287450885bd13050b8625c8a0f06e2146c28b83b1142e3e4421084510dfa581c271429d811e146c28a83a910221e3417a86bc852f14540108015141e0a845118a1327ba289423782968493048c05d808f0b0214540108015059e0a849ee952d1021048e05d88150276146c091878d0a2a1af414c978b049202ec04785810ae6005400d85790a2e0e942e58059053a607c395945f121a418214ec08f074a146c28c8401080a1dd477a87dd081218b2124c0bb0492203a14dc5730af2145c8c3829c852f28945138a130f621dfa124c0bb102a15cc2bc85010b962682121c345033b00cc986413b82761d242bc813b0ae6172a09dc19d01760a4c28d85150a32145c09d878f0486092440a8beb19763fca124c2430276023c2b98015101a1ba436f815d085e0ea416096ef13420c142868251223e51b2121c2490486023a124c249033a04ec140c78f0a36145428c8ff2849304ec05d85810af22fac0ae872b17d60fd41e280bb0afe15e440a867f011e1604010831704960e42121c7a53092341a09dc0bb033a15fc2bc871d0275055620b82e0827702ec4098155053602ec409808f101e0eb439e805902aa16040108bcf2c8604ea0aac08f0afe15e4120413b8176204c047880f075a1cf402c8bcf085e1b6c5f58243033a15fc2b98015052e2e74286807105c602dc9c78bb10eb21ddc31588b302aa04ec12483ab050227444f8812914c90a063d4895f12d224dc8348823074e0a021d5c9bf148604a44ed42e380e2203c36d881317d6145428c81dd090218143ac87770c5622cc0aa813b04920b8c3d4895f12d224dc834882305020e9c5298b8b13ed0a0655f89d5050228321d3c909159a2e2c50242e395962b545288b9b14f50aee24080b6853b3e042ab8f7a8537005400d80952eb60a5a121c0bb0486203c0478813075a0a5c226858100420a6ca2f96431de90a6e2bf880f011e204c1d68015003615e404a842f0a1a131433f4297b006023a121c0bb102615fc2bc80bb011e0906125867e833b0a5c14980bb155a0674121874b2f361fd40478015003609043a48059021622f49b6944d12be258483488f917165dd4262829b089a451c839850c85371ec4c164241833a1d2405d82430fea0a4cbcd8779033a2ab4120874b0f520164047810b12be22d4834829b0f621b6c1778ac10e165de41b7967b09924db47ad8452853702ec12187f505265e6c3bc87a912be41a455687b1033a1b9438d9779097a1fca121c243052f02ec142c08f0afe15e4808867e84871fd4149819d101a4db4210976501762ab42bf85790c5a19fc1218235074e12742658a3b309e114a121c5171e0e155c3a48f0c84831cf40cec0bb155a1fd414985810af22b0c091819d26da1084259815d0dfa528439582410a3e5a2c4af896120d222843f887af0f7206342298a5b060e3e245184241896610845528b8d12be41a43f884830f5e0c1c0c68a3714be0e0c231940c833b048c05d85790ae6172c047858102ba1cac1cd89a128be18b20aec6e9307a1b7a091c80f0177048c05d815d0ae615e42e58243102e261c3164123824602ec2b9815d0f460a4c28d85190af2145c2e58817033a131c1208059048610bc4c386df165e3e4cc1e86fd0fee1dd43bb8797046618ac0388155050a2aec55c8a5d149a28044e5879b0f520eec20d895f12ce2ee44a687350e6e155c19e8e9e850b0a145678a6514122744c2184192896216c4a542858f52259c4b4894d1046610c4e78a070503109ca254249958a273455a8a03084e08b481c4243824602ec37442418176057440b812317c2023a119c2330ab2155c6fe42339bee15747b9419791661ba20aec15d0f7a048c05d87a3052615cc28d85190af2172c0cb819d0fa642e456187f52eca4ec42de89691eb224a4227846508a60e9ca179775045e1a2a0cec0bb0246146c28b8401132a1b7a0cbc15d0f461ef40c6812301760a4c28d851714be298c28f8a5b0fa603e41be86df1f26290a0aec7a30f7a06340ae880914ad063628d851904810576091829302ba1f4c404936c82bb0a4c05d81230ae615e41e287611012172c5428a6b15164db42de819c824702ec091815d031a2024545418d82461d3c1e280bb02ba29e43d187bd07d2298c0c6844f0465057605d818d02461d3c07c87a30f7a0fa43c685730a3614542bc8197070a0e0c2e5818302ba28a439c8a1282bb0a4c28b83ff08060f146bb8559197a08cc22783d102ba2852119c78d0a3614544b982710d79065e0cb829301760634091874f078a1e8c3de83e90f1a15cc2bc8a5714d64ec44b485cb150a24a42de819d150617bc343419d8a2a1464302865b0fce278422c8f58832f2024091418d82461d3c07c80bb159e1e3428d851510122a341c2838314461ce451e4141811a449a091c12301760a4c047857f0ae614542bc801f0b96205c0a08ad1157a16f40cb85030466124c23f89f30cde06340ce970f0f120e8a119cad3089a205c28185010af215cc2e5808f002a28fc5ce9031016e289424089870465065e263808f0b02146c01085191eb2065c22b90190f260c4c555945f025a274a0cbc08f074a3bd40cb81fd829e18b20cbc08f074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7222fcd190781117622584312b4e0b3cbef8ee888b31cc45a9444b88963bc222bc73108a72d4c950444b9e1e156c2db8eff00b23a0421dc6a7254110c63998f128853055c254441b85aa46d220bc6a3082b1494b0f88d4881719c495044099fa60b64353882924ba567c291440385b248621f8c02d0b2e156c2f7945687db1d0492843e99a3e0f064179768877b012c2cd802b20790e5e1a78397075b0e74c0f43ab83d60864a338eb4875316cc9e143a786d21bdc2c2858f008649bc7cb87c726950e960ab9622874718b4165862a87235cb4b4242e581ca37546ec42a38b624452135c2a5054609ac3cb877485c70efc1e0881885c32144b7542cd82ae5392113cb57045e08ac1138b5885971e4c8d842bb8c6a38d2156c32f1fe904e606e8bcc826b0f44b75828c800704e40018134853b015c2cf935500064cea14dd0ff02110a5635e8bf30b1a47ac89985fb0cd50a4e00a82c50596008a142c55b1fa10a062c685b30c0509fe9bb862a84cf4b348c4425384a606948384253a0fe3ad2128c0610599063622081cd02bb5a7418c414f820655ba09dc319090a0c4a05dc4852c6102d623380b4816f1cf488e408f8902205a041c1dd2bfd00862ad8db2803f165c8e894d4803744f475a4015803e145405f80b70ae634042bc85cb0036005404786230c5a205c0a6843104a605ec05b85730af2172c680801b002a203c28b86230ffe18b440b8677011e146c0468b030af2023c12984310b0200840418501160204ec18c4083811e160401097c70a19006e05d80b7003e145414a924719e1005605b801508f21e34311862d029a5f5c2bf8579102a19fc21884c5165d005628c851b21721d6c3de80b7011e145400a801b0c4618b440a814d309610c4129808328be131428683a9074a0b949b340bb816e15cc2bc8a9304ce02ec54e877d0b96094423c814f2c5a1f0c550985114d9053e54a80b7152615fc2b98a9f0cd219540a740bb953a1ddc3d48267016e2a4c05d875b0ec2007c047851b0a2a008400a85190fc61e3485c818d152e2964097812d13c6271c7c68a2f05525afa05dc967126202dc549808f0afe15cc54f8669017611340ae8a59025e04b423789e3138e3e34517415d8eee007c3ca8a970d5a09c4acd86e88177007c05b8a9f12c21ddc54985f50caa2a5205bc01f016e02ec3bb878f0f261e5c54f8a9d152e296420d87ab12ce258449888f90d5a1aa41e887510fa902ee0ae825104fe145428c84792f5602ea11ec4270f5905762b985790b9502ee05d814f803e14547b540bb8fba02dc54f857f1762146c28c8a9d102e203c9f9901914b24b8c53640b7850a145c00f8515016e15cc2bc91871ebe357413f85e70afe146c28c847901763be43fc867f101e20540f587cf21721f7426b8f4f1ec20704342891b047902ee00f85170a2a02dc6ae8579011e15fc0a7829b0fa602ea0a7c01f0a2e145405b8d5d04fe5a1c181815d0502053a05bc5730af20a4c2e5801f0a2a0a7405b8cf12d0e0a5205bc6e90f26188413f80b708f10a762b985790526172c047808d003e145414e4293803e15cc28a85790b960a4c14ecdf30ab63d9a14dc27f0ae615e42e5829508f20a5e3fc880e852b007c28a851710ba358a149c51b0a2a005400d809521ca0c0c14286bd02bb007c2b985790b9609fc047857f0a2a057436f9175052644343fd867f098a092c6788f9c8527100c14042858f1e1e4c8ba815c829f023c739814e84ff145428c87590c0a099c28a8517003e35843d187a50f4e023cb70880f1a0e196c3f3825313ce35440dc8d1c84cf2a6c00f85810a2a15e43d287a329422a6455087031ae9094600f85152cdd09262cb93a727ca151a120c597123e17020fec02d175d04ee2b9801504cd048e6e58e011bae5fe46e340bb8482205205bc57f0af21fe433c40b58f0a38aca5687d4803f023c2b98015003604ec091874b003e1b743a480bb016a02dc04a8249093a267a05bc13b02461d2c00f80bb016a1e343a4808f0ae60054a3680b7093a24ca05dc1fd01760926091813b0dba5a1a05dc1fd024604ec3a5801f0a361e343a48beb01760a4c28c851719761dd43ee8409050907f6091813b0e96007c3c686dd0b9e1d2404791311739007e2b98579230e02ec09d81fd0492023c2b9801500362e74c018095003e09442608ef504cf11fc15d42518176204a00fc08f017604ec0fe98030492005400d8095173a01642c08021062e02ec09d81fd011e02ac409801f0746612a0fec08f1026094c12881fc8493048c36e813a824702ec407812300421604124978b02761e3428d8519002a099cbc98fbe84cf092428a93dc849302ec407813b0a36092428a8bbc8493092409180bb05f6205404785730af2172c02c946d2d4e042a124c37101f2048c09d80bb0a36146428b829d052e09243ca84d12f161b9c13887750f5e099c40883b10f863e4437e8295084a09fc81388932f9e0a6c1f68a91148226d4293429b884a5f3c1f6890e852b2b545468a3d14f626bc22887f120d6149a133c13b052e09243ca837101f2146c28c80bb053a5e2c3ba87af09a209c43738293011e160400a801b0af2007c28b839b0e561b5420582ad01060254133829515aa29444e88707130601d42ab8df884cf109413397ce852f02ec09d829d06e203e40918293011e) (q (ReplayFast.packedGroup 6 0x16c4323895d0e7a1fec8ba910d04360854b6c854922420aac89845498dee1cac9ee945f2335120e2cd85c311fe235c241448189023c1c25e8f0f01fa06442c7803b105e43bc8b594c30d461ad435785e70a92210c9e08fb7219e07ac19d8d3324de17e497745499106020477481c7218912f61d38e8089030e9c25e8f07074e3a042188eff0aae1204b52454191fe23f40408faf0a3304dc0038fda890323fc47e88d71f5e433c24044bd9e1212f478241b58a3206d4234c82f08d1148669283c0836b14641d381b51dda39d477585570dee1cf497c41b58a320e9c7878f071d6a14840da8efe8a7b07ac19d92d08a371bdc089925e836b155c37b8191036a146c293c73125f1146e2ab873d0a35148673b8e790aae3d5a28dcc5b01562f9228cc50f1de2145e1d38f070a2b10c475a8f0f0c6a3c4c74090cf068a210c424911910c6427c07e8191036a0e2ca6185e70cc21154912450f9de2138e78483a71e0e3c4c77f84ab1d011366267905306dd13463e58316899b4a2491a44bd9dfa39fc78884aba19e4fd4ac443a78d7612ac25e858f074e12a47fa43a781be12ac25e80db002a32bc2c785b5105e0e9a25ec4ab22aa037c2db80591ba512ae25580df097a3fd4197832d1bae3bc42188ee900ba03f4021858f22d6024404986dd2d4213261e88b26897b16dc25c84a11dfd12e606f8dd68967020444192668957037c06d8dd680cb0d7c2da80d721920064a5d80650e820bb49de83b689530cbc0ca44938c020f92120c0510c76234c1209290885300ac028851311fa0b8c47e849311be1e7cb33424183d6181c060905128b106ae67583c082ff1e94b8a4125866a53f206fc241024a037c2148f070b2e156c03885b71c6605fc78984a9020a3a040938eff0356436c4bd883502b6237ca2c85fd25a506ae719831b064653e4bc280fd08820b3c75a81ab26c512a60bf8f131c6600ac02885970ab612a477f84ab27ee436a255c0150b1a16d4719831b064653e4896910701fa11040f5862f20b63ad2254c17f1e2616d471983572cce1afc7f2435791c24874472417f9c6600ac028855b00e216dc15a81051d024b6441b90db2442464c18d80fd02fe1cc4b0f88290a025e0c03d417f813600ac028851312ea569c47e890704e63ebc41093c1021e05fcaf48eb4848304942148f07105e38cc69682411e260d5439642419e1e156c2db82b51d0233f496c4125824a4dfc12041258482037c2148f07024a1d046968356891f00ac47f88fd1202235c83a85250a92148a092c5b71e260ad4740809d1dfe00ac02885970ab6144c24785c32c3e20a446a807b00f2149429182cf0d4609dc092975f001a1afc4709666891f027401580510b2e156c28988ff11fa240446b8faf11be0b8c83a8fb72782599ca2c807b057212ec0a2879f05b60fcc2b389151282123c38488ad09471764304448f9e02255c2924395813a00ac2cb855b0a2623fc47e8faf11be587c7db93c12cce5164ad383470e120d240a282db091d0906417824108d20e52249c09d005601442cb855b0a2623fc47e89011f5e237c83a8fb72782599ca2c807b057212ec0a282db1102159c43689410d8a1a54458863503f50e5612080430b1e3c1c21480df09261cc401580510ab620bc2db8d2d1e260ad4740961f105201ec03c82cf02b649bc373862b303e1dac3ad87691f220b1414993d702a10906783842901be124c39883710ab620bc12086fd1dfe34b425186a30d763a0488692f90e5a0e543909542894700ac02885970ab61494a7588d511ba237c419966728b247a403d42419e0e10a406f84930e6200ac02885970ab6144c2db8f0f1dfe3c4c15a8e81013a587c120882911aa01ec2928523059e1a8c32786e10d7e599c47088e51162212c3808fb6892700ac66095a70d7e0b3c16982db09261d0437344938ab6165c4ba88fd11be5164028890120ea01e409f8faf11fe33043cf85130d763a046938f0f1e2602747db93c10e120d24247c8b1110218d4c05448d9e1e120e9508efe89034a84780446b8b0645c4307867881bf037c21491ff1dd1105e0288faf11be538cb67966681bf3bfc06f84291e0e156c2db8417056a049c71944179dd23acc21443b38ab609021c8c63b1f7216c486a43578b22120206fceff005a3c1c21483911dd2156c2db80df056a3a0420b907681bf3c1c2148ee9072250f417a802d0e620dc4028855b105e34cc6978d3101be3a0c83b86a329d6149492e842311aa3ebcaad94e281bf0ccc06f85b327920ecc1ab83b887233ba417a8eff0ab6165c01683908897165c2ad968528ae5a9466095a70d221e1c48082b320ea2234211953a88533bc42258f0700a2156c2db84290322120c719871925e6436c774837b106a3ebca71916508d5120e2258591085234b42188731090320bc7dc44299e0e591478384290896120424191651c4910a62ad8027085112168fd8b4100861ae47ff44839e0e112c9bf84819dfe11f62cb855b0e4911c60e1922088df5a14a2b87871271112e783844b08de11c477844798d7e1b9a238c7191c6511be77880510b2e156c2db8e331dd2064401392f32d62436c167837b0e6220d47d794e307a611ae740845d80b23bfa225cf0708961174778802b105e0b64ad3843108d334b4bb4445d9de23c1c014845d089601c42db845f21ee) (ReplayFast.packedGroup 6 0x156c0158f491ed60b647d4858f29ee3e0c0f785fb1dc11e5622e882f1d523dac2c780431b3e1e4693785b30b09117600d8b3708b91e266e38725856a381222ec01b08ba0dc4392877e8f034eec1168b4e8e4b155c02b87812d4a165c70087510e491dfe35d8ea88efb3e0c15a8ea888bb2cdc22e46c7a8c223f446f8faf11fe235c2db80590aae165c289876900721a9429186c7013a015c7db95b90ce65444171894f0f3e0ae47e289130c6624f4458871d8dde1b12363cdc70d8e3a3a22ec45d1e621e04b5287310efa00e437e855716a638047a495770a4a0a14acf882888bb16dc02c871d0aae1df402b85970f025a949d3845d2c8e1dfc4158829045a235c7d788df2c3e53acbcf95768f031d3c700477f807253dc16c8f488efb16dc02c8ea88ef700449e947698aae518401c967e8e43056c39047519f5e237cb0f8fb72b7219cca8882b928391d3e028855716691ce6b0f88288e6b587c392c829128d1c861e880028e3b3ccc78d84ab1d091c6e1b483128e1b00ac385c16311e91c1e2ad80510e072cd469546e18c422d1a363cd2b27d60a12361c7332c89181601d80db21f5138ea3088fd11be3ebc2ab805717c63edc33984e32a2112e65e380ab1641125604f93da88bb380c3998de28037006c78343ab86020c9401e915304d256bc0639665291a526c30293770d5a5d2436b8250853716c42c24153892a5e52069c5b300ba20bc2db82cf06060bbc1c4936906760a6c069401b8756006c3a0815309720c04bc582e5807e20bc7cc82e481bf0c6c19194f922be037c07e42e586aa430206fc43f0032117200dc15309720eac180909902a612e41d580df0b6e0b947408e6f1e1e34b400d8301007e20bc77480310d86029441a88391f5e21447db833b0e961b9cc0f83f9080a0a4ca46810f02b6071409883d12ec603f2361c1530972006c1d58ee91a5a0c0401f882f064603f436190b529351b0e25c8ee900360c8c07e831b075634b418097610d5b0c041ce834f1d5d0eae1d58ef08d5316c4301465183d60cec6ac43ab8036055c32883ab02a6037c01780a5106a3ebc6eb8e81007e4f040f5882f1a5a3e642d8927d27851a3639580cb252d117e10f821d08bd1a1e8998602892b45d4886849506711946778815301be006c1d58dd700ba00fc2da882f1a5a1944774936105f61bcc8ad90e502e6596431088031bd11946417803f1a5a3e6402e81570b6a4c64328866f8e6220fcb6c865ba6ee59641ec88b28ca320f484f906487573bc400d83ab02a6037c7898dd71cde3c3c740864fa196433a00ac01528a1182e00a9008858f00541634605802a320a0a3c015028d180e00a91068bf7005499545f5802a1f022ecc01524d5161600a93908a2f00549a64515802a3f6224dc0150b09008e00a802288631ae469b43ab8036054c06f8dd7075601747378f0f0d720bec872936102b6179c5898ba087573bc4737805d007e20bc6968ee908623c3c98c88351f5a16cc1d580d906760d941b08fef059e596205dc6b90de60bec7da967922d6422c57493510aea15dcb1880bb085a126c86f817310061f32249c43f06ca0c52241c82f0b6e4da45c142f185e600f4178415381be16dc00d81530a2e3bfa22ec30122be004c87441538036120c2db8ef11dfe054c22e82cd0aae6054a548e812b2e207a241ceff0906006c28a84928a2f375c250912e8a2b50f42ab80df0b6e0b9409344938b6e01647788e8103225b7a00dc01b1c65120e77f84830036124c71944839dfe006c2db8e3309061284a9f95451d01120e06f801b1dd2373c6e8831d090512f6acd97b08927037c6eb84878aae45fa241c5971b9e374c6d7855700725ac4b6f96230e6236f4b798dd887d30cd416182f33056121c89841b5860217d200dc01b036a037c2c893831bad0f8e1f28b20836b06d49bf801a874f1ccc1f441b59e0e005400d859107c606d4778401b8036120c92783a6890355ec234c49316410e9e00d84831fea0cbc2418469074e3bb424184b90902145a1d3c01b09063fd419783a708d2120a1d3c48309720e9c77884810a29120e25c8483097a3c1c2ec8efe8beb3f2404980972afa521a2eccf0f0aae4e0c2e7c5710aea102a2dcc73108a5120e2418f068a1f191cbd044838a1e12f47878eff0aae115c2414581a8ae1cc42b944ab8b3612aa2bfc6a32df5006e00d80f10971006e00d8ef08a4352e4a5e87dd208e19aa1f4c345284d006e00d83a70b6e042c73783e91e0d146e1f295cf0bfe18b222fc8b321d10fa600a801b036a16441f1c6f724d506d62c084bc8037006c77841ab8aae5d3a00dc1b500360f8c0d583e90a4244f475a832f0dee166c289805721de15fc22f43e39e0e44f425e83e30e624c8477f44538dee4be21f1cf0f1d6a18d425e80570b36114c23b833b284e155c1f1851a88a70cbc37b8eb500ae144c2cd85b90aae114a2dcc59b0b86509c47f833b10c648a48de44e3aaa20cf44a9904e8037138c783801b1e1e12f4784863500ae144c04e90ef1e26433c42188b10dd63ba4197857e8b0310c42c08faf11fa5a9477f4581a19e3c4a2bfc0351ded114e77b80351dcd06d677881b5074e16dc085848108a6152600a858f265506ae1d381aa88a73c3c25e8f070a921cc477f855708a515e647e8faf2b4515ce2ab8b528a9320bc24185571a3a))) (q (ReplayFast.packedGroup 6 0x38f405c85b706e204240dd849302b30dc447b833902b1124ea0f8e690d0a45d4886845f892e2baa14fc441064e560418b86ad1f91087602e8da903d6572c10e821f116642ec0ad829f047504662da805d01ca20bc2db864704322e0c86c864b06d604621cbc05d01ca181219acafd1c2a008c8e2826d26d10b0e048801b1c22399471e82c31cae0e5c19a8e6882b303f40f484df07a22e8c2308b9e823359649bb88b30c2e04640ac43358036399471e83351b7220bc02e8da9007e339c22f43979cca38f41618e57066a36e40728e47007e01743428ce7105e1ccc9098905213e0e5c24985bf0ae215d42bb8fdd0b8a0c6c0728e4700ba339c302c82f01a60864b8291c48b8b1104ac08317019652aa2dfc441007e339c8b585330d6a192410c85b30c16177c0cf44938d0a484c483887b120a427c39988f701fa070426f957f047e0b3c1d9c15b21750e5e7328e3d1cae0cd46dc80e51c8e1a1490988ff120a427c43191190e6600fc2cb85131c461254b7386eb0bce14cc1cb83b306360394723805d19ce20bc06990bb02e205e4a338e1503d647121d9c05d19ce124c869882f0cb50e5e7328e2303521a1447b833903ca2ea219ac6850e190b0e34285b709421b1c6dc82b51cd21d041d9427581e20b0a048c275072e006c04883350b7e171400d86e10c0a530c2f3858f0d0a00ec2cb882f0376191c37d88431f5e446404088fd0cc6419c3e78731052e03c41808d29012e1c8407e42979a960a5c93746fb8b1e45ac35a94c300764f047db81eb06764e0c2c78d4b0f6518168318ec28b8b20bc30285c48dc31a14729871c8c0b20bc2c7916b0d5e1ad430294c30bce1a8c398803b0df61da435a882f27823edc0f5833b0dc23d4c0f5858f105e1ece93785f913091bee351941f1b56192437d87699086020444187b28df7507c6d581bb0b1e3edc1bd837706fa44f407e83d1000a221c93788c30df61fe422497730f99181634294c30bce1c74a0f86048e3b46249ca96e68c0b163c30245c5a83e1a142cb90670b8a23fc04088830b1e45aca6186a30d5e1ad42f387b30c091b86a6286488c0b3b9468982788b7f0cd4048801b04ea1a141cb8597105e3504a6185e70b7e3c7407883012cae400404b806120c606840e8815b01fa119c83387312ed2607a233c8ff120e4464040887b0cc6000c233823e8b7f163c02b8597283e3cd4bf385fb1d75138e38e85be866b006c13a80910c0a015c1cb859709c61b8438e8f3d01e25f9c767876905870cd40e882c28ed31a1407e83d10132573c591471d80ae1a142ab876900725184be5824911fe23f40f888d71f5e237c2918fb72a225c0cb1746e18d0a01c42cb906711fa241c7d7887b1f6e56e42df80bf1ad635bc79e80f1060206ec5849105047e056c04c45bf8b2e419c47e8faf2b723edc46f8057013a1a1428985570ed200e4124907d2a221a94171879f0572253c7e289130c6624f438e85be89c7006c30280570b2e507c37087310f6a138cbf38ecf227a165c02b97e71d9e0dc4417864712ba45d4886821b27ba451c8cd44e3a83e155c3b4803928c223fc27193ce8f6b2cdc7b746e1a83e165c83388fd1f5e3edc19d86e1017e3dbc3d7c6f716551b86a0f86850aae1da401c84e320f9181659b8f24812309d41cb882f0f5e0244302445d865e03f2048c58f00361a14048845d27063a3a22ec01b0d0a024467d882f08ba1cccbb48eac8123530c2c7916b0076036c02e917901221b64370445da986179c2c7916b0d461a142cb906708ba23fc88c808111065b9c73887b3826a44f407e46058b1e3a1c6a0916b01ca530c3028f1d08ba1ccc79a47af84ea0e5c00d87af166e1ec674d80e51e791ebe00d87af166e455474d47af8b6e1e44399859720ce241484f87af166e3a6c05f80db22f22c54167832f2afe03f23d7c82f06361ebc2b88b3700763a6c6b891828f5f44fc3d5cb371d351e4675684a11edd0f0674384a11e4909d61cb801b04ea0f0213cc5b10c0616147ef4275905e3cc43c88275270a3d2213acd9f04ea1ccc13c4275a986179c6cf827504f35da47c14135806a0c7409a4275a19e0d1442188490102427c2b580fd227a3b840d18035250a044c09b827504f22f4a3c8c03b1ed6155c01c87911e9203c4180879b11fe23f446b88df0a4a19cc35193328f370c042ab8d9f0b2e170c398949b09eb13d486847919ed6155c2558f830dee149c7b584ab0a7f155c01c85972d4a4accb42959f11f90f061e08396851b002c146445d8076036c02e917901221b6436e862116a22cfc29f8b48878300ec4178d9f1d52036c02e85b31fb90e5e00d845d07821e443cd83968f3b010c2c7926f29861bec0c54397905e006c6f98ccb0b1e010c3ce85491c0a507c6f28329249e49bc37d8449072e0c523cec0570b2e5f9c6e5479b80ae5fba112cd2b11fa3ebc7db88df2cce0ae43cf855b0b2e5164480907511fe44649f881f103e6015c04e86850a2600aca4e933105c60b6c11289168f330d7c0bf45438f3e1e842a14791803611741e087071be6371c41780430b1e332c3c8479599965da21e0c45d00361e5479887990782380209ac1b902691b8e2d894a321a90f064178f6b0b1e010c3718f831b3e0f02371c55b0e96367c02b926f0eb61fe440a89470a0240cc41480fd2c3e1b8a3ccce010b2e) (q (ReplayFast.packedGroup 6 0x20c048846b167636e23c0c083012211ac732439ba21a0e6c39646c78dee55c22bcc731249511ae877801b0f0211ac02b85970d8e15e42ab97e71d9e15e42ab80bf05f6015c2cb95a3108a238c37386bf0a96181c3cdc647252115e62cb857927d91b1e36387038aae156c6f946c780ae1c0c3cd446b905e43bc6cf8f6b0aae16c43638e0105f61cf43fd917525f21ba43c6846a8d8f1b1c7b54781a1de43dc00d882f0f563aa487785b71ed6367c24b8f5d066640aa24bc0591ed502460488083092e1e0400d8e691cca3844a0f91ff1c8d1e060418091092e006c7328b371cad125e87784970f02006c2cb87b50f362cdc74d8057283e3cf419980f12fce3b3c13a82f08f372cdc6f94781892e01044178f831d523dac70084ab1e9203c43cd8ff111fa15dc7d7958a892f006c02897ef0f62006c7548f6b0956125c7a487810f671a8c83b47b180363e0c34284971edd02d605a90ba83bb077472b4769805a156c2cb95a7056611ba32ec0591edd09268458095016b42c4b1891908123020c0488e6504921da4022801b0d0a09c42db86b91cd236e415a805d05f6391c84580952426179c0ad88ff120e06ec88c808110f608fc32e8663000618cc05a47698036020c04887071cc9092604180911cae020c0488e65166e006a048c091049216cc877882f1ae243c46f94249a1de01442ad859700363dac9f6890120ea2c1a048c5b70036024434280b90efa0162048c5b70036125c37040838036024404182490c091d462c685fd2a0a14cc35a80110e1b4cfcb40453f8b1a1bea124c249105e38f429f85971cae38447378db90ab600ac0b19059280114fe2da859719ce395c2c685fd1cde54146dc85330d5e1ad42ad805100222c1c89988292882237c38691708493155c37e882f0b6e38f401c863b0b6243543a78e110ce214fc29287310d4609246dc910d11a64fa42628617032d1d3e2da863b21aa016439cc35f0e591cd62c685fd2a0a14cc68097f68cb716cc18182ef26d24714b1a8e148c0b196c30280830122006c4178ce71c7a395c2c685fd1cde54146dc85330d6a156c01580110026058c9c594e11c460cec99f93d70b75196e3028083003639a471e865b095610546dc97971c8d181600d8091010638f439a8e110c0a39bc72b46058c7616cc86a882f0b6e39a46dc8e57056a156c028858d0bfa541472385330d5e181400897ed01f91cd62db8e1103bb0774734408381221a94041471d8f6237ca386d4ed28b11c2e06d90a08df718ec30146c78dfa0922352c59109931bdc2ec424980ae155c4a38163105620a4a7588d72b3e52ba041c0910036020c12484c90e39171e07e83e50372510a264c59104f61324386803b0b8e4e0c39245c78e660d148678849213e15ac82e80fc8993015c2cb855b00564e2c4a38163105620a483a94010102587c48081eb0b8e08a425c81d30c764a34952819889734dfc767427ba6fe3c92124c083003609242c884c909724e0c32d84150072155c2c8863b0d4a5f7407e83d103721b1cb0f884d117e235429185e7251a4d946e587cf02264a14be2827b046e11ea363c5570b2e4accb5285e711fa4a347d791891b951a962ab97cb274e07bc47f86a51b9512e600d80830492132432d84150d4600e425585570b2220bc6f2803b0c765f7436387312c3e12e446a80b32aca148a363c5570b2e4accb5285e711fa4a347d791891d851a9646b91ec8cb7155c02b874f0e6a5a92264c4ab0b223c7422e93831bb5117601b84ab0aae015c4a38739089509262ab863b1e6a092429f87312fba03f41e8845d1c0a5f6c25c8b21099203c47a6445d8aae015c2cb894708ba1d4441444b981fa0f440dc97db0971132659880fd0a36487a22ec55700ae1e044a386a71052567cabb44158072155c20a865a8493155c02b80392f964e9c12481f111fe23f446b8faf11be148c2928fb72a221a9415c894f12a61b120eec2b500b1020e2c8801b0b6e1b1c04186fb0e161c7415a87250e6611743868e6f01b602fc8e581dd22f203f4acd84c888bb1c9438e855b00a2181422e4725a6fe3cf2302d80d105a181238ed37f1edd1bee18d85b70d8e16442cb855729020ca41978ead1d1e03f4ac4873309be23fc48292b30cb6452484f85e72bc60a0c0dc972908f51b8625086e0810716dc363859100361bec385913f0e1a156c02886bb26fe16442db8f6f1e7a3e3c4a382d91062427caf1863b010603f2386d37f1be51c2e9bf8e9a8df716dc36385910036155ca4086fb1b8e4e0c5988e8f01fa137c1e8831d18b2118462b46fb8aae01444a3882b0102235cabb85e72d9a4a3407e88c11ce11b8639280588d8f3a1c79a937f056a0164792465b8b2e155c01c96848c0b1ccc16c95e289c718ec2d9849a892f00b438544938b2617ea172c44103da54ba161c6a317f108961938441251d024616180910036399471e84e31cae125c2498e47003638f473282251b72339c17245c586aa535c01f8f990e820a8c40085bf82e6422c2d8872926961b4440296da892f006c7328e3d044a36e42498e47060200fc673882f092e388c0f6829f1cca03f40e08e3d044a36e424b8e230d0a165c2df90670e621ba435a83e503d22f222dfc64701fa23fc47e80811f5e4f040f581e9006a0f440cc810f235a1dea24bc0570b2e5f9a249c01b1cca) (ReplayFast.packedGroup 6 0x4954130411f8f2a3812056c0a10a7602440b38ecf04c2059c29d83dd00df03d47f88577015a0ccc02086bb04d24824954834f0ed61d6c17a9131210e0f841fd811f004659e403743dda3be37cc028802906521aec74d85130c6a044c0d780f507ba56840eb8013284a15dc74a8317067610dc7db8fab24490f7605f8f2501fa5ad41e883dd1616142c40a8b1f1712114458e426184c2059c050853b0122129c8778f3c894f129c8778ece894f43bc2538e9b01ba43dcc158f6f086e544ca699224894f06bc08986350b2e015c1d395dd24bd1206a01956288ef206c4a086c488a71a1400d43e3806a071c18e83d1050e0c741e8926684c3059c050853b0122098479e8ec31e3a0f8c22980fd02723a3a229c44d07a2114c06e8e8e87c73c741f180fd08d3075ca4243e3806a06bc089844d07a2114ca6185e70c0204dc1f2884d178e237c1268279a4925442130c261014214ec048816707c609e40778bcd2f9a3a1c1e6c58f079911661e880fc84f309e474380430b1e530c30085f9030635048c683a884f309e406e813901fa0f44229c469298509e62c794c31f2e1804357818319f61f2483a82791202544c75643e387c656f474d43e39e4a3a6c1f195132e563dba1f1c90120ea0a146f9433787a212cc415426182ce098419b43cd81fa45ac1e886b507c50cde7678057074e060c68997691dc9098602b83a7014214ec048833700860f340778bcd030603f41308f351b560f440b68b2107ee0f72130c3cd01de2f3402186f708a6210c4708fb70ce60cec35f826088a718d40d780fd2232218c912957b0902179ca3443cd80ae0e9c229882b0799114e02b83a70b2e144c4318495244a1eec1df8829079b0f3479a949f1c090f360c18795293e3504bb443bf9f5e237c7db8673067a1a54362893b11e50cde0b38057074e02fc2298f6e84c737cc05f8f251ede527c2d886f7272d0986a9b85b10e5e1e8c402816c82cf028429d8167012107ee9e08fb70ce6544425d82b9028a07eca0d886c82cf0984131833701ea0ccc7f88ee10ae215d41df8e010efe014401b8113013e0dc42898bc32aee14942f991d11052539c03d81670a8a0abc00643bf806e03d47f885750ae2010419985b709420bcc75486710a4a1a8c8b792b6866f098c28e85b7066e01647a48ea90f621da42dc8f82866f098c1308041030616dc02c8e011e92367c75480ef09563e0c23b836702d9098e13080410306098c07a83332b4203f419b802d25423d5c5e1835b1ce10cde07a8ff10aea15c402095a101fa16dc9508f5711aa372c25091d11ce10ade46a88df2cce00b402888dd106601ec15994e70b2e516409f86a72c3e5072131c2610b2e16dc02c82631d860efc73880370bde12aca2b84591dc9098e31a8037254217bc08981af1eae235446d80fd1f5a214c7f081d7066e489409b84a70cc1098615b8ee104c203d415b83cd013e044c3bf851300a23cc424796a5005a0ca45e195770a4a1514006825f04ee01ec93b88292c3e3e0a130c2b71dc20f3402882b70446144c04f81131e923cc424793a7005a01442cb8fd305b2544c41493730d12237c1318261124e60c42a342b7879a00b40288597056e03d495085ef11ba515c419873100f60b3c19493f88a8b210c47088ff2f665a9215bc3cd056e16dc95088dd1066016475d8e71293e3b0a15bc02d00a2165c289809f254217bc08981af2d6e49cc46a88db11ba515c95d8fad11be0b8c42988330d3248942a385451aae1eec25b879f0dfe0adc09f81670ace1bc21e6c3cd0b021f968ef8e008b030f3407a81830b2e00dc95085ef11aa515c7d7858106b61f940ba8e712f1e49123f2c73111aa36ecb0f8b531b99160628584f2879b165c1e68de501de3fec7a485811cd600dc95085ef11aa515cb0f873116a63b122c0cf5709e6140c07e43cd8b6e01641e68dc71d521f9473843cd879a3b8425585971dca0efc01b85ef0b010f361e6803b01de1f94798959924ae03f4acd97988fcb05d407796b71eae07ac12a81d701f90f3670084ab0b2e00dc95085ef28ae1cc45a98e04877f4a84770428b9f52165c015949f05b20a2c415882929ee0efc131826111063ebc46f80051f6e5164b3383cd06821e840a289ec8fb747343ecc53b0faf028404147d58396459a3e9c31d01f91f36a1e8f6c881300b420445ed99f6060c12e8255098a05b21f8c02d013a23fc47e842911ae3ebc46f83f12aee14947db86730bda50523e5d10d0ff6092c27b850912ba19f494985830c2e47e459547c99d1e371c1428e868f831cf4315910d0a122cac30b94dc8a7b4f0429e8fb68f73155c2ad8df08f6b5ccc42047b18ab61ccca8988fd1f5e433c74d83f11d511da60168cc12b4e0b643b447818b6e07747348e571c8e12ac70845df8b663592235c46b0b223034020833322120bd45a08269240a44c435b96a107c20fec1fc806f0046054408f85df0c4d11ae02085910b6e5b4408595088123020c048846b0f561e04a1e882f05f61ae424880bb0b6e042405ac6b921160bec01e805d0169092601e86b905f609223c0c7ab00361e04041809108d61ec4a308e568f6350f43d888fd1f5e4f040f5859727961ed42ab922d1c351ed63d880b90b6e04243428b388f6338448ca8e568f57006c3c08083012211ac3d58d2b1b711eae48090750036)))) (q (q (ReplayFast.packedGroup 6 0x47f2056c11d0331027e24b8ea880df02b4205818302ce01bc04f804104e2028429d80910396439c0d68ea91e92367c7008029270e3dac3d886a71f061494228826910821ed435182a90aea0d9c1b182a508565952205c06f013e028429d8091302243bc3dc41ad81ea072c94e40ad813e028429d9811012101be050853b012201bcc08809e80df02b404f80a10a761eac29d80f5253a072c03740ad814214ec3d581ad0e06102c0d685b7015a439c1308dc70f6257cc756440b835a1c0c205443b8aae37ca205c09f015a072c02b85970f6a210419d85711f9e211447195110c0e51ba201c12100190afe0788ff0835b43bc04fc09f080606b42ab853b014202442ad8df101de359c6b4948300be05d492b82bf00760c22201c1ad014214ec048855b013e047c700409f814214ec0d680910aae156c04f925507e3477c6f943dd8fd6142c3a587bd10290c260ca816c813f027c050853b035a0244381855701de00ec0c18d712906495c0b68175057e017c0cac211228904e602b85971086238429e409f814214ec048809f023f060c7cb86af01de010ca61817524ae520cb9b830300be18ac68382cb260a07b422392e4813f06b4a6185e71f2e1e4c2c780a10a7602442ad85970a26047c6f28dc7027203741f28ff520020c6c0d090e701ba088c0ca8e051bb603f46e58733006a0f4404f863502262c9c09b86d710aa21344288b251652427c7d688ad123a489438486610bc60e2a08fc1ad2986179c7cb80a10a7602442ad859703063794184846900ae376c6e580fd006a06bc08983d1023e04dc3c18fda8613015c0e590910bce1e4c2c78043227a03f46658ddb038e1924937803507a217e4184930327ae043c19d81370f063f3a0d6c1ad030a028429d809121ce3aa41f883dd035a0614050853b0122072cb288185039603d48738e9b1b8e4a8446e88332cd6056c9fd43f1835a0614050853b0122439c0e583f1007603bc0ba85ec87e30614050853b0122439c1ee81ad1d36481c3e443dd835a0614050853b0122439c0e58aff07ba3a1c6e380a10a76024480080f500563a3c2018eac87bb06b4050853b0122061457f90e71b8e06140d680a10a7602441ee81cb200203d4873802b03063a3c16c95a70e621f2a1eed0e71d0d06b6050853b012206b40c28263839603d49fe4201ac3e07ea0d6c1ad030606140e5820104c6163c02183dd1a9649bc224916087bb088c0c2817d00ae0e9c79a8285079b20a40fdcfaf11be07ea131c2010b2e098c79e8f49005a17bc95082b728ad098e10081ad01721ec479a84091edd08060d6818504022bfc6f28057074e3812100c1850402379499185710aea0f72100c1ad00ae06141d38e051f063dbc2e79322835b06142a481ad0dfa08041318f3108123daa131c0710dfa10ec1314201835a1bf411185971e7a3d241f892a1056e170a0d6c1850a9206b42b885750aee102c077803b030a072c1008597079a170c47e8faf278207ac0cc80172905102e700840b1be50f767a4840b1e790f360c187312942492c3fe9822835b17ec0c241a39fe2400c1ee4185835a14ec0c281a300e211ac0b341ad8a761f5c0c2c18523aa059a0d1c18502ce068c1e68591035a059c0d183cd0fb106160c281a31d850f368e68dca84f71a5c23b41ad9fe203c41e6419581ba06520d1c27b035a088c0d1427b82ce06b4111853b0142020c2c8827b1fe20f76078846a84f706142db8261030a059c0d682230a76028404185910b6e02e48c488451f5e238c47e86730d7e542c0858f3d2d4a0bec39886e6835b14ec00d8167035a225428e81850e4906b629d801b035a059c0ec91cd030a164413880411b4e43846f28f3d1d1e00a4225943f0bce0adca5741ad8a76006c0d680fd02ce164460441ad8a7606b400d426196663a3a0d6c1ad0226059c0ec85911a0a059c8e681851bca3c7479e8029287e0f442f38137188252ba0d1c53b014243bc0414185830a068c0b3807104c20f320c2c16704f6059c0d181850b22372c76791951ce212ac2648ee4879b14ec235418582ce061413dc485034714ec13087d6830b059c13081850fb22d0429d801b06e216442cb85b7065a068c89f80591be5068e020832d016621041b885b702163a6c07e82fb006e137c85791310d461adc9f99685188e0e0462c418584c214ec00d8371014202e48c481ef1086211443188e32a22181c08981a324b60614041862f086e0cb48ac91c10afa1bdc26c867a84c3059c130827b0a3a12e213dc26102ce47341b885b71b963b3c01480591ce21a9c1ee426182ce07642c883cd1082010c28e81830b22044c23480fd035a129c130827a894f06b408991b3239a376c6e38ccb006a0f44a1f85e7234204dc5768e04879b059c0ec85911082059c0ec83710b2216dc1e680dd00b2540405f84a9249a3dbc07e8733035a2bba1e6c167239a0f346f98e9b1e4a3ea413143cda39a16441e684a71d0e12ac2648f34894f00dc142882b11ae0f7629185e7287d0f366e384ab099238120b3c0a10a7602441ee8167015a0f340778ff508a30cb479843cd82ce0f7413880ef22ae075c1e643dd82ce49540568ee102ce02b47008f4908d2044c0b380430b1e02b407e81ad04c243bc79843378b62180c37b84d084c30b64142831d066d059e0b38f6b015b028429d8091015a) (q (ReplayFast.packedGroup 6 0x3a6c1b6801b043a3c9498c883b10f2120c39e86e308be16f48ba91c30fc61f9c0ef85c688bf1cf498c883d213e0c7c22f44838c7625745e095b32219117e8ba80d327b90db6988821c81c7046429b81390a760db422f8d491e76351478a8e8901c600c400d9407106a3eb402e98191b524f8475e445f827214dc08c836d0a763a6c22f85b7092d117e7fd801b0d0a3c9498c9175238620ec3e797a91d9d0db679e821d89523c920a2c2cf070a570c04a41198a6e04e429d81191cde08746f2814506d75f9400d421d8b1a17f4299800f1cde00742db8145021a42840a9cdc70e323a1a0a2c1830b1a17f42998025001e541435786b51cde340489991030342028c41c90750f9216d4963836b06da5cea08cc5370272007429d818302a63d240a2803f1d1e516cbe6883b003621e43428118828b14ec0a2801b205e37920a2c183003a352c0a28e8e82a704e429b8183003a165c29d8153007e087498c831f107a427c2aa845f1d52367c2da8f9921f64f0c2ba84830e622cac065895c88bf14ec2cb821d0aaa007400d81bf0d0a4c6441d8879007e060c2db8119021244348ba845f02b115560c197cd19f6057210ec03f03063cc47438d412f9a01747cc801b0d0a19bcac64153827214dc00e85970b6e14ec10e85810e320c7c2aa801b021a054c9c945558306371c66585548b0314ec2c0801b205e376a2c0c1831d0e35042aa421d9e621c647004119823208720a9c73102a5120e02e882f01a602540bc817126d64154241453d8b6a1a1a29bc53b010604e400e85970a7a382c71b8cd31c7e335407185371b61038e07190ed0606495a29ec01d1c8e14ec041801d08ee38f400e85971b72384429bc55b050a083c41488df12b655b223bd7cd1c21051610786f71b523f0400c80670e3651d419c847f2806122412b413988ee04e473781451e7a39bc2cb8f25017e4c6441a86f70b62015c7d788df1f9e4f0419d81eb0e5248e48e744858fce14da23bc139028a11dc79e8d490b6e007405c810700ae14eca8286b50d5e37946a5855b22664ca400d96412206033c0ed954b11ee0ce4a7d447788ee1214254c7191be5121679284778b1a17f4a8286b50a6600440c184770e32332c38644778bfa350438641458272007487e8e56827312a423b8145090a3cec09c8f22890b3d2402b8597090a14f498c4485807e015c2cb853b1a7a34ec2d88f9929ae4f0c2428575003606dc01784b9a53e4ce2254c4a908ee051425c8f3c8a8f5f440cf453d906a3ebc7e78517a782134619d81eb09651326395872910021b242df44b99a9200fc6a58f990b2e1fec23595b0895311dc254813982724c62259c73d040112a60a284771e4a12a419d90cb1f6d12a602b85970a7612a400d81bf030600fc39e84b900624ce40f58f53096512e639e8d4109673e6459544a9830605d4683815c894f18d4a638113086e56d2242c5b1007e015c0ba93c32cd215d440092970cf207ac108919b0c0e4f04422862d11c614ac99a4477828a14ec0418183003a395c01f8ce70b6244343fd81751f321cf428484f70e561c9c1ec91f888d7015c7d788df1f9e19449e04451aa6e535c18a84432cd1057688b817507b244341b190ac815b05742248173015910ee19c8b14815b00fc299908b0aea02b48f5440b8aea190c8f5916a828b05146f281451c02102c0a2843b0e62015c2cb8ddb263220d47d78fcf06761eba21dc145081660842cb853b20ce006c2db801d0172041c6ed831f23021cf419c979488170514154c01d1b71051602b809d0dfa165c289855b0552009c20581a124424d8c953897d267220d441c879f05663ebc46f82e320ea3f3ca2c807909760dec0a2901c88170aa42db801d0172041c37e840b1e921c64798441786f64b3a205c0270ab6015c2cb853b205e006cb25883720be028c0fd81c9105203f403c85032ab90efe013855b0b2e56944ba96b111fa0dcca4842a9803a391c00e8e650dfa14ec04182230516156c02b85970a26527c01582d9105620a4a7b8faf11be07ec7e7956d28b207d424a833d0d2a0efc3628753275a24fa145c01d1c7908064ae85831655068ea01966880b709b402d97b882731bdc41b8138830b592c00d406f8d0a2baa00ec53b00de164400e81850082068a0c2c0a10a76061403780a10a7607640414185810600748e9806e803b01bc29d80a1003a47340418b4104021644b749253023b09a4196803b05f60a9489886b707c238c41fb836f081a44448ac401d803a156c21d937f00dd0076037818503a600748e682010b222104050853b0c090076037818503a61644420811d04020614050853b003a439c30242018d4a01ba00ec01d00de06140e986410b22483474d87c9006e4ae200ec06f030a074c2c8884100de1f6c0378591030a074c420811d00ae0274037818503a619040be85910142144c29d80830446007478e8f3d1bca123cb52866b0bce52bc10088d4803b00746f984ab1c0a332c0378185035b601c0b3c1d30c82164433585f70bfe145a00ec01d02ce12ac2048f3482cf3dbc7d48f24803b00a4037818503a619042c8866b0bce007435394ae803b01bc0c281d30b22190433585ff0bee601c2cb8f25017e35c416c828522e253dc414849b03d644f420b8199033603f43e987232032007414586a30d410476037818503a6) (ReplayFast.packedGroup 6 0x25f483a82730517100c03c426fa17a005208bc55b002a42f401cd1df1b8d005601c801501a9034e28980d2802b005401c8f1c802b00542ab80390a3a00742db853b04c25b7caa2831b11ee0684137801b022e37941ab942325be4aaca88833b2782240430395ab03d65a9476197812be23d348e78f4884df16dc28e982704c1045e2db851d04c200cc17240398072045c1454039802a045c14b80390aae00742db8db90812056201cc26f0e620a5c00a8039022e0aa2172c55702ea491c957862a855314ec04180150aae00742db8e6902b215cc198852284df0a5c00a81170ed20aa400a853b022e09bc04142978b6e007400a811709560562137c0390b2e155c198945682b301647084145a9ca20dc47f883920ea20d446f85572952207c3c3841b0c6d045e0ac8117002a00cc0a2826f2dbe07541bb83811f6e211483a86371bb509be0a280150b6e0164743414582b2005498c831f10725b7c83a814482b3045c00a851d0b6e05641378297078200cc00e95552a8a07541bb8fb71f5e23f49d3865716850a5e00a815904de14742db96df078109be2ab831f2dbe4c6441b88ff2952179c28e85b70a76027ca3092470035056608b801502b2155c019851d0b6e3cd41e086f70a4e07562ab85972d4a23f47d788df1f6e19cc19e846e82b3045c2cb80150aae00cc18f96b12dbe207c39886a3030614742db87910dd244349f488d306060bbc2629692822f165c00a84ab2b12240483a8117028b16dc02c87c8822f165c00a855700661ccca2b919f0a760cc401ac1b70035005601a801501ab00747234015806a035400a8de51e9201442ad859701c70714a2d897d106a20e43988ca8802b00d400a8f1c80b755e400d401580b6035401a80e3022e14ec00d8031007e00742cb8f49280e06fc342883b2d3621e47f08731002a0564a60814482b31abc6a58d4902b218b4311815b0c1e08fc85c84d7102d05663578d4b1a9217e429590b9052d05160f48339175100566a5803f1a92422c37486df0bce0bbcb7386630daa3b0c3e7869f102e203c00a84c71165045e02d80d5006a038c0ba97cd1a923d246a58e8f28b620d47d78fb727820cec0f5862d07b218040a284f70ffe412426a881303aa393206ac0d5006a14ec08b801b2fca379208bc05b006a59042fe858d1a920074a828d4b0a661abc008801326ca4cfcbf685bb06721efa06ace6f00b5034e45688df2b91016e79e803582b200d41889319022e0c7c39988351f5e433c41e805b213e007410e8183017e3a6c6b880d30dd203541ae862c843b3fec74d4159806a016c10e415382ee05bc7ea40d582e205e42d9805d1c2a0cd404380d4822f038c02d8f6e81a70174167830305de4da48e2958f067602341c383d909ae4344459405b806a0c44071805b01a639bc0699319106a060c2c68faf219e00742db85fd2a0a14cc68086b50d5e054c008800f002644cc8818669022e04343f3979103bd045e2fe964103b60ce4be1933f2319034e98c831f0b2e1ccc41a8faf219e20f484f801d0a76045c01f81591b3e3aa4be680d282b3060c9c9801b007e41340ba8cfb0c5a0f64300814509ee1ffc108881510264a5c824916b24de1b7432287df088e1dec94c4145807e07b40ba930511660fe4284843521760dbc1f280190275045e18f8597263220d47d790cf0e661c6400e85130a76045c00d93931c01045e70087330306045a0a1c45509d5045e11193191072214441a8fad107a427c892831f0062026c6e381c5028a1134b6e8dcb0c6a044c912946711f61eec25b8439117622dc43788cb03fe050c08b8fa31bda0e3a0a2cccb04460ce407e83d1028a372c0f3863502262eb409b8131084e17c408b9038828b083c2d986472852424ca9396350ff2183c7ea91eb07f205dc284862d2cd21804803931707ca205c36d953880b700d418880e30e32016c7378e0480b70e94137859726323e0c18f853b00364e4c3988685037e36ac417803f107621e441a8faf003a05641728ead00ba05142d9803f03da4f0c2ba865b0dce607c3748b950d363e4402d42e59b56165c02b829d1f9e4f04772833b03d6191c17240d380ba034c85d817902e20cd602e882f072e0cd2137c03f263220d47d7831f0062026c00e85970a26060c7c18dab209a05d475680571f9e4f0419d81eb03da129c772871106720c54189844904de59a20eacd07007e07b40c58489093e3f9c0ea9668874b1c6470243119e4a00d40718f3506221ccc2cb8e6f005e376c2ad805112fa4ca41d29641019d0c4639985970a760c4400d95791e610db634281bf2d350c4618897cd005e376c399801d0b2e156c4be9623038a2e62188ce870c9e3cc208cce6f1b7d00d61428035051639bc00e8db90ab6046430385fd0c4500d601a8285803a395a01ac035051614ec04180e3003a04e439996452f9a36e201ac01d1cca060c145853b0106038c00e8513050a11dc0ba8e69013a015c67390cf10860204316862b0bce00d41b688f72dba388c0d78113062200321b6c59700ae433c42288e30c0e152c35f803f03da212484f83450e6600745e9838b059e135c37290bb0d5e0b2c00c87f910261f7c3e194e8850b00741428e130d8636b2142c01d00ae04e41d3855b1b7104e600e8e688233165c14292a328b1038e08c85370272038c79e801d0a76))) (q (q (ReplayFast.packedGroup 6 0x46402b863b0b1a088c73795050bfa32cc357853326ca19ac0088025036e4cfcbf693390b76077c0f5936e82331634111882f0b6e0464737950522ba32cc35a86af0a7a377208bc35f06b9037e01c80df036600541b88c010a76006c11f81170b2e00541b8855b0412009c02b809b0a2620d441b88df05c655b43cf80c2847f477c6ed41a38d5e068a0d9c01506e2300429d801b007206ca104d45b1e6106ce1ad8e868347076c3f041178ab6009c13940df80723c92056c7a10a9500e600a8371041200e408b80310b2e14ec056855b1aa6006c169832301be0a542e185c1052e1cdc28581b31296254416d8963204e1eb42738c9081bf0c6c29d8d530036156c6cf80fd09fe5b74181873101be3e0c1aa81a30dee0ed4123845081bf007496c88371726028a056c209002a00e402b81170062165c29d80ad06360c8c19a801b2676037c0df8685280e4ce4b4d8835107607ac3988faf10f23edc19d823f01fa372c112c647044908fe5f98301007e03f4bc583b109ae13b427c823f02b6523206fc32317e6380401f8d9f01fa3b840f680df053d0cd68ef8e0123be2fcc04d85970a26332c07e96dd1b96417c31a88351f5e22b47db86eb06760c54189818b087e09b4b9d40ad8412005401c8117066a02b400a8391003a16dc11180b9020a00c405288351f5e4cec9e081eb1f6e0cec34281bf044600746e58647044a60921c8c59727261cc41808031014a20d47d793c103d6237c5f9805706af1b9c91c978b0dd21abc33e86230ff205ca056c0ad1c010cc611281e8815b00c405288351f5e4f040f58fb706762fcc05687411ea60cc2056c031014a20d47d7933b27823edc19d874b17e600fc180978b03da088c0f5801d0a763b8414f86e903d21abc05643358072082400a8117066a005429d83570035068e37b94d70e822fcc7a981a286af477c01880a5106a3ebc7db833b00ae026c2cb851319961d2c2859497102a1ef427a83572dba0e446e5435797e60f748a8900706ad0e4631a88ad0dd6129a1c7cbf30a16525c40a84f507ba45443fc878f06af1e34b34816f1f350cd629d87e50035068e2d882a30e52200440286d103450b16b6e80ce84df597439442098072045c104826f1ed506ce9b1914f03660f3214bc55b0136165c28992d9106e028c32988b10e021bfc7db90512ad90a562ad80570062026c2cb851311fa10a446f82e30f160e52137c01506e2156c6a982d3064614ec00d80bf01fa13fc1378f6f2be65d0c76782cf279909be29d801b0ab600c496c883720be5b747674209802a00e408b8f6b00ae00c42cb853b1be6477c00d9407106a237c19a4039802a09bc08b8039052e082414a87310a7640bc00d80e9058a464c86d80fd063651c2162c0510ab6165c83d42958a7640bc00d80e90ab60a52104cbf30a760b146cf820906d50b165f985b706b61df214bcea928b601442ad80310b2e33d201cc26f022e0b1400a803906ae0a5a1aec6e30e590d5e0df868504460d5c1af80310b2e5a6c39887ae86af16dc0728788852f16dc00a8223056a039470180e519860d7c14b42c5802a045c13782c500710cc62d8803f1f321322162c0310b2e3aa40df86852d361cc4162833124a23722198c0310b2e06fc342969b0e620c04bc58bf30b8a3ab2162c0310b2e06fc342969b0e62501c41c885117e614ec37e8dc719f60c0401f81ed0dce607c1fc840505920b14149948d2f12043c0ad97c501f900e629d801b17e60d6c01c429797e61cb2137c117002a0a5c137902f1ed50a5e00a853b00360dc4600835b1d35045e08b801506620c8c417853b003600c414b8d5326760d741ab8d7101be37ca1aec58d1cde17f407e8dcb0a660044af4435780624cec6a983230a760c6c6b880fd1be63b3c18095e929321ab4b294297863614ec00d8357052e16342fe85330026457a1abc53b003616dc1ab8e6f2fca1e221abcf6f056a3a6a1a5c77b2fd10cc601880a5106a237c7d78117002a0074198834b00ae4f040f5858d0bfa14cc00980112a0a1abc41785970e96340494d862d0c4614840ef8607029a14e42a582ed08f10d2e2c685fd0a660044a8286b51cde00c4052882f0b2e0d5c680835d0e1a0d2a1aec83920ea20d446f805123ad0d5e737855b06961d042c6882f07210d2e2db8788866300c4052883511be045c29d801b002a165c19880571aa637cc19ac3010e961ba437393670d7e1e4c921854a8663045c29d801b002a0a5ebf2826f86e21c7208bc117002a0a5c13742e587a2070c001426f802a045c137837105ca37cc169832301fa0c4605f84848607033c4be42d380ae00c404d85970a260294b58897b25e620d4b0f82db05a63ebc46f82e31f6e4f0433984bb027a1e7c1a542e5802a0c04172831b064602fcb4180fc85cb005401880a5106a3ebc7db833b247d09be137829786e2300401895050bfa1ad43578d012266440c0d081db014620f441a88891f5e3edc19d829705530c8c07e42978d46142c3a5862d049a0edc1678459000909be2ad83f0822f09bc08b42958062165cb5895a706460b3cb7b80fc84e701442cb95050bfa1ad43578d012266440c0d094b0822f00548ef811704e6371c02887310062142ca4b96e129e61f7474d95050bfa1abc14a8cb70c5909ce018809b0b2e144ca5396b1007223fc48080512b4e) (ReplayFast.packedGroup 6 0x31c35c908b05f612440c1803d04d242c4a6482a504921e5c1f0831b009201841fb86e5014e1afc41a827f11be48da063c0c71e7a3dac03d8733003e165c29d945b2af220d400d8faf219e0872063c01505f601ec00f8091010607147a4408380f61ccc0414091803e16dc8cf95450e66098203ec2f3017e2f040e180fb2bda03f203dc07d0122007c1b8807100f6035400f807d06e201c403d801505e6165c29d96ed003648ccabc409182b201f600f807d0122031c0e280d4818f01f404880d500fa007c0638057002a00f42cb802f28b64ce441a81eb11be1ae417d86e522d61afc2b8854b0c0e068a063c0911d5a017406340d59cde3e0a063c07d04920052048c07d047e005203ec183002a00f400f801d05f601f40638f3d1ae23dbc06a809101fa061c0ae8e9b1ae2060c2db853b003604240de96392ca6526c1338ecf297619049ad40919ae2024206ac01522b60bec0c1803d0365031e03e801f018e551406a9847002a352c00f9545030614ec0db801b019e0756102813985f600f40ba90e5291a018427d83d72a71035600f96df0066155c00a82fb007a09c406a40c78b6e01642ab801505f6007c130879101061cc406380fd064255a2063c01519f602460c180908107005401e801f04d24bc203ec183003e005400e853b01063cf47b58d711ede01f474d81c50122061c05388351f5e145c7db40918dee0bec01e80c7237e565421f90df06c6596203ecd7105f6060c01e807d22b6017400d9659012a1a14325815b2731020e041801f0066155c00a82fb007a09c404896df01ab0754190837701fa3edc42188d72de102462db8059003e060c29d809f0f2233ec83c82728107007c2ab92fc80430c8456f401f83ba007400f81391cae020c06a801504e2007422e8db8803f005409c8083003a00841798e570aae007c398961f0dd223542bf402180420354111801d0f01007e048808300ae155c31d8015284e007c19d97ba8273008409c42418fba19a2041c08303bb07ec04841b380ba02540bc863b0b6643549b48ce52cb1020e01080d5044600742db81dd1c21008604881fb01220354111882f002a00742db863b0366020c2ab8021287a0bec01e8cd501720424a4d963929762562041c1b3010602420d9c09101aa088c417801d0b6e38443a78e5681230354111853b01210566a1e801481ab035400a943d03650356123801d1cae155c0ac80d50366165c13b82411b7109de00e8ce7030606cc29d827382ba006a123c1fb01ab03541398159048e156c0d986fd003a1bdc72b85270ed109ce0ac8247002a011435c93610a6a17e430085770aea15c40d980150de6156c0d9801d0306339c3ba88010af2007a123c1b30a76006c00e824719be33740ae8db6848f091c0ac801d036614ec00d8db91cae05d42ab84570aae165c2e188fd11be09e2123c0150d7206cc00e95411b71056600e8e11036614ec00d8015003a16dc12381591cad091e0c186f3008a1ae49b0853519ce05cc2ba8208847f0bec35c94de8413200495a41b3803a39a429d801b0366082400a801d1c2247fc72b8557003a00548ff8e5700ae02741b882710a26477c6dc802d047e112ca4e93312c3e108c46a95770a4a15143c382af2b81082600a820385ea5d420d9c53b0366006a010c5b70a7600820d9c1b30406156c2ab801d002a165c0c18ce71c8e384472b8db900ae433c35c82fb22d605d442285710aea439447180610dca549c91c827e840706cc00e8e1100ae391c1d38e1083f7459400a41b3803a16dc02c80151c8e395c0d9964f1b7106ce00a86b9008a1ccc2cb855b12ea23f446f94590c0e16cc10781a3b03614d20b4cb890d05020e46993e903d6181cb4f93c080f738147a684871edd0096897871c802b009400e8e3d002a009429d8083034605a400e807b2bc239a203dc55b003a0dc4600835b1c2210540158051047e01ec13b82cf2cd61a8c04e80510ab6165c289874b2ebe247c35f96a52ada0adc47095c12aed05a61238209034614ec0128083002a0dc4139801d050a0dc4111801d03661cc401580510ab6165c289850b2dc257840b482031cce20ac4148faf03f63edc0d78635092a044c19d86eb064e3a52142d5e11cb109ce60087350ab600742cb82411cb1091e10481a3002a14ec0128083005601442ad8285047e080e03c815b1a0e1d2c28588150ff2080a11fc55b105241d4b0f96748413005429d8025010600741b88c0106b63842101c371180201e403d815b059e18b4936975a8367027401580510ab6144c66089750f3e23f417183bc83470054012853b010600748ef8db882d31d2c1c741198b1a068ca82411781d2046206fc5570b2e20d441c88df20ea2364ab686372cd655d4af582b308461a443c3888c804b009406f97e301be425c00a85b7004a155c093883711fe5a94398822306e203e408b86e081bf14ec06f801a8233068402880330aae033c10196a30c8209542b8815b2c2d037e012855724b20052012c0df2fca009201cc02700a2156c04d8597106a20e441b88df20ea23fcab6945900f23b542e1813f02d20acc16f941d1116034c80784a2804b005401c80df1e4a00940d98ddb0602046479841b3807200546ed80e51d0d04660df8057044620bc2cb802f212e55e499c88350e6207ac46f8356804b088c417801d0b2e)) (q (ReplayFast.packedGroup 6 0x127c2eb401d8102220c1f14015806a14ec2cb80250ab6007c03c80df2442009c01c85c12f5a006c86d85c3020e1cc418d80e300a2005400e8045013609c42898d9d1b323d2431c84ff0d720bd40619749054a0cec12f840329c101e600a801d22ca005400e807901c647fc7a4407980f2038c00e80150d7204fc39991651f0501e60c180e3004a007400f80150a7601e435c97e5003604fc39881172442436c0d081c3019e0c6c07e812109fe141417a83b12d220d7c1ac971f1d5104fe00f8025004e01442ad8015003a011404d85970a2656944be85c32d620b3c47f890106360a9483a825f05150486b208f4880f3009400f812100f203f408b847080f31bf400f802500f225f2090c015003a038c00f80250242045c91080cf027e16348bb413fadfa3aa208bc731002a007435c801f004a01442ad8597022d048600a801d0d72007c01280452b4a0b3c8584079803e009401380510ab6026c00a82710b2e144cad285c319820b5447e890120ea01e4090827b1031038e012855b0b2e007c02880e2822f20d441c88df20ea2c64ab640d3a74a05ca063d71d1c2a5652012c015003a009400f8183199645949b085f91c02516c41a8faf018e381406980571f6e3f6c19d8b971bc9034e0638025030616dc6e380d31bca0d6c3c440d3804a005400e86b9003e4d842f391651c02516c0638e051072214441a88df005e071402285350aea15c466581830b2e14ec39995790036083ca93867b2c6a3f5415583f90a1254e499b83cb2e79031e0128015003a4594700801f0d72516c41d8fe1106a4d8402285350aee15d42b88ccb0306165c29d86f302e62004063846b1b8d031e40085e70412006c34296e71bde372a01ac1fb003b031c00f80d3004e156c01a85970a76007406f922100721704bd6801b0622611a083c38106ee453c8418fb681bf007c01380510ab6026c00a82710b2e144c41a8839106e3ebc46f82e320ea23fc7db85431daa170c1bd80c28073007c86d802700a2156c04d801504e2165c28988fd12023ebc46f82e320ea150ca31401d818e007c069802700a2156c01a801504e2165c29d801d106a20e441b88df20ea23fca2c956d1daa01e42e186070d7e0b3c0ad8e9b01be0dc401c91e70035037e6b88e9b0e62060c2db82612a2619742da86f32a86189c35b85f72a56411a00ec0d3003e4884c2380d3003e48840638015003a3a6c5e085eb019d031e069855b003e031c05c8127003e031caa281a10172034c013855b004a00742cb85b70a76041c06f97e30309037e00f883701be543407e40df803e034c2ad88d72aea179c0639545006a536406740c781a6156c01a801f0a76031c1b881dd2fc6006c08b8126818f031c069801f0b6e037c41b813f29c9037e00f801504e2051407e80df2a1905162cb801f0ab623fc2e1882b0c6e00541388381028904fe07e832104c1031e06380d306e2077400f8035225e045c29d836a818f007c01a80d30ab6005413885b704c211f40a28381018e18dc0d087e7105619b446b963a81ab15dc2c186f9208e1f84245866881a7068c012801f0aae034c05c8057225e035470283a71bc9035600f80d3017244bc01a80251bca1bf406a801f2dbe0c6c01280150b2e14ecaaa832106ee179c07e82690dee0c5cab894db086e372c463801a81ab007c0198557002a09c42cb96a528ae5a3447e87871f5e237c7db8673057224e2069c01f004a00542db80d3225e0564101878881a716dc0d94035806a03540698f6b028e12ac09f4147803e02e48978f48827f156c00f83bf0d4e5554b6f95eb0702567c414863681a7007c01a80d5038a156c00f922112fa034c20b936281ab075401a80251be6007caa280d51f5e4f040f580cf0a7641e400d81c9002a5d0407e40d58aae007c46a88fd2aea195c9d34035802a051c01a80d51d32080c01a80d51d3216dc0a38015056a1f3206ac01f01aa051c1b881c501a7007c01380510ab6026c00a82710b2e48844be88351072237c83a94592ada3b5403c82b3084604fc16f888b126e403c30487550c62034c36240d5806a051c1b88c01004a37041ad8025002a16dc15a943d1be900d60a38371003e0054138803301aa112c39881dd225e00d407480df29ca0bd418d93f883bb007c00a827101be514a06ac0d503ab009470041478b6e051c0ea84971d31075600f81c5028e3dac00f81d50ab6165c910883511be55b435f897d028e026c29d940b0036077474d887d1edd07762ad859711be5164303873301a63a24317909a83ab051c0d141b380b2371a0d1c0251be5051e2db809f01ab155c970801e818f007ca29883920ea467c2ab801504e2014476a838101bd02462c685fa81070a4c36a40358a7600d203ec1750272076c277825680f756545c44025802a00948ff8082804b007c04180e5225e0054179837100f61bf40c18071003a14ec012807d1ae202fc01780a3106a3ebc7db833b064a0eac90083b08107031c0c1801f002a14ec04880831a96033c0e181b701fa075400d4083802a0bec06391650122060c00f801d010635c45e080cf0386075407e4091818e01ec0c18015007a007c8b282fb01223cf46b8802f014620d47d78269219e3a6c02e80950046051c0bc8e15238a086457e40c7802a031c35c82fb007a007c06a90b10c7103562cb8015003e) (ReplayFast.packedGroup 6 0xf45f58d971eea4f040f581cf02ea491c12485f70bfe095c7f686651712204a0e7c641039e0f340cc42af9ff60aba1fbc3d1038604c2157c11f017e08141fb82af239a10e2157c205082a0fdc9d9801500664cb405288351f5e112c0ed85031d3e3dec15793b688970054019932d014a3ca441c8851106a3ebc92385e700663a7c7bd80fd1fb60f440e1973c87ef047c05f820507ee10ee8e68e6287ef081420a91cd06124ecc20494e4861310ec731420586123fec1028389817e047a102c2051cca10541fb8205023e1cc404f8015071200f417d821d1eed0e265a194e51072214441a8faf107a252484f80330b3605d4923862b0bce176cb47928108962ecca5a94e307120e2c0f58007059e135c12b86e51026068435f87ed026e1c541418f32840b08141fb8439a766111a102d3b3040a0fdc105c0151d3d0816102931f0d4610e2102c3f7023e4ecc3988033002a01c499694e5020220d441c883b1f5a21447f0873d038a17bc22880fd08b2082c10291b72cc511662f781c50066081a228c5ef038a005499694e51072214441a8faf00663ca42288f7a88af3ec49db445187a21462225c3451f05111e00a8e5e887b44a407e43f787ee0c2608f8beb2906017c077925705de05d401d8d07061110ee18f8f2c87ef3d9c73193b30942105492381750c56176c1fb9281087305d431582fb21ca491c2ed972126a10fde7528f731e5a0fdc7c044158e7a047a1cac02f2632028c0e28f2a86df3f6c7bd42af83d641220b6c6eb264d05760ed864108820abcab886f90bd1047e0b6815d023e0e540ae42e7868a1ccc98c8fef106a0b3c7d7809500923f6a0cbc635244a17bc330813708b6081a0aec16d085205b40cb8d8d002a105400a93b31b060b9c399815d1ef50b9e73793b31eee516c41a8faf107a427c0e28ffb1d3e05d403884391ef60d147ed93b7009242ec167965b0baa0e34794831b0642407c13482e7264e2dd41b7857d0b06504221cd3b31b060572103c6350226519c9128661026604dc5e284191172216ca25419782da065c6c68015082a0054103928285c35b7407e4207802a3fec9d98f771b063a7c242924702ba03f42f38f7b0642070c5d9873305c217520cbc64d032d08161038710832f05d468382050ec205d4923828b032d10a600a841ba7663d0a20bc59b267110569d98e5e8417005476b416d8416105407781751a0e36340b6441584160e560ba91cd0076491c1458d07040a1d843c78817072a22cc12442d789ba0b5c1c3440b840e05d438841cd840e073412c43c38dee1c9a105cf471cc60f0c105840b090a3df2205cf5906424ecc7fd8f811d4a3dcc7be82431cde3d9a1e1cf4704164ecc7fd8e631f020f0ca2d44099f020f0e41a8faf1d4a433c7b94363a44e20d47d7802f01363dd47538edf0a26015c1e1420b86c61bdc2d887fb165647241b3840911a6363410544099b0e1022201c58307e35c948b84363a3020d8a1e1d413094d0d8e32683632be6079a1b1c64d03aa102c01f93b31ff657cc2d8840306c63d643fd8415252e07ac10583c3078a1d843b68d7719e633643f5846d07e1082e10586e3215a453220ac7fb0b621614299900722e5102e8c085b10c9a164c37b851508060d8c1b38d8d08131b8c3fd914d0a125bd420844038dee53bc88d425584aa5a5c12d43f7863e090a1f8d3d5014d0fa600a8f4287cb1e942a9419598020b7a0b6c03f02da1014203817503290f8e1b4971b12850f76b5d8d6087b3140c19587e887af23dc21d43cd82ea005c87243c191661b9a1dfc4df15f50ef617d91e483f739f40fd43b1a57a4fd490943ab90ae3a021d2c8d7056d065e31585db2d1e0e549408196872f42bc898913d2d410e5640b84c7101d041e72f8d831e5244cc0834391802a3dda083d6110062041c07e438f8bfa16341208d0286d70c8486d42df8b1a0b7a1abc1eb03110d5646f854a81a730e4069423f8b5e548c65886210d3608fc1d143378dbe58743744335908602044418134820f070c08343118f5a4ec45c6842700050c2e0b786190c550c0e01e82fb04390bde14697c4847f17d440787c5047e126a170c6a32d290b7ea8285fd26fa1abc35a82411a0217943ba42db85561ba216ac5a127110b4e0de92208597005479c42b386420aca15bc6a324610ace75b94e4824300c409042058c5a50e48be41a383460812157c1cd27450a7e307909a852f191420542958bf60cda129c0a104a50196ae5806484ff1dcc13f42778ed609da104c6450411090631f8240851705c41ec42878f4e0b2a142c0f107d1046e321811a831754dc0c5427f8ece51e213dc3211fd509e6964830a84ef1d8c9eb42738846588208dc11b0c39091e067824684cf060c6bb425f80363c0a124c4f70a1205d4a4642479cba06bc70e423f8f461f1c3ba85e10bba18a210ec063203508169a293bf0821080e2ed928083f700f4286914705ed077658b8b0b08b62c320ead1bb1eb1068e3d396ae830b134c267872a82b3436c97996b1106a0dec5df4147925601ac17694cc828b0cec396413f859e01da090c31f0201045e34281ef10d1037e1e881c301bd041e1e89193110a0b8441c40e38bde0f4406fc287026d030e16b8379110201e623a847b11721edc21e403980ba0bec01e915b2cb100d64599658804b417ca038eb4803f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc42808327076a0ee41a882e683931664a2d88351f5e483c19d83272ea9062e0398189980204e62d592c50c2a153403683cd04225932039cc01027201cc2db835b056901ce03986bb1cbd01ce1ad801b08a6062ca04883910a2005407e91ff1e5201cc4608ed680e703f48ff8f290646360ca04883b10f220e44289075107a22240df80a10c9a07a40b183d103125f1403981eb021e0a240cc82cf0c925d6a0c5d40910763f8401381bf0b325a6c39880150a02062c76b92410cbd062e6c18353064e5ff48759580827f489421b97f3062904e66008139027e006c00a8e9f1b06397c025858f008643bca61926f1e52179c0b181bb17de3b5c69480fd07a2000c426832903da11247d78bbb062904fe00a92551cbd04e62db80a1027e088c082801502723a7a09fc01b18020054013864d031611340e49221107241d409f429b89ea5dda0c5d45b106a3ebc07e80150b323a7c6c1920f2f0e1d2c27a833b0fbe0c9c20481730df2062a09fce9f009604fa0b7c16f25920c2c0b7835f18021d041ae416f828a0a6c1ca816f07c104febc3874b0a1620543de90070fd618b435a815b027e5d6a204c6230c5a183c0bb861723d62cba1f0ce691802009c02580151ef636ac2cd81c5267207ac1e6c5ab258a18548f9800f211a564a185c0151ef505be1858c010e8a142cb7088150ffa1fdc1e686af074605bca0182ed2dad0f363a2850b102a1fdc3fe96e12eee1b7c0b786c92cd10e560a2830b1802578400a8ea119fe0672185c29b0b6e3004082830b072a3c4c0a3801a872b0e5409c8e68872b04e400a81471cbd0c2e75680151d3e30040a3c5ad0a9a1d0436786f5208a051a14dd25518020c2c1ca801b1e2634b414d43958d0a00a40b194c30bce5b9c9b893408537530c7cb858f24c60a6ca3e430b98020c2c00a839507123b621cad5d91dc90c2e185801b0e0e0e247bd430b8086163c1528dab06150e266c1976886c707b42d593c2861707b4a104309a986095e32385ab0a9a463a0a2cdf31802051400a8d711ec606763a5819c815f0ca4a1280af0aea00449854145828a1aec12b8efe86074b1400d42e785fe5b5212bcc01028a095c1738e9b00961664bf38ece85cf0b9c3268271002a35c41578f6285cf44f479280151ec60bd485791310d6e421caea421d8e9607ac10e425784ae3dba157d2c500d601b43a5821d1ffa086cbd18816854b16b42a6937484af0054aed4249885a18aa123c1cb24fd05160a28e56840f1d2c10e4145828a37ca0edc5ab06760d3ca7180490a9e187c3ab419da58a18541034145833a30040a2817503b50876b9f84f50c2a47ccb6a86230c86141cb478816840f01b431584f52805076e2cc820703b63bfa103c205017e35c41034205802a3d8a0a2cc01040a3dbc0a295e104390816600820506be00541ee872c843b3c04aec801a840f0c2cbc3926309ea4f7436c9776828b502441a8faf002a4bb46b08e97028a3262100cc9901820cec0f58200840b00549648f6483b7502441a8fad1f5e06fc00a8e9b1ec6582486681eb26b23b3a0e7c1eb26b1067672b819d1be616dc0e78223020a04e474d41cf9be6071491088351f5e0bd477f8e9b017e3264285935e833b02e40ce871d002a3d8c3428ccc833b0bd4ba88efe82eb0054add41398d0a058c8cc84d728b620dc47f883920ea20d47d7802f0096166c64c807720ce0cec94340ab98a62ed40558b1a823f0c8473140ef80fa39bc053c07d033a03bc08f80a7039e111a08fc07d033a029c0778e62814f047c05381cf07d1047e7a380a780fa067401f84310272005403e819d01de073c226811f0e624cb420a840b048e029c41a8839107620dc7948fad10a23f8447f8f771ff600fc018801500e205d492385e703b63a8473682072425076e018801500e20b9c09082071db104e609c81cf1ee504e603e819d007e047c5f581751a0e076c17d90e50d7204e400c84ef042259c482441db9ff63a9403e819d01de0c240ba8d071ff6073c01f811f17d60e5441a8faf219e105420581ed06c63dfa077c0ef179906760ce97cd00f906760ce81cf80fa00fc0e7811e833b06741f48f4683ab16ac2c2419d80fa00fc08f819d039f087436d86dd216e15c48b5419d823e01f40e7819d088e398a0e7c0ef1f2e1b7492b419d80fa047c5f5819d082a05d4683862b002a39bc880803f039e0bec87286b90492012403086e50daa4544409867704ae068405388351f5e3dec7ed8e9e839f005401f8f7b1e520b9c74f419d80fa4404050811f1cde0754053873d081104062cb94a480fb040403e8428820301f47a340a58b323a4203ec38900fa0abc10280a505f600f410e91cd088d029603e843b040901f602c807d055e081420a811f007a029417d821d0415029617d803d014a076c19590b10fce536c28184a50d46179c220819c814b0bec01e8731043a00cc88081010066029441a8faf0b360bec00a809b0a2219341118175248e43943bd85e70bfe468c0248bb30d120b8ca718fdb01821a8c493833d0682361476c81f526a2220420983e080fb01f418182ae80fb3a9408f82af040a0bec134803d17d601f418d8321054a3d646c886a329b605742f3819d819e4ac203ec415055e081408f8beb29ca20d47d78f73048606749e08d97067607ac03e94e5106a3ebc08f82fb04d2) (q (ReplayFast.packedGroup 6 0x3a340259757043a543c9ac97ad0149035600a92c91c8101fe03480130aba005403f8f4125c2390203fc0130b6e01a4a36855d00fe140c0e692fd1c8a13cc70b407f802616dc034946d0aba5d2c0f388a715cd01a60ca86bb002601a400a807f01aa397c2ae82f52652425c0db800710724cbc42886a323de59b206ac195180201fc12996bb06a60c9413492093072082c20680d480ff01a400a80130aba083472f8f292652425c0b181b7000e20e4997907510a259b4141807e841b4b240ca420b86a609a4bae9159081a0832034c19518020d6c00d8069060506561848253032a475413c820a8613004c129819523aa00b42ae83090b3620ac42188ff2662485ca87822d04f2006a184c01523aa00b42ae88d70a46179c13c801b251a4e2c76b42ff8b2207648bd943f0f1e18ec2d885d921aa0fc20cac0130aba049c708825300260654223429b980216ac86a944e832b47d430a819484a7094c35d83ed05350b4eba78e7085370a6c0098c0105a60eac00a8cfb033a3a7a169c01304a60a6c16982ff0aba225c78942ff8026094c14d82d30096166c2ae851105fe235446c8faf1202538cb1e930900361c042d5861526ad0bfe2ae92a085a703d4016855d06522f0c950429b8026094c17f82d318020c2475482f506660054016855d1eee4b148b786a305365a12184cea91e620b4c00a83091eee0a6e398802d0aba0a6c3518525169e235446c8faf1202485ca8d822d1e1d0a6e6cf92c500d60a6a184c04b013a1574288848f0b850bfe60080151eee367c0ce42d38b361664755425384a6004c169940f002a4b247bb42d384a60054a984253802615741298127088d0b2e44b801a84a7004c2ae812700261574600825305960b4c44b8e0685a7004c60082530596157471997f927e2073c71142cb980216ac2a6819c83fb00b42ae945703fa179c0ad862484a714747078615040e065631581eb02b654a2037c61519d1004e0098de504a6004c03781951e760b2c6008d4504af513c13c425384a6004c0ca92c90595094e0ca8013059601bc79d8e891c7e3514600944f23ea092477581eb2c1206f407e4221802a4b247a041958026088400a81951e850886009806f1e91087676082531dde07bcb044175805e4b148fa974b009207ac0678416802705d40098df282eb004c0ba8144840b010c2c7836282eb004c03781951c01004e00986bb002601bc0ba820526fe0e420bac01300de300410e81751ed508768ea8278831301ac27a822082eb163c021817526fa33dc1b141758b1e010c299825724aa010c9be858f02ea2fbc687836282eb010c9be858f1a4a0d8a009c01302ea062400a83dd06be30043964175980201bc0098189043a16341af87412a0a05fc0ba42a58bfa163493797f50b75087600a8d7b0e7106260098c0103120a9410241758d5e1ad429e4013802605d4009806f1802395c17f821d002a3db474e8f651e0247dc0db9608843b08747b580151ec60926962830905f9087672b8e9b0b6e0874169835d072a3c7c5fe8d5105ea09a419291f5258a0bf430a8215001e01b4abe9153049210421cac0151ec63bfc0de91f72c110d7607e9193106a3ebc0258599018207ac8fa820485a70d746b58d6f1dfe03f47cf82d286bb3bfc07e83232809087600a8efd1ec23d440de821d2c110bfe600806f00260d7417f438f85ce513a1aec0151ae2513c7b142ff802a3d846b4819c847f4b1430a806d22de1adc65a8622802701bc6008189047e0e4400985fd0e960e3c311862d0c2605ec1fc82ff303d004eb2085fd0b1a14cc1a980e9001e004cb5c8fcb0af615f48f88d110cd108fe964818980de30040c483910416111c013804b0b3618ec88181a124424ce441a81eb1f5e5cfc64c833b0bfa16349b295050d6a14cc0088013267e3fb43e185ba831301bc0c492ad1d51062603792ad047e062478781b72c1207ac0f793591dc10c2600b95e8847f4ab473240b18f4e0f92037c06f016237920e4c0450d6614d20b4d1eb0a6102c603783e900de3cf496480b0828f530c35a86d7047d02c603781470b6e06240858ff50b1e010c0588169065e19340f1416982d2051eaec818900e6051c0e48e8f004e009441a8faf1de24e2476141c99c12385c713804b2fcd051e7238e8f0096009c0e29359014b07ac20b40738b360292037c07300de051600a8df680df051403992c9180201bc0a38e0480df072403741698b1e3004184406f980236e403785b7027204140b486851bad076e024935682d316646e3958d0e6216ac2a683272eaa516c1a888351f5e076a037c06f027205a46eb8dcb1b8e05be0f782ba80df19342db974b020a38a40f4806f1bad05a63268e290b6e04140f4806f1b5d01ce0a2816f02d24b24039416982d201cc0e4cc010086163c0c5c5ab0b0a153493741698b6e062c0e4835d02d204143268e9323fe3a1c74080fd03d20e520b4c04b180201cc0e4818b06ba009c2cc864d1c52488499c88350b323ebc907833b03d616ac9ac92c50c2a1534007801903da4f0c18c857502d10e560b197d886bb16dc082864d01fa38cc34281c130490b9e3d29262839316dc0c5810500e630040e48e110096166471982e72b52419c71188fd1f5e4d249ac42e799ce0b9a0e4c5b70316041403980270b3230040e48cfb1d021a140df969b05cf) (ReplayFast.packedGroup 6 0x39a20c3c1830d0a04e47194175a20201be01390db106a3ebc41c907519324af4025859b03060b7c03795d902bb060c7c1836d02723c4a037c37b00dd056672b8159108620dc86d81871cae009c05182c51781056605f92bd1932486c7b7406f80de01da091d5d902364b24708802700d2004c75687330b32060c9568ea906da04e4740411b80d25792080c6f70b621fec886873d02021cac26191c92805040637b87c0816f16c405b4073abb23812034c07300d257640a2407380d201cc702406980e601a408081590246046c31d8591002a1aa44178f7b1b56095a08dc11b002a39a4aec8e5e82b301a408081230d4e55dc2f3943f023600540ae8e5e8237012c2cd802d0aba046c0ac415d8b6e36341c7412380d2040403986a72aee005409185ef1eed048e35395772bb217bc7c1410180d216dc1b8805900e6005474f95d91d5901ce039815d002a37dc080827900e6057400a8df7198e0e3a06ac7330b320e9c000945680e70574700815d00e616dc1b88059002a37dc6e387330b320354962974b0092375c9f38fda81ab057403985b706e2016400a8df71b8e372c9628049006e06bc0898fdb108644640408863032e5d32057c01700924d248714073802a05746fb80730202035413c4073815e040489e815d01aa05d42db8c0100e606240914175836204020aec10100d205742db837100b2005456c851d1d3e05d413c809e82eb16dc02c83aa82bb157401685990e66515c2db8ad90bce0dc428e85ef287e027a080c1751b7200cc2db810106e20164399801502ea05742cc8dd71bee371c1b683451c02072c12480fc8397137c15941b3aa4a07bc22b4101802a05d40808df682eb05742db855d00d22b64a898371002a23fc4808059106e41d40ba8e0d1c0e58dc4a34175a12e0b320aec0d5039a05746dc81750b6e0dc40d9415d802a16dc1b880590aba2b64a8988ff106e073c0ae974b1c1905762978ad90b6e0dc402c87330b32072c98c8cfb02ba3a1a0e7c55d2a2623fc41b8ad9002a16dc1b88059039e33447068ccf289d073e56c85b706e20164b099220839b073c06a81cd002a5d2c6fb41cf81aa07340a280d50b6e0dc4a3681cd039e36e42cc8cc71c02332c6e5863525ba416c30a92c50dd607ac33e931b003209543ff9402839f03542db837128da073402c87331b8e0d146dc80cf2202514c0f3883d106a427c7d7838b276e135caf741cd802a16dc1b8805915b23a7c2db837100b2157456c951311fe20dcba58e1124425e9475441cba2020a420d8c6bb00e5067615e81f6823700b42ae859b023652cc5f388fd06e65e9a08dc377070243cc9074101815e01cc8d380d500d2004c70092c9258a0124080803726b207ac6dc81c5082e371a080cdb90066009441a8faf1bae371c2cd93ef1b95035606a806902890356057807301aa476cad040d580e601a40098c01241603542db8100815f01a40a280af023609e40348145033a046c057807300d2004c07e8dd72ae6371c01b81b923ea07ac6dc9637082d06760348145015e0bf408d4195881a60e4a1d83ae82373004009806900e6046c0ca8145065214742d5854d0e960abc30a92c509ea18ac020826905ea0a842169344832b01a4700811b015e01cc03480130a3a16dc24981951c0a05146eb851d0b6e164ca1086eb1b7216ac2cc851128ee20d46e392c50c2a076a0cac0152ae637da08dc069015e01cc0098c010236065435d85b70313147411992c50e96062410341958d76048a08dc0af00e601a400985b703ca227408d819d020a06543a58aee833b004c2db92c9046506562de8aea823736e40198e011bae4f8c2cc83ed1c0902be057807300d2004c0ce811b1a7e42f42db81951b7106760578069180200541c78dea823702bc03991d5015e01cc03480131b9636e40d881130236376c4b78dc702eb05d40a2411b9b7200cc1e895071072214409b81310bce056c3128144815f03f4039811b01ea06740e580ae833b01a4600801300e638042db81011eae372a0cac1272e9608ca08dc01300d201cc60085b7032a429c08d41958b6e03a408dc0d5020308cc665819c81ab049c6dc40a58bde06bc03fc11317d901ce6f2806980fe01a406a807304f20fa2039c07f00e601a400a873d0c7616c486a87fb27d2300440787e302023d0a039c0d500d216dc0098059005a157428e80731c8e02942f395772ce62364480951b02365eb4778411b8b6e0982052c07f0c76004c03483e90b56435472385b700b201cc06a810b0aba046c0e681a1014a06520e6cc0117be19b43f387e30fba1dd497f81cc823716ac31d861b2aae046ca9e902d0cf5073619c94c11621065600980691c8e15740d09453265e20e43519075214904062d8861b0d9e443a06ac06900fe18ec14d83e8814b5344a29407f80fe01a40098f490aba225c778407f81aa01a403f80151e82554c746859b014a004a06ac069002600b42ae85b7002a016406a95d902023a2c02592a10bde2354a2b8faf0e62080206ac0151e8603542db805900e6029206ac5b70a3a0982052c6150b56300496281fd00da01ac398854d0c5642b4868940280ff01a403f8013014a391471380690026157400a8e4101aa3824bfc93f1039e385a052c51d0b6e503c05280590b263a342fd821c814b00547a08eef005a15747a585990442))) (q (q (ReplayFast.packedGroup 6 0xf4401980030262147c0058884836300148ef80050b6e03bc77841898002001400a928281630d149db822f0715018e03180b1007a0ef417983252b5e454c0c496a0832f23b41f9415180760ef403180b105f63fa48579131072e5a840a8931b29e259642be843f2381048e2c88122831708e443b8130831300f41de837117ee09a4b329377069e350a0c3c2b9110105d6078833305e105b6bb7800482bb0adc85740b78dee16c4002800105161cf48ba910d0f5e02dc9ee842f2d8247e20acc4c5098612ca0a3c28505e105163ac87650d7a5a4201cc039000a006e9d9801a825b1d042d8863b21aa3f9415186d10d92200440290472db504765a0803b065a442408e412383a645ea08ac03b024903ee07885911fe1029e17995af064a09a402d86b70d620e8c71883ad0819024e02d967880fb17fcb914039800a00042db807d01f600e202dc2f3007a56bc19298168073001400085b7232e01f2000c06f00b6005400081150b6e0014077882f1b063a7c02e96e3007200142db8001022a016c04980151d3e3d0c07780a708a63ca498c883b1fc2470c76b91350cbd024e00a8001000a024c9d9805d0e16397a053c005276600540534093822a024c74f4115812602e42db800500b603bc4178001007e00546c1811502120a5c886828b12ba1314c1141158b6e0004002805b01de00544178388820f3ddcad4913d1dad01a694b8068820309a41968294819b00549d98e9e814f00147378f7681270014a22800080b70fb4000c0051cde00540378f77002a00040378f7a80030054037800500020394066805b0b3216dc077801b0126397c9c9843d1e85024e000800501ca16dc077806f019a114c06d858f00ba00fc8b580930dba2d3202dc01500de001400080e5014e03342cc800501ca16dc00280ef00b503363998f42814f01bc00080051cbe036c156400180de0e4400080050b6e01bc00d91df014d000603780151ef60054066868500de00147a18e9f0e66484c1a288ff120a23f441b8081213e3ebc9db8fdb0092000400394071cbe06ecabd85e70266056c11590bb059e0e32066c0cd00de0c2a066c005270a03343988599044620bc342806f000a005472f8e9f037e0c048ff8f290062501c41a883910763ebc7d6885110f2433476b8101020e07ac99c823b00920eca083cd83052e03f472f803103d202bc0cc83d1235e42ea080c00506020c9cbac834f303d033606693850009033603791ff002a166434280cd2b1a38e2066c599088e00c41b640c78a561e4c305406fa7660012034c67f0c8619140e440138b0a0a92002c06f028a01a400a806f1ec600149bf80c6800b0014034801500de031c8b28f62800b01a4009801500de397c99690db107a222479482d91ec6031c2c681832a0a1a8c35786b5001200140b1812d020e006a063c069002a01bc7b180c7019a00547bd801503060e22066c069002600540378f63019a031c35c80151ef61bcc0228d8303060dc49b085350ae205cc9d2873d12da04048a694df06ce40a2066c069002600540378e5f265a436c41d8879106a3ebc0638f7b1eee3d8c1b885b7019a3a7c1b481150036114c1ab8b82822b0da4a6b80151b06060c1b8974504120064033966928ea500a066c59b242e134464c40c780d2004c00a806f1ec6031c8778069002600540378f63018e010c2c78d8303060dc42db8f2924de045419784691fea1e7408580cd0b09045600a87331b06060c0f682d90fa6575c1d48e9e818f048c35c8045002a3ddc72f87330b32009c1b6801b1afa36046c1818306e24d8429a85e70bf215c42ba857728b6071441e8835107220ec4a48faf10a23f8495e95271d3e426c10792b50c42185c3f687f905563f54063966904d654cc372841301fa1a3c1e586bf174204dc38a870f02be045419f83430ada1bbc43f86610fa2248a091c0151eee397c3998599004e0db400d8d8303060dc49968f2921b60b64439883d1072575c19d909f20ea3a7c4aa974509ae003c00c804903da0c4c18c8289067212240ad863c823703748a140738c8e126a037c06f00e601a49568df280e701bc0348df300e6163c0ea806900de37cc03980430b1e332c0c1926e80e701bc039806f1b723804a2d88351f5e01bc03480132592371c069d6371fb501be03780d30086163c0c1818a81a7034c037806900260dc42db811b1e4a010419681230b2232e493080b282475764034801302463dac08d8f252e6a01bc196826901a63a6c6b8818306e23dbc1d8868524c63bfc35f823f02da43d2091c5ab017e1ccc7b787fb0d9e0f0a08dc0690026034c16c8e9b06e2576496292631ede006435f87332bae43d418d87d30dd60c5c189843f2ba1034eb5d806f0306034c2c78f97028e32c2069c0b9023501be0348013024605640c38175030616ac16f806f0a9a0c6c18f818901a63cc47c19735274a09a435c908f24ea176c14740d381a60624037831f063616ac2a6818305be009c025859b06da0644b6e815d0dee535c93a8fbb062e186c189844306760a3ca718ebb24ca210a069c06f063e0c6c2d5854d03060b7c013804b01720dc41bb80d329c50626037831f063616ac2a6818305be009c02580b906e23f6c069c843106e062479897350d72034c84741898306501c09c819082eb05d40c3c18305be39940c383b12bb2) (ReplayFast.packedGroup 6 0x50f411080f100760dc4600874106023f1c0a2949b00c2017c8ec42518da20942147d0df2cb1007600e828e858f03bc06242c5a3a2160cbb642b78ebe49e2159c6f7056652a4ab891008567033cb3942319dc64cec7bc4227844e2d545c2815b046e08c20c2c8050aee15d42d382c7030a4a5a118cb65184a08c45c342af8b12169c37d42a3835206fc10440738b4a01ca150c48b033d0a7e871864706610a6e0ea933b02610a5e2d28584852b125442193ee85232354aba428f88d208fa061c3730185071e2da868c81c7071c07140df8646037a146c31d05ad0196677806484ff1dac13f42778eda09da144c26d26250a1e321829e81870ac406140e3806e038a142cd070745037e01780de84d75c24135400b801603f20d3c323232620f441c888910a20b94582828d0155002e0e1812723264c7400540ab80620fda015c02b00960b649804015889a088c0f781a7002a4774055419598ce30f41c28c60823f09a419281948003000408f42838002532a13dc00117fd09d60008d9484c300046c7425580023e02129c0011a15093e0008d90849300046c4423f80023d6211dc00119b108860008e62843b00046c5420d800236d2105c0011c5d08260008e1e840f00046cb42018002348a0fec0010e750796000868a83bb00046fe41db80023cb20eac0011ee507460008f0c839f00047a341cd8002158a0e4c0010ac106e6000855e836300042b241ab80023d120c5c0011a8d06260008e60830700047be41758002361a0b6c0011ecd059e0008efa82b300046ff415180023c2a098c0011db904b60008eb8824b0004684412380023b4a090c0011ee9045e0008f26822b000472d410780023dc206ac0011af103360008dfa818b00046f040b780023c62058c0011e55029e0008e3a813f0004797408b8002390a037c00119b5018e0008ea2807b00046e1403980023a9200dc6a30115005657c8c12800b070c0054001800a16dc0c484a100360dc4077801500c602845ce803d1d3e604c00285b70312128400d837101de005401e8e9f0072018c0198001288a1e442cc873306da01bc124809e807b16dc002801b06e203bc0c4806301422e7400a8183014e1ccc058803d30260bec6c18f7b221a0564a4d40b1800a4ecc00d80a70e6600540c180b6814f018c2cd8005031200e4019836d002a56b42cd80390b6e001400d837101de062403180a1173a00cc00a81830c76029c01e981305f6360c7da949b0092425c0db9339106a07ac7d7895906dd029e00293b300de00e4031801b002a3ca49969319024220f441a909f1f5e5b1c0588f7a80df00e42db800500360dc4077818900c602845ce80fd22020f5c19c81bd09be09ec56f8b0f059e203404b824f2b9e13040ee4063800a16dc0c484a1002a060c031806f1c22054474f406f80c600e4098806f000a006c00a8183014e1cc439993b31b063dec886828b09fa13c4b6c8410814f01bc5a08005002a4ecc083406f800a0bec00d8015030601bc05387332766360c7bd917529be1e342018e4d2381029e03780fd000a0bec2cd8189002a4ecc1c88685038256a483385ef006e3b5c47f88fd08ce235c7d7815b0a5259e487286a32e4e02ba037c005003600540c1859100de1cc439993b31b063ee47bd406f803600142db818909420dc400a81832766360c0378ed702ce0472037c0fd000a16dc0c484a100360dc400a93b3037218ec2c880a7007a01bc26f80d5063609a414a811c80df00142db818900360dc4077806f05960e42037c01b0b36170c47e8faf01fa137c00a85910c76029c76480c5063607bc8848ed680c7018c00285b703121284066406380de062401c8015088e018c1c881171dae44f40c4801500c60e440dd85ef0d0a3ca40c180fd07a2045405bc0b71ef504560c48037003615049094063800a00ec82e80fd0372006c00a8f2907a2137c3e985911b06060c31d8063014e035476b816702463dec3e7873308f6452c1c540d58b36006c0f793b90b7a5672053c3450d523dea031c0151e52018c0e9928d0bfe171a031c1890036005407e81b91e520f4426f803703063b5c0f781130316056c05b862d1ef6179c06a401b8312018c0028115003616dc00a8f430446029c5ce9812814f001403180151e8604540c18150812707bc99c4063822a00140318125000a062408a82f3025a469c0c480050b6e1284092912f1b0604540c1943d014e024a092c115003600142db81890942049470880f127a20ccc07d8fbd1d523a7c342855705e207441694125800a045401e801b002a05b40928189022e04c407893d102ea604c0e88ed682db001408a80fb00c6111a092ce6501e2072208ac005002a106c08a801b000a4ecc0028189060204b48d3806f000a06241808125025b31b41c84125800a16dc0c484a1024e005479480fd037a514c41c88510016056c0c18125025a3dea092c0050602060c00086fd0e965d6c373862b303e18b4c0e86cd050d04560028429003600142db8189094205b40928e11022a00ec07882750d0a39c40d581b0824b00540b68189000a04c401d80f1024a09d40e48117180e3b5a0e4cc071eed06c66038e9e82db05b407e8685000a04c401d80f1097a301c00a88751e5105b60028131007603c40b68c07072104c621c8004822b384408a8ea8803700140d8801a8017)) (q (ReplayFast.packedGroup 6 0xbc2f7931f003604da029c0530246056466580d31bee049412181c5019e44041ec8e0081a7048c0ac8ccb00a6045488080d3108620dca2d94531c020f6406740d381a6048a08ac3450b42539441a8faf2c6e3f3a029c123068a05642d08223021233146648ddb063e4c64121883d106a20e46fb909f12923ebc42881151f9e4edc1c588470092001c02a8053096257e44548551119a216435f816b0e2a02aca1a4159a3be091a092d701219d048e091812523be5b9416341258246147402f8159238e379a091c3710a3a017c08496e51c09045639880312efe5f042ba8e050a7600bc2d08e0128b617bc97081c5107221440e688ef10be0454a459338822b001c0298133026e10640b5410981de0772083c6a30e625a5205dc255056a0752057c0e503b901be16c831f12aa1c041c3403180be41bc02f803101220774057822100de033c01481310226363409c81d50b3e144c025809d0176060c31a945b106a3ebc7d688191f9e49c491140bb9b1a093c3a840af80be36341279768812303bc5f882ea80df57cc018c11503a20244037805f006204c40ea81ef255a0aec0c14031812200c403785b100be167c09881ef034a0a7429f81b881230244aec81d4812307442cf8647006201bc04881bf056502460488182806301bc02f93b31cde00c4057825f020e05bc09140af83a200c402f8e6f00de060c14e81308063017c9d9803f00de02841f680b9021200c406a82670f36185c148403183a2015c2cf806f024a191c0df80af03b600c425c40af824a01bc0df859f00be39bc05083ed0172042405d90970d8e09a441a823f03d23ebc26f80af03f62b9205dc06f01420fb405c810900be2fcc0c580ba824b017c737818280df01bc08ad06f00bd01be02f824900be049403795d901aa099cbb4406f824a08ec05c806f02ea193408a820905464b140f7806b02f5049611d817500be08540218124842b015c2cf82150477017c2a4823b2bb2045211dc05f0a9201bc10683ed0116015c2cf86470172042c0ba864d037600a40b1823b0d8e029c16c807710523ebc94f9216847708fc0f484df15ca12d456b406f80be4ecc037827b07120452037c06f00be00fc0ba823b024b015c2cf8253058a5f9c0924253afce094a162d71300bd0a6ebf381308477015c2cf806f042b05d4bf3820880df01bc2a4805e80df0fb405c810900be01bc11d8647007e16c410a82918a1e608a0bac05f20de05d2124c2011a420a6a0bac05f0522062412481752ed10ace0ee929f25150abe0f5928a8123024402f429baed2082a0bdc105041a07840b18ad715b641b40bd42918b6214fc02f426f8b0e39bc08185cc83734a2c0664197832e06e2128d4770599091eb7280ee835b08cc09341799de615dc2ba90dd2dca259488682e912b904ae2f386a321490406266871f0529017e02f81012bb6395c05f816d02f220d4a2d82af1ed5040602f816d017e03de2c5961a813360a4bbe405f8202017c0d691c70e7e03dc12385a7055e43747798575030a09442ac809904de0b14095829084a357643718511009602747bb8d7f1e8617bca2d931f106a20e4351885105363b5c10a825105b20b6c794429b9f5a1a8c0e295d91afe1b8c089863525ce393c0f58f292c6a0b6a128d45b1072214441e8889263e1a8caec8d7f0dc6085416d932d1e52038c1704247855e576473282511cbd06b616b810180be16c4016804b00e202e4aec81d50466040411092e1024e060c0e7863b25ea47440ed883510520acc8f19452820357640ea859f00e208cc2d88d8d0096091c0e781ad03a20bfc0c192a111aa23747d791d110663f3c2ba980d0676076c2ca8100835b093c9d0938b030606b4098424780e257641198d8d0e820b7c0e882ff01ea091c0c1829b02610b7e0ea816304dd0b162d8855905890b5e02f90dd0e7e1b8c03880b905960dc407c839a842b0854b1a42cba1ba3bcc2c5810284a31564128974685373d5c27984ff047d0a2e9e08fb726623fdca4e426f8b621564a9d82c510510516940862c81e702e48a040618ab2397202fc05f1be6017caec81dd1bee01846dc82af1c02071404c406180c2077204cc73f02f23e9a030c58b1de5017eaec805f02da169c05f8f6322723dac0308e5728b605e441a406181e651ea02fc09900be5764137814500c25b9477882cd04a220d2137c05f013206dc84b82af107621e439f961b0aea5cbc8ba910d12ba5a3c26b81eb235505e62d3817884a3169c39f8179ac3615d42bb826e828b5b9478340618e8e03fc5fd85770b4e018204cc05f00660284aec80990b2605e4077814482f302842c9803323be05160e885fb0535026602f95d9013203bc01981d503a2167c02b81b720b24ce204cc74106025e2c1b88c01028a02647e4817902e20d641db82511ff905163a083012f160dc4600839a80bf576402f8fd70e7e174c77982cb0b4e1cfc15786f7294215d4145826f19ae1ebc3fd972f22ea4434b6c814485a75a3c316428badca235491886a32e5e45d414590f92d1e552431642cb855e3992137c0570b3e3ebc46f93c11f6e07ac19d826e80c30dc45fb8301013205e40b896d92f39017eaec805f01de01841278d8d030607540e8859f00ae5f9c09885b10c8e1bdc3fd972f0e7a45d488687af23920516b478eb10c590186352822080bf) (ReplayFast.packedGroup 6 0x7ac003801b0126380484b883910a220d40298511036e028404e85ef263e376c6e5807f1c9d024e97d80048037001c00d800a80ff043c14f401ba12e20d47d780050e9a3edc19d801a800f001c7a480530a3a017c00280a101724c7c03cc6a300b7558487c874902061b7c1778089011a1b54aac862c8017001c7a1851d00be06dc002802f01723ddc0b7805b1ef6168476b8f290e9a59f46fb804b02c6024c005405b9eee1ecc98f401ba41215dcb0d40078a3a017c003801b0bde3e0c28e805f212e20d47d780070036179c0028f7b278207aca908d39100e597a00dc05b036e4ac484b802f00360d0419e851d00be001c6d288351f5e00147bd859f00ae4cec9e095b903d63b943208e511a1a20d446f80550b12169486c867b01fa181c307807f0a96182c3bb893880b7006c0039097106a3ebc28e805f005e3dec9e081eb2676014c28e805f212e20e401781b72562214441a88df1f5e1444050809d0b3e015cadc80551dca016c03c8e4e80ff20e4428883d118a22241e880c301bd016e1a0833d1b4a027402d8079821e438c323854680b72064349810480ab1e7c056401b800e425c41a8faf0a3a017c7db8f7a800f425c41a8faf036e001405c8fdb219e4edc0d9800703d6015418d932d22023b5c72896c52ae216943238f770aee19fc00d83992c35015684b88351f5e4edc0f581b3219e4af441e8949000a01546fb8f291dae1694323867f0fda016c398965f1eee0becb5590f880b70d142d081cb0e2603f4375957080ab425c41e88351f5e4edc0f98fdb00aa001c0d990cf068a4af441c8851118a427c0db8ed71afa360403c80fd051a137c1e8805a80f307ac0db802f089a39447bb85ef263e04dc099815504560e1a02dd5f900f10016029800500fe016c421883701560b340b340aba12e20d47d7805b827600160188255000a016a049d453267220d40f58faf24d2089202dc05303a1001603f816d000a015c055811903b900162d09097106a3ebc7e7833b005e06dc99c81eb1072214441e88c5180202ac05c80930c8e073c0ee81270602089411f805b03b60c8c00283d102b608ac1a5847480b70c0412795af00b6482435186b10d6e1dec8c6931f04fe060a082c851103a04cc13281651155024e2d08093026102ae05581cf0062095402981d1267a4af2055c0ab00fe05b2055c05303a202e4093855900a602840388105009600c40178163212e20d441c8faf1f5a41d4428934300ee0b3c084823f000a09542d0920f242e0cec0f580ab023e4d6411941098096425c41a8faf1f5a4d0c01881090b420952084d20f242e0cec0f58225026102ae08b93590259024e0db802f012501fe02981d1212e20d47d7807f04e204ec088407f80a6074403f9097106a3ebc09d81cf03b602ac08a81dd0646042411f413b8062095495e83450276077208ac03104aa014c0e8807f212e20f40ed85a1106a3ebcadc883910a22314444816f0262087413081c50c9a028405581dd021208fc0f483d1022a056c0b2813b06920d1c2b388ef027e4f040f5822b233a511a09fc1dd0a3a07540e4929524220e845d2413b9f6e04669d981d48213093c6c680310211045617b82c305c902ae018825500a6074484b883910a220d47d7816f026216840e2864d0142058c945920f03d60cec3238225047e07a498a80aa82130c9c01f81ed02120d44b304109864e0a24180949b051e4ddcb2c84f923ca10d400c981f073a04ea069c5f92d5901fe02981d1030639bc0ee81630bfa16341278d8d2a0a062c29986af034e0044bf6823e80a701fc0698109047e057c1b88c01049e014c08c818280a7057c03f8109047e034c029817b064e093c1b88c010b420714a2d928b106a07ac7d78fad241e0cec08a813f0261057e03f80d302f6014c025815f039e3f6c421883728b6062a0afc07f02f6168402992db039d04260af81088317076c8b2818282bf05ec029804b1fb63ec41b541098386034c0bd85a100fe014c0258223005e04448c983d1064620f441a8839118a3ebc83a8851241e0d1c0e78261043a5e1c3e781088223073c8ff81da821311ec084811102be02aa084d005296e48ba069c17b00fe014c0c6818b01a6060ca2d88351f5e4af40e740d3831604240bd85a100fe014cbc381830f9e07142f7928b2a8e034a0c5c18b021302e4029807100fe06b40bd85a1039e08cc1a28108831b01fc0b6418b82f61684029974b23ea033c157417b80fe05d60188254824b1d6c13b407fa34a471c092807f1e7904960ba807f06e20d14092417580fe00c48d28f6e82d7044c912916d1039048e0f58b45209501fe03f95cd00623e0c2f78053024615a406987cf25c2156403f87492c3615d42e980311ef647cc12588168247014c9708559038a01fc3a4961b0aea00c494581eb20963dea03fd1c72b9a01fc0918f4880ff471c029804b005e0714a2d85ef25c220d441c85591f5e21447ed8f432e96185403f8ec2824b573402985a1241e210c41b945b02463cea009d65f17d616242d280128247014c091804b1fb6210c41b80cf2ced048eb6e805300963f6c421883706d603f208ac44122460632084c02f241e4214421883711ae5dc4a2940d3838a2482029c0530212477c0ee4053adca014c8d28df280a7056402991c703b9014e0ac80531bc9006ea29883910a2)))) (q (q (ReplayFast.packedGroup 6 0x134c06082ed10860e94a8a4053800a000c9cf91c71c6500ae00180b9001a014a014d2fb00050076014816326f659b2001c03104aa1684127800d03a2363405580b900064ecc30a81dd009608140b68511258a4c6c00c801d026206a40f78295099a1bac21b831706320ca419784d9039e042cb3d83bf047d0076001801d03b600c405593b303ba00340e8861504aa168489e9359047e07ac0e09217108602049ce862b0bce1c8200ec0ab005600340e8800327660774025803104aa16841278d8d0156007409892c526b201ac0f5821b242e0aac42183a5215d007628881a903de0402001c0ab03aa000c196801d00aa0774078814680ab02ac001800d03a24e7c015d0ef02d9007605581d500060cb400681d1017200740ee810b1fea4e7c0b6401d839e04ec42188d70156075400190ef05f605740b64003849e00340e88d8d0062095405581db0006077400e913d047e00ac0b6805500760ca407881b480ab08fc2f781cf068a04ec3e984df1086524c040888301c6041c09a402b8b1e55ec8b593850bce1a8c0e7833502750076018825500ae00340e885a10535000e02b803104aa168400681d1053600c412a800d03a2015c2d0824f1b1a02ac89e823f03824e7c0b6858f008649bc0f684492986058c1e885e70056000c0e7884d06523ebc9348314801b001402a8221001a007402a81ce803b0074131805502610076285801c812316ac2a696d4803b007400680f900aa17bc01b809f047e3d5c17581af022618d407a82230122096c0ad8133109a21447d6891d244a519cba6866103ea115422d81e5124e2444119853b0c2a47cc306857518e63fc4ae74091803a01542f78037013e08fc0d781130c6a02442d08511044602740f5886928ce49ec43288671f5a21442b78919026e1bb4330878507a20794493890b0d55027e0d7811301ea075c27f825904ba07ac0ad8860812301540ba400d80aa00c412a809f257a21244a4884311ae02041a285a1003a00b402580912e9618542d580550a2202742f7923124c61afc05288b10dd604c408981af001a04dc92f827d03b502962b6862f2f7a1c5a04fc371048e01540ee409186e2091c02a801d00620774016804b044602446d282750242167c2ac92a111aa23747d78fad10663f3c145980d0676489404f832d1679024695e884311ae4a842ac81d480ab577c0028055238e0244723801d005a001495e8843010202b430a974b014a388a056c005015a030e2ac8e5e815b24bc95e409180620014734405fa4c61b2c9628019001e185482586810aea2bdcbe086db273a1e5c1534055800a5b946dc401d80aa469402a805f0062095405590ef03b60244021858f257a0b6400e8842815700141104091a4aa073a02fc0550122077202ac0051cae577c0b64053801658fcbc640078d465dda002c03100aa425c41a8fad1f5e001400381b7015600bc9628049268638142d0933903d64d646e5400580a600c402a8163009600bc84b883920ea01dc1678005000e06dc3a683932c36002c2ba904b03d64a2c2d08f8318da3dba029c00500a6017a055d3b3000d024e087829280ff302c625822f188d017e00380a12912558202ac0531e261684003800500a6028405c93b300be01541c9814e80bf001c9628049000a4ecc029802f014202e40e2805f0206048c99c405f838a001c9628049000a00bc3a6961b0aea571499c405580a63c3a003c05500be001c02980b900fe3014783407f800e017c002874d00a6002c77f405f80aa01c40614055800e014c6eb800700aa01fc02980052862017c789407f80aa001c029807f1e0e0014a188053015901fe00283012a29015602a8007012602ac029807f015b3bfc7788157048502ae0028053069a39bc3c98f0f000a0d342fc858700ae144c029802f013a516c41a88391f5e3eb47db833b00fe433c6a48d1b231a05ac0398eb480ff00c40298f1280ab014c0038f068017161cb0d4007800a001c2c38f210015006e2c38f208027169431d90d50025001e005800525f6001c6f9801b001600143a6816300ae167c0db802f0b4a586c2ba9097251620d441c81eb11be41d433d80770c0e0b3c915401b800e3d8a005c007015a3d8c05680ab00fe002c00380c300ae144c2d081b7000a00bc04e80710036501c99c883503d607c40f98faf11be0b8c7db8055068e1694323867b23a2181c2a587090d8206c445688e70c6218cc454882702ca17c41e78ba08037006c79d40ad80fe00142c38053014202e42d2978d01a6191cb0d90d502062faca1880c7069902ae0188f7b005e02aca0388351f5e4f040f588df0b3e015c018807f000e00140568d751ae6169432396350cf619fc30387ff0a961afc06187490781030e0028053014203ca056c02f280e20d47d793c103d6001402980a10172161c2d2978d00e6586c323973f02062fac33f9431069a1f1434e8172815701fc018800b000e001402980a101723db46d08da30b0e1694bc686470206463c1a6407f8062002c017807f046201fc0188007000a014c05080b902de3b4468a8d170b0e5e3414b8103007e49ba03fc02f00fe501c0b788351f5e3b0c8678ed680ff002c770800b005e4cec7bb401b868a5d4a005c0050b4a014c05080b904de44e405f8007800a573484b88351f5e00bc00580572fc64cec7db93c10676) (q (ReplayFast.packedGroup 6 0x15d4a368062801f083c2d9867b0aea19f43ff805f00321914846941728de5cfc007807b0631003e0338019001e0324034831725520f1444d909480d30cac03485d11016079c12c406980b2018e01a816c80bf003c06e9508802f5cac1b49699218e006467795cb010a005c0318647024a4274126805e80c7431c00c905700c60cac677820f1f82572c04285b3171201a2042c08527b2022602c816c810b03aca3f4073819e0a0a031d3d9041e5cfc6d48fc119de0064033905728ea0ce423f8489280618f202fd4d72cd101763a48010809715dc025405b81da019202ac58b0b5208648408073061e035a024cbeb2c362fac00585d300b615dc024840107ea0f1c1e28055292a01b202dc37101da03e4031405597d6174c2c585750ee2100402a86d529121854ab5904a80ab2fac2e9858b0aee01240bc82cb00971fec0e3404997d6002c2d2876108020ffc1fa83c52cfa174cb7293b30b9615dc024981f26ce44348df850c8093022404290aa8083026c962974b0c2a04e4024805b216601f40e2945b263e17bc08980910a2220d441c86a30422214402f8e4f00a900ee010862c806b1ae45ad402f96ee32241168c2280431dbcaaf401d8b0e01f2008c021047e0774018801101b61284156816c80230774010823f003a00c42d986470432436402e85df17ea11041b283612d96067c0088034803b077401780b3003900be11082a3005e028c41c883b10a23f8409881dd0076179c9a093ff045a0aea01ec37100b100860ee80b3004100a6b5d80d4804300c40148021009602d40184021806203942268223016e02c40dd84df0042036c0f480a70642489c41e909f008200fc01e8339174500f62d9805d01ca00f404a945f013a451a01ec5b3059e10bc1c380af0a19008601880e5016e137c05881bb089a088c01e81e9014e2b94010803101ca03448a3839f012d00f6018844d04462d2c0564029817200a404f80a5007a0164055d37f02d900a604f80b90051027e05c80ab01720294111810d013d02e605280b3806239bc02540a5814a0072057c33b013902960e081dd007600c40728271089a088c05280db011607a4afe83392e7102960ee844d044602940188223270202ba056c0ad006102be01881e3015b128491d816c814b07740528271089a07a425e9518814b06f40e08188813f029404f8030814b0294055c0af00790296106832304e2113406284df07a20ce45858461161d027e737809f02d9022e22682a9063a022a04fc0af00b1027610f80d88007000c67c4099800633ea049c0031b8d023600181f8810f000c0ff408180063a7a03ec0031d3501e60018e8e80c7000c676405b800639c202bc0031c2101560018e86807b000c01e404b894205b2020c16d094200c201dc031094205b4abd8041007600fc29985710aee08840189805007e00c407280ef03a200c402e824f009603640f58057042e015202bc1eb0062093c025805d006a09b4bdc80230326015615d8130809701741b28361006901067378071003900ee0b88ce080730c840534031800600e2014c0030d7600f200ec01d005200c40018e8d0356039cab04031800600a407292fb00c500a600180cd003a378cbbd8dc4803b000c75481831c020074073918b22563fe419d8d9b1b3e3e94798803b1cca3fbc167809702924eba00ec731002a060c07385d2802b000c754401387f2607a002c7491029000e01480050442000c0c18591006209540098271002a0c6c194832f039e08fc1a2801d01de39bc0e884df0276212484f83870ad60b3c398863b00fa4d9a00ec0150652073c6c6803104aa093c00181830026077495e884526fe41d412b816d1fa6075200ac003030600c412a85a1002a04c40e991092122004401d816d187e07740f5804b242e211483a87d503a2251c13c8232802b000c0c1803104aa004c00a800f0076010c0ee816d008207448ea81cf003a3ea2020c1dd271600769628232802b000c0c18113006209542d08591002641740598cb9047e06840ec83d103a200540ee93890f0659b200ac003030607640e881ef002608fc1e8817d0062095413880b901e2073c1a284df0fa6005426c851b1829004e0018005002600a40188183044209542c8804100aa074419691090262007409d82d5039e0afc0ee401d8052004c0018183000a08841968041221204c4089859110820684134805503a200c405c8843108a020483a827903aa015c00e81dd01f6047202ac0290026001411080033012060a014d6d300060014ae68e648027001471e81db0b4a000c79895d30c76004c6ed8f252bbe3ba413c8f290ab20262006c6450f8a126a001c00d2da6000a006c003234a00340028e56801b000c00696e5000a00a471940378bde00dc9d9851d2dca19343a4956100b61a8c02a923102b6021c04688db00da607c4299353052500a600693b3000600a428e96e50062193405c80370bde06ec03c923111b6214c3a4956100b601540ad8087011a04cc3738093303d01e600693b30052000cb7280310c9a02e403c402980520032036c7490dcd01ae30b89032c69015631582030c59014e1fd840700d6068a015c06d0da61542006c003000a36e40158e5700a602e4006914080a7012c00280311cd216846718ce70006014c72f85a30e9a4b1430a961b00d615d48f9867903d6) (ReplayFast.packedGroup 6 0xa02dc0eb0005015e06b800280ab086400140538196000a026c01f1c81012e00f8e26807b038400140378b66000a018c5a9000500a61408002803f003c00f401d95d6007456b40239dfe1564783401f80064b2400f80290045007e001801f0e9a000c01880298e8200dc01e8371180200a41cd403d80b6000a01bc065000500ce964800280634b24011402b8006084c0fb4029800600a415a8799040d008e05d8002803b08dc572401b8006038402a40178006003c84097d1126900561f180038036005401891a500621d240188003002e007401185a50036558407f85cb21ae01240158036802f005c018402b8b4a461c3a49561030a45d4b9796d926ee0b4a011c03103420714aa7805680375734018401986f23132001c0310b4a000cab38014802f1d2400b400782c20132001c031003201e4005801d00ae000c00d807c800700c42d2809900063014040802b0c2a3c843a680530aea412c33c84d3000e4c7a00cc01d06e20064007810280335584018400d8e8600e486e400b801e375c0088749001e375c00c8db91996331c04980110b4a00ccb2f8e01038a4b24b0d85750aee01ac022803d102a205c3fc800b07f2607c81284330c1e19dc3168227188a42e4245849f257d002e0078dd70022597c700800b1be6024c96480332c3600646dc800d00463794128883911b216942ba806b008a00f440a8ccb198e2cbc35185290bce188c33b8fd4807b332c66380930046010401e850c808b169410f87ff0cfd01061fc842f303d00f62bb84f109fa104470a90d308fe5ee2019c033001e375c04980110073012c7794033801e375c00885d3001e01746eb402381265dec0ee401f81da174a00ed6d300610066b6981dc802f0074b0d400f802e0006000800f2bbe015a007c0170002003c00f807d0032000c97480410101007e8d2801680335b94049400f801e573400bc0010061003e0008014801b00cc0138df28003213c6c68019002e003c107973f1ff616cc1118617217a0034310956301ba0004011801f0f5a259c4b0896912d623ac4508929204e07946148b65007a01640d88075181e600436e8c31008a18f461280470856306c7c48c17067211342448038808f0674208403d80320034310820f0002088c2d98ffb2e7e003c00b8617217a008c00f87ad12d224a40f28b65185225ac813896711d601640d88075181e600401e80458a120f6c0fb403d841e088c31e8c25102a205c3fc8c45089a122c01cc4e5095a307a00fc5b3041e3fecb9f800f002e006430b90bd001a188400080232ac603741118c3316d20794493892d114623a48138047215a18f46138039060a10ac60e801f102a205c3fc878f0cca1fac226848b09ca12b4610401f84461b7461a8f8918320ce400f8489186e050c6104039985a304403a80590361008e111841300460794493896300722da40238423083e42b41828c48807310949d8944d0f52109c2108b670ef22d745af8b6107be2daa011cb65084e30ca000c20f2e7e16cc00c800d0c42185c111800108260f9c1f5808710e224b40f2802309ee3f52011c023192a109c5bc4023883e10845c04001807a083cb9f85b300320034310956301ba185c85e8017001e3fec11180010f5a257c4b4896b10d624a481381e5008a008c5bc84b1286613a4226805f011600e2011c6170b6604f4043808d097e12dc258817d18c6325c63e8afd019219d40114001807a083cb9f85b3003200343108617001e088c0008c6b00c6011464a4063970204f4258808710de233ca19844d2bfa31e42278463190a0c1c62e4001841e5cfc2d980190c2e011c8568000808f0fe42028fd48003006400686210c7a088c0f2892510d600f4107973f0b66558c06e8617001e3fec0008087097e12dc2588c65193631fc0648675031e008e186830f0046126c2968046800300640068621044607944969027041e5cfc2d9956301ba42f400b800f07de04f45bd847309d211340008068807b083cb9f85b300320034310956301ba185c85e800f1ff6088c19d84bb2e8a019c856803d07d604f403187ad17022dec0f2892d204e11cc274844d06ea01a619c8b7080c712ec4b4896b1252409c0f28b79286613a4226837500bf0ce45b7403d897600f4436887110de258c447892d119e0794031805f2c4a0ac45c08c95193e0de4139406392c660045e5830508261eb463c8c950776018c2748ca506fa1b6c65340638f3e061a02fcc51047a2db201ec4bb010d003600690bd002e0222006c287041e5cfc2d9862d007a05a4322800d256900f60bb8287041e5cfc2d98575252e549c3fc940303ee47ac15e82c90dc90066315820f0cfa1ffc2d9973f02a5005e2d980eb2d32005c5a29410802f03ac107973f2a0616cc240400f841e5cfc2d9800f01d60124ab18b452a4e03ac10795032805003e00b800f180200f4b37400f8032003c3108017041e5cfc7fd85b32ac60374074946d02d9011627b85091fa9005e022800f002e185435c805f07921dc45f580830dbd017e1078035252e1fe42d985752a4e15dc35c90ef0032003c31090bd0c2e18547fd81dd008a176c303973f2cd20aacb8b83d304d61afc366880b0636104431e82d1034207540288221039e075401380a9017a0d5441a4019a6c242f4044400f841e42f4007914301d63fec08d85b30cf6))) (q (q (ReplayFast.packedGroup 6 0x1a40218047006600d4017926f07ea10045f5803a802700dc002803f0102137c11f801f055a004a00ac1630021004e005803f000a004404084df0446135c049800700e6078400e8b8f005210b456e8ae122262bc2003c00b002d001601f84d700965b4c3a480072ac2356c0028015102e002c3de8d5b0aea55843a491a5044600cc00687ff00d60084351878d0fd600642f3862d2a92004c5c740198ab200b429488db11ba214c89281632c92425c70e803d00aa00640dd93528043002c02491a500c6008419b40078016012c0158027007e015c26d84df09c2469411196d3165a1d2426b9561000a5b843f680a301fa35ac41e883902c6014c4a49075000e3d8c167838506f201b401c86bf1ede167438a4007800e5af403b8051009e357c0cb402b807e015c26f91a52da6012c26b8cd51c9255846ad801500a600aa01fc00f03a200fc025405381221844024874921525fc2025c05d2ac100c62c78043006100fe8d28eff0e9203dc011403d8016018472a403180d249ba015c0c31cad00a604a8433171d002e0058029234a17f42c682411a02003c69082a48053020c014858902d900a66ad816c80175734014800b0106088c0b6937f00e100a60418029012e05b42fe858d044602b49b28bdf0fce00c2014c0970155002e00580290b1200aa014c05902da00fc2c680110402348401485328077017cc0f40318076077a011d561001e38cc007804b059a20e483a8157234a356c01980230b9252a4095930e805f103c1fe8b8f1a0d00ae02e951680330a840cc40158b1217242ba805d007a016c00a804b0032014c033802f005600c46238c230702316404c830717b631ec0cd818080630e141c18c3b181602641838b9103360604621402f98960e14644402b80b6019c02e8031009601f42e480150032014c2c4803d00560b741c282d918b2324c0178bdb0cb23c3a017c02f184500ae2c4803d00b646946278f0f1c6600ac77f40678b92005402e804b0032014c2c48575007a016c64e8c8f189a30ac20e837f18b6019c651807508e623344b18f37194101d618391a880cf316c6158099060e2f940cd8181190100c600a85c900623274647822f046e08d46158b7f17ca014c00c8c67095e328440b84cb093a32041228c768063016c01e805d0b92162400a8031102a017400d80910cee017469a801a80630064029807f05ba0e1416c83811912308c62c822917b60264649802f860e07a463d844d093212dc638878507aa227c45a97ff2c1900568d2805b002a3bfc02d803d00ba00542ba803100fa38b47194015802a014c2ba805d00b600bc018c43300d62e3a017c031005e2d8c1178b7c8063056c0178237045630a200ac5890b9215dc02e803d00b6469400a8c9d191e319c40b803106ea012a018cc5b006208d41178be5011a30aa018ce3321b620e446c848c802b172400a881680571954a5440158116469402e8c9118c2023c64686d91916005462c837703fa5fec4a540158116469401e805d0aee16246488c61011e32341608c6f18e20054015844d093e25cc5ed82710252029c5bb402b9c9a02ba00ac08b234a00f402e85c9192231bc6388c61011e323416080310ec21d743c78c8701121b5404e8067002a0be403a802a813b127c0978bda81131724044408f8d7e1c1415c926300360ddc62c8c6f18e24ec44af89372c5e1b14645868f05322ef2045c5890b92017402d91a50116023c931801b0706315489d86df056e02740a2408f8116017463482c10b12172401e805b102e012c1c18c5518de317c0478bb70133127c0f4408f88ca25cc0948271014e2dca046c4cb093e42fc7c5408b8b9201741be801b011302440458677102900660ca80890032323a044c37b06fa311a015c17f005501d62228074810f01c4008820a810b003c01b8ad701322b92038c071010d017e038805e80170564005403f807e002a02ec05d0015020eae6805880d700dc03540398e8600e203ac075011101f60c8807c80f7016c2e94079806e19ea034c0370b0901961738d8280c718b437484330dbe188c0a68f9c808300dc8c38575008a1d24019800f0ff2203c00287df008201a2026c01103a1012e019801b8036012c03295cd0101012e04080010096006c0408031009a559c03d404d8102015c00d80312fc6559c03c404bada6020200dc08300ae17bc326802d010200c4025806302c606ec042801b0c8e0154026940910722144099810f0152067c3a4918703d2199c04740858106012c031808100ae5b4c042804d25aa4c74a2a404b8102015c974939f2da6012a041c08100b65584040405781064694040403b80aa00dc046830f00ad000e02a80a5006201ac3a480450ff201b436f8003086600ec1424099813e0262023c075222d007e02c816c802b007c00a4003808e000a01cc039000501160228002801b003400140af803e430a056c4e3000502a6bf08002814f007c0a040a5a852000a04fd3250005027600f92d68133007c8a34097a8e6000a04ac14b0005024e9e480028123548c00140598006007c02c408da102000a045d1850005022600f911a810f007c0864085803e3afa041c01f1e79020600f81ce80fb007c778407b803e391203cc01f1ddd01d61b4800280d3007c2864067803e0ce2032c01f1e81018e00f8eec80bf007c182405d81ce) (ReplayFast.packedGroup 3 0x3d8c7b7851300a2167400a80170c56181c2a586bf00da000c1558ecf1e4a18d403788fa802f00140ad8621047207ac03c401580a25f52009c0132da6001a009c00b001e001c72b8e65004600cc9cf8e5e80230124003400fa34a001e005800f0026005c00880150032062404381bb000d00661278d8d0031005600a8016803300c400f4017801e0742009c00f00260132003c00703c20062009c00b0142003c038801700e6078400c8aeb15e2058c0094019800a2b94049800f010a2b5c27e8b8e8027002c050800f00e2005c039802702a2079401289271072258c4288310800b001401f80110446004c038801f0b1e)) (q (ReplayFast.packedGroup 2 0x142f392b10d460082002c007002200cc0098d5b0aea011400680410e92006c032862d0c46018c0ad860f0d4645a40048f288007001c00780bf000601ec77f4003800e002c008800f000a004c7b58057017e35c4013809b281206fc41e8835107220ec8928d5b213e237c83a88790aea00cc006806b008a) (ReplayFast.packedGroup 1 0xc000805d000d000eab080068003001c0058013000a000c00092e92fc63c3a002c0070016000c000801300663c1c7bb81bf0e92356c2ba800d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46568 : (runProg 6 (evenMask 217) (s46568,get4 s46568 0) p46568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h100 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s46568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u111 Z3251 111),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R Z4228 u112 112),Z751,Z751⟩,⟨(R u91 Z1384 91),Z5188,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),(R (R Z6871 u54 54) u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3486,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z896,(R Z4516 u100 100),Z896,Z896⟩,⟨Z1529,(R Z5668 u100 100),Z1529,Z1529⟩,⟨(R (R u111 Z2433 111) u112 112),(R (R Z7079 u54 54) u118 118),(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨Z399,Z3691,Z399,Z399⟩,⟨(R u116 Z1034 116),(R Z4787 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u128 Z1647 128),Z6254,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2810,Z7451,Z2810,Z2810⟩⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨Z1214,(R (R Z5039 u112 112) u124 124),Z1214,Z1214⟩,⟨(R u101 Z1899 101),(R (R Z6591 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2951 57),(R (R Z7815 u54 54) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,Z4300,Z771,Z771⟩,⟨(R u27 Z1401 27),(R Z5255 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z6926,(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨Z247,Z3564,Z247,Z247⟩,⟨Z930,(R Z4588 u100 100),Z930,Z930⟩,⟨Z1547,(R (R Z5783 u100 100) u124 124),Z1547,Z1547⟩,⟨Z2537,Z7143,Z2537,Z2537⟩⟩,⟨⟨(R u10 Z460 10),Z3749,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1109,(R (R Z4828 u8 8) u100 100),Z1109,Z1109⟩,⟨Z1728,Z6318,Z1728,Z1728⟩,⟨Z2845,(R (R Z7519 u54 54) u118 118),Z2845,Z2845⟩⟩,⟨⟨Z671,(R Z4004 u8 8),Z671,Z671⟩,⟨Z1239,Z5090,Z1239,Z1239⟩,⟨(R u37 Z1974 37),Z6666,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z804,Z4368,Z804,Z804⟩,⟨(R u85 Z1481 85),Z5352,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2311 101),Z6973,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3599,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z971 91),Z4676,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1580 91),Z6006,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7337,Z2606,Z2606⟩⟩,⟨⟨(R u27 Z524 27),Z3792,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1156,(R (R (R Z4865 u8 8) u100 100) u124 124),Z1156,Z1156⟩,⟨Z1775,(R (R Z6392 u54 54) u118 118),Z1775,Z1775⟩,⟨(R u116 Z2892 116),Z7654,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5113,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6738,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3441,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u1 Z833 1),Z4452,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1510,(R Z5532 u100 100),Z1510,Z1510⟩,⟨(R Z2354 u38 38),Z7010,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z383,Z3644,Z383,Z383⟩,⟨(R Z1013 u52 52),(R Z4755 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1623,(R (R Z6089 u54 54) u118 118),Z1623,Z1623⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7385 u54 54) u118 118),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z570,Z3859,Z570,Z570⟩,⟨(R u85 Z1186 85),Z4926,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1840 u44 44),Z6536,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2934 121),Z7735,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4148,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1356 u74 74),Z5142,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u121 Z2102 121),Z6821,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3294 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z755,(R Z4244 u124 124),Z755,Z755⟩,⟨(R u91 Z1389 91),Z5192,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6889,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩⟩,⟨⟨Z179,Z3495,Z179,Z179⟩,⟨Z905,Z4536,Z905,Z905⟩,⟨Z1534,(R (R Z5710 u100 100) u112 112),Z1534,Z1534⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7108,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z403,Z3708,Z403,Z403⟩,⟨(R u85 Z1073 85),(R Z4795 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u128 Z1651 128),Z6262,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2819,Z7459,Z2819,Z2819⟩⟩,⟨⟨Z642,Z3914,Z642,Z642⟩,⟨(R Z1224 u8 8),Z5069,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1933 101),Z6608,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3351,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z781,Z4320,Z781,Z781⟩,⟨(R u91 Z1421 91),(R (R Z5270 u100 100) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6935,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩⟩,⟨⟨(R Z272 u38 38),Z3572,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z934,(R Z4612 u124 124),Z934,Z934⟩,⟨Z1552,Z5954,Z1552,Z1552⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R Z7160 u54 54) u118 118),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u10 Z471 10),Z3762,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1124 85),(R (R Z4835 u8 8) u124 124),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1737 u38 38),(R (R Z6338 u54 54) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,(R (R Z7536 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z675,(R Z4020 u8 8),Z675,Z675⟩,⟨Z1244,(R Z5095 u112 112),Z1244,Z1244⟩,⟨(R u101 Z1988 101),(R (R Z6703 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z809,(R Z4384 u100 100),Z809,Z809⟩,⟨(R u85 Z1493 85),(R Z5370 u124 124),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2320 101),Z6982,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z332,Z3614,Z332,Z332⟩,⟨(R u91 Z980 91),Z4692,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1590 91),(R (R Z6019 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2621 116),(R (R Z7350 u54 54) u118 118),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3824,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1168,(R Z4879 u8 8),Z1168,Z1168⟩,⟨Z1789,(R (R Z6482 u54 54) u118 118),Z1789,Z1789⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7675 u54 54) u118 118),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z691,Z4088,Z691,Z691⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5120 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2053,Z6746,Z2053,Z2053⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4468,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1515,(R (R Z5548 u100 100) u124 124),Z1515,Z1515⟩,⟨(R Z2376 u112 112),(R (R Z7034 u54 54) u118 118),(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z387,Z3654,Z387,Z387⟩,⟨(R u116 Z1019 116),(R Z4759 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1631 u64 64),Z6094,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R Z7408 u54 54) u118 118),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z582,Z3863,Z582,Z582⟩,⟨(R u85 Z1190 85),(R Z4934 u124 124),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1879 37),Z6548,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2939 121),Z7746,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4164 u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1364 27),Z5159,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2122,Z6829,Z2122,Z2122⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3312 u124 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u111 Z760 111),Z4260,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1393 91),(R Z5205 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),(R (R Z6898 u54 54) u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩⟩,⟨⟨(R Z189 u100 100),Z3512,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z911,Z4552,Z911,Z911⟩,⟨Z1539,(R (R Z5714 u100 100) u124 124),Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z7116,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3719,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4803 u8 8) u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6282 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2829,Z7477,Z2829,Z2829⟩⟩,⟨⟨Z654,Z3950,Z654,Z654⟩,⟨Z1229,(R Z5078 u100 100),Z1229,Z1229⟩,⟨(R u101 Z1940 101),(R (R Z6620 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z789,Z4336,Z789,Z789⟩,⟨(R u91 Z1426 91),(R Z5292 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z6940,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R Z295 u69 69),Z3578,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z941 27),(R Z4640 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1559 27),Z5974,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2571 116),Z7297,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u10 Z480 10),Z3776,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1132,(R (R Z4846 u8 8) u124 124),Z1132,Z1132⟩,⟨(R Z1759 u100 100),Z6343,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2859,(R (R Z7554 u54 54) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z679,(R Z4036 u8 8),Z679,Z679⟩,⟨Z1249,Z5101,Z1249,Z1249⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6721,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z817,(R Z4412 u124 124),Z817,Z817⟩,⟨Z1502,(R (R Z5400 u112 112) u124 124),Z1502,Z1502⟩,⟨Z2332,Z6992,Z2332,Z2332⟩⟩,⟨⟨(R Z347 u69 69),Z3619,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z990,Z4716,Z990,Z990⟩,⟨(R u91 Z1597 91),Z6032,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),Z7360,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3832,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1176 85),(R Z4894 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z1814 u100 100),Z6496,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2923 57),Z7691,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z705,(R Z4112 u124 124),Z705,Z705⟩,⟨(R u10 Z1324 10),Z5132,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2061 u112 112),Z6782,(R Z2061 u112 112),(R Z2061 u112 112)⟩,Z3177⟩⟩,⟨⟨⟨Z141,Z3467,Z141,Z141⟩,⟨Z883,Z4484,Z883,Z883⟩,⟨Z1519,(R Z5598 u100 100),Z1519,Z1519⟩,⟨Z2380,(R (R Z7065 u54 54) u118 118),Z2380,Z2380⟩⟩,⟨⟨Z391,Z3661,Z391,Z391⟩,⟨Z1026,(R (R Z4765 u8 8) u124 124),Z1026,Z1026⟩,⟨(R u128 Z1636 128),Z6136,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R Z2722 u21 21) u54 54),(R (R Z7431 u54 54) u118 118),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u108 Z600 108),Z3873,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1201,(R Z4963 u124 124),Z1201,Z1201⟩,⟨(R u101 Z1889 101),(R (R Z6560 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2943 121),Z7770,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z729,(R Z4180 u124 124),Z729,Z729⟩,⟨(R u27 Z1374 27),(R Z5173 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u10 Z2136 10),Z6842,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u111 Z765 111),(R Z4276 u100 100),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u27 Z1397 27),(R Z5219 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),Z6921,(R u108 Z2205 108),(R u108 Z2205 108)⟩⟩,⟨⟨(R Z193 u100 100),Z3546,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z922,(R Z4572 u100 100),Z922,Z922⟩,⟨Z1543,Z5748,Z1543,Z1543⟩,⟨(R u57 Z2506 57),Z7131,(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4813 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6296,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,Z7504,Z2837,Z2837⟩⟩,⟨⟨(R Z666 u69 69),(R Z3988 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1234,Z5086,Z1234,Z1234⟩,⟨(R u37 Z1961 37),(R (R Z6661 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z798 u8 8),Z4352,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1469 u21 21),Z5316,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2296 37),Z6950,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z300,Z3593,Z300,Z300⟩,⟨(R u27 Z954 27),(R Z4660 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1566 27),Z5994,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2583 116),Z7312,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3786,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1147 u118 118),(R (R (R Z4861 u8 8) u100 100) u112 112),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1763,Z6372,Z1763,Z1763⟩,⟨(R (R Z2884 u52 52) u64 64),Z7643,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z683 10),Z4052,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1253,Z5106,Z1253,Z1253⟩,⟨Z2016,(R (R Z6728 u54 54) u118 118),Z2016,Z2016⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z827 u112 112),(R Z4432 u100 100),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1506,(R Z5454 u100 100),Z1506,Z1506⟩,⟨Z2345,Z6999,Z2345,Z2345⟩⟩,⟨⟨(R Z352 u69 69),Z3635,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1001,(R Z4735 u8 8),Z1001,Z1001⟩,⟨Z1608,Z6070,Z1608,Z1608⟩,⟨(R u116 Z2677 116),Z7368,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,⟨Z1181,(R Z4914 u112 112),Z1181,Z1181⟩,⟨Z1822,(R (R Z6523 u54 54) u118 118),Z1822,Z1822⟩,⟨(R u121 Z2930 121),(R (R Z7709 u54 54) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,Z4132,Z712,Z712⟩,⟨Z1348,Z5137,Z1348,Z1348⟩,⟨(R u57 Z2076 57),Z6791,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3472,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z888,Z4500,Z888,Z888⟩,⟨Z1524,(R (R Z5635 u112 112) u124 124),Z1524,Z1524⟩,⟨(R (R u111 Z2429 111) u112 112),Z7072,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨Z395,Z3668,Z395,Z395⟩,⟨(R u116 Z1030 116),(R Z4770 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1643,(R (R Z6158 u54 54) u118 118),Z1643,Z1643⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7444,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3879,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1206,(R Z5005 u112 112),Z1206,Z1206⟩,⟨(R u101 Z1894 101),Z6572,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2947 57),Z7785,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z746 u47 47),Z4204,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u91 Z1380 91),(R Z5177 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6854,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3252,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,Z4232,Z752,Z752⟩,⟨(R u91 Z1385 91),Z5189,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2160,Z6872,Z2160,Z2160⟩⟩,⟨⟨Z172,Z3489,Z172,Z172⟩,⟨Z898,Z4520,Z898,Z898⟩,⟨Z1530,(R Z5677 u124 124),Z1530,Z1530⟩,⟨(R u111 Z2434 111),Z7080,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z400,Z3692,Z400,Z400⟩,⟨(R u116 Z1035 116),(R Z4788 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u128 Z1648 128),Z6256,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2811,Z7453,Z2811,Z2811⟩⟩,⟨⟨Z634,Z3884,Z634,Z634⟩,⟨Z1216,Z5059,Z1216,Z1216⟩,⟨(R u101 Z1901 101),(R (R Z6592 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2952 57),(R (R Z7840 u54 54) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z777,(R Z4304 u124 124),Z777,Z777⟩,⟨(R u27 Z1402 27),(R Z5258 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R Z6929 u54 54) u118 118),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3566,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z931,(R Z4596 u112 112),Z931,Z931⟩,⟨Z1549,(R Z5784 u100 100),Z1549,Z1549⟩,⟨Z2541,Z7146,Z2541,Z2541⟩⟩,⟨⟨(R u10 Z462 10),Z3756,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1112,(R (R Z4831 u8 8) u112 112),Z1112,Z1112⟩,⟨(R Z1734 u38 38),Z6320,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2849,Z7525,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z672 10),(R Z4008 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1240,Z5091,Z1240,Z1240⟩,⟨(R u101 Z1985 101),Z6668,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,Z4372,Z805,Z805⟩,⟨(R u85 Z1482 85),(R Z5353 u100 100),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6974,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R Z323 u8 8),Z3602,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z973 91),Z4680,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1584 91),Z6008,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2615 u52 52),(R (R Z7340 u54 54) u118 118),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u27 Z529 27),Z3805,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1157,(R (R Z4869 u8 8) u112 112),Z1157,Z1157⟩,⟨Z1786,Z6454,Z1786,Z1786⟩,⟨(R u128 Z2893 128),(R (R Z7657 u54 54) u118 118),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u10 Z688 10),Z4076,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5114,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6740,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u1 Z840 1),Z4456,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1511,(R Z5535 u112 112),Z1511,Z1511⟩,⟨(R Z2355 u38 38),(R (R Z7013 u54 54) u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z384,Z3645,Z384,Z384⟩,⟨(R Z1014 u52 52),(R Z4756 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1628 u64 64),(R (R Z6090 u54 54) u118 118),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7386,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u10 Z576 10),Z3860,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u85 Z1187 85),(R Z4927 u100 100),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6538,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2935 121),(R (R Z7738 u54 54) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4152 u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1357 u74 74),Z5144,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u121 Z2106 121),Z6823,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3299 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z757 111),Z4248,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1390 91),(R Z5198 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2194 u44 44),Z6891,(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩,⟨⟨Z181,Z3508,Z181,Z181⟩,⟨Z906,Z4540,Z906,Z906⟩,⟨Z1536,(R Z5711 u100 100),Z1536,Z1536⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7109,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z404,Z3710,Z404,Z404⟩,⟨(R u85 Z1077 85),(R Z4800 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u128 Z1652 128),Z6264,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2824,Z7462,Z2824,Z2824⟩⟩,⟨⟨Z643,Z3922,Z643,Z643⟩,⟨(R Z1225 u8 8),Z5072,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1935 101),(R (R Z6617 u54 54) u118 118),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2972⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z783,Z4324,Z783,Z783⟩,⟨(R u91 Z1422 91),(R Z5273 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z6936,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩⟩,⟨⟨Z287,Z3574,Z287,Z287⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R (R Z2563 u52 52) u54 54),Z7161,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u10 Z472 10),Z3763,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1126 85),(R Z4836 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1755,(R (R Z6339 u54 54) u118 118),Z1755,Z1755⟩,⟨Z2856,Z7540,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4024 u8 8) u112 112),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1246,Z5096,Z1246,Z1246⟩,⟨(R u111 (R u101 Z1995 101) 111),(R (R Z6704 u54 54) u118 118),(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z811,Z4388,Z811,Z811⟩,⟨Z1496,(R (R Z5375 u100 100) u112 112),Z1496,Z1496⟩,⟨(R u101 Z2322 101),Z6983,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨(R u91 Z982 91),(R Z4700 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1591 91),(R (R Z6020 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2623 116),Z7353,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3828,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1170 u21 21),(R (R Z4884 u8 8) u112 112),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1791,(R (R Z6484 u54 54) u118 118),Z1791,Z1791⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7676,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z699,(R Z4096 u112 112),Z699,Z699⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨(R (R Z2058 u100 100) u112 112),(R (R Z6776 u54 54) u118 118),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1516,(R (R Z5569 u112 112) u124 124),Z1516,Z1516⟩,⟨(R Z2377 u112 112),Z7056,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z388,Z3656,Z388,Z388⟩,⟨Z1021,(R (R Z4761 u8 8) u112 112),Z1021,Z1021⟩,⟨(R Z1632 u64 64),Z6112,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2700,Z7424,Z2700,Z2700⟩⟩,⟨⟨(R Z590 u44 44),Z3864,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1193,Z4935,Z1193,Z1193⟩,⟨(R u37 Z1881 37),(R (R Z6557 u54 54) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2940 121),(R (R Z7756 u54 54) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨(R u27 Z1365 27),(R Z5162 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u10 Z2126 10),Z6830,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,Z4264,Z761,Z761⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨(R u108 Z2200 108),Z6899,(R u108 Z2200 108),(R u108 Z2200 108)⟩⟩,⟨⟨(R Z190 u100 100),Z3515,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z914,(R Z4556 u100 100),Z914,Z914⟩,⟨Z1540,(R Z5715 u100 100),Z1540,Z1540⟩,⟨(R u57 Z2497 57),Z7122,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3721,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4806 u8 8) u112 112),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6284 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2830,(R (R Z7486 u54 54) u118 118),Z2830,Z2830⟩⟩,⟨⟨Z656,(R Z3976 u8 8),Z656,Z656⟩,⟨Z1230,Z5079,Z1230,Z1230⟩,⟨(R Z1957 u118 118),Z6622,(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z790,Z4340,Z790,Z790⟩,⟨(R u91 Z1428 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),(R (R Z6943 u54 54) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3579,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z945 27),Z4644,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1560 27),Z5976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2577,Z7301,Z2577,Z2577⟩⟩,⟨⟨(R u10 Z481 10),Z3778,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1133,(R Z4847 u8 8),Z1133,Z1133⟩,⟨(R Z1760 u100 100),Z6344,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2869,Z7555,Z2869,Z2869⟩⟩,⟨⟨Z680,(R (R Z4040 u8 8) u124 124),Z680,Z680⟩,⟨Z1250,Z5103,Z1250,Z1250⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6722,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z820,Z4416,Z820,Z820⟩,⟨Z1503,Z5420,Z1503,Z1503⟩,⟨Z2333,Z6993,Z2333,Z2333⟩⟩,⟨⟨(R Z348 u69 69),Z3620,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z992,(R Z4724 u124 124),Z992,Z992⟩,⟨(R u91 Z1598 91),Z6062,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),Z7362,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3833,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1177 85),(R (R Z4901 u8 8) u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1815 u100 100),Z6510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2924 57),(R (R Z7694 u54 54) u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z706,Z4116,Z706,Z706⟩,⟨(R u10 Z1327 10),Z5134,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R Z2062 u100 100) u112 112),Z6783,(R (R Z2062 u100 100) u112 112),(R (R Z2062 u100 100) u112 112)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨Z149,Z3469,Z149,Z149⟩,⟨Z884,(R Z4488 u112 112),Z884,Z884⟩,⟨Z1520,Z5600,Z1520,Z1520⟩,⟨(R Z2381 u112 112),Z7066,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨Z392,Z3663,Z392,Z392⟩,⟨Z1027,(R Z4766 u8 8),Z1027,Z1027⟩,⟨Z1640,Z6138,Z1640,Z1640⟩,⟨(R u101 Z2738 101),Z7435,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z608,Z3874,Z608,Z608⟩,⟨Z1202,(R Z4969 u100 100),Z1202,Z1202⟩,⟨(R u101 Z1890 101),Z6562,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2944 121),(R (R Z7773 u54 54) u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z732,Z4184,Z732,Z732⟩,⟨(R u27 Z1377 27),(R Z5174 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u10 Z2137 10),(R (R Z6845 u54 54) u118 118),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u111 Z766 111),Z4280,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u27 Z1398 27),(R Z5240 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2207 111),Z6922,(R u111 Z2207 111),(R u111 Z2207 111)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3547,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z924,(R Z4576 u100 100),Z924,Z924⟩,⟨Z1544,(R Z5751 u124 124),Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R (R Z7134 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1095,(R Z4815 u8 8),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6304,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,Z7506,Z2839,Z2839⟩⟩,⟨⟨(R Z668 u69 69),(R Z3992 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨(R u37 Z1962 37),(R (R Z6662 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z799 u8 8),Z4356,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1470,(R Z5317 u100 100),Z1470,Z1470⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6951,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z317,Z3595,Z317,Z317⟩,⟨(R u27 Z956 27),(R (R Z4664 u112 112) u124 124),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1570 27),Z5996,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,(R (R Z7317 u54 54) u118 118),Z2587,Z2587⟩⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,⟨Z1148,(R (R Z4862 u8 8) u100 100),Z1148,Z1148⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7646,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u10 Z684 10),Z4056,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5109,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2019,Z6732,Z2019,Z2019⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z828 u112 112),Z4436,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1507,(R Z5469 u100 100),Z1507,Z1507⟩,⟨Z2348,Z7001,Z2348,Z2348⟩⟩,⟨⟨Z380,Z3637,Z380,Z380⟩,⟨Z1003,(R Z4751 u8 8),Z1003,Z1003⟩,⟨Z1614,Z6072,Z1614,Z1614⟩,⟨(R u116 Z2680 116),Z7371,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z565,Z3845,Z565,Z565⟩,⟨Z1182,Z4917,Z1182,Z1182⟩,⟨Z1825,(R (R Z6524 u54 54) u118 118),Z1825,Z1825⟩,⟨(R u121 Z2931 121),(R (R Z7720 u54 54) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4136,Z713,Z713⟩,⟨Z1351,(R Z5138 u100 100),Z1351,Z1351⟩,⟨(R u121 Z2093 121),(R (R Z6803 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3475,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z890,(R Z4504 u124 124),Z890,Z890⟩,⟨Z1526,(R Z5653 u100 100),Z1526,Z1526⟩,⟨(R (R u111 Z2430 111) u112 112),Z7073,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨Z396,Z3670,Z396,Z396⟩,⟨(R u116 Z1031 116),(R Z4773 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1644,(R (R Z6160 u54 54) u118 118),Z1644,Z1644⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7445,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z612 u74 74),Z3880,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1208,(R Z5009 u124 124),Z1208,Z1208⟩,⟨(R u101 Z1895 101),Z6580,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2948 57),(R (R Z7794 u54 54) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z747 u47 47),Z4212,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1381 91),(R Z5180 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2148,Z6857,Z2148,Z2148⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u111 Z3257 111),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z753,Z4236,Z753,Z753⟩,⟨(R u91 Z1387 91),(R Z5190 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2168 u74 74),(R (R Z6881 u54 54) u118 118),(R Z2168 u74 74),(R Z2168 u74 74)⟩⟩,⟨⟨Z173,Z3491,Z173,Z173⟩,⟨Z901,(R Z4528 u112 112),Z901,Z901⟩,⟨Z1531,(R (R Z5690 u112 112) u124 124),Z1531,Z1531⟩,⟨Z2450,Z7089,Z2450,Z2450⟩⟩,⟨⟨Z401,Z3694,Z401,Z401⟩,⟨Z1036,(R (R Z4789 u8 8) u100 100),Z1036,Z1036⟩,⟨Z1649,Z6258,Z1649,Z1649⟩,⟨Z2813,Z7455,Z2813,Z2813⟩⟩,⟨⟨Z639,Z3885,Z639,Z639⟩,⟨Z1219,Z5062,Z1219,Z1219⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6595,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z778,Z4308,Z778,Z778⟩,⟨(R u27 Z1403 27),(R Z5261 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z6932,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3568,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z932,Z4600,Z932,Z932⟩,⟨Z1550,(R (R Z5844 u112 112) u124 124),Z1550,Z1550⟩,⟨Z2551,(R (R Z7149 u54 54) u118 118),Z2551,Z2551⟩⟩,⟨⟨(R u10 Z463 10),Z3758,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1122 85),(R Z4833 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1735 u38 38),Z6328,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2850,(R (R Z7528 u54 54) u118 118),Z2850,Z2850⟩⟩,⟨⟨Z673,(R (R Z4012 u8 8) u100 100),Z673,Z673⟩,⟨Z1241,(R Z5092 u100 100),Z1241,Z1241⟩,⟨(R u111 (R u101 Z1986 101) 111),(R (R Z6701 u54 54) u118 118),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z806,Z4376,Z806,Z806⟩,⟨(R u85 Z1487 85),Z5354,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6976,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R Z324 u8 8),Z3603,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z977 91),(R Z4684 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),(R (R Z6017 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),Z7341,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3809,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1158,(R Z4874 u8 8),Z1158,Z1158⟩,⟨Z1787,Z6456,Z1787,Z1787⟩,⟨(R u128 Z2894 128),Z7661,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u10 Z689 10),Z4080,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6742,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z852 u21 21),(R Z4460 u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1512,(R Z5539 u124 124),Z1512,Z1512⟩,⟨Z2374,(R (R Z7024 u54 54) u118 118),Z2374,Z2374⟩⟩,⟨⟨Z385,Z3651,Z385,Z385⟩,⟨Z1016,(R Z4757 u8 8),Z1016,Z1016⟩,⟨(R Z1629 u64 64),(R (R Z6091 u54 54) u118 118),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R Z7395 u54 54) u118 118),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z577 10),Z3861,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u85 Z1188 85),(R Z4930 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6540,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2936 121),Z7739,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z721,Z4156,Z721,Z721⟩,⟨(R Z1358 u74 74),(R Z5153 u100 100),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2112,(R (R Z6826 u54 54) u118 118),Z2112,Z2112⟩,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3305 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4252,Z758,Z758⟩,⟨(R u91 Z1391 91),Z5199,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6892,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩⟩,⟨⟨Z184,Z3509,Z184,Z184⟩,⟨Z908,(R Z4544 u124 124),Z908,Z908⟩,⟨Z1537,(R Z5712 u100 100),Z1537,Z1537⟩,⟨(R (R Z2461 u44 44) u64 64),Z7112,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z405,Z3716,Z405,Z405⟩,⟨(R u85 Z1079 85),(R Z4801 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1653,Z6270,Z1653,Z1653⟩,⟨Z2825,(R (R Z7465 u54 54) u118 118),Z2825,Z2825⟩⟩,⟨⟨Z647,Z3926,Z647,Z647⟩,⟨(R Z1226 u8 8),Z5073,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1936 101),(R (R Z6618 u54 54) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z784,Z4328,Z784,Z784⟩,⟨(R u91 Z1423 91),(R (R Z5274 u100 100) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z6937,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩⟩,⟨⟨Z288,Z3575,Z288,Z288⟩,⟨Z936,Z4620,Z936,Z936⟩,⟨(R u27 Z1554 27),Z5970,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7170 u54 54) u118 118),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨(R u10 Z475 10),Z3764,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1127 85),(R Z4840 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1756,(R (R Z6340 u54 54) u118 118),Z1756,Z1756⟩,⟨Z2857,(R (R Z7543 u54 54) u118 118),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z677 10),(R Z4028 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1247,(R Z5099 u124 124),Z1247,Z1247⟩,⟨(R u101 Z1996 101),Z6713,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z814,(R Z4396 u112 112),Z814,Z814⟩,⟨Z1500,(R Z5378 u100 100),Z1500,Z1500⟩,⟨Z2329,Z6986,Z2329,Z2329⟩⟩,⟨⟨Z336,Z3616,Z336,Z336⟩,⟨Z985,Z4704,Z985,Z985⟩,⟨(R u91 Z1592 91),Z6022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2624 116),Z7356,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3829,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1174 u21 21),(R (R Z4885 u8 8) u112 112),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z1812 u100 100),Z6485,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2904 116),(R (R Z7685 u54 54) u118 118),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z700,Z4100,Z700,Z700⟩,⟨Z1318,Z5129,Z1318,Z1318⟩,⟨(R (R Z2059 u100 100) u112 112),Z6777,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4476 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1517,(R Z5591 u112 112),Z1517,Z1517⟩,⟨(R Z2378 u112 112),Z7059,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z389,Z3658,Z389,Z389⟩,⟨(R u116 Z1022 116),(R Z4762 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1634,Z6130,Z1634,Z1634⟩,⟨(R u37 Z2712 37),Z7425,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,⟨Z1194,(R Z4945 u112 112),Z1194,Z1194⟩,⟨(R u37 Z1885 37),(R (R Z6558 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2941 121),Z7757,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z725,Z4172,Z725,Z725⟩,⟨(R u27 Z1371 27),Z5163,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2134,(R (R Z6836 u54 54) u118 118),Z2134,Z2134⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u111 Z763 111),Z4268,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u27 Z1395 27),Z5209,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6917,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩⟩,⟨⟨(R Z191 u100 100),Z3539,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z918,(R (R Z4564 u100 100) u112 112),Z918,Z918⟩,⟨Z1541,(R (R Z5735 u112 112) u124 124),Z1541,Z1541⟩,⟨(R u57 Z2499 57),(R (R Z7125 u54 54) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3722,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4809 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6286,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2831,Z7502,Z2831,Z2831⟩⟩,⟨⟨Z660,(R Z3980 u8 8),Z660,Z660⟩,⟨Z1232,(R Z5081 u112 112),Z1232,Z1232⟩,⟨Z1958,Z6623,Z1958,Z1958⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3372,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z793,(R Z4344 u112 112),Z793,Z793⟩,⟨(R Z1446 u124 124),(R Z5300 u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2285 37),Z6944,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3589,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z947 27),(R Z4652 u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u27 Z1564 27),Z5986,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2581 116),(R (R Z7304 u54 54) u118 118),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u10 Z482 10),Z3780,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1135,(R (R Z4849 u8 8) u100 100),Z1135,Z1135⟩,⟨(R Z1761 u100 100),Z6362,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R Z7564 u54 54) u118 118),(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z681,(R Z4044 u8 8),Z681,Z681⟩,⟨Z1251,Z5104,Z1251,Z1251⟩,⟨(R u101 Z2000 101),Z6723,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z825 u112 112),Z4424,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1504,(R Z5421 u100 100),Z1504,Z1504⟩,⟨Z2341,Z6995,Z2341,Z2341⟩⟩,⟨⟨(R Z349 u69 69),Z3632,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z995,(R Z4728 u124 124),Z995,Z995⟩,⟨Z1603,Z6064,Z1603,Z1603⟩,⟨Z2646,Z7364,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3835,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1178 85),Z4904,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1817,(R (R Z6521 u54 54) u118 118),Z1817,Z1817⟩,⟨(R u57 Z2926 57),Z7699,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z707,Z4120,Z707,Z707⟩,⟨Z1329,(R Z5135 u124 124),Z1329,Z1329⟩,⟨(R (R Z2063 u100 100) u112 112),Z6784,(R (R Z2063 u100 100) u112 112),(R (R Z2063 u100 100) u112 112)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨Z885,Z4492,Z885,Z885⟩,⟨Z1521,Z5602,Z1521,Z1521⟩,⟨(R u111 Z2420 111),Z7070,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨Z393,Z3665,Z393,Z393⟩,⟨(R u116 Z1028 116),(R Z4767 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1641 128),Z6146,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u101 Z2740 101),Z7438,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3875,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1203,Z4975,Z1203,Z1203⟩,⟨(R u101 Z1891 101),Z6564,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2945 121),Z7774,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z735,Z4196,Z735,Z735⟩,⟨(R u91 Z1378 91),(R (R Z5175 u112 112) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2138 u44 44),Z6846,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u111 Z768 111),(R Z4288 u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u27 Z1399 27),(R Z5244 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 Z2209 111),Z6923,(R u111 Z2209 111),(R u111 Z2209 111)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3550,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z927,(R (R Z4580 u100 100) u124 124),Z927,Z927⟩,⟨Z1545,(R (R Z5770 u100 100) u112 112),Z1545,Z1545⟩,⟨(R u121 Z2519 121),Z7135,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1106,(R Z4826 u8 8),Z1106,Z1106⟩,⟨Z1712,Z6312,Z1712,Z1712⟩,⟨Z2841,(R (R Z7509 u54 54) u118 118),Z2841,Z2841⟩⟩,⟨⟨(R Z669 u69 69),(R Z3996 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1237,Z5088,Z1237,Z1237⟩,⟨(R u37 Z1970 37),(R (R Z6663 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z801 u8 8),(R Z4360 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1473 u21 21),(R Z5330 u100 100),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2307 101),(R (R Z6956 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z320,Z3596,Z320,Z320⟩,⟨(R u91 Z967 91),(R Z4668 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1571 27),Z5998,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u118 118),Z7333,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1154,(R (R Z4863 u8 8) u100 100),Z1154,Z1154⟩,⟨Z1771,Z6380,Z1771,Z1771⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7649 u54 54) u118 118),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z685,Z4064,Z685,Z685⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5111,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2028,Z6733,Z2028,Z2028⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z829 u112 112),(R Z4444 u112 112),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1508,(R (R Z5491 u112 112) u124 124),Z1508,Z1508⟩,⟨(R Z2351 u38 38),Z7003,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z381,Z3641,Z381,Z381⟩,⟨Z1006,(R Z4752 u8 8),Z1006,Z1006⟩,⟨Z1617,Z6078,Z1617,Z1617⟩,⟨(R u116 Z2686 116),(R (R Z7374 u54 54) u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u10 Z566 10),Z3854,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1183,Z4921,Z1183,Z1183⟩,⟨Z1831,Z6534,Z1831,Z1831⟩,⟨(R u121 Z2932 121),(R (R Z7730 u54 54) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z717,Z4140,Z717,Z717⟩,⟨(R Z1354 u74 74),Z5139,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2096 121),Z6804,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨Z165,Z3477,Z165,Z165⟩,⟨Z892,Z4508,Z892,Z892⟩,⟨Z1527,(R Z5656 u112 112),Z1527,Z1527⟩,⟨(R (R u111 Z2431 111) u112 112),Z7074,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨Z397,Z3689,Z397,Z397⟩,⟨Z1032,(R (R Z4781 u8 8) u124 124),Z1032,Z1032⟩,⟨(R u128 Z1645 128),Z6162,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2806,Z7447,Z2806,Z2806⟩⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨Z1210,(R (R Z5014 u100 100) u112 112),Z1210,Z1210⟩,⟨(R u101 Z1896 101),(R (R Z6589 u54 54) u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2949 57),(R (R Z7805 u54 54) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z748 u47 47),(R Z4216 u100 100),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u91 Z1382 91),Z5181,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2154 108),(R (R Z6860 u54 54) u118 118),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3292 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z754 111),Z4240,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1388 91),(R Z5191 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,Z6886,Z2170,Z2170⟩⟩,⟨⟨Z178,Z3493,Z178,Z178⟩,⟨Z904,Z4532,Z904,Z904⟩,⟨Z1532,(R Z5708 u100 100),Z1532,Z1532⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7092 u54 54) u118 118),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z402,Z3696,Z402,Z402⟩,⟨(R u85 Z1070 85),(R (R Z4792 u8 8) u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u128 Z1650 128),Z6260,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2815,(R (R Z7458 u54 54) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z640,Z3886,Z640,Z640⟩,⟨(R Z1222 u8 8),(R Z5066 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1932 101),Z6606,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,Z4312,Z780,Z780⟩,⟨(R u27 Z1404 27),(R Z5265 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6934,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3570,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z933,Z4608,Z933,Z933⟩,⟨Z1551,(R (R Z5847 u112 112) u124 124),Z1551,Z1551⟩,⟨Z2561,Z7150,Z2561,Z2561⟩⟩,⟨⟨(R u10 Z466 10),Z3760,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1123 85),(R Z4834 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1736,(R (R Z6337 u54 54) u118 118),Z1736,Z1736⟩,⟨Z2853,Z7531,Z2853,Z2853⟩⟩,⟨⟨Z674,(R Z4016 u8 8),Z674,Z674⟩,⟨Z1243,Z5093,Z1243,Z1243⟩,⟨(R u101 Z1987 101),(R (R Z6702 u54 54) u118 118),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3386,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z808,Z4380,Z808,Z808⟩,⟨(R u85 Z1488 85),(R Z5363 u100 100),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z6979 u54 54) u118 118),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨Z326,Z3613,Z326,Z326⟩,⟨(R u91 Z979 91),Z4688,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),(R (R Z6018 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),Z7347,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3823,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1167,(R (R Z4876 u8 8) u112 112),Z1167,Z1167⟩,⟨Z1788,Z6464,Z1788,Z1788⟩,⟨Z2895,(R (R Z7664 u54 54) u118 118),Z2895,Z2895⟩⟩,⟨⟨(R u10 Z690 10),(R Z4084 u100 100),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5117 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6745 u54 54) u118 118),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u65 Z859 65),Z4464,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,(R Z5547 u100 100),Z1513,Z1513⟩,⟨Z2375,Z7025,Z2375,Z2375⟩⟩,⟨⟨Z386,Z3652,Z386,Z386⟩,⟨Z1018,(R (R Z4758 u8 8) u100 100),Z1018,Z1018⟩,⟨(R Z1630 u64 64),(R (R Z6092 u54 54) u118 118),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7401,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z579 10),Z3862,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u85 Z1189 85),Z4931,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1878 37),Z6546,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2937 121),(R (R Z7745 u54 54) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4160,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1363 27),(R Z5158 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z6827,Z2117,Z2117⟩,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 Z759 111),Z4256,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1392 91),(R Z5201 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6895,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩⟩,⟨⟨Z188,Z3510,Z188,Z188⟩,⟨Z909,Z4548,Z909,Z909⟩,⟨Z1538,(R Z5713 u100 100),Z1538,Z1538⟩,⟨Z2488,(R (R Z7115 u54 54) u118 118),Z2488,Z2488⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨(R u85 Z1083 85),(R Z4802 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨Z2827,(R (R Z7476 u54 54) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z650,Z3930,Z650,Z650⟩,⟨(R Z1227 u8 8),Z5077,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1938 101),(R (R Z6619 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3355,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z787,(R Z4332 u100 100),Z787,Z787⟩,⟨(R u91 Z1425 91),(R Z5282 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z6938,Z2276,Z2276⟩⟩,⟨⟨(R Z294 u69 69),Z3577,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z938 27),(R Z4624 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1558 27),Z5972,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2570 116),Z7296,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3775,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1129 85),(R (R Z4842 u8 8) u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1758,Z6341,Z1758,Z1758⟩,⟨Z2858,Z7544,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z678 10),(R Z4032 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1248,Z5100,Z1248,Z1248⟩,⟨(R u101 Z1997 101),Z6716,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z815,Z4400,Z815,Z815⟩,⟨Z1501,(R Z5380 u100 100),Z1501,Z1501⟩,⟨Z2330,(R (R Z6989 u54 54) u118 118),Z2330,Z2330⟩⟩,⟨⟨Z343,Z3618,Z343,Z343⟩,⟨Z989,(R Z4712 u124 124),Z989,Z989⟩,⟨(R u91 Z1596 91),Z6030,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2626 116),(R (R Z7359 u54 54) u118 118),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3830,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1175 85),(R (R Z4887 u8 8) u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1813 u100 100),Z6488,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2915 57),Z7688,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z701,Z4108,Z701,Z701⟩,⟨(R u10 Z1323 10),(R Z5131 u112 112),(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R Z2060 u100 100),Z6781,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z3158⟩⟩,⟨⟨⟨Z139,Z3465,Z139,Z139⟩,⟨(R u85 (R u65 Z875 65) 85),Z4480,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1518,Z5596,Z1518,Z1518⟩,⟨(R Z2379 u112 112),Z7062,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z390,Z3660,Z390,Z390⟩,⟨(R u116 Z1025 116),(R Z4764 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1635,Z6134,Z1635,Z1635⟩,⟨(R u37 Z2714 37),Z7428,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z598 108),Z3868,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1199,(R Z4959 u112 112),Z1199,Z1199⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6559 u54 54) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7766 u54 54) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,Z4176,Z726,Z726⟩,⟨(R u27 Z1372 27),Z5164,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u10 Z2135 10),Z6840,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z764,Z4272,Z764,Z764⟩,⟨(R u27 Z1396 27),(R Z5215 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6920,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩⟩,⟨⟨(R Z192 u100 100),Z3545,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z920,(R Z4568 u100 100),Z920,Z920⟩,⟨Z1542,(R Z5737 u112 112),Z1542,Z1542⟩,⟨(R u57 Z2503 57),Z7128,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u1 Z417 1),Z3724,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4811 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6288,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2832,Z7503,Z2832,Z2832⟩⟩,⟨⟨(R Z665 u69 69),(R Z3984 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1233,Z5084,Z1233,Z1233⟩,⟨(R u37 Z1959 37),Z6624,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3373,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z796,Z4348,Z796,Z796⟩,⟨Z1447,(R Z5310 u124 124),Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z6949,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3591,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z951 27),(R Z4656 u112 112),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u27 Z1565 27),Z5990,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2582 116),Z7305,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u10 Z484 10),Z3784,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1138,(R Z4853 u8 8),Z1138,Z1138⟩,⟨(R Z1762 u100 100),Z6370,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R Z7640 u54 54) u118 118),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4048 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1252,(R Z5105 u100 100),Z1252,Z1252⟩,⟨Z2011,Z6725,Z2011,Z2011⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z826 u112 112),Z4428,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1505,(R Z5433 u100 100),Z1505,Z1505⟩,⟨Z2342,(R (R Z6998 u54 54) u118 118),Z2342,Z2342⟩⟩,⟨⟨(R Z350 u69 69),Z3633,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1000,(R Z4733 u8 8),Z1000,Z1000⟩,⟨Z1606,Z6066,Z1606,Z1606⟩,⟨(R u116 Z2674 116),(R (R Z7367 u54 54) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3839,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨Z1819,(R (R Z6522 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u57 Z2929 57),(R (R Z7702 u54 54) u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,Z4128,Z711,Z711⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨(R u57 Z2067 57),(R (R Z6790 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3471,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z887,Z4496,Z887,Z887⟩,⟨Z1523,(R Z5613 u100 100),Z1523,Z1523⟩,⟨(R u111 Z2427 111),Z7071,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z394,Z3666,Z394,Z394⟩,⟨Z1029,(R Z4768 u8 8),Z1029,Z1029⟩,⟨(R u128 Z1642 128),Z6148,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7441 u54 54) u118 118),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3876,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1205,(R Z5002 u100 100),Z1205,Z1205⟩,⟨(R u101 Z1892 101),Z6570,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2946,(R (R Z7784 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z745,Z4200,Z745,Z745⟩,⟨(R u91 Z1379 91),(R Z5176 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),(R (R Z6853 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u111 Z770 111),Z4292,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u27 Z1400 27),(R Z5251 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 Z2214 111),Z6924,(R u111 Z2214 111),(R u111 Z2214 111)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3563,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z929,(R Z4584 u100 100),Z929,Z929⟩,⟨Z1546,(R (R (R Z5771 u100 100) u112 112) u124 124),Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z7142 u54 54) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z455 u74 74),Z3746,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1107,(R Z4827 u8 8),Z1107,Z1107⟩,⟨Z1726,Z6316,Z1726,Z1726⟩,⟨Z2843,Z7512,Z2843,Z2843⟩⟩,⟨⟨(R Z670 u69 69),(R Z4000 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1238,Z5089,Z1238,Z1238⟩,⟨(R u37 Z1971 37),(R (R Z6664 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z803 u8 8),Z4364,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1475 85),Z5341,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),Z6972,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3598,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z970 91),(R Z4672 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1572 27),Z6000,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7334,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z522 27),Z3791,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1155,(R (R Z4864 u8 8) u100 100),Z1155,Z1155⟩,⟨Z1773,(R (R Z6390 u54 54) u118 118),Z1773,Z1773⟩,⟨(R u116 Z2891 116),Z7652,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5112 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2032 u38 38),Z6734,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z830,Z4448,Z830,Z830⟩,⟨Z1509,(R Z5511 u100 100),Z1509,Z1509⟩,⟨(R Z2353 u38 38),(R (R Z7006 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z382,Z3642,Z382,Z382⟩,⟨(R Z1011 u52 52),(R Z4753 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1620,Z6080,Z1620,Z1620⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7375,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z567 10),Z3858,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1184,Z4924,Z1184,Z1184⟩,⟨(R (R Z1839 u44 44) u52 52),Z6535,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2933 121),Z7733,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4144,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1355,(R Z5141 u112 112),Z1355,Z1355⟩,⟨(R u121 Z2100 121),Z6820,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3483,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z894,Z4512,Z894,Z894⟩,⟨Z1528,(R Z5660 u124 124),Z1528,Z1528⟩,⟨(R (R u111 Z2432 111) u112 112),Z7076,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z398,Z3690,Z398,Z398⟩,⟨(R u116 Z1033 116),(R Z4786 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1646,Z6164,Z1646,Z1646⟩,⟨Z2807,(R (R Z7450 u54 54) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z619,Z3882,Z619,Z619⟩,⟨Z1212,(R Z5017 u100 100),Z1212,Z1212⟩,⟨(R u101 Z1898 101),(R (R Z6590 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7806,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z749 u47 47),Z4220,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1383 91),Z5182,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2155 108),Z6861,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46568 ok46568)
