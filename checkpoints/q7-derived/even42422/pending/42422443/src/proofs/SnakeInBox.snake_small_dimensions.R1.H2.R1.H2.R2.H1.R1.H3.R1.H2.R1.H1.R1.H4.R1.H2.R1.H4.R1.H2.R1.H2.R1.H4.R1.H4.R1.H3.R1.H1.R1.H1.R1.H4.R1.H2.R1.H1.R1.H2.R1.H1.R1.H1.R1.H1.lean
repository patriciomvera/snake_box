import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 1062946276331094064) (lf 57349)) (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848834) (lf 1062947927477813256) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742819) (lf 6493947545257412608012) (lf 7315742819) (lf 7315742819))) (node (node (lf 147335430619140) (lf 3293521) (lf 9445732885811436437596) (lf 147335430619140)) (node (lf 1080969475564863656) (lf 109962840309806) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 184724396580936) (lf 846764694902824992) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056437) (lf 8781343811501069385742) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 131956428996704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586587) (lf 135802839941188) (lf 6107586587) (lf 6107586587)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104918) (lf 1035935128222482476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1080969475765305396) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 693629114103578632) (lf 53332689952801) (lf 53332689952801)) (node (lf 14167680482238421270592) (lf 8707854082677108604960) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1597587) (lf 3440943) (lf 1071960072789737532) (lf 1597587)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 12101424440460528091144) (lf 135799081844748) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68726792429613) (lf 96766418878476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95668115988614) (lf 3277149) (lf 95668115988614) (lf 95668115988614)) (node (lf 134153036538034) (lf 16107700288) (lf 134153036538034) (lf 134153036538034)) (node (lf 14295916741) (lf 12013928496) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 9530114062) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 15033983072) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860077) (lf 8486403080700132130846) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567305453124927572) (lf 122057803939910) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 139105067180221) (lf 1153006175592693786) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677893785) (lf 1116999922454822970) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862534689) (lf 8486529204579442917448) (lf 70922862534689) (lf 70922862534689)) (node (lf 141302345474209) (lf 9127460872) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956250817) (lf 107764756545596) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8191345268403510935620) (lf 4764803079)) (node (lf 131403519221903) (lf 16644276344) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925327) (lf 806241099852414990) (lf 1925327) (lf 1925327)) (node (lf 9298240007367613317292) (lf 8781496932788888633356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1243039678253383684) (lf 3244397) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 1564839) (lf 139653010145376) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 14765416540) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 882783596988366862) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 131951596429336) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 1080987067146305576) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976408625308) (lf 140746078945331) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 122056528871456) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 1035937878545055816) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 1117024664016584800) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079493) (lf 882780299124572168) (lf 134706081079493) (lf 134706081079493)) (node (lf 3383707) (lf 14764703814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 1153043558988234822) (lf 9740205143286557491204)) (node (lf 1369129474381414440) (lf 123156577386536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465167) (lf 792718200235491354) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762097385646) (lf 1071933684510752780) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 131952670900264) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 96765009854512) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 8191345238716696985614) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357615247) (lf 1008913529518686238) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 630578719991365640) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 8117450185926272122912) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101716705222793) (lf 1035951072684589152) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910847266882) (lf 806229004821676040) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720846502) (lf 8707854069482969071624) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 140752387571806) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 8707863098672456384560) (lf 155655)) (node (lf 59927477723149) (lf 138554572824700) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217821735768159698950) (lf 806229005090111500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 8117261023746805940236) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 417827) (lf 105565196386356) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 135800424022048) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 7231844330904412749838) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426299748362) (lf 1597596) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107355) (lf 1117019161895043174) (lf 12685107355) (lf 12685107355)) (node (lf 16846135515) (lf 999906881429028932) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019293) (lf 792718202181648410) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1318945) (lf 878304193998700596) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1080969476167958586) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313249) (lf 87970057289736) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002305) (lf 8781650066171335786528) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3309873) (lf 8781650081564498575420) (lf 872488965)) (node (lf 61027123585039) (lf 136349643374616) (lf 61027123585039) (lf 61027123585039)) (node (lf 745551) (lf 990890333708189708) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 9395896332) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837191354310790) (lf 3211615) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417831) (lf 125357748158536) (lf 417831) (lf 417831)) (node (lf 16443416773) (lf 16577429564) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 130851414065166) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 1966147) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 1144046257351671838) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766869) (lf 135805658841158) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719037) (lf 1071941381092147226) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1008894837821505688) (lf 963877535526600768) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 1080990367828721736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323)) (node (lf 9482770506746634698944) (lf 122058407919676) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 8781650085962545086532) (lf 4764917767)) (node (lf 16040583343) (lf 105563719991326) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173398220994) (lf 98415820718094) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 8191237151226128269324) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080563219) (lf 3162479) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 16913399932) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 15839158380) (lf 15101255833) (lf 15101255833)) (node (lf 1040503) (lf 8781532962685419290638) (lf 1040503) (lf 1040503))) (node (node (lf 34636831121423) (lf 1144021517937393688) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557073053) (lf 1080990365681238056) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701855) (lf 999920075568562268) (lf 69825498701855) (lf 69825498701855)) (node (lf 69826438225983) (lf 7231916398394055458848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15503515811) (lf 1144024269602144328) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134155788370116) (lf 74772159971336) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211529) (lf 17180917830) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370117) (lf 3342663) (lf 999920069864292432) (lf 110511187370117)) (node (lf 106114751783081) (lf 102266124582956) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 84667764465690) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 8781641047976964751372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 3187075) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 131952939335724) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 1071955129416925232) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 9445804900524521013262) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326807) (lf 878300894658461736) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 1080989266438029356) (lf 8523358271) (lf 8523358271)) (node (lf 140202699514015) (lf 8781280757807751200776) (lf 140202699514015) (lf 140202699514015)) (node (lf 2105473) (lf 87966299504672) (lf 2105473) (lf 2105473))) (node (node (lf 101166412513416) (lf 1117015865977405536) (lf 101166412513416) (lf 101166412513416)) (node (lf 125908377215173) (lf 846751500763291656) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016393) (lf 8781713103371979554824) (lf 8121016393) (lf 8121016393)) (node (lf 3326223) (lf 882802288686039088) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 882808885755805756) (lf 1106053)) (node (lf 12684992653) (lf 1144052856904466556) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 9396215820) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943843) (lf 87970325725196) (lf 16040943843) (lf 16040943843))) (node (node (lf 112161730035853) (lf 3359063) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466531) (lf 138550545711156) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 135800424103968) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 8191075022739054264334) (lf 2056419) (lf 2056419))) (node (node (lf 120409073885339) (lf 13087653934) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 1144050655263965304) (lf 16845889723) (lf 16845889723)) (node (lf 14967070875) (lf 1112519962998456388) (lf 14967070875) (lf 14967070875)) (node (lf 68727329366109) (lf 882790194729222170) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53330676293657) (lf 1008913530995081268) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 1080973874617188416) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 720650711867850760) (lf 15101321437) (lf 15101321437)) (node (lf 141304358904033) (lf 107763951239216) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 1062957271447289924) (lf 4630618117)) (node (lf 11879702695) (lf 12483526714) (lf 11879702695) (lf 11879702695)) (node (lf 876635) (lf 1112519959240359948) (lf 876635) (lf 876635)) (node (lf 132507057823917) (lf 130851279847436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (node (lf 1515699) (lf 139651399532616) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 573491) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980582645) (lf 792711605111881742) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719763613) (lf 17047249022) (lf 121508719763613) (lf 121508719763613)) (node (lf 11658900734477227950124) (lf 1080969474959999016) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 139103322218653) (lf 122057803939920) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 8707863086577828479002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453062808) (lf 131954280783936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691323553) (lf 1117024662405972040) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 8191147077034557440008) (lf 15504007331) (lf 15504007331)) (node (lf 3195139) (lf 13153910852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 130849266335814) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 125354929586206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 135799216144398) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 990868890010042380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3482023) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 1080958478769815576) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 16577839214) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 1062927584633339918) (lf 2089207) (lf 2089207))) (node (node (lf 34636696870927) (lf 109964250284104) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971869) (lf 1144046258022760488) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364418591) (lf 1071977664975962163) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 8191147090228696973344) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 131955624009812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 1144046262183510118) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449927779) (lf 1071931485487415304) (lf 7449927779) (lf 7449927779)) (node (lf 3326217) (lf 15972810832) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812293645844612) (lf 3244363) (lf 1062971565098647632) (lf 900812293645844612)) (node (lf 132503030833321) (lf 123156845821996) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966972559) (lf 990890334647713818) (lf 14966972559) (lf 14966972559)) (node (lf 132507124990128) (lf 9445732841830971326476) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805780631) (lf 3416479) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 1008911880117026880) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 103358791122995) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 96767358402586) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 963877533915988008) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1135039059036438572) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161129118) (lf 6493893499862860808200) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 1071944679626948640) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15772016813) (lf 131956697751652) (lf 15772016813) (lf 15772016813)) (node (lf 8412670172896167502018) (lf 135798813409288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8120999977) (lf 6936615359831718608908) (lf 8120999977) (lf 8120999977)) (node (lf 3277077) (lf 8781532981377116962864) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 103359462293564) (lf 1204359)) (node (lf 130304812916909) (lf 98966247473176) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416069) (lf 1112492471449255948) (lf 5436416069) (lf 5436416069)) (node (lf 2056427) (lf 8117288045344570212364) (lf 2056427) (lf 2056427))) (node (node (lf 9961593097067773902854) (lf 3539287) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103366442524850) (lf 138550948364346) (lf 103366442524850) (lf 103366442524850)) (node (lf 7852499029) (lf 1112518861070893088) (lf 7852499029) (lf 7852499029)) (node (lf 1859763) (lf 96766553096206) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026805) (lf 8412490003615593103390) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 16576544838) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 990876586591436826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297089473536073752) (lf 1135014320561684532) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 35738221944865) (lf 1144046259633373248) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321377) (lf 96766150443016) (lf 15101321377) (lf 15101321377)) (node (lf 141304224751809) (lf 122057602613296) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 999906875724660804) (lf 13221601413)) (node (lf 97318524477583) (lf 15033663584) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794253) (lf 806232303759261710) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 792710505600253964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3556974597) (lf 3309929) (lf 3556974597) (lf 3556974597)) (node (lf 2023609) (lf 139652339056726) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 1466448) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 7231970431693979353102) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853224602) (lf 878307490654584856) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187741) (lf 8486403086197690269736) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265136760400524181660) (lf 129750358917200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513900345131228) (lf 107762877497376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1859747) (lf 1144021520621748288) (lf 1859747) (lf 1859747)) (node (lf 106115557105825) (lf 9298185950421209350228) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852630117) (lf 846751501434454024) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 129755526299716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 747680011046158471) (lf 3227973) (lf 1071977664975962182) (lf 747680011046158471)) (node (lf 35737416622121) (lf 98967321215016) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 720660606197432346) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 1152998479011299340) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1144001177240715294) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 96761721282608) (lf 14295834777) (lf 14295834777)) (node (lf 8658034745) (lf 999877188910710798) (lf 8658034745) (lf 8658034745))) (node (node (lf 86441664369572614550798358) (lf 125357413072996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697948) (lf 8486367059599694495788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862875) (lf 1153057309192093790) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358756543) (lf 846764695573987360) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3825606697) (lf 131955758227542) (lf 3825606697) (lf 3825606697)) (node (lf 1728707) (lf 135802302988339) (lf 1728707) (lf 1728707)) (node (lf 135255904018658) (lf 1062924286098538504) (lf 135255904018658) (lf 135255904018658)) (node (lf 3260685) (lf 130856648556636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3178833) (lf 1153051255569743952) (lf 106507)) (node (lf 8855301943827497320616) (lf 136350985551916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513262256791076936) (lf 12013797408) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958515) (lf 693632412638461966) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 3383707) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405299277976) (lf 1035937875927810120) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6241869851) (lf 999902477677985843) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 10335420442) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 131954482937896) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1080966176827719726) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 8190993954647226564616) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590849) (lf 1062937480238071840) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 128654538801314) (lf 131956831207435) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670172895966150788) (lf 135798813491208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843396739112) (lf 8117206980551277395980) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3473689) (lf 1062946276331012144) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 1071953475720052784) (lf 155653)) (node (lf 33538393350157) (lf 136355549569144) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 1071955126732570632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 7231817308207136849932) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988890263601156) (lf 3342673) (lf 8781713150650979549278) (lf 1206988890263601156)) (node (lf 1466419) (lf 125356003328046) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 882803943993278496) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 87970459942926) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845061103626) (lf 3211649) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819341499) (lf 1135030261869674592) (lf 12819341499) (lf 12819341499)) (node (lf 8255135771) (lf 107764152664132) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 140747824168986) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104910) (lf 1116999921515298860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 8486403092794760036404) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329633) (lf 693629114774667272) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238152835136) (lf 8781641058972081029152) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1597603) (lf 3178801) (lf 1153024867290366012) (lf 1597603)) (node (lf 61026184060967) (lf 117657945423896) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 98415686582284) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 103363488743436) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113260302033030) (lf 3293533) (lf 113260302033030) (lf 113260302033030)) (node (lf 516153) (lf 138551351017536) (lf 516153) (lf 516153)) (node (lf 121510330785989) (lf 16577331248) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 120955809267726) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638235) (lf 15302418532) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977645) (lf 1080987066475216926) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567320846489067610) (lf 129754385449030) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067049149) (lf 990876586591518746) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123708011454621) (lf 1144021520219095098) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 1080989268317077576) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821409) (lf 120955406614536) (lf 17248821409) (lf 17248821409)) (node (lf 141303419248833) (lf 12617039932) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543626759) (lf 3195197) (lf 8707854102468317904964) (lf 1543626759)) (node (lf 11745419407) (lf 16912711804) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 846754799298174990) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 882782497476739084) (lf 1957999) (lf 1957999))) (node (node (lf 1243039680132431876) (lf 3260781) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 1564823) (lf 16107995236) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 16577691740) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 882783597659455502) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165851) (lf 131954482806808) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 8486529186987256873000) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 140749501890640) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 129753110380576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766215) (lf 131954818703432) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 1135039062526099552) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260036) (lf 8191237149027105013768) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424519) (lf 14898937926) (lf 3424519) (lf 3424519)))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 1071986461069115462) (lf 9740205152082650513412)) (node (lf 97318524526761) (lf 16107503656) (lf 97318524526761) (lf 97318524526761)) (node (lf 6375989319) (lf 846761396367941658) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 1152998479011381260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797335) (lf 3449251) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 1116985077034582056) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 135801497845808) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 8707863079980758712334) (lf 17249018041) (lf 17249018041))) (node (node (lf 105014166282395) (lf 1026907583170502686) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 8486403088396713525292) (lf 4362592315) (lf 4362592315)) (node (lf 122610245099679) (lf 8117197971152999383048) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 8191237162221244547104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828759099802173576) (lf 131956428505099) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953868501719538221060) (lf 9127223304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016421) (lf 8707863076682223829000) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 130857722298476) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 8781650074967428808752) (lf 548871)) (node (lf 12685025453) (lf 139654084452478) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 806232303625043980) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 8191048000041778364428) (lf 15906726115) (lf 15906726115))) (node (node (lf 94568470126724) (lf 3424597) (lf 94568470126724) (lf 94568470126724)) (node (lf 417811) (lf 109963242962996) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 87966299349024) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 720654010402734094) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 13087522846) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16845873339) (lf 136355549249656) (lf 16845873339) (lf 16845873339)) (node (lf 14832853147) (lf 1112511166905303108) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492573) (lf 8191147086930162090010) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342749209) (lf 878307492533633076) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751483038) (lf 1080973874214535226) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010214945) (lf 6493974564656153624584) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969585) (lf 9445732852826087604256) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 73733) (lf 3326257) (lf 107757508804676) (lf 73733)) (node (lf 11142112670088899641358) (lf 10604478494) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 876623) (lf 999897532962947084) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 120955675049996) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 417815) (lf 126457259802696) (lf 417815) (lf 417815)) (node (lf 134705007206597) (lf 13153894451) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 6936768483318561112078) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 1966275) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658630518499585720364) (lf 1080958479843557416) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 121510733455517) (lf 120952453726259) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 1153006175592775706) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8265006124671624773784) (lf 1008913531800387648) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268019740704) (lf 9150620998433449492552) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 140746616209416) (lf 15504023779) (lf 15504023779)) (node (lf 9482770504547611443392) (lf 129754989428796) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 120952453726278) (lf 4765048839)) (node (lf 16040452239) (lf 109961766567966) (lf 16040452239) (lf 16040452239)) (node (lf 14832738501) (lf 135799216062478) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 8707745985290935238668) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838725143) (lf 3285391) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 17047617662) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 16577822828) (lf 16711868617) (lf 16711868617)) (node (lf 974951) (lf 78070694854670) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 107213659275304) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 9150620980841263448104) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451415) (lf 1112511168515915868) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747966) (lf 792721500045443104) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 1117024664285020260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820260036) (lf 990866690986786824) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227913) (lf 14764703824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 1062970465587003472) (lf 110512261243017)) (node (lf 132503030849705) (lf 109962706092076) (lf 132503030849705) (lf 132503030849705)) (node (lf 6375989263) (lf 98416626106394) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347121) (lf 9445723834631716569100) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410057) (lf 3219847) (lf 3825410057) (lf 3825410057)) (node (lf 16711622837) (lf 837768497206870068) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 1112519961656279088) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615723) (lf 87971265249306) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282383) (lf 878307491728326696) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 1080990365949673516) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 5682236760618164142088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 990879885126320160) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 828759099802173576) (lf 1135030264486920288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125907571875973) (lf 846775145363636232) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016361) (lf 9445795890026731372552) (lf 8121016361) (lf 8121016361)) (node (lf 3178773) (lf 882802289357127728) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 8117450201319434911804) (lf 1204357)) (node (lf 15906349229) (lf 10470227992) (lf 15906349229) (lf 15906349229)) (node (lf 5436416071) (lf 16577036300) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 7231844329804901122060) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466515) (lf 139650057355316) (lf 1466515) (lf 1466515)) (node (lf 6241820755) (lf 990879885126164512) (lf 6241820755) (lf 6241820755)) (node (lf 2056403) (lf 8707583856803861233678) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 13087703092) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845856923) (lf 1144052854287220860) (lf 16845856923) (lf 16845856923)) (node (lf 14698569883) (lf 5369282611) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 8191237158922709663770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297071879269629976) (lf 1026927929504596020) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 70922862583841) (lf 1080987068756918336) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345490653) (lf 720650712538939400) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904001) (lf 11811733552) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 565253) (lf 3408183) (lf 1071964470836248644) (lf 565253)) (node (lf 12819243183) (lf 12886179904) (lf 12819243183) (lf 12819243183)) (node (lf 12175328519692063621130) (lf 1153019920293822476) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091565) (lf 140746884644876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 126458065109076) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 1466438) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 8191147080333092323342) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730829) (lf 107212853936152) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900736126696718380) (lf 7822320299542938452008) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 139103053717661) (lf 135804584968272) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 8781650062872800903194) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 131954483134528) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 1135039060915486792) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 8707655911099364409352) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227907) (lf 13153992772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 140746078945350) (lf 11208302727)) (node (lf 1450033) (lf 139648580960286) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 990869989521514510) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 999876089399001100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 3359091) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 1080987066072563736) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 1112492473865175088) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 1071934784022298638) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 116561320050772) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 8486313016404165951532) (lf 139100905906333) (lf 139100905906333)) (node (lf 105784551419033653416149022) (lf 1071977669606621276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 8707655924293503942688) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1135043461646352504) (lf 565315) (lf 565315)) (node (lf 6913024071) (lf 1152996279988043784) (lf 6913024071) (lf 6913024071)) (node (lf 3178765) (lf 17180917840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793297612932) (lf 3260747) (lf 1071978764487606352) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 125355869110316) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714383) (lf 1112510064575086618) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731837104) (lf 84671925010446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268893321) (lf 3441021) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 131954281513024) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 103366106071100) (lf 6376104027) (lf 6376104027)) (node (lf 8255266875) (lf 103364428267546) (lf 8255266875) (lf 8255266875))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 9298276000423524368428) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918370892693662) (lf 6936615357632695353352) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 1153009474127577120) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12550774947) (lf 1117018065000661092) (lf 12550774947) (lf 12550774947)) (node (lf 7822338331541218279556) (lf 74772159815688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778593321) (lf 7231763265011608305676) (lf 6778593321) (lf 6778593321)) (node (lf 3326229) (lf 96762392526896) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 990895278289109052) (lf 1335431)) (node (lf 130304007577741) (lf 102264782405656) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 882803942651101196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 8191075021639542636556) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3178845) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1098981675520925874) (lf 109964048269376) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7852433477) (lf 1112519960582537248) (lf 7852433477) (lf 7852433477)) (node (lf 1728691) (lf 103363622961166) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 14228676692) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 1080959578684112926) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 120952453644339) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768237) (lf 999883785980395546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357631641) (lf 1144021519816441908) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 8486511190180933402696) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345490593) (lf 103363220307976) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686305) (lf 129754184122416) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 107761535877253) (lf 3359035) (lf 1062957271447371844) (lf 107761535877253)) (node (lf 131403519221927) (lf 15302099044) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925325) (lf 9529876494) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 8191147079233580695564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704458245) (lf 3539307) (lf 5704458245) (lf 5704458245)) (node (lf 1564851) (lf 126458870415456) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 974928) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 846754799969337358) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282651873420) (lf 900827138058944536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472891) (lf 1080973873006575656) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 135805524607056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131196) (lf 10737991712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 1144046260975550548) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 8191201120230085984264) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 130855037943876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1153042459476590662) (lf 1122313)) (node (lf 1369121227842879528) (lf 102265856147496) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465223) (lf 10335182874) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 990868890010124300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 900812294920405032) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 98418102419504) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 1062927584633421838) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614550765582) (lf 16107724956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298023808194401632412) (lf 1080969475228434476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025195679) (lf 5682227753418909384712) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824415) (lf 8781496943784004911136) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3288670217) (lf 1117010368419266646) (lf 3288670217) (lf 3288670217)) (node (lf 1859779) (lf 12013461584) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846502) (lf 1071931485487497224) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293453) (lf 140752253354076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122891) (lf 3211601) (lf 1153052355081388112) (lf 122891)) (node (lf 1080961229026328744) (lf 138550008840236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1513262256791076936) (lf 10738393120) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007667) (lf 693632413309550606) (lf 1007667) (lf 1007667))) (node (node (lf 12416393353) (lf 3408255) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 131954818383944) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 1112518862949941308) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 120956614574106) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 1116999921246863400) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 8412616113201252728878) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 8707502788712033533960) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 1071944679627030560) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 128655344124076) (lf 131956831969382) (lf 128655344124076) (lf 128655344124076)) (node (lf 43435608825863) (lf 990866690986631176) (lf 43435608825863) (lf 43435608825863)) (node (lf 1621361843262521384) (lf 8707502790911056789516) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3490073) (lf 1071953475719970864) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 8191345257408394657840) (lf 548869)) (node (lf 59927477755949) (lf 138554572242955) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 1153019920025387016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 693631313126834188) (lf 8255299691) (lf 8255299691))) (node (node (lf 147337511018506) (lf 3342675) (lf 147337511018506) (lf 147337511018506)) (node (lf 434227) (lf 16107552814) (lf 434227) (lf 434227)) (node (lf 102157552558725185994768402) (lf 87965628260384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 10404368998033136959498) (lf 3309953) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105016045559963) (lf 1035953269090599012) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087323) (lf 135802840023108) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 7231916395095520575514) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 1116999921649516590) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 1144046258828066868) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 8117261021547782684680) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 9445723845626832846880) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 999902477678149692) (lf 873787397950718084)) (node (lf 61027123601455) (lf 123155503644696) (lf 61027123601455) (lf 61027123601455)) (node (lf 13490487432) (lf 76973800554508) (lf 13490487432) (lf 13490487432)) (node (lf 1639370194860933164) (lf 107761535320076) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113261375774854) (lf 3342685) (lf 113261375774854) (lf 113261375774854)) (node (lf 466967) (lf 139650862661696) (lf 466967) (lf 466967)) (node (lf 14832804037) (lf 12616958003) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 122055320911886) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682651) (lf 15436636262) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 9371954882630858309662) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567320846287716436) (lf 135805524607046) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 999883785980477466) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454617) (lf 900827140743299136) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 9150611991234194735176) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1153045214564941984) (lf 122054918258696) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171700960) (lf 12617121852) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 8781641078763290329156) (lf 2617368583)) (node (lf 16040452263) (lf 17046929534) (lf 16040452263) (lf 16040452263)) (node (lf 1925315) (lf 882803942785318926) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 882782498147827724) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 16108011622) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 14899634270) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040562678857908) (lf 8191237152325639897102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022421519) (lf 1116999920173121560) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138589) (lf 1080989266169593896) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701911) (lf 140746079264848) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 130852622024736) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 1117002671837872200) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 1144046261780856928) (lf 141300197630113) (lf 141300197630113)) (node (lf 134156258156770) (lf 8707745983091911983112) (lf 134156258156770) (lf 134156258156770)) (node (lf 3457287) (lf 15838576710) (lf 3457287) (lf 3457287)))) (node (node (node (lf 9740205152083657170950) (lf 3227975) (lf 1153051255569743942) (lf 9740205152083657170950)) (node (lf 106114751783085) (lf 138549740404776) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 882803943590625306) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363565) (lf 8191345237617185357836) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910025) (lf 3506553) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 900814493943660588) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 990888681219186736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153058410315284664) (lf 8781650056275731136526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 1144021518340046878) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 1080973873275011116) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 8190984947447971807240) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 8707745996286051516448) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101166882300070) (lf 131956428505155) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940559313576148996) (lf 12013600776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040457) (lf 8781650052977196253192) (lf 6913040457) (lf 6913040457)) (node (lf 3260687) (lf 140753327095916) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 8781713125362212110384) (lf 548883)) (node (lf 11879686285) (lf 1135043458626453624) (lf 11879686285) (lf 11879686285)) (node (lf 44535120453701) (lf 9395658764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 8707556834106585333772) (lf 16846266603) (lf 16846266603))) (node (node (lf 112160656171140) (lf 3490133) (lf 112160656171140) (lf 112160656171140)) (node (lf 1482931) (lf 126455917625396) (lf 1482931) (lf 1482931)) (node (lf 8043744303020015894674) (lf 98417028759584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 720654011073822734) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 13087604776) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393243) (lf 138554572505212) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 1062957276212330564) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492541) (lf 846761397039104026) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53328528793625) (lf 900827139937992756) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 1080987068354265146) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695200) (lf 6936696422425988169736) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358969569) (lf 8781713116566119088160) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 990899676335620164) (lf 4630585349)) (node (lf 11142328850567662002214) (lf 11275567144) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647179) (lf 1062947927746248716) (lf 647179) (lf 647179)) (node (lf 139104396091627) (lf 122055186694156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221203) (lf 3342687) (lf 221203) (lf 221203)) (node (lf 516119) (lf 16107765832) (lf 516119) (lf 516119)) (node (lf 1098999269653364932) (lf 13154803780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 7231916388498450808846) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638221) (lf 16644595832) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696767540) (lf 1080962877890134056) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053766813) (lf 120958292295760) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 8707854079378573721626) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453079196) (lf 1026927930309902400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 9298194951023394340936) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 7231916385199915925512) (lf 15772459235) (lf 15772459235)) (node (lf 9482761497348356702400) (lf 130854501072956) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 79187223900077411688054791) (lf 3408193) (lf 122052099571782) (lf 79187223900077411688054791)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 78070694699022) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 8781532961585907662860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893331) (lf 3309935) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 131951865561112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 15972810803) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 990869989521670158) (lf 974935) (lf 974935))) (node (node (lf 52231030448159) (lf 107214464581684) (lf 52231030448159) (lf 52231030448159)) (node (lf 139101174472861) (lf 1117024660258488360) (lf 139101174472861) (lf 139101174472861)) (node (lf 52232909938719) (lf 1062970470351863900) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 792721500716531744) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 1026937276360065108) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 1144046262049292388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134156258156740) (lf 999873890375745544) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260681) (lf 14898937936) (lf 3260681) (lf 3260681)))) (node (node (node (lf 756688309476966532) (lf 3162443) (lf 1071977664975962192) (lf 756688309476966532)) (node (lf 132504104607919) (lf 116559775957036) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731087) (lf 135800021450778) (lf 7449731087) (lf 7449731087)) (node (lf 140753663541484) (lf 8707863078881247084556) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10330428900450345598984) (lf 3375485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 1135006072613863476) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 1153018270220443696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615675) (lf 720660607472500762) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326799) (lf 900827139132686376) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 9150620983040286703660) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 5903597689503081414664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 999887084515278880) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 101166882300040) (lf 1144037463741677664) (lf 101166882300040) (lf 101166882300040)) (node (lf 125908377247941) (lf 882803942382665736) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912811049) (lf 78074720927756) (lf 6912811049) (lf 6912811049)) (node (lf 3195157) (lf 8191237171017337569328) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 8781532987974186729532) (lf 1335429)) (node (lf 15906218125) (lf 86871619387416) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453641) (lf 846753699786547212) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 720652910891106316) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 4094107701) (lf 105565599039546) (lf 4094107701) (lf 4094107701)) (node (lf 5704933445) (lf 1112510064977739808) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 8781370833098833657870) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 13087752250) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 7379454321087469649950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846119067) (lf 12013142086) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419804) (lf 8707745992987516633114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1297089471455674392) (lf 131954483036212) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 35738222010417) (lf 1117024661869101120) (lf 35738222010417) (lf 35738222010417)) (node (lf 123710025212065) (lf 8191075019440519381000) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358772929) (lf 11811815472) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 1153029265336877124) (lf 9463472261)) (node (lf 11879702671) (lf 13423050824) (lf 11879702671) (lf 11879702671)) (node (lf 1695949) (lf 693632411363393550) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 7231916387398939181068) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 16107864148) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 2023494) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 8707655914397899292686) (lf 16712114389) (lf 16712114389))) (node (node (lf 846764701413228684) (lf 878294296514854936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187765) (lf 8265042157312772997160) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053652125) (lf 129749620490291) (lf 139103053652125) (lf 139103053652125)) (node (lf 139104664395965) (lf 96767761055776) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1306097771362959395) (lf 1116999922857476160) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 141300197744801) (lf 1144046260170244168) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 120959433146436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 999920069864292422) (lf 10134610055)) (node (lf 26941189365801) (lf 94569274638376) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906480269) (lf 999877188910473230) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735727) (lf 1062926485121712140) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1144046256949018648) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 882803945067020336) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 1152999578522927118) (lf 2023639) (lf 2023639))) (node (node (lf 52228882882575) (lf 117660831678550) (lf 52228882882575) (lf 52228882882575)) (node (lf 7084401006900703232156) (lf 1080962878158569516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664121374) (lf 1112519964609069148) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 8781442900588476366880) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 26940786663433) (lf 1144030866671910996) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 1144050660901109880) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 990866690986868744) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 122060555403356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900812294652502150) (lf 3293515) (lf 1153043558988234832) (lf 900812294652502150)) (node (lf 132504104607913) (lf 126455380754476) (lf 132504104607913) (lf 132504104607913)) (node (lf 130856783569038) (lf 1071955127940530202) (lf 130856783569038) (lf 130856783569038)) (node (lf 140753663541424) (lf 6493947546356924235790) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 101715631349897) (lf 3539325) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 1135012669683630144) (lf 16711622825) (lf 16711622825)) (node (lf 6241869907) (lf 135802303070268) (lf 6241869907) (lf 6241869907)) (node (lf 17114833147) (lf 107762474844186) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9372062976718496792620) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 7231763262812585050120) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 990879885126402080) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15772115119) (lf 1135032463510175844) (lf 15772115119) (lf 15772115119)) (node (lf 8412634141899923931268) (lf 98415418146824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8120770601) (lf 639588117598289932) (lf 8120770601) (lf 8120770601)) (node (lf 3375385) (lf 990888681219342384) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 999902477678067772) (lf 1597575)) (node (lf 130304812884109) (lf 105563317338136) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899512329) (lf 76970511982604) (lf 4899512329) (lf 4899512329)) (node (lf 59930565189677) (lf 8781370831999322030092) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593105864873598986) (lf 3195229) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675520925874) (lf 123158187999296) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12544308438262509879364) (lf 1153009474127421472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 107761669537806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 14362894422) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504365) (lf 8265006123018195828766) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 120958292295750) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768221) (lf 1062934181703106586) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910173) (lf 963877535123947578) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 1080987069293789256) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248821469) (lf 107761266884616) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 130853695766576) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1071964470836330564) (lf 1105927)) (node (lf 105015240155279) (lf 15436316774) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695939) (lf 12013649934) (lf 1695939) (lf 1695939)) (node (lf 9298240007368015970476) (lf 7231970430594467725324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687641) (lf 3178861) (lf 5704687641) (lf 5704687641)) (node (lf 1466535) (lf 16107962464) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 2023504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 846754800640425998) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853224588) (lf 1008913529116033048) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399599773) (lf 9150485872852442087464) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811278492) (lf 130853897093200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345000124) (lf 10738073632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912598055) (lf 1008916280780783688) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 1080987070233313366) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852564549) (lf 8781496930589865377800) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 140750642741316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 1062971565098647622) (lf 40134926082057)) (node (lf 1369129474381430828) (lf 105564391079976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376005711) (lf 12013748250) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 999876089399083020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1026913084487008296) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 96762392371248) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 1071934784022380558) (lf 17249018101) (lf 17249018101))) (node (node (lf 86441664369572064459407374) (lf 138548935098435) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298010295745849426076) (lf 9150449846254446313516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862871) (lf 76974940848136) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 882793492593016864) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825541129) (lf 1144031966183538774) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 806221308240166920) (lf 1613893) (lf 1613893)) (node (lf 135255434215590) (lf 1152996279988125704) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326221) (lf 129757271130206) (lf 3326221) (lf 3326221)))) (node (node (node (lf 221195) (lf 3244369) (lf 8707863122861712195676) (lf 221195)) (node (lf 1080969475564880044) (lf 139649520484396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 184723389923400) (lf 16577200160) (lf 184723389923400) (lf 184723389923400)) (node (lf 111830139851395718072385586) (lf 8117261024846317568014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 3441023) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11584834534455804051482) (lf 131955623690324) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8255168603) (lf 107756837699635) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 122056126218266) (lf 17114816747) (lf 17114816747))) (node (node (lf 7010483411371519295630) (lf 1135014319756378152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 1080987067548958766) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 8781289765007005958152) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926620958785) (lf 1153009474127659040) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 128655344107682) (lf 1117019164512288870) (lf 128655344107682) (lf 128655344107682)) (node (lf 56630687899719) (lf 990890333439754248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 8781289767206029213708) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 990888681219424304) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3326235) (lf 8707854091473201627184) (lf 90119)) (node (lf 59926672416781) (lf 138554572243011) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 806222408020246540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355992209000642732130) (lf 693631313797922828) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988890263601156) (lf 3375445) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 483379) (lf 102266661453876) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 98417028677664) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 6936696425724523053070) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426501148682) (lf 13087473688) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 138001528627387) (lf 1117018062383415396) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853203) (lf 990899682174271556) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 792718201510559770) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 8486367067296275890234) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 8191047997842755108872) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002353) (lf 8707863089876363362336) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1071960072789819452) (lf 1089541)) (node (lf 61026184060943) (lf 16107372568) (lf 61026184060943) (lf 61026184060943)) (node (lf 647235) (lf 135799081926668) (lf 647235) (lf 647235)) (node (lf 1639378441399517228) (lf 9395814412) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 113261375897743) (lf 3162463) (lf 113261375897743) (lf 113261375897743)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 16443482325) (lf 12617932860) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 129751902421006) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 1966091) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 1080989265498505246) (lf 68723839311917) (lf 68723839311917)) (node (lf 1567320846489067604) (lf 130853897093190) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224719069) (lf 1062934181703188506) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 864779649745649816) (lf 954870336271843392) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 9371972920119112007752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181475939) (lf 129751499767816) (lf 7181475939) (lf 7181475939)) (node (lf 9482770506747171569856) (lf 120958896275516) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 8707863109667572662340) (lf 4764852231)) (node (lf 12819226767) (lf 92369580261406) (lf 12819226767) (lf 12819226767)) (node (lf 1925339) (lf 78070023610382) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8117450174931155845132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 16644964472) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 16577708126) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 8707745986390446866446) (lf 991351) (lf 991351))) (node (node (lf 52229017165847) (lf 1135014318682636312) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472885) (lf 9150611973642008690728) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690001951) (lf 140754065293392) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 140748226822176) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11745419427) (lf 1135017070347386952) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 1080990369707769956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129757741859012) (lf 8781532959386884407304) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178761) (lf 15972810822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083657170948) (lf 3293511) (lf 1153052355081388102) (lf 9740205152083657170948)) (node (lf 132503030849709) (lf 98967589650476) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302181903) (lf 98416626024474) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107185) (lf 8707854071681992327180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214797321) (lf 3539321) (lf 2214797321) (lf 2214797321)) (node (lf 12416622761) (lf 1008900885000749100) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 999895880608145456) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 88521357582479) (lf 878296496611885096) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 1080981569856520236) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 8707493781512778776584) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 8781532972581023940640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 96768366002312) (lf 131956429316192) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953940565910645915652) (lf 9127780360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040425) (lf 9445732839631948070920) (lf 6913040425) (lf 6913040425)) (node (lf 3293455) (lf 8781496952580097933360) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 9445804919216218685488) (lf 77978150488493595035746308)) (node (lf 15906250925) (lf 1144050657881211000) (lf 15906250925) (lf 15906250925)) (node (lf 4899528773) (lf 12013633548) (lf 4899528773) (lf 4899528773)) (node (lf 1941739) (lf 8781343810401557757964) (lf 1941739) (lf 1941739))) (node (node (lf 112161729912964) (lf 3539285) (lf 112161729912964) (lf 112161729912964)) (node (lf 1532083) (lf 16107601972) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 87968916832288) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8117288046444081840142) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 11543273516) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 139654084132990) (lf 12819325083) (lf 12819325083)) (node (lf 16846151899) (lf 1071964475467087940) (lf 16846151899) (lf 16846151899)) (node (lf 70926889361469) (lf 882790194058133530) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293663) (lf 963877534721294388) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356260913) (lf 8486403099391829803072) (lf 35738356260913) (lf 35738356260913)) (node (lf 12987084341976450596896) (lf 7231844327605877866504) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358969537) (lf 103365904662576) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 106501) (lf 3522869) (lf 999906875724578884) (lf 106501)) (node (lf 11142328850567594819598) (lf 11544002604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876611) (lf 1071955127001006092) (lf 876611) (lf 876611)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 679955) (lf 3375457) (lf 679955) (lf 679955)) (node (lf 93696104730989123072213014) (lf 136352864600136) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 16577495108) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 792711604440793102) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506840682637) (lf 16913031292) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696767532) (lf 1080966176425066536) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 123709890928797) (lf 135804450734160) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 8781641055673546145818) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880453079192) (lf 1035935129564659776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9371981927318366765128) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 792708306576998408) (lf 15369789603) (lf 15369789603)) (node (lf 3162371) (lf 140750105870396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 129749620490310) (lf 9597689991)) (node (lf 131404458745999) (lf 123155906297886) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 98415820800014) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538181550126) (lf 76971183226892) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671562903) (lf 3342703) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 1080956279746527256) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 15973376110) (lf 16711868569) (lf 16711868569)) (node (lf 2040055) (lf 999877188910628878) (lf 2040055) (lf 2040055))) (node (node (lf 17044242358287) (lf 107215269888064) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 1135039058768003112) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364451359) (lf 1112518865097424988) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711701987074490430) (lf 8117360113933724549152) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503515783) (lf 1035944475614822484) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 1117024664419237990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 1062924286098456584) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 15838576720) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900803497552822404) (lf 3195211) (lf 1153042459476590672) (lf 900803497552822404)) (node (lf 106114751766697) (lf 117659287601196) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845519) (lf 990876586591281178) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 8781650055176219508748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1135009371148746810) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 882808893070671932) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833435) (lf 720660608143589402) (lf 8523833435) (lf 8523833435))) (node (node (lf 122608365609119) (lf 954870334661230632) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 9371981911925203976236) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 78074452492296) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 1062937480237989920) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12550791341) (lf 1035953271707844708) (lf 12550791341) (lf 12550791341)) (node (lf 125908377182341) (lf 98415418064904) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121000009) (lf 6493893502061884063756) (lf 8121000009) (lf 8121000009)) (node (lf 3227925) (lf 8707746005082144538672) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 9445615774628938547260) (lf 1597573)) (node (lf 103915728511117) (lf 94568200896536) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 846775145632071692) (lf 4899528713) (lf 4899528713)) (node (lf 1925347) (lf 720652911562194956) (lf 1925347) (lf 1925347))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716799950966136882) (lf 16107651130) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820741) (lf 1062947929088426016) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 9445453619753585475598) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 13087801408) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548349) (lf 1080956280149180446) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 7986610246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 84667764621338) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297089473536073758) (lf 1116999922052169780) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 35738222010401) (lf 1135039060378615872) (lf 35738222010401) (lf 35738222010401)) (node (lf 17248821471) (lf 8781370829800298774536) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751857) (lf 120958090969136) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 990899676335702084) (lf 13221568645)) (node (lf 16040468655) (lf 14228357204) (lf 16040468655) (lf 16040468655)) (node (lf 1679555) (lf 720654009127665678) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 792710504929165324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945853788618670227) (lf 3211625) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515671) (lf 123159664394326) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 655411) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 8781442890692871716878) (lf 16712114357) (lf 16712114357))) (node (node (lf 990879889489084556) (lf 878304192119652376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187757) (lf 8412616109902717845544) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344076) (lf 129754385449040) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104127525053) (lf 103364830920736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 1080987070099095636) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778806341) (lf 7231970428395444469768) (lf 6778806341) (lf 6778806341)) (node (lf 3318163) (lf 122058944790596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1062970465587003462) (lf 11208351879)) (node (lf 35737416622125) (lf 95668786282536) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 1062947927880466446) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 1071933684510670860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 3424627) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 864778000343236638) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 1112496871911751728) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 990869989521752078) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431759) (lf 123158389817440) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697964) (lf 8486340038001930223660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424395685918) (lf 1153042459476590643) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887615) (lf 7231970441589584003104) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2751782921) (lf 1008923977362178134) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 1144052859924365436) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 999873890375827464) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 129757136912476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294652502148) (lf 3342667) (lf 1071986461069115472) (lf 900812294652502148)) (node (lf 864788446912544936) (lf 16107536428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750412361) (lf 10737836064) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663525040) (lf 7231817309306648477710) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805780617) (lf 3359103) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 1144019868938387520) (lf 16711622809) (lf 16711622809)) (node (lf 8255152219) (lf 990895278289027123) (lf 8255152219) (lf 8255152219)) (node (lf 16980599019) (lf 10335338522) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 1035935127954047016) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 9372080991117006307372) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 639585918575034376) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 999887084515360800) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 102266259734690) (lf 1144039662764933220) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670170696942895236) (lf 74774777298952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621351947657871400) (lf 639588118269378572) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3424537) (lf 999895880608301104) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1062952873400778812) (lf 1335443)) (node (lf 1062952877965025420) (lf 109961363914776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436416009) (lf 98415686500364) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 9445453618654073847820) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81605370723245044522893318) (lf 3244381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134152768102578) (lf 126456722931776) (lf 134152768102578) (lf 134152768102578)) (node (lf 14832804051) (lf 11811577904) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 9530032142) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1080969474288910366) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861204) (lf 135804450734150) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 1071941381092065306) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 1008913531397734458) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862534705) (lf 9371954905720602493000) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101304993) (lf 9127378952) (lf 15101304993) (lf 15101304993)) (node (lf 141303956250849) (lf 140749300564016) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1153029265336959044) (lf 1006706695)) (node (lf 131404458762415) (lf 1966236) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794255) (lf 792711603165724686) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 846753700457709580) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243022086067339268) (lf 3195245) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 1466519) (lf 138553498501216) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 14764703795) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 8781496933888400261134) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 1026927927625547800) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 1080981569588084776) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298154428528259072156) (lf 135805658841168) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513899808129212) (lf 120957017227296) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 1026930679290298440) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 1080989269927690336) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681093) (lf 882780298453483528) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 655430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 1071978764487606342) (lf 9740061028098481635332)) (node (lf 1369129474381430824) (lf 109962437656616) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449747535) (lf 16577151002) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 1062926485121794060) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 1035920283741765672) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 98418102501424) (lf 15101141145) (lf 15101141145)) (node (lf 141303956283577) (lf 1152999578523009038) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357615255) (lf 139651064234110) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 9298023798844391161900) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862863) (lf 630578719320277000) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106334) (lf 882793493264105504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121824393) (lf 1026943873429831776) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 1112466082901360648) (lf 55531042054213) (lf 55531042054213)) (node (lf 135255904018598) (lf 8191345235418162102280) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162383) (lf 130856782774366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155085) (lf 3260753) (lf 8781650099156684619868) (lf 1155085)) (node (lf 1080969475564880040) (lf 105564793733166) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 184724396580942) (lf 792721498770374688) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 8191048001141289992206) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091634) (lf 1135023664799907924) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087579) (lf 107764152582212) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 129752707727386) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191075032088930599054) (lf 1144021519011135528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 8486367063997741006900) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 84671522357256) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421467232) (lf 8191345248612301635616) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 128655344124066) (lf 1135033563021803622) (lf 128655344124066) (lf 128655344124066)) (node (lf 56629748359175) (lf 999897532694511624) (lf 56629748359175) (lf 56629748359175)) (node (lf 7449976939) (lf 84671790792716) (lf 7449976939) (lf 7449976939)) (node (lf 3162395) (lf 999895880608383024) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p41053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20948f1c39b23bf076c13051b5a39a11848ef91b51be9477e8e6845923be47846af91b5805e46d28f0c04f0145477e21591cd0c4e230c4658845117e23ac412845f08b2476472b8e3f0736477612e82210152476e00d91d4a3b300a48da51cd88be118422c90631da2407c1cd91d9239a028c00891c320ae16148e451cda03e0e6c8e6876904a60f347b78a9d8b162a728ecd01f08b239548e788eb104a097411080a90036013c6e7802901061f6c45591d7908e475619791d385f6474630a81fea39f395421687d50109473680f839b08ba41742bb91c90b22415a8e5c511023147262308ed108b210a429188a3115620a48e3c25d0442029a85ec42d085242f28e2d0230eaa40828dfc42b20ba46fc80e51c388a604bc04651c188563dbc7ac91bf840a189a8dec7d5117e10ac3138dcf1caa46ee0148082a37345e444051b78b2215c28dac42b232546ce36a86d10ae946c623b842d084e15dc29e853b1e1e123c89d51af8daa1b442b551ad8b763f8a8d5c2bd0d32176a45cc8b907c946a609881b0a34f09040525199a332020a787cf0f08b6469c2c28fc8a34f116c7d8845b08963f028d1c02900c54646184811a9e1f46448d18f0ea34b3dbc8c68e14a347116c22f84612346161c8d24eed82da05d477651a59f8e10d421c85770eaa15c474f816d1e75468e225844f08b6117c230842d085215dc21c843520b23b3472887550ae204fc0ba91a11e313c3e8c8845b08be118421684290aee10e421a8ec120661d542b8813f02da05d47ae8f0f0b0e40b42298e43234346648b64805919620128cfc65f0cd2087a406c6690cbd03260838109019220340ad519d8eaa15c28cdc03700e546663e9919791d21ffc8a25141917a231447488ab0ffe1f6c8a05195840e464e8c18082a323116c8c7c45d1f8546363898209212b189c84a8084a31745944515189876a0f0c1665187886e461614982910049460e84a8626a19700a40ed90caa30303840c8807303a609828bfc7070c4d45f63d686550f4d45ee12580a4a2f322ac414517787861eb28bac16d0ad945ce44188a508f610a4290513b806244ea8b8c01322df115404950b588a242d28b6c079005e02028b5c16702d60b328b4c5870901459e0178087212a18928b2c8ab118915ce22780928adf15cc21f856ea2131b441c191088ec71b443b1433f867e1bec39d5163806e108c1fb429d851a0ba414e47df8fbe23a43e351618b2a14f243bc8770865457e42b887aa2bb11ec8adc7dd1092220a8acc8db0f95455e2478536a243448447b51558fc2454e47588bea2a31ad4372514f86fa1e4c1e74301850e0c028a6c8f911ed1b9636782f50dc9452e27f81530209452616183cea28f068c1e65145815a04128a1d1390105450604080030209215e4758856a27f43741f2513da1321f4a89dc08107c644e63ee884910bd44de43288db0fc523d645388e910f12146428885311e920ee47c883aa26b07142ee5133858603f2898c0cb090612da2aec6d10aba1d8c16184bca25f1b3c372512d81ee01ba881c6cf220544ae07b81aaa253127c34e51278d9e0bd488150d1870e19720c1c6b903052246176837d04ea0f22417d121112105660ac880d855e434440647bf8f7e20ba892c6d10dea1d7a444c8f11111448e369910aa24323e446e47bb8f7620f417f511f8c661cfa88ec84f2237238c47051198d721cf2150c28d0541445e37a873a830718bc39d417f82fe0b0c0c151158faa444e4758814a2231af439e510f8f7e2142882d10501d91fde47187f6a21b1b3c359910b056a1b92469c6cf0d6e0bac37247c18f82234c33e510b8b561772884c7010ec520c63e08831055d441e0e686530bbd44163fb88e3109d440e35886e4a2031a5416650ff8d820a7a87ec40d17dd1fee06f82cc8f7b1ef43fd50fb851e1b44380869ca1f30d4c09d429b851a0a6a14fc28d053d43de37682ff850e0bfa87ac8f9112143ce37a8760a1e30f8c877c0c121db216c875c8cb0fe11d0e285811885330a3414c473f8e861a0439f50e98d721d04851c6910b89212e35d87408d070d941d585cd855e428c42545c78da607242d885da87a3171c34185cc879b0f4415983cc97a70acc16081e8972b2e545e9876f17a9439e09790e580720232871c6bf0b851e563ca837d0ec5438617981ea87830f041d982cc917321742fb87b78f6e22e286fd0bf2182437646090db91b6216286cc2ed03d6435e16083c8a11700e484550d5855e434e41090d191c620d2867c039089e023a866c2ed05e606ba0f6c1c50bbd079e0f382b503d9432e04190c984b6431e3ea88eb104942a620b90a8a18b08dc32e50c383b6096a860c3d30b7600b41f247b581061f5c3da885907c942fe2dd8624a17b021485dc52321731f6485bc8cb114142d63078448a167182422450b1842a18ea857c50d0d390c161828163022d42b6113809aa1571444224408380f2020a854c04100c5026e03d809aa14f08d405250a585e60792449c67d112623c446a486191d22182851c8f910614286023809a96c717545b1509f8fa6427647487dea13703bc166509991d21ffa84bc80111d61f8284ac8c511561f6a849c4830969424636981c50599423e1c187010629423623980a8a117113c1fa45e1839a1782844c5e51761421e25e80d309dd42161688319074d) (q (ReplayFast.packedGroup 6 0x4926923905108d24132923c45f08ba417a922c1750269490e21590bf1eb949060b291caa47f42f478c523d83b6367a91dc2fb03f948e6288811aa46f06e40ff519d8b3646723aec75d0ae148d682e918d20a948ce216842b1abe373c8c68dcaa4631d5432f522f8d621d02916c3db0d39488e09092230119210e4758842a4570bbc1e352298af6148a913c2ed0791021e2168429117a231447488ab0ffe1f6c0828003010d48968c481aea44710e408c520b91d21ffc905522183b6373290fc38d04b94876216842b20c6395c8c69058a43700448bd52198026047290bc44703fd48562478524817302e47df52138a22047a908c8cb1089360610282031ca91d6e42487dc817310ac23091b70eb636047688ebb0c4e22f447487ff08c202e4745846108ba3b3c0b28e79236b04fc85e4d7781c2018205cc4611186232c45091b51d9a231445587db237e37d4229845d1d9e14141cc88451182236c42c88bf11d6205409f84270326065c199857708ee02f405c8d7707c639e47608129241f129429c51bf885a02126c0c75b027e117422f8d8102da058482f91bf1e3622f447487ff08b210b4214920b820e0bec125861503fe451600d80a49b031d6c09f91b708ba360480e901f02ea451478651fd885a10a48a05145885635dc31350c38ffe42f62168429228936068c790c31b01206646588189b0346dc3ad813f02ea42f48fe8399241611642158f1d1b02189c02788bf014a23ac110920d904a0972905c459085635dc31391db1b9d482647488229aef10b42148d76a40f10b421488bd240b23a43ff81070496480e17d92018c2a087c0fd51fda36e1d6c09f8175217a11646c891db809e45ea861d0c31e760e648db842b2402189c82b91df236a20948e0c8eb1139430e3ad8175218646dc09f90bd085a10ac21491db0c4e470478e839923be20944758801228947d630a865ea3b7114c09f88bd117e23a4475881523ae0e640738192a3af1ffc282813f08b210b42148eed049646f4056810aa37b0bec8cbc61503fe008c22450c380b646dc3ad813f217a116421691bd11d620948618f6f1caa0e6412e808504421f6c05288ab0036475a861c4590856189c8ec88c31c2a232c1cc88450496476c05250bd88be10b4215842920c63c7c3138d77a32e22f23adc46108be46dc22e8459085610a43ad90bd1da63b447678ed51d7647343aa86271d9a22fc46088c311d6236c4658825116e216445091b51d16166c2b8856f088610e422385230a4a11dc24784bb1896312422c842d085646346fa90c31aee00d407b81af071a4624130805303a601b2861d0c30442198c2e790c103b63b042fb803923cb16d41fc50bd88be46dc3ad845d08b210ac85e901d2046407c8108cf519e6471431391cd1186406c46588a1236a3d642cd91cea36b10a48fe50bd88be46dc3ad845d08b246d48f090bd1b9a37445f78bf11ba647bc2cd8755239f15c42b7850f0146029c02b8055049e46248f250bda36a117c22e8459239e42f482f91f18496029a8e7c45f08ba46dc3ad91f104a61cfc33b8ac8a17b117c22e91b70eb646d48f884590b3642f405180a700ae0154110824b239d479636a81af099e03e43d382cd0d0e1d028e7c42d085610a469490631a4e462431381af035a22f445f88c101c2048447488eb11b63c7c3ff88250fde02b401580bf04ba0c6408450bd88be11648e791e511d61d543e485710ade110c21c84470daa47d472a9057005242f423b824b015200f48ffc1db00c547d622c842b0852189c8ec88c11186394446d88cb10b222842928523091e11dc12580a90cc6004402b910b21820fe472151f188b247248f291f1239a41748ec8e52a3e341948ec8e58a3cb418c8ec8e56a393470c00880a2a36b118422f91b70eb6117422c842b085247848e491b51b9e47bc31391f11b9547268db845d23ea0e648e491ff237d47268fa91e5085646dc1cc91c92402189a8e4d0570b0e4722900c39923ff22fc475882523bd47f62c38522a39346dc8e49056a3e3161c46190b70a4547968fa839908be46dc3ad91f108b210ac229850523ca419c8328627117e23ac412825d044247ee054801d23f3185422451e588b247943aa8fc6a3eb117c8db875b08ba11647b98f6f23823db47b887551182230c46d88cb10b222848fa91f78b2e15c28fac45908ba3db422f8f710eaa47947b58c890852110c21c84470a46149423b848f049602a4331801100ae442c86083f91eb947ce2828570a3e311648f58399239e23ac41291c6a39f10ac45f8627239d47be6e68dd11ba647362828755239947ae22e845f08b210b42158f731eda3dc48d287551ed6479628291cd8b2615c28dbcfa3040a3f128dace8b23c236423adc42b239a189c3b4845d08be118422c91b523ca3b4c7678ebb073646dc3ad8e8aa36f118422e8ecf1186232c45088bf11d6240c22c84290b161e043a291b70a463b328dbc505236d1d6e2cc875b1d9a1cfc8f5475b88a604bc28285710a7214f43ad91ed8d761cea8f2c42b239a189c45f88eb104a11648f291e11b720e6c8e351e5a36a10ac8e68627117e23ac412876908ba11648f280a3014e004411091c304ba1cfc1cd901d203616648f5c585157d479621591cd0c4e22fc475887b23ca3d648f4c58b23cf107c24051e58856473431388bf11d6) (ReplayFast.packedGroup 6 0x46d422f91b708b2442c09f817524363dbc82b90630732161c12590c32372206c6e7923f915620a48ef521b88be116438990591ed60e6412591b91b96076c130882511d6200491f51b9809e0292885c0b908c211dc8da91eb236e11648f0921b22163dbc82b8dcf073246e2927c24b23e946e60ed841f04c246e48b4510b8e26416c6e5845f20b21d5468f84590856092c054801d00ae165c00885710ade111c331910b083e437c81683f5097e0fe290dc45923d6117c21c921b20c647dc832521b8872117c22c871320b2416c8fbc75523ed11de22e84611c2a02e4383845908a611dc097916124923b3c8c7d21b23854586282916088ef11dc8c7524d809e00d403852358252142c919c59d0a7948760cc8883103b212440e44779c2a114c22f846101721c1c22c850508ee3b44769870d1daa164c8a0d1cd0eaa14f429b856b02521fc606d817d06f6481a23bc45f236e385405c870708ee04fc0bd81750fe21c347b78f1d0b16430c40a88eb100242f23f8c45304a611648a091fb1ee63c841cc87f0a3ff469422447f1a17a1ffc4748823102609840c981d301c2039c3f88dd2a3f714142c987550a6e15ac36a84870982129c3d383c705620ad48d2844907b617748f7c24b0cc5469630986110d3945067b88f1f073242f43ff88e91046204c130819303a603840738dd10fe3013c01a806c88ef02e43838e1508be46dc23b870d20c614143f844778a0a11dc3f8c45308b2092c8fd447788b2117c22e91e123de141422990671ee2164c1cc853d0a6e04a42478f1f01ce02b401580c10fde1fc446d88cb104e205c3e6825d0332088423b80a9007a018270ac0b908b2360470a91a52362118422f845d228246d490e923502da4784919802901061f5447587c908b2092c054803d083e47fa91ac42d085648d2901c16d233947ae38691d78e1e415a8d8d04f0e26412a8a0c0b91c2a46946c0825308b210b4214846108be48748a08399237e1f6c3e987d5115623a447588290ffe205412e8221236a46c4053813f02ea430c2c38f192406041a8daced10e263b328d2ce550e2639428a0c42d085646947b550c38732065a70acd81017238548a090c32492475c8278e4f209a11ac765870d20a6168422c842b23d6142c9228f17205646fc3ed87d30faa22ac47488eb118a1ffc3e48625049616d48da84430b42345468c91e101523724008803d00ae015401483f907ea4624295840b1aee06aa8f5c707085a10a429e8537024a123c8f551d79b0210b4230845d1d9e394c82e870d20c216848eb84470a163c6c04287db0fa622ac47488290ffe11642168429015a42f4084813f05f60c6c12e8221249707fc00d80a8a3af1c1c21684290a7a14dc092848f010a475c78d50c39b021c1c21684290a0a165429e8537024a123c8618e4f23d7492c78b50c38a0a360422c842d08c2117c8f58ed11bea3b4c73c870d010a3b543e9919d11d204fc86151eb88be3604216842923d61c3472a8f1d249702148ebc02f015a1f4c3eb88e911b61ffc3f791d6a3d711640b691e10a0a150c216842923d647bc04280290fa61f5c47488db0ffe1fbc92691cd24963c82926c42d08523c7c925c0ad23af042418f80c2a28336042259251089638546c0842b2282413c727902b0062475a922c031244310ac8ebd24b0105450622c846108be4504768906302da47c28a0c45f08c2112c21c8d8101721164216842b08521c348eb8df51da63b54760919d027e059473c9141217d481e26087a6a3d739648ce8e56a3af116422f80b90e1a05b47e391cd1f9138566c084591c2a46c47278f69209a46fc1cc846b0fb63b2c455882904ba098411080a5009e076c6e451b19b021164230845d1eda3b3c7298399237e1f6c455882904ba098411080a5009e4882776c3d7006e108c1fa4e159dda360405c870708b210ac2828e15209e393c7b4870d237e0e6482987db0b2622ac29e88c51052097411092071d9611b4828861508920f5c85f902a9c2b3bb46c0845908c2117c8d88ed11ede39548318399237e1f5447588151c2a47c42c5813f032d46c6230845f0a0a3bb46c080b90e0e116421684270e1a38547458df51da63b541cc91bf0b2647343ea8537027e23ac2478815032e129423b913b1d81385622f85051b0202e438384591c2a475c1cc91bf0fb61f5445588eb1052205412e82212362029a8ebc5051cb2395c2c991cd248a14f28d8c13f02ea065c09a91b09c2b117c8f58e151ee246fc3e988e923ad3bb66c0842b08963bb4230924c9ddb112c6c0842b1dda493c926d04f1c9e40ac92591be9ddb360422c842d08523bb47278f691d9602141cc87db115620a412e8221014e04fc0ba91a11e2d3bb621d8d8108b210b4214845f1dda3b4472a9063010a47c43e9813f02ea23a478e87ff0496041c05282fb003607fa776c0b90e1a112c21c8d810e0e094c9268a3f24a63bb4745525384a611641cc8a33079a1e8c3c9853b147215ac23b84bf146949362258d81085a10ac9298df5249a3b02929c0b90e1a117c2258d8104a61164776839924a649148f8525388b210b472b808524871f6c455882904ba0884903d245014d3bb622f91eb1ee23bb409f9207248549469279251209d493e6c0845d249e4172928cfbf249f10b4215845d1ca640bc926c08524971f6c45588c5217d))) (q (ReplayFast.packedGroup 6 0x6ec2328467085a10a41978333050e0b4c1b5810501622a728dece631a8a350480e8f2aa28308141cc825308ca116c22c842b014e15c411091410e1a189c45f88eb241945061e6907b0caa48d2878c42b1ef23df470b90d3840a1c3431388c511561f6c8df408781721194233846308b6094c22c80871a6a34dc8388d391db641dc7bc8505239a04fc0bd81751e4e407472f845323f61c7418a90f0a03b0e642168429040646fc3ed87d30faa22ac47488eb10521ffc40a825d04c20414083819303760dac05882df153b0abc869822e810f02e4232846708c6116c22c842b040a2a7431388bd118623a446587ff108a021c229901d18a2313c76c8edd1d1a14148e68399027e42f41978e7b05f604a408e853d004202d439391fea03b118c22d901d1f99407e40d869ca03b114c21582050c4e230c4658845117e23ac41288bd11d21ffc232845b0a0a407486f901ea1e3092c8cb50df873209741108459204746f4197501f8732116412e82212372376c053813f02ea373c794501d88ca116c22c8f7b239a406609f8175217a3bba043c42b040a2a7431388c511561f6c05c846708b6101c04391bf1bed101e231845b237e3972043c0b9040a10ac54e8627118a22ac3ed9019117e23ac412845b04a6116420391cd0e3a04fc0bd8175010e0e648df825d1846088418a9200810f385c0438eeea033119422d91bf1cc1101e10280b908ca116c2039018953b02e4232846708c6116c22c8707153a114c80e8ed91dba14148a0501d953a1c1c05c901d08b6118c2298f77073234cc698846520e61164811813f203e40e4255850b1e4a092c8dc8dcf1bad407e22d846308ca41cc10284590856092c8dc901f1bad408e22d846308a60e641028459085647846eb902320720f5c01c81db04c2209425288eb07f222fc2da8624a047118c22d845923c2375c102842b203f104486f501d88a60814232845b04a6116428291fb0a7a14dc7bd812907323ca4056848f08ca116c80e8ddb15ce129481e501d88b247848dc813f044242f412e92090ffd2b9e019842701ce10448784a9d8e0e081405c846708c6116c54e901d1db237dc2828537094a2b9a80ec0b9153a1c1c102846508c6116c22c842d085240648398e5d1a6234cc7bb8399237e1f6c455882904ba0884053813f248a40e4255850b23423c9280cc25308b2141429e91fb1cc211647bd8399248646fa54ec20508ce116c2258a9d1bee2b9e9228ec2953b112c102846308b6101c72e92452071101e225820508ca116c22c842d085610a421384071cc239148e6813f02ea381c20785bb217e22f446088e911b61ffc42c810500060f92203c44b0872119422d8459153a1d548e6856b027e05d4257820508b610b42158429084e2b9c7af8f11073246fc8fe87db0fba1f4c31288ab109223a441488690ffe098408285e70be600242034ae7840a491254ec20508b210b42148f7b073246fc3ed88ab1052097411080a7027e05d48d08f2888ef00c42dd87b4817311dc80f80b92032117480e8a9d20361c2c811859715cd46de2908cf5a38221ea573cae708ee406422f845d203a407c05c8a9d20361c2c8e2902308c23aec81091b719e633d422c925502da473a92ad01b08c23aec22e901d08b23d642c392552022113c01c925711d621ec8b4841f1b7247840ba92598272023292bc3d7085610a445f889d0c4a14842da848f07f149562158419217e1204928c8bf11d621ea573c477203e02e454e901b0e16408c80c845d203a165c23b90191c7e117c22e901d153a118475d9021236e094c22c8ae702da47846dc802901061f5447587c903b6432c20f8063044200f4846522184420972573d01b1eb2161c10f813d15cd2a7623b901908c23aec22e901d08be408405c870708b248848c785911eb2114c12991fb20460f341d18a9ca3f747340bd91faa44311dc80c845d203a16449105235843e2d6a910c477203238fc22e901d0a0a118475d845f204246dc6798cf5203e02e4383825308b248d4928925324424042929c44b0955488622c845d203a118475d816d23c236e40149220a4a3408c80c82531eb20f341d1858b0cee2e4a91ac50508b210ac90191cd027e05ec0ba8f0d23f647f422590bf2021486e3e487ed91d61fb2033c067000201928f5c0e1035d471e11090caa27f42fc2dd913e89570f5c2558536a36b1f6440c8198895712ac25191fea363030c885c8db0fdd38563ff88e910a92256471889490370f6c30b84488fe3186430b869c88ef02e438384591c2a11dc82791b1040a1c3482987f1249241342358ecb231e413492484530e0e206c91a813f1ed20e642358ecb08b23c5c12591b91b92373e07390bd0326347e3ff88e91025206e22c904d08d63b2c8f892488fe3414c22985050b2614dc29e812f0252206c2c9850508b23b2c2369051239a1d543f8856a9037414c2c984530a0a14f40978f69073204a478b8537091e116440d813f217a1ffc4748823102609740c9822101ce46e46e4481b82523c5c056812f1ed247846e480e7005603043f788db104e471a23bc0b908b2118422f845d08ee46d46e7881b23d61c1c0b680a70146015c02a8d1f0e26349469190632216419268fc16d1a3a347c82c905b22174624127859b0eaa1e9c0d782f70599373e82a871320b9206e05c846108ee) (q (ReplayFast.packedGroup 6 0xc5242cc37b078e0adc0c0484584964232415c39915411ffe3898aa28fdf1a4430985dd0cc51f762c485228f970a3c18a474f849618540fc44ab9032064a216c7ff018223a43f540c98732097205cc6190d39019605c845b0192116403284671d7a118c812816d08ca47c481340c98172119c22d80c91d410e5607b81ae871f0e6c19740c980ca032405c846508c6116c22c842d085610a41c7813f02da058483990711e4a463c3ee90690e26189c90588bc871f019406480b908ca116c22c80a70496116405180a70442015402b91c9085610a483b8d3d1a7e41b410287130c4e22fc46188eb1196209445085230aee091c166921f01f206ba064c0650172118c22d87cb019204fc0b681611e4a1f7472e8253085a10a404292050fa50b4e30a81fa83ab212441540c988b2478405c845b0f961f74231842d085603246b08dd71bb207548c68dd483ab11648f0842d085647346ee870d2129032605c80c903aa116c3e587dd08b210b41698e5f010a1f6c4558829108e097411080a900361fbc8ea42d3817203240ea845b0f961f7422c842b05a6116c3ee87ee83ab116c3ee8463085a075472e8085247e1f6a0eac45b0f9611648e68fcf08b61f7422c842b03aa0b4e31388bf118623ac4658825108a47720eac45b0e1a3f4a064c45900ca478405c845b0f961f74216842b0e9e03246b08dd5231a3762064c0b900ca1f2c22d87dd08b247843a78463085a10ac16980b900ca1f2c22d87dd08b247843a7838f072a0e6c1c6818908ce118c21684290fde216469a8d391cbe41e40149203010a14443e987d51e4e23a447584ab0ffe1f2406481d52151216603280b908b6116421584290c4e22fc46088c311d6236c46587c9116e216445091d91cb614942478e630b361d5490184430872143c46287410d72076c20b90c12152391401383f8918b1e9c36b81db082e430485485fb1c8a009c8f247ef88b610b446287130fde397a462c45b085a396c3f7c029010a1f5447587c90d3d1d3e1cd846308b611643a78dd7239a37723eec2051f9d1d3e1cd838d08c6116c21687dd1cba41c483a91d900521684042870706361f4c3eb88e911b61ffc3f7874f1e4a0494285853b0e8606ac24780ab01c203023a7c42d08521d3a3eec041071e0e541cd818908ce118c22d8459085a10a421385950a0a47348d990791cc635146a08d4323b200a4042870706361f743e987d524a6212447488eb207e217c3ff87c908220f8c031848f03aa14ec06481251e551f2e22d84651fa11d3e05681088667076c02f406581720194199469f83b642a21b5c6e30f4d0cce22d8fa4810f235433e406581721194233846308b611642158429010e0194834907320e23b647bb8713040a0e6431388bf118623ac4658815108a2284199832f0a4a12ac09f87ca80cb02e4032845b1f9d019604380b908ce116c2158429040a0dac1cc8065027e1a7c76b87130c4e22fc46188eb1196205442288a106661f2c292469f80ca05d409f820508b610ac214874f0d3e189c45f88c311d6232c40a884511423f2c292839906661f2e05e81928d3f0e641028459085a10a4386871320de3c8c3aa869f020e1ffc474882308b21f2a34fcd2f05f6092c30a869e8f970974130822103b646e46ea474f840a119422d842b20da1c4c31388bd11d21ffc462406587320814232846708b61164215842900ca314476b8edd0e26189c45f88c311d6232c412884511420cbc29182fb0aee162476f87550ae2111c910869f8cc607fc0dc81b70bb9019622c8399040a119422d842b1fa21a7c22c91e108b61c4c6ea8041073208140ed841704c2209c46d87cb01ce019234fc6271186232c422869e86d7081404380b908ce116c2158f751d1a1c4c31388bd118623a446587ff108a228480c80b908b611947bd84671d1a11641b5869f865e12ae17d840784961854925436b8172116c2328f7b07363df43aa838f072a323c0438f7508c6116421485230aee15c4288850f0272163c45888af11c623e447088f70e9e2c4c58787970e822c4434f86da85a741a472e918d20e1021e05c846308b63f342c880b908ca119c231845b04a611642158087079a0dac1698ed91dba3b6c7468edf040a0e643868627117a230c47488cb0ffe2114255813f08c6116c2338ed90a0a119476e8c4f18a2114c22c832f05f642f42038e7a895714142b8832f08a60bec30a9197089219544d942d388c6116c1698fcc880f04a457a894f023a14e422480b50d764692169c45b1f9e14141b58253079a10ac10282d3080e189c45f88c311d6232c412884509552316232845b217a3ca2255c39908a6094c55090df0ce5101e229846508b61164383870d0a7a14dc6a3907b1a8604a424784ab1e5640fc0568ae723b63772169c20508b611642158f7d0e1a0e6c31388bd117e230c47488eb11961ffc4128845080e04fc0ba8eef08b6323c13082d304b9101e8f091df1b250dae233845b0856101c1b58df71db6434c76f440788c6116c2158e5d20ea41c4103870d2306101a1b5c46508ce116c22c850521e20e641b58d351a72397c10191bf0fb622ac414825d0442029c09f8175203a3c9a1b5c39908ca119c22d842b040a450409f8175237a1c3431388bd117e230c46288e911d6232c45587ff104a21143ed91bf04c209746128e0705a7) (ReplayFast.packedGroup 6 0x1f4c04052c590c22152961c37f0f954b0622685c10c7e1aec1fc52bf90c61f5404052bd90c21f1a952d2a525154aee24480b6a57300cc2dd8484a56f1d542b552b58866201494552b38e060c52958d09d01314abe40287e501314ab63f08098a557167c29e52a98e1618aa953c8572181187e10692a1002a022a30ec4970066187c30e852511421212952ce1509094a8e00c806ea5430834863529f83664742855c46f21554a7604d929b8fce45e412d529987e64a5e35f85c4a52b108c1f95293a12e027a948c70b0c4d48ee05684f900f64a3c110809b0fc22004007925f036648ea947c1f903f606cc17d87b310060422946c7e110024a2e0568104a51310d4046528781ee01d2942c5a303594a0e44d8520a1cb113c8725281841a433a93fc3c5035949f601f90aca4f70f140d35279878a06ba426c5990ad920f61d4883d109949de331856f24eb173c939c4af081149c611a80a6a4df13e4083486d8b7221b2936c3c50cd209fa480c841120149ae31392698862148a933c01503f1499628888d6890b125c1f340af892612c40578484a4c71d543d440ef81de4212930c8cd0c95003684c84f9020a003440f525f89f249760568108a4b717542025257919a219a92ac67d24a7210417f520587624812927c0290101492627f88e2a48f00fc04c51cd840e46ea8d0c241233b11cc0535199807e026a8c1c44103f1459e3ea8084a297020c000809aa277087c0fc5131844e428286fc1531192424e0048098a11317fc113864ca10f087c517508583be07841665013807e1f4c84e809a953b112c8d54885910a1272482c2fb11f311cc20348b987a622e23f7c6890fdd23c603c913a91df01f48d048eb80f2459a3dac0310f6923a636a908691c700bc8cc48db88b6460a46cc45b21bd01de22d807688ef0f4c23b48b788e622da46bc46f23391d76237875c91a31b3489848c980fa452a1f1c3d307c50f9e1e983e687c30f4c1f043e587a60f9217ec28705f912d636684b491771b3484946db8d8e1b6a25bc6cd096d1d36364874c8e971b243a5440987aa1022085c07d0215040e03e8102821301f4084410780fa041a200c3d5080110161ea84049167178c844410580fa041204ec07b01390a5e1428296812f01ec04b409f80f6027a04cc07b0131100e1ea840291570d8c842408180f20202042c0790109222e4459012914f11cc927489788e22a72445c45b248d214e23791cc9083214c420481190a620423fec8530ff921b6471886c8f8b238c3e247b191c61ec2424c8e311151ee642487b8900f212440347f390921fca3f4c8490fd120d64758834801f23ac007488d9166225a442c8b3111906d646881b4809b2344026486b91a221aa043c8f1010d21d647888ee907b23c441e480991f22022439c8ab1209211e45588468f67236c3d9486591b6219240fc8e9103d1ebe47487ae90e323a4464486f91d2229a33ec8d90cf921b646b867c8c0f22ec3034485910a1212219c873086520de4388432906b21bc219483390ea10ca40fc86d08650abe41b82ae8f8b20d415747c390660aba0dac81f036901363e2804c8f631f0c026400f8f62003a3dcc7b9001d1ece3d9800e8f5f1ebc00750dd87a610742dd802d21b94286233807b214146ae01b83f4a2c70f5c8b151358da644d2879c6d121e5441e369910691231e4c44847958da21e520f6c6d303d9430620e90c08ebf1b443af47678da21d9a3b0c6d10ec112361ec848c87e70f5c1f947658da21d9205bc293016d177636985dc8bc31b4c2f045d98da617622edc6d30bb5177e36985de8b670f6c2d943f187ae0fc21fcc3d707f10fde1eb83f687eb0f5c1fa44bd8daa12f2813c473204d1a3e34791aaa48b1e5c893508b87ae422a8ccc079233107ce00f81f30239490e42b87c8a47f167c90750198a1240620afc1e103be058c0af82cca41f112c9075237886a10fc29c522f84720b32466c8ab119948861eb84a507f1487e3a3864ca2eb11c4282859522e9483623982410cb9469e23991a6a41700dc22583d7094a108c1f9520988a647ea902c3bf23c9480e37d81fca3ff04fc0d451e580a247928fec453025e47ee1068090a30701e48c151e580a60b328efc5ff0c99477638391d58b6a18aa8e7c2af106a238c8e2c821045946fe23785050b2a15b286ec3e521ba18928dec453025e465e01a808ca283123c8a050f1881a00c4878847ca30700a48c1518f80c21f4642487d0a30743c403b50e78896439a8a0c4af01c2139a889c1250e8543c643d87d50101437e209847c80ef105423e407580ea004403b50d38d721cea863c615046e07e284ac7130a45423e02091a2a04f015c12680a4a04b1ae43a0501d82e20b3280cc5070d39405e847924ea0274924231846520e520e6157885310713bbe3d4922f0f55200647588009d7b185c91b4d39859a015c12180a89a6b148c0cc889da226227254ec51102ea2a72647c1db00cd31463e487d591d61f52612c7d511d61f245734b1387461c2c5514b1187b2112257ad0130e16405a573c0290d3d232e147908e884f00cc2148427092e14941f188a19142232c42d4a9d8232253e00c80a291ef1bfc3b148e18e26189a46ac02903b6020c8638260918b07c422448c1a18e097245fc247059922de3ab824f0cbd20a645582211052097218ac28f0702)))) (q (q (ReplayFast.packedGroup 6 0x1e1c1c3865521e52e961b383a8853b0d4414e4b39821e0c5259bcba5167a2ce42f18b36974b2e942f885eb17412e965d585e7174944763bc82dd0db644741d4549990fa11f2a4bc46108fa510c04d54958c1218f2a49c6f50ec548a62799228a82701ec0a984ff28260262a48c50508de1122a47d0190e3e14daa46d43d10fa45649b0548b8cce11cc32e548988be11f241bc3d5106d521ea2190a0a90b15e423c5481846a185423991a72342112400d81612901520e020947d24b5520695991d0a8ff167c0928537119610fc331547d90c221e403b547ba86650f2a3cc3890ecd51de2c28478a8eb1674a1b54738bfa1c1c31e54578242515aa38c1d122d551be29c854109e21c1ca36c81f117a189aa35c16d035d51a6223863aa8cf0494a32c50b0a71518e11090a0a8c3111c29c45938b264ada9b0c02b26c1517e24f84a726755176a1d847aa8b704bc9ab545981f203c4166545782ca06a295bc46f256d515695887c6a8a713e4290545182c206a299cc6410c761bdc99c544f8f661f5aa26c47102da028aa25c165035951261e281b0a88f0f141405445a56221e2a21c7e91105510640f8878a55b02b4956543f82820262a1ec58708f520de92d85ff106d50ee3e88882a8435084202543980824c3e014930ea86f1cac29b543590ca21f298fc6090cce09042399027263e18eaa19d15b010150c6238856ca85f494446c542d910211f2a15c02911b250a68ad8082a84f13e441a52d3815a4b4aa12c16d23414b560b692d4a6c700ac02088d926c621f2a11c02b2843179c854541fa13a208a89fc3d3227d507642a941ba13a4ff2a0cc01900e5505e2888184a82b182432f54138fd221daa08c6c105354ca630a9328a81f16d4383863ea81b1bec3e5530388aa4c0aa03c20d280d502e3e88062a81348bc0bcc1790145501e11a808f014a10eca02c01b03f1500e2d5869ca78f143c9e354018a1e14349e953ffa2ca20ca9fec04708ce026241bc865106d4fee8f0838523714fe6238817b23c14fde113809ca7eb00d49dd50ad88da42b29f9c453025202329f8c49725e2228484d53ef844e42843f1886524b54fb638585890a4d4fae09f8104a7d3216c42f90eb0fa24f9e9f380c0a7bf00cc020841127bd4f9e0048060a7cb123c1f153e3815a4e5a1c1c70107061d829f0c03f00664f7e9b0924325e300cc97853dd88e205d48f053db8436023a2e6c3130e090e9e2e683a6a7b318649685383829615f49c153d78a2a144c9e953d58c224b429e9c5bf0b821a729e8c0410056105c9b093cf8f8e4f36430925aa797426c9bd93c98fd222929e3c61908914f1632588cd0fcd4f0e01f937ea78300ac01f93610f921f1c400909d26fd4efe0a09246a77b083404953bb841a023a9dcc86510054ab603e83d5008e050400792aca76f164429b53b588a218ea9d9c5ff0c494ec602790a6a73b00dc1eb844d23560fcc2df932b273a4b429d7c0fb01e60b329d6c7d522d94a0e27c93970afa426494153ab828623ba9d4c6b90b894e9e28290b4a74b11a440f53a3847a0282917c0a3245e02929d0c2fb020522fe12188bea73f05e40bd82cca45f0e14917509b8afa426a9cec51508914e6e3e493998faa493a9cbc14309fe04129cac5ff11d54e4e2ce8536a61f4c3c9b0530987a64c229c8c05500ae0b3280ec17320394e3e99d8448a71b13e40a081052717347c0ca538989f205049578104a70f46948555385827e02629c1d37b032a4e0640c87e4a6f711ac9bd537f828242f404c537d815a03029bdc14b01314de625c848ca6ef103c9b45375808e119c9b9c14126e3026484f8080a6df1824855536d81ce284a9b5c03f00c14da601885bb26cf4cfc04053658c2a42aa9b1d15926c3039c030535f8af6147a9acc45526b14d7601c82150ae54d6e0fc801501254d6610a8092a6af115410d8090a6ab44e424245b3837216ca9a9c15311c54cf699e90a0a6a30bb40f2534f846207e29a6c46b02a602729a5c6fb06294d260b6847123c14d1e027917b88e645ea9a2c59f03514d0e2d0853ca68311942ea8400a67f44e41f2533da5f21f8299dc60d2673182c34e532388a24c8a99bc20f218d4cd605688c8a66706e42e453318cd61cac31e532f880a4cb611085cf0cb94cae306860b25a14ca612581fea64f16d41f2532587ae113422453238c7618fc990c72b0ce94c7e891865ca63b1454189811ca637083c31d530788d64c1a89bc405226e428298cd1bb18a2468a98bc60f041e07e298ac16101514c4e289869c96231cc438f901916221a72986d30d15cd4c4609f928aa31f463c434530f98a20202986cc5123754c2e3ea91baa613125c478530782a60262982c455006a4c0e10a808ea60311cc8f052ff85ea079297ec49701814bee84f90a0a5f31f5404152f7a10a01b297ac45125e71cac31b52f1892e0f8a977d1670fc14bb610d90cea5d71f4c04152e98f5a1eac37a8766a5cf0e0c3808766a4b7119492d52e5886a110431d52e38146015416652e18c12199c31d527d88da49f296fc80508654b762da863a8f730f4c02084110f72217c1f152db83b61074031924307c54b6607b806ca5af309404052d588e215c2969c4ff10ee201c08252d1894212a434e52cf89f2042284dc4f30a4103d607a909aa59b172431f52cb90be4b263ad8080a58f) (q (ReplayFast.packedGroup 6 0x55bc36285051c1a4f0c3ea887b0fa64274a844dfb9526094cab78cd30a1614241f78131025e14b453a46c59526094cab78cd3087e110c21c84470a1614241f78131025e405c29685050d8a37ec1108a75a4021b74ab946c59526094cab78cd30872111c285850907de04c4097852d0a561b1410f8e3b14ea48040fc9573002a1acc1fc4a75848a09243e581fd002a0fe4359917d2a260f0c53a8a7903ca17ac52a46c584a61b74ab9920122fa0f0c1e882990d892a4e66986dd15253aae84c909d08d6437a73ac80510fd37be3ea887b08f92a4e549956f19a6142c28483ef026204bc296852b0d8a55c4ab9920122fa0f0c14c4a93aade334c21f84430872111c285850907de04c409790170a5a141435995712ae648041108def15263e947588fff1e12400410492f895271414285843f088610e4223850907de04c409790170a5a334c35995712ade55cc90082211bde1b042da852b09e22a4c32a956c952700bc04087d510f61f4c84c87db22ca55ac7558e751d663ad410480ad2516042422e862b063e11fc2a48a92aad71184ab5847caae7232ca4f87a6aae30f1433487acaadf334c1f7852d0a56199470086c12adb2a3c5138ab5817a2ad2ab5c40b09dd546e2dd841907c944ee332949496732ce4a4f81ae99a710fc2218439088e142c1f78131025e405c295913b29023c54a618cd303fa0804a8d55659c2a0412a8dc52d0a5604bc78a82212a3637b42858dff0a0a5474716551b9c02546caaac5b50a0e14247509555187a4f4aaaad5191d39546ea8d82210a1602143e9909d21423bdaa8dc02f04424be428280830fa6427411090a11f85546620c9366a5f34d34a8c87e100064be278ac6d51d8f1b3c2744e0d9d8e02b478a4dfb9bf639b4a8e8e0c99a744eca40823707de04bc09884472986334aa84c50b0a0a5424a8d90a12a6e3b6a9b3c03126cd541606b8024aa073024615951d180d530e14881b920315206ab29514a277111c285850907de04c4097852d051e232c3e5949f0f520b1412486650cd240640dc913aa02f092c0529481003607e48e8828f202e199410f43ef8a12142c21f83ef04965594a6195052a061cac70092b32aaa5452ab4c5070a16110c25280b700760092ab3c8050fb2020aab2c447087e1b4c3688662aac7092c223843f228a07e2ab0c6c3053d557e1048f8eaabb3e6c1018faaaab738ec7175559877a1cbcaabc29f06b1555639386bf0a75025e01f8096aaa70e141c091d091f721d447d5507894e40621f7c1a907de14ec39787272a0e13a43cc81b0aaa3151445d554fa29a22ba1f7c3ef03615536230809caa9321ec46c53538832103c9a943ef894e14a40d485090a1614142238443077a0ed41e2949f2a0e061c15f82cb01b2035480c81b903fa0094aa4803907de552e700821eaa9310e41e283bd2a92465c10f8665147d027e0238467013d552621284ed0f422ab4aa3d5432a8a37042078dc8aa8b107420b902aaa871064209841f1b7d5506230847caa7f457c23e553d80660f8aa87c47d006652baa85d50f2a1554ee0ed8da69c77081c1028e229c03111c21c86650c6d37be7008def015a38eaa9cc0312287450c1f1553788b611f29a9cf171c9e41349a98ecaaa6b111c21f95338da61b4432c55319a4a104c69d552f807e018aa96c4470872024ca95c01503f9334e10f81fc9833111c10081fd0372406460c82050412388260cccd3040e30628b3d167104954a620f803f292d549e698841f17fd3b1e7638f14aa4b230404252db805a4b6a3dac3d30f6938eea8c8e3aaa47525c61e552188860afc02c9184a85b0974032917928593b1e82395191d8d547e2dd8cacaa3b02b4a8c551baa12104c8508edaaa334d34a8bd097119154568e88ebd05224062a89c6570ca61e92a88d0a11a424cd4633550faa1e2d342f98bcaaa1f17d42f78b44aa1b4794039550b96762e8c2f88bb081bf004c00880deaa13417478e934d1da1541e36a850b0a0a036c0c392b305760e1475e9018aa0b14242858439088610fc12594812a064acc90091d1002a470aa81c1ab293e101aa80c48f29f953fe2ff845f103d4ac601f92b10fa553f62408625081616d41fb480d8eaa2032a7dc123296d53e61038626a9ef04fc2b654f58faa4f0aa79c03500dd53c68b694efa1721482a76d4b9081a53ae43d94e990ae4bc22a0c047080914ee29d84390a81539e223811503fd539618783130ec1538e06c80cf00dd5386037807103824292a6fc06f00e207049d754dd806a1902a6dc7470aa9536609982170121535e009808ca9ab011c20154d38a2205942b654d1a4be030c18f8524a99f1c4c29254cd89f24a2aa65c2152993183c0fe54c791421492a62c5a329870ef40d854c1900e2292a5fc3e3297b228429054bba2b611faa5cc40d287952de21d8439061252d608e94b3803e07f2a58c041080552be8af83e2a78700c404047eb81ce02b406087eb213a42649e154ad80de01c40679084a51300d494491b8a7b70c2408e464188aa4f6a31cc639087619022f0c6530bc152ae0e081e4838f00948c281c705991be6062818d01d91bde37b86f9089152a61b9874a828f093c0b580a681c7051c0718194a94f103423d54a587ae112c22454a388a604bc29c54a18de20c02a4fc3770f9552760d183450795526e374874a9757) (ReplayFast.packedGroup 6 0x42e4042559788e2028aacad4bb22d9564e2bc959188ba11fa787c47d1e1e1202ac7c45f08ba4122a34c43928d1563601b83f6ab171c4c2ff9192ab13117c978915f28ed561e143836d107156161a5873ea84300b443d887910fa215c430915928420f92ac1c45f08fd560618481faaae7119cab948fd91fa1d32a03c4192a7e546a997c047213a2184997809aa4cf08d4933808f002200548c180a4a4cf08d421a843b24ce501aabfc455043a0242abec39904c155ee27c8104a52b00d42279294aaf315f42799094aaef00b420d83e2a9bf46e49fdd3fb29bd55d601883e2aae7218484e804729aa026425794f6aae31144223862d0a7d55be0208404aadb1c1c311556b840e020aab4c5bf0b82406429b55678b76556a96bc02925ad558e1f188a10a3d557605181af00aa015c8c4555b90ba459431155598a464b244525555816a1232a77d4ef0105552e89e8080aa8b53bc04255438a0a51d62289474a86f1144a1b48bb819622ea16bc2d70db554c6aa98184aa4f113c1f95509805e5422a32c12928c9548616381eaaa2b0bcc07e55139d561f4aa88c175023d542e07084e8aa13020422d8deea93300fc230806122b25262a81c03907f15176a2e8060a90301042088060a8ff11ec1009428a6a721fc23d515da2ba020297cc0e70331467e17783caa26728ec2f88a2ca1c7106c23d50e185de44cc1e550df88960fe280bc46114cd38062cf94a29bf705040814c19817a0182549c03707f12a0e23394d494eb00c404087d510f6299e20c847c9497054c9234a1788960fc2362c453025e024232bc6a30db515862b083890ec914a674e85bb1d4d101e229813301250fbe36382e3018a1f1217bc03f28aa018a0cdc0ad005e559c08440cd94ce556a01dc03b0e5e1c9c1f780cd0a5a1cac284850b0a0a111c10f956303360bdca6182cb058a061c0d643ef8a16111c21f82370cd252041f5c8cb0cbd0bde70081f883371c9c39785090a16111c3ce949f2a6a530c0fe40cda37a00ec39785290d8a066c28385090a16141406687cb058612f41f540cd80761c9c17b819b07de520412280cd0da6195c32984070f55033601d872703361cac8de85290d8a0bdc22380cd0daa0fae21284e480771b1417b819b07de142428584392ae2292c2959017007646f4ab083eb2ae654b410a8a17011a00548e8824503c629d407884d923121a2c2e58a932a8655145fc4a75894e292a50bc19b149614ac01d850b0a12405cab083eb2ae645f4253948087d70ef46fd403b94961b1417b819b088e00ec1de87ad0f4e19943688651094e033680c83d10b6500ee80b8a4b03361b1417b83ef0a12142cab983eb0cca29d4a9a86bf2a2a530c50b8bbf00760332203c0f123110fae0cd850b0a1255ccab89201048a0fbc1f5843f033e101c52586c505ee129c07b80f109b243848c4868b21c64804285850509e22a4ca988c191505405e07c83ee9bf708441af46c5894a1b14525c53b025e292a362cb2705ee0fbc21c872b0e4e1b1401c83f90b8a1a2c0dc85ab019a37ec2858447087e5454706c8cb0cc5033622180d1019a00926fdc0f9177d1b16393872b164e14242858447087210fc3628dfb07f11b16393872b0a12142c223843f002a1b143698e012a2a07e4465919e9c0308dc124821f0f9607f26fdc5c5037216ac362cdfb0cb2197446586c49bf719a43c3821f0cc607f412487ca94972c9c0cd83ef0a12142c29d95712ae606841f5c7ad22fa199490042f787de03dc5258687051e520412582370522111c0fe82bd057e066c2838505097a0164a90803905ee087cab48a7507d61392525c6870d3217245254cd3a2be11ea5e6c0310105292e343828f290208dc15e83ef149603dc8704b3788c2026a553c08308ba37ba525c3ef01ee32e45458a4a95272cdc329950a9517106420f8bec9497141428583ef03360a44223828f03fa1a1ca40823714ea092c15f82bb030e0bdc10f812f035a292c29d879d1bf62b0a540cc3d14af00fc5f24a4b8a521364a898b3685ef1a1c158828f026255620cdc6cf0dba530c1f782f70a16111c21f80f109c6133c26d8a9320322c9c14d8bbf1d7a07e446582010cbe1e5c1f780f7164e142c2848ebd0f960b04223843f1196197c33490e108721414278844303121da429d812f0336068480b947f0b560fc452b8a831502292a541d3532a8655146e04a8194be2a6c5458aa705b206ec12c82850d9a032c3414a579502295c2f98a82977f091412482cc964f04c4397853a95270a341478a9302620ef4397835895271b7434c86cf2986111c14781fd07de03dc27184db1526172428280f10a160aeca40824b030e08dc669853b0e561e5c3c28dfb17462f345df8b270a92549a6fdd51f1991334e296812f2a952a4ea618447051e07f410094810496088434c84390a1614141f883f30b8a009c01c950301061f4c84e90992a22555253ac72b1c01299e103955c942f091412480f48d8b07f411b821e87df334c285850907de04c4097852d2ade2a4c1298a7507de1b145498a17040e02143ed917919a614b411090de942f1b1454982532ade334c21c84470a1614241f78131025e14ac6fd82490f96383410f955d03fa00541fc86c114da285c05e8a66a1bf09741c686dd22f938361f78131087e110c21c84470a1604bc80b8dfb0442))) (q (ReplayFast.packedGroup 6 0x183c11a81f9036e5adcb5ec27b04fa0bb40f453338c1e4ccc0fe56bb88a21cdc0989160a43f11a490f4bd18baa1d1c5e856b98d721722b5bd60f18764ec422c8cb700f243c465856b58e8e2b2ab59c03111b21034b5156b18e0e18e2322c42b0c89562e104958aa82711aca0952ad88ce4ab23dcc02d0f714a9601992a4801b01f4006514b88c2452a428c18b10a10ea63bc83a8a973116ca5c5483883e520aa3bc45f28ed1876218861c815f0f54057518d80f24632b3fc02b2cfd59f6104967ca9ab119ca6a56098b3658223f5c02b0fd55abe1048084aabf081caaf403b8b4200eaa4ec2e5293959b617a94aaa9170904a4541b5851206d2242c033090959ae109966cac4f1154b3546f186f61bc22a0c4670a810dbe1b79626964f168459354d988a65362a50c36f2941051e2398146a6f314349bc526582ca4992a93c0392a4d540e22795028b67185c2d9556185d2558214ec6bd05395ab6220863cad57103c1f256a988325a9eb51847cac231144b0856a5881e496ab51d15f07c9583eb078cb0ad435a1465f560f87a600c403d828b0512011c3d792c6931316542288287050a4e9c2b888cb13120a84398960ead3f142c092853cac2f02041019616ad3b123c2cf8538a36300c4145828523624f0ab4dc37904a15a6639b9670ad2f183c39b863ead2b1184a03569388320f94b48d15f29115a3e22887372d1b183c31e568b88325222b44c4f30aa559e618494b3022d191627985790c8a564c47ac8f50aa94b3e1019678a27b4f0c89e92cead0f08dcac052cf85160a1c967544f85160a24018944f278543468688658ad0b00c4145828522da125c8d8535580624d548b656838b0a11fa8d8d1b10fad23c61e988f0ad03081c0424573807215cab3fc28b050a02fe07380beacfb0a1c1428713066159e614382852cf159ee28493d2acf30e641955677a9d650f2b3ac45b082a55bab39c505276d59c6285812b0a7d0c16091830481df59c403780ef00e159c6029805101ea421403a566f84160c0c11981f6acdb183c18181faacd7087404756698afa599e27994f0accb1d6c8b653ef808e4fba939c5cf24e615b2b31d13901095986103965fac425792896c04f225959761109486acb7175456256598baa2f1a944c04f006a0234944843527f539d6b238e7527c5595e01a820d0115595608c843f0145594ea9f92f08cc319842aa548588ba52129dac60f2769502e01f937aa7cf13cc29147198f8223b438c522d87b248b223bc20708ed4f6620e81db281643028b9c03f083a4d823f9c587083600b424b80e722e61f443f993e690370f5c224881b27b159460148ae718a255aab27c3d509e6118c40f564d882e20dab25c87d00ed59262858125247d591e2c08480ac8b13cc29253538a42117485b9352ac87183c0fc546590be1f4464752b388a6519208ac1152565535620894d4ac8300e42529526ab83052c235857d09e65702b1fc461287958f62358098ac7704a48b88742a817502c42f53a589e64e92b1cc41324b558de20b925a9203013c8d3474b8fde1f2a378c19f233d19861b786f105fe24043a5465b8cc2110432d5635897615b2b19c6ed0e311c5e2a388ba8c43188438b510585c6195a5d2c6a10db5061e06d818690a3031416d910517490ea616e86a106361bb41d488510e2d1a9635e829a85af1a9416b5631870e1d92b17c6e90e994ac6958924e8c9b11b4326511d8d424472b16c4f9020a44f4042562b8b6a123c1f356298e5e14f2b13c6f10e994e6e014803f2736018ab12c2e721fd588e20b9572ac43456c042561f8b6a4d9ab0ec043008a1f12b0dc37b0795586617586b705354cbe233932eac2f0cc4908d2110fb15856335872d0c79584e8ac805eac231cdc31e560f8d8614dab06c9210049488e0b081212446023400c84350145459e8b38260ac17073412856098eb205bc2b856078d661b92ae0d5c10aa558163f488acac0707140f2560185e60b32affc349079957f646c957310f157ee04e941f04b957e63a295f787361c3c3c055f5827e5332a43d48711b10b6612d82d904b957ce1088406abe304a404955ef84060212ad7c461007e076cad753db8a164f6aaf6c7350d394646285812b232102c605880c502094a6e93e82272535373e0a0839901ce373a525c46b149557ae23095e6abd31a748d283db2921373e6e781932702491aaf3c41f08f957962c3847eabc7111433155e1882a4d82ad2c39b2b4956ce02084152b6601daaefc47102da4722aeec2e90531576e09f957aabb321f48ac95d781ce019aaeac6150cc5574e22e85812b291936326809aaba30c3c0fb55cf808e496aae6c43b03f933d667a8522ab9711140125441a88211e2933c20d24cd0516021814501315726add847ca8ab51540305399a73221eaae3c03f26c119363f388cd0c9957162ec85df0d223af440d82c10a221f2aae1c5ab0bb1570645687e9013156fe0fb95bd803e0472addd3ad10f556e60708577035d56de20f95b588c200fc23e95b3a876018aad7c41f2b5d56c643d847eab5f11f4a1d91a2ab5b13e40a08106ab57047c00f81f6a79f010420b93cf215156a602781e103be45ac05055a7844e432404255a58e1e0cba8d4c3b92351568e096821701155686229959f8252465aacec2e70531566e108812d011547de23791f6ab33) (q (ReplayFast.packedGroup 6 0x65aa83c07d09f25794a7f8878a9bf16442298505026614e2a5ec0b3023d52de22981290a1614fa90cc07d09fe4b7c9f1409384220c2409394b72a5a4864049544f8e8e2e62a14c4972135502609493b58a16046a961c59d245d1c5603e871486b70c241ad528988164b0c21e847108324b3c9898035249a4a24027806f05e653840f280a1058e0b040db8181021a0092961c41926261064961532186120602961c40b258638a298dc38102260602989c40f083a3722967c40f1c9d4b0e027803529bd22762be9579113a430a955d22f0a721cd480c522f8a7a541c29d52118b12471e1ce8196a36310fc21a853f09a214f28afd0b9010505e602a8178a27b3f2c9f88fcca10310944e14f8b884a24626abc439088e18f26a8c057245d34ae11e80a699f3058408d4cf788a218e4ab8863e99db125ca5e92f099cf08f40b580a099cb13e42798d8699b34bc470a94cc999b117c22e907e996f117c22d8dd0994b15e42c28de6993b09acad440d984825b0c0a3860908e6199c32f80d904fa1a541e287629917086439b86389903598c9784c7f806231bea14847c98d3183c98d4c63a5e23daa630c45f08b63dc262dc5790b0a3e2a62cc2192c2131562288637088e14da629c4352d59313622f8478988f1194a584c3b808250825ecc66b08e20904304923090175a8cb2347b188ba1c5627f881e8cf713e42798f248cf311c4027940887f713fc0a1810686bb183c11a81fa8663148c293842907be11ea195c28d051e0d72155c293051e0472154c5810b164202026d60f009a30ea153c40d08f9013640582a9009a080401880830fb6211c1538c5919490a9e02682010062020c14587d321321f6c42396a108a21464b0782ab0cf60a9c33c8287050a186c3d88189194a0cc4195839b0e2a23b440483fb17b2316a621c40d2a6d2f66084810309fe056a1fdc12517b10aa6026880b2d420fec10782a887f7013462196a1009a083c1fd4c43841e337261fc60f0c6d30de2fe881e8f630134100803101061f6c42387b0986b04fc3a285549017084c026cccd2c1e013461f880b1886080c0188c4d0c1e020c3ed88472d0a314c2288c610c7e16d4b598c469017583c0268c4d009a583c405968518a61cdc228813122c2315422e80310c1e18fc2da96a897b3142c955480b999a583c0268c3f186e2f64621968518a6202c6264bd980624842405c4512c1e0134145828700621cdc4058c352a9602040a187d30fae1f5462a909921b621ec28281090852183c31f85b508fe0f9c2bb9156901759c424791b08f6332949678c7682bb1454989404d809a32dc2da9518809b3334018815d1016114402682a90f62318c7d247b1999a0574405804d0552114401887b117b2318e10180830fb6211c6a88c618406316614382850e0e0cc25ecc45117b24f0c3ea887b0c1e18fc39587311f5e316438f8989004642d422c847108fe15fc67c4c598a12530c4c4c1fd258607e23d8cccd101601349da81250a16058408c802108a2183c85a863f08e64c82154c45105160a1c01882a918c202043e990990206042409f84f109fe339c238898885530494285969d23610136405815d199a00c40268cdd1f4a4844645404d8a323334b0782ab051619ec1548679050e0a24142861b00620f4c03c83fb009a318c10180830fb61f4c3ea884721321ebc43d92cf18b20424195833108520e6c38a847d21e223cc20d87b098c70a2c143803100f2318c04087d32132042421490f119e1013666683fb050e0a1401880ff0a16013410180830fb6211c96791b10656123c1cd947519390136b0782ab05520a9c1e98079190245b48d887d70fb21f54a27848f2216206443d967f009a51d47d743fb85160a1c018807901021f4c84c83fb18c2042421490f119b10fee63f803101021f5443d807907a6513c28591b1091e51d46768cd90b1654241fd94a697f71604ac8480b98d205746668ce52d0a0624b0782ab051619ec1538679050e0a1430d803119ee080c04187db0fa6211c84c8bfb18de040c0848331065613fc1cd815b0e2a21d44054bfb80620f4c03c8289051633dc10180830fa61ebc01e87db108e0a1c142816106621c1ca4591e10152471c5fd4c69999a5b3c0aecd5702b9203e8af848082bb05744078d2b227a5b2c634480fad965a141458287006201e440756cb82460584b3cc60f2cf15a5e00f811699cb5a14672415d82ba355e22896969aa3183c31f415da76a0574b654d1b8872324e223863e82bb5a141458287006201e4649815d101f31bc04087d32132042421490f11a3505766668ce501fe583c15582a9054e00c41e980790102513c3eb87d90faa442c40c887b2cfe01346ab86652d163542026c58b0746120423f8197081a11740ae804d101d585e2c0845d29754ed666686390e0e5b349da96852c2d5b3eb4296ceac2f0a1c142803119ee585c67256cf806233dc6728c932423080c967921101055b36b4286390e6e32fab65d6851a555b26b4596c7a9ea21ea666cccd2c1e30eab62d4bb01015b0e238816d014d552e14582870062552c08156c188e202a2a45c435088218fa971c6810d221722848d16b25c5036612084730c12522c8d3865f04f609f405380d907120bb484856bf893e14fab5bc6d501b60b32666d6b70cce00c404087d510f63334b458cb6ad6f) (ReplayFast.packedGroup 6 0x51960a68dbb90aa4bc265bc0e31ac632dc7cd8dbb2d953c6e2dd83d1158536ee9a38d98996f5194b6c8fc51e3632dc6dd4f1b87a64d2401a91bd2446566c78d8fc1290a21e47e3814d1ded3c6e82a96fb1e355b66a3293471b3d519622d96f72db25bf46ddcdbb002251346d294651b76005c013801100261b14229859f025e359c1009701087e48dc29e848f0e0e0f8c42e91650c4e17fc6d457018d8a114c1e991c9014a04fc0f8844909e236a42ff8d7f00fa4ad26ddc3d32446470cacd97012dfe36eca32c3911b4536ee6dd8de51b0e377c1029464adff023c21a959b244605b42cc944d00365bfab80c3d30402368c6d48d7f1b36519603e84f928c95bfe0478439087615c40fe870113115bf62398147204e092c8bd80a70022006c0b0959b23a21d2e465874aadf31b54368856eadb30f4c027934901ee00d48de922300da4d1c33881ed2b365be4b6c948510f621e48a996fd0bfe05344708ef2adfb3eb42dd96ef840a5bbab6ccefb07a601f427f8fd90bfe53fc45e96d91f4d5be6b7c8efd2df70f4c7ef85ff029a22f44708fa8adf30f7483f85bb0baa0f445e356f7adee369c8de83911fad5bde1ee96f70ce25be46f184251bd251342ea80570bbe2ea2b7cd3491fb95bde9a38de32deb092cb614d638832358ab66c5850901358e6b18e2f2dba116c71356a38402189a6b2c1ff03f2087c19b833d0361358eb668d651ac64bc486d887d08fa116c6af51dfa2a65a8a8bac78921e5359e0b091129acb038cb668d67006645d49db8d64a2eb167c238816d22ea14142b884af0e8a357c22d82a7110221e44668861080600f405482210496477c6b44cd3a5e215e466956cdad9a38bab79d2510c555bc61bc83c8a5130f442dd8a7299331b3c276481190ae546a1c8c57908ba3262071d2890722038c4088f94addf1c4c31556ed871a0cba89fc5ff227d5b561cd8f7ca54f1c1c29d4d1f9a3e5a1286ad2a70f9122d640093e28f771eec3e14811a1aa3cf2058d2f110b642dc87588552132125c05684f919b2497c06085210a4a02c41b6870b02b6163c40888b4a1ab368486a8fcead2317fc232881ea7d317fc2328834920b04fc48252cf805a039c978849727d143b697890ed259d59c610294658e2651b267dc37d0ec9038e1c8928901c633ea64cd4eb08f1038ea328c9901c659c2b25d0db2c9559c6b6e845b1f2557a638e87272bd151960718d98a3b716cc34e4c999f36038e0718c9923b63cea9dbc45d280d30d6239824b114e30d40544c9981c6326486ac0e728ca430264cc0e3193201dc7e25023840a55f25f3c4b9256d2f8e393853681c7038c6c4422fad224bc20a6c07d2da9038e6d380e30299041e09f8106829b11f422d8d9e81c700cc43d88811106454c400884310ae45e4439881d07c64bc42478da308a6038c6d485ff029a366c1028627276e1c346d28dab27c616749598d7e829b537cb388da50e0e1cbc2c08dab01d30e8c3a3878081c7114c2478be317ce02543218473049618549ad8d9b040a0e64abe80c90376408c6d28581029a038c0cc822f01d24352811c505276e408ab38c45329be59c4b75cda527c635fab74c033227d5b9e10287132dcb17fc31353b78a0a1c1c9db56e3840a1c4c93556e1805a5b7e22d940699f738bc1c88d5d19f65b6c7184cfb87224a246ae84730496029467d8e26adbb00b4a0356db805a117ca0351db88b6010462f47b180fa1ec26a7c45f2cc533ee01e8ca980ee116ca104c9990fa45640738c8e98bf508403b4391a3b632f48ed92890722328c63e8c992dae317c22f8cd098bf00d41e9847d1102220c8bc881d19a233ec11080c91952024c1088c5f080e541c6614cfb806a013c8dc80a1086a11c409f808f198e08442c090c31951326601a8c991a4a116cb6b8cfb0422101cb3b8d4e99f7326416282b919f60f1c1cc867115415b6610290beadaf11cc36886d32bab092caea51dbad9a476a085c01f0156042a8edd1db1f9d5b5627c94feada704fc66c51dbad9a476ab68d51b10ba215486d88cd10c221f432484010a8a11e2b67c85d22ca18aab66d3472d954b4e03e92d2ad970f741e886710b762b0a059c0b300490a66173834f05315a8e2dd862aa3b70e4494491daa7f3117c22d9062a3b73d0cb6590db10fa476cb2388d920b9476eb6590db10fa00d423891b904424fe40e991db2d46522480651db88e2476ab59c7552d655a8e86d887d10ba45e423e825b22d2116c0328201080e415a9fcc47123724fe401a804f04865a8ab65cfc5268e19c401a83dd2d9607b456283d1158617548d656cb955a013c0368a6309c62b1c2f8960ead67165c3d556a380da33249d74391ad4638ba0a6c391029a065ab56c30b03fd5aa606782cc8193081406456a3a5125a8c713845b11b2092ca0388791c6200049e656a3809e389c22d88d9280e21e400088612d4a38c423980a4ad4317545d4569d814a10f42208471004a07fc050931b81aa4c6ab42c143218559fe22d96638066501ab07c03307c956462b387a6a5fb00cc4054bf1883610345f85289a51210642078d18a59f00b407380ad25f9238610288e0929f11c40ba894f023d474e20c92ce8217474c0855289a51255c620c8cb8aa9715d42648570a8db17fca36529f85f64a7a9adc453026608449ad552d88a657c2a8cc3a30b06))))) (q (q (q (ReplayFast.packedGroup 6 0x424e0a090932af55d8eaa08fcea66753ec999863aab734bc442d90b721d6125c66c80ad2db204fcadc80c0a94f06cc3d741cb88b6529a0e3c1c703960b32bb0c30906a9587eb0f8638a64f00c499355bf861256fa999c60f2665480e9018988aebf083c31e515f8062457cbae43318b0a1c3c198575d8e1e48a2badc1431cf55d66223853eaeaf09c413581f8aeab06dc0ff575388d65152999c3090c7a1ccc99957518b6a31a2ba7c2332cd5203e40783e4ad635ac41985327a64e31a2ba6c73708a218faa6dc46d09fe054ca6d4cf78e6e33daba5c14b27f949862ea926110b95d269e68854a7474ebc80e93a2ad2b5a5474d417782ee1d72ba3c37d0cbd19e6480905f1a5219e211fcc3d214232ca11dc23b047d431630a90c4847f08fc1665745a6123f2a9edc12b27b556f6184958103ee111cade42e5851a0b92ba1c23723a15d063978134ae7f165c95b573d8eaa47d611b91f4a64f21ec42b9326ae77033c07e531388324c4a17cc3c5009e02840b3816123721104673890104ee082c96c801503fe0c54344869105f217640e842f9ae6e0b3407a806d002a1b8c0ff82f9062a1a04150573982c2047a0d3c123034d5cde147829103fd51aeb61823d0b3205b4b7c944d00ae11c4a2c9091077e51aab9ac2352d855cce2bf8478a273021489c8484ae6311ac40f572f8e165b92b96c1b32e57082c863572780365c9ab94d3e526d15c9e00a806e886710ccb92d0b70a494b7e03c84ff25be4cd2b91c6930e715b3eb6783e4a353167c07b91a8ae431614b2a571f8bfe188aa2ac03f28a95c76368865aae370f742949366ae33167c87857178862147ab8ac70d15915c462ff9710ae2712ec0b4856eae231c348c9570fa37631449b553e588324f92b86c6cf0da21eaab85c46118dd5c260b28123061248e2b83c5ff21b95c160189694ae07057408f54afa95e11f2b80c13f03595bfea3c81aaadfb08fc3ab865aadf704fc1108096adbf14dc894c4a722515b4e0a195188fbb1c2c3ee5143806214dc24791428d931b243658648817307fc75e80b895cb117c63745038a064a2a089c113016d02c657280b11f295aae01885bb2d5556ee2d187a8a76b04949da5565892e13cca6754c1877a048c0d550bf8bfe42faa3bd2491df133e6092850b19f151be3859192a8cb3c8c9249068a7f307e419e821ea7d7076c9e7531ba63607fa9dbd3b703f147c62dd840f0f6902c68f880b1006255ac3eb90db15ca16ec1f293e5881e3efa9dbc309043d1816207905089fb181427e881ea54b07342ef52238a16047a06fc4bb01bd47c67e78ae588322b928e4c6b90b95462e3a6954f0b194326864956a996f117c65b50f1826214ea172c2e5059937be6f7808495cb02c457290f11f2600c4b6f50f180f23fe422d90f095cb02c423b8ae4a2ff56eca44500f8b1612026bbc28f05224742572c0b11f8a109e22d807921e108be09b8ae481c713e495240b1845e02c4071840b1aee109c9894fe7a7f2488a38ac5950a0a1d72058c22f01c635dc058871527f23be238ac0b101c635dc11792231df102c60718d77201e3f9c117818907a602548bf8011004e00d4a2680a10146116421a847323163f2c0588cd92caa4bc42a3885510c21c546d085ff296241428c5c6c50b3e04bc10081a9231603e40788d3d1a7e22fa8bfc07d01c635dc7f3822f07a6470c8bf8fcb09f23e54acd8fa500ca1c4c102946d1fa145fe807847323e1403e071822f201e058477c500f827e33646bb900f004e038c0b68fe7045e45fc7e5859f0d8a080409784531fa2462e03e83d30bfe3f34234871528de21549f2517f802245ea807c0e31aee08bc8075029aaca0f8a807d6d323863f2a7f3c22f1f9d3c0642a90c09c03039441c4d779c5208be20c822e9ac75b64a6094cc996f17fc3254ca9a31618aa213c035225908be0718d63196e5bf41178427195200449fc944d1f3211746698d770bfe3e726bbcf991f2e11741e986c508a6167c09782011de201f438a946f10aa123cabb4ca9884e470c65483911f2d33a685b887f290932a68e19223084e08bcb7e83d32b3632a4674845f29d651dc23c85771aee51947854d7788e205b4a2681792d865be402b8247194235dc7cf4ce999d233ac8058fe708e205b42cc944d02f25b0c3898057117e03e49128673201e1cfc2c28bc29953470c7cb4427845e5bf41e9842700224fe4a268ca908ba11f443d887922a6200442b9577091e4bc470085ff0e2a3bec362859f025e08048bf853a9c033f64780859f025e02b427f923727d64722654c3d31fbe3bf422f85ff291201f443d8879106a215c0a684f12aee3f542478e00884f08bcb7e802d276e566cb7d96ff291211f465490290e26109ab7fd4eb2df75b6c8e18fd8845f08bc7cd56f78af2595697888a12db150b68e096d8845f08bc008944d1fba4fe422e847d10f6200442b9577091e50b49788fd6a85b114c2cf812f246e14e405184f1027e4a2c77f53f98022004c0b081212ca908be117845d08fa21ec42b92f12ded35dea2c9224845f5bf401696f71aee08bc8414d77ab3605b42cc944d2d865bfc9fc803d0442080423e942d10fa0e346bb56f7a3863f5a6bbc1af22b235da654c16d0b32513401e8ca929d611f424080650b0a04b40d683bd1f915b6627c96cb892e1482912c5a32449) (q (ReplayFast.packedGroup 6 0x3cec8b687d510f6579493cd20b1f8149860818fb09c07162c23f48eb8bee040c4758fb296df08d45b74c7d9caa2dbe21195ec947b492478b48eb8baa08d402780a5086a028401b89010846482c1fa94ad2b8605cc09b8a3c84f700dc2118b6e82e3040c02780a508e239240508e1317f621ec40093e31c0605cc0b89085009e02840b980a50882083c763958104f609dc00a866b18f91bc6220843526611a3634688eb0de1460e9058e2a91d7080401b804f276208d422080a103f60e048c146f18d1a00dc2ff804f0de2117c4758e271c220f5411a80a5014211c471692191bfe05cc8c1c423295923ae01b804f11d6029423891831e76574c7e151838826117c6378001189b54dca1a925a91d7013c11c823d11d6102c5b7d3af00dd23ae22f8dee8de317fc7148fbf00f200bc04188eb0fb61f4c2da88cd10c217fc1ea84650baa5a4432586490442029421a847107ea3f3420586f09023102c2da91aa8d1b040c7d981031c4a3ec42fbc4132a11171e0178e248a7349449d94103a7ca14e4081890124ce38c229cd2670a72040c7149349020638b423480330b8e38bc2ff8e270baa5b4229cd267020638a411a804f23062044052843d230a11c421f84350142040c29c817302e217dc60990848bef00cc2ff868d00e201b426c84df087e10d429b87072ace546a29cc03308be17fc1e9951b0b7644fc42e90db040245943db887d2e3e313429c87070aee330c5b7853d026a0eec13b81d30bee17547134b6f96de3992408c45f0bfe040c01388110442389c930951a9023040c708804f014a11c47169647102221ea8c1c5c7020638ba70fc419081e413a0bcc47102f1327623893b08b8f040c70f94dd0206474c6098c0f1c4e00cc2ea9183009e171c67381d303c2077cad48c9d1172424413185b525c9460e02785c725b20054763c235262d38261ed8437088a18f4b5c863a8b8f171c9d848a9900222a42aa45c788e210d422c94dd0206013c48091d30b8e074c7188e291c4e384471680330baa591c45c8235110221e42da80a1119a21bc634813f0cd638222e3c2350206537476385c71c513b1e0818e1fa9ba240471845c7820653748e9845908e2013c050813f0b8e080413d866b0a7221e44378881119a38267138e111c5a38cc2ea85810e8e192421885549997436c1f34cc38b0e15e470d4c7382ea37fa5b7ce1924323822346ce111c564fc471645c7a9ba040c48093b1046a083c98b835d08e2171c9738e311c4e38b42ea8b6b16de19ac3a38e328a7311e429c96470b1639c229cce1f2e66386a177d5dd00e9040e081804f05de339c9f2936901ee14e410082352306028400a829102ce332c97b45398a72040c9f293692ed114e617780f7009e339c8d485390402460c9d88235003e00540db84410142359c03681fb02ce0784bbb453985de167c8d480f70206013c673934927ca24049d88235086a10fc22080a122865cdc0b38539036214cc34682f90cda09fa346c04f014203dc67381e103be56a4b5b8ec68a731104b9b84350b3e0efc1e2819d0a725db4253849f0d121bec88081b70171040e02782ef27ca03dc6618201020649e41dc91a9034e08d430780a104fa09dcb9b813f193a31b466c8d2e82070bbc07b94770772069c48083dd05de4d240278ce701ee51dc1dc91a91986080444593e5046a183c98b81fb014209f413b9737036e0bec09f81e1193a5adc33f868d0d9e12b4274857708f221ec400885702064bc46394cc385de4f946409477077208648d48cc2834f05840d34cc3846a183c13e82772e6e330c64e547785de03dc93cc04f19ce08d4307820f262e0284b9b81fb002a059c0b087cb0d124bda29cc59f077e0674881853909d2141c25e519f81ee168c93c513d8b3e2f1280ec59d0e561ea263ed19f00d92abe46686489007033c0c046f18a964d02177c04f27ca4da411a93b1088211c40508aaf0402460c00a81b705de078421a86f12ef208040fd838105f65cdc0188cbd1e7a3f3489e901d1df20fec40190db07ca16d431f974d2819040e05681028de33f3ca848fc485df08040fd83812e6e09ec13b806d05de033c0c082cd2b021bc43358cca955f4ec411a804f01424f9455781e103be08d4220973708e211640188c6f027e32f47e6901d28ed2abe9d8823508b24f949b4804f155e01b400a93172ee92abe557823527621104b9b804f014211c422c93e526d201a4b4e81b718fa0dec13b820f2ee931f601893af29c6020c3ea887b18fa591c6635183a76208d48c14aaf955e013c11a80a102c2059c9d8844119ce44b4943801503c2077cbb881ff2eef44043e54aaf846a2abaa71ccbd19724eba557d3e507ba2404a71977703da2ababbcc4592b912abe02780a508825cdcaf6867f0d161b3c2e48aab155e178c5545777a9c6013c0388015262d538e02780a508e2110422c80a127ca4da4bba820103f207ec00a838129c606040878a34aeeb00c404187d510f611f47e755ed809e0284107835d2c860e0400a94ac8e471c8caf642a98b0e0aa2bb9c58920d15dc610581f8a2031a24880576fa976020abb6c43f086a48dc8f6853caed7142c09a4bb197622ea42f58b3aaed332047eb5767873a0cbabb2d41702395d8e2e790c4ae935d241f2448d893e1232b8dd71b006202043ea887b26d25d8aae8c2332ba1) (ReplayFast.packedGroup 6 0x4fd252bc19508c2319452b909d05220a3c1498099013604fc1109217023d319650a8c0f26c231940ca909d08c20a441478be1007e026c1108139042e07da632c2ab18e22f8487287f318c9065643c9361181e285423086950d0e505c15581270e824a0468381951a4652e468641958b0e226c4098461051a33cc6028cef032a1c4c0b880bd152133ce2c394ed092e05c46794d079a9a598c683541798e2319ca5c8c6526c7433c872821702714d866078a152d72443c5f08c67242710549b1510f88a64fd250aca15221d30ce2308c32a21f050423080ad198255ec402887f2bc943f684e8c3390f2579250ac2bb057e03fc0be8c0f08a605049fa82b1057e03f450a80e717c930be43c958298570a441479742942f427443c87e122a6162c2c08c331856214c6178c1f0bfe5224206840b142e306a6a4ca231941302609f828f0526301c604814b023e144461542ab85760afc1478293022e505c1554d09a8361f4a602c28f052604fc0a0814b18ca484c6844c01851e0a4c63892131a91288e148828f041e532250cc22123a1222663c8ca11112443c6008a19083e288a50cccb326c602dc5ff8bdd14322fbc22d88ab0aee162c2c38c0517fa214c22584a50a0a483c0ba97412ce530068878ca1016e2a2cad490fd26c62f749b49361180143f687e8c1eab532a2c5f68c1b287233fa87ec0b721fa4d84ad450fdaa3643f49b455a99a4630042069438a6c30a44763515d8cd20eec3aa85970f51443e9338ca09113328415d82bf0a8622240c091a1221e050c63a848d18cd443e50c80b705620afc07e80e71429288e50c8291051e288a514d617249d288620f88aa943302dc601848d17dd22266508a1911122884a42887b10fa1f548e0915922da28a493393610082307a514c0b70d321a1c5ee93f117da426c8678039089e123c10d85c507f1289612084730c12199c32e4a2384824742510c0b71437107c2098bee943302dc14782930a1656a408f8129027e2864ae980b7083e2f7250cc58108ba22ac5ee80e7032a206443f9646915700bc8ae4889994202dcb6896db17fa160422e854305620afc147828d01ce03f45128a19143616943b484d109ba13145108a2914461abc24182d711be239c444910f093a22ac90ed21d21c55b6e5fe82b1057e03f40738a1eada302dc20f8bfcad7304a4ad4548d88b61054020948c929f14444a7567b809e330ab26c13f242558de09595a8abdb1aacb19516f843a45baadfc0ad271156a628582aa865704cc39b821d065555b6003800b29fd546e20d9368a66316d424783f69a9f17fc24680b71a9e538c22f93311abe45b464e87db0faa372c8b2887b17f652246e6840b142d4cc6a71848d22fe389a50bc44b094a59cc9988a16a9c712347df442d885a53326dfd06f0afa41d26a7c48d016e538ca8d8d4f1b7d559e20c9368aa37546ca71848d1c8645fe20f917eaa375b6ca71c0b71f66368471494ad883a4da2081c20b02052b960148ae4a8ef053443c53cd8e1e0e743c04aafa27e42fc00093cd1179219e5578866a8e3085c86752f7891e549a246d26725ed02d605a848ca86305d40544ccb99961f5a9d8c51102ea50c28a2c66b22894e9e3838526a7471674395845118aa517c31b52f7a5ee02dc6d093d11e794cc62da956ca5ef104c05b948322fe3572930c5072cf545163958638a25b1f4c4308e6d808258da454c14327c613fc4544e4b8c1e4c9270cc471274d3556bb5853a995f0c24ac081f70882451264ec5872b29326e208943898fb13e43ee4c3180821194b264aab8e1a5d9a480c20b2b0119e6184813c82e31c4c29341038a1604acadf40b78206240405b81711a2219e417c8c9a8cf302dc0b88901020634449338c311a7e34a422d841322da1f5443d943d2416355217cc037084644b20b8c0b7196a0be40b880b708261754369842315550be665e80b682e302dc0818cae816f040c027890102e202dc6618d0e816f05c448082f9016e0efe9338e56816f0be40b883bf016e38621dfcc9d05f205c40278e19077e31f433c43bf92023dc401b804f120245b43e987d5213221ec9f196471e3e102c1df4e19820624048194c9d85f205c44809050877f01c403781e103be4e8a17cc2f9016e0efa63ec2b5056609ea1dfc2f9009e00dc11a969d0372108c1df42f99202040c0b882f924ce393217cc901020605c481e8c7d05f23d9a63ec103120245b43ea887b18fa32748244c7d8826591a0b8c171009e31f4661c3d7006e461263ec10319592dbe0b080a3087e047a1aec20f06b923ae18593d2877f4ec421a823507ea0fccaf6929682e305c417cc04f19ce24049d8823508820284ad4816105f24b6400a8ec703fe5dc433687cb04fe1a441df85d928e11a3609f924883a300dc21180ee816f00dc1eb804f19ce240411a80a12b52059c0b0806d01ea06dc01281d1016e1a5c2ec4171a4ce23ac346810302e208d463e8e4282e323ac3468103009e24045b785d5082608d4052843508e205c470980370846482c038806f07e638640f684d519862e6a0b8c04f014a11c4220843f086a028408189011c9605c401b842300e252b41fa83f303da0e041c485bf25a22ea431787049c97392c736803708461604038806f07e607b426a8b9a915b201c4564b6f820639145b78e5e91d723ac7df845f24c2))) (q (ReplayFast.packedGroup 6 0x44c2bccc65921a223dabcbc3a31f5d53e62ff94f88c5346ac01b85b507e618a424788888883110431b5795a2f61854125801b003a1124053811523a14fde23693f6895712ac3f24c8f883a323a61dc41118755a1e1059686af2700dc211806eaf231184a038001292d56e601995b8af1f081c7e252a380264a8abc6c4972a8942ee85d8084a4af573c92b978b8baa17fc232864aa5f74bec04257898caa0e1c3b054138bfe504abc3c01b002a01c2bc2c497146d5e0e1038fd6af03103c640437f86fe07f2bbfcb952efe5df63b9977caeff1dac5cb577d8ef22f5abbdc3852d6d5bc613482ed2de1332e0188ccb01054b2e01892cb07cd5de613594aaaeef1154686577582a6533484b93fcaedb4eb43f052c9a1364f2c452800125914d0e3959342a4671cac919487f8af213cc29090b710fe564abb5c5b52a055d9e252976727455da66ab853caecf17042df9743a03251d2936c24124d9185e01b91ab07e61afc30b574188de198c32e87550ced5cf6113825cadc704f491c56dba5c618dab68c51102ca048408c96c180264d62849c801213a424ab1ec60f0c2f185c2e2563788165902b10c1652225585e0ba8570aba711bcb9e55a985f6497aa9bc08f002a2622931c59b24c5500e286850f088e11bc3aa8665227618ec32c8725280553b62c395e510f647048a996e2a9970874396913aa9931cfc1e68aa2a973081c04287db0fb2459485b929128fb10c43ee541f809e5b022d8c1c90b621772a0dc14127f949a604287db0fb2459485b92690c514aee7c882031f41034606780d10145043606a810d2575317e020845b0836317aa0bc3d7089652422afc0a5070a028a2acc55f0ab211229b0c4510e5644ea911c203010547660949208a30f00fcb1e5185a8fa59d28b4c413196543c661e823f2e520a44147954110f61f5465690f1292e08840fb8201010943c601e8cc31501325e4008104847f325c11f8cac999311848cc423f9992288c11f4c398a220a3c1498c3899df11bc9184c178e6e43c211fc23f19922f9420d802d1a0e303c6778c6f2e16117c60b8c3ca02f117c6934f0f825a55fa643c41b142f5224a21927c847f332411f8011004e285c61e8c8719de331604187d510f6405a62ec60908a2524250bcd07181e065450b934919de020c3ea887b1e1e478409f8c5d24923312787c45914cd08fe11f82bd0562079461e8195009e4b6211fc0951992341c6168221181e08fc84f93c29aef02dc0584c57851e0a3410b8c569a9b123c94a4d0f889e3436090919694ff0a3c1498a7e992f332464b8c2d0442521c6594c97987a59ec6648c8717ca33bca158cb2990f341c6074c5787720d5261cc165023d30b63079736981708846bb4c098be65c2a5b7c28f0526058453fc123022d285e147829316dd07c62bc9666832b29fc664819504a629fc50b80b103e259ec65641f1832a07c41039621032a094c0f8820714fe285c0588c0b090254dc23e8f0f0aee11746048c8717de34848b491d91a3a1c1c2828c29894a14da60bcc07199d302e46c841f17dd30260ca825314fe285c0588a8b2a6e33fa0f8c1f1181d301e148828f2651285e61e8a1704420654148828f2445285e53f81f1032a094c54a8201142e30b464b8c0718ad285e50b8c39290e321a50bc19504a62a541008a17187a301e23092ef229602743ed87d522f221ec12e818f08fd285e0ca8253152a08040f882bb057e302c6038461181257ec04e8399213a305c43c95e508fe30a46868a169813301c0a08c089a1b58dc0be4a7f980a29fa63cc5dd0cc529fe653819518f20e6412982bb05620f1c53f819518f20e64552825305760ac41e38633154133be1008aa49907161c0199677092e10a4a5f4c0584262a96148828f299107c66838aa503e2065412993611906343467f845b1a9a311454a8c05008e084404c8cef0fce45e40648291051e088411391d11a1d3536641803504a60aec158804f230e461404782111a994d860ca8253016230f40ca8cb3081a011c148828f292e0884911c22723a2333a90bc45b29d935361e38cef1a930e6448b4aa59a9208440ca8253154a2a526a4c19517ca094c15d82b1078e0af40f18ca703b60a3c1468a5914b60c6452e4aa59a0e065412981f1016232b20f8c1f1153f08448674a95857a0aec148828f03ee07f430a8250951300ac0ed95b294ff0a3c14685db95122a5418f8aa283e3341c0ca8c7904a60aec15883c71a92329c30a90cf03e2333c0ca839904a61a6415e828f051a176c53f8a89152a2a8454f831f0ce6191c551878715493526683819518f2329c148828f03fe08846a48cc917ca03248bc888100ee32ca6a4c2211802013c664823f1a47507c0644d0785220a3ca654cf3a13a319643c88d8911310c429241959942222463c8d49032930061eb8039230906560ca8c3c942b161cac142ab8052107c6374195996611840ca82ab02820aec15f80ff02fa011c9ba8c010006009c9c48a15195a482c6604a15857a0afc02c890b23090aae0ca8cb30556011c50a8c5c98031034b8d4a1588c202143e987d5213a21ec04c937b027e2854af28c00855706542308cc90412317465382ab025632746604a57844207da50ac28f0526488a0caca15181e065452b8c6518e3011c6594c6588c2427404c813f18ba0a3c149811f0872) (q (ReplayFast.packedGroup 6 0x16c07e48fb89be28dc7cb406985d201a407e467f81623fba310c7770eda2dd226ad7831c550eb653d8a6914f21a84b1941bf837e19fc174829e837f57741a181bf034a13541a3834515820cd4174859d075a18841e744c9806a101a1d6d5dd037e0d1c1a284d50992137c5608343066a0a341d690852f0e07f2310c37903f513260df81a5169506feaee8345068e558429d411babba0d0c1a283471a36046c67b845109aa14f208dc4c905d257741a38335068a0d0c0df8d1b02360dec96f44c989920a3417495dd068e0cd41a28343037e2c246ac8b071a36522c18b980d14562ae45218a31147628bc5228a390dda0db4353876d0c4223ec3a6580d86f65adc2b58180899357741a383430c721e8c1468345037e2c246ac8b071a36522c26481bf05d24b7e172867f053d462e0a98d629aa311ac96f4b07834a067c1d780f5077a2c1c6a84d59837e2c24aee834706860d145a581a5033e0ebc1de8b0705ca354636786d5149a35648c58a4089930dec26485a4979309b498b42c9859235420dfc1bf2bba0d1c1a18639068a2f24899d1331481462e51c87771485324e21b84450c7d31fe22683f8960f522c5278c930ae106feaee8343038206fc19a81f6960b106c63f4ae38dd215241ba918a95bf15241ba962e95bb2b745718b0695bb2c1456e85e315bd2c162f585f11609578e21e95e2aecb013c0505759a29a0dba890c57d0af23d325e5c50b0a6d2ae651c8a2b0a922912529d12106dd22ce4598bca949f10d421c8570949b293c55c8a530a8a293255cc5470a922ae2ae5c19f20870dec0c04bcf846206dcae581fe97931e844694ac188765d6255bc5511175293e5608ab70aa2293a5d8c6cf0da21e9257acbb115ea3eaa5d8c70f0e1a410a0bec17d176217a42fa8b48822f0dec08b4ba98c5e170a584c6d106fa0b920becbb1179e17b45a64117822e05f2459c8b316122ea25a5c2e901f92d1ec068a0296872d0c2f285f30bde2d2a5a1cb430bd217b45a34b43968617d45e44bcb97462f1c2f48bca961317bc5e74ae39612179c5714117aeca045ac07c02303fd60362f88978ad3b06dc02b969cae1f00a4b87580bb0162d242f28b3ab017179c2f98ba8a4d3082438992688473015c11c80a0b0131beca4f4a37948628e428e8a36b00f015c05058058bfe463257fc713092e2bfabf2c1c32fc94bde20592f6b00715e45105801aae61f1abffc41311b250d454157fd81ee108c03a57fba5e2436c43e82a6aff3353484d57f78c2a5d02b1cc0472c7148a63859228afeb1184abbc4972aed5fce282812f247d488601c845324415fc60949358afdf04fc8c354f780f6427440f809909e253daba9c14b2ea55f2602384132f9258e284fd09f26f55086020942129094cfe016933f237546d68da924eabe3114c10d95f12fdb00549504c3388c2050404c909d18655fae01a808eac03052c9fb455f88e6013c813806f00e2157c0689600afd3118442a90db213a218443e93fd1506151c23d54a7a212196a419d4a703fd0f864199441103e459442a86230a3a0f82bf3c23705a507ae03582f304d607aabf2c1bf00495f8e37e875e91e3550c24788f0afc3125ca7857df83820942859c47321655f76395853aaaef106ca9f957681bf03dc94381e103be037c0b781692d6e326484240dfa50e03dcb7c81af240a0ec403780df2109518621d9460afb7183c0fd50a38d02428a5e9cbd304fd5f667a185bb1e715f5e01f93d9805a4f629c7c3d728024e3aa34d40128d15f5623090932c7d4afe01492bf0a815f4e304846f2649479e2c391e6afa31854a0b57cf82c24782617d4ff185d5f360239646af970dec1e457c9a86a550284bd335212e292abe3c46119395f161088138af871cfc55f45398a72560abe0d1a5282d5efeab98447265d50e620b9438a68b03dc9a257bd883a4b3abddc4a72ce55dee00f811ea1ef01d40388053275d2bbe127908c84c7098cb3642e785ce1a92576c1c12ef52bae1b690f686430c8418e832915dd0c86575832115d95dfe07380c0aefb0c4c05c4b95aefe2e54bbe8b98ac8f591ca21937aaf73085486757b7a6f6510c5fd57b5889e465abd9c48f0a3d4e2e0a1938aaeff1d14bbf534388a24d0aaf6c31f2bd92abe2078aaeaf6306242464e0987ae3822b3cc2132cf1316e2c38c5a87530d8c1d440af89e602ba844c46d2111528e2ca94a298af04b462b54cb88aa532a05ac50701691c560b78714ad0f1854b434c8d832a323269bc23f1a6d4a3e03e928ea4ef11bc93b5421883a508241bc465106d5ebe37e8448af5b039c9c152db807e4b6a88ad115278543f622d90fd22615eae25c95e8899313242ba57a98a2205d48fb54a38a0a528a889c13f22255116230803f288a438abd3c5471f5144de023875508de197c32c82210b9e44daa2ec04128b95e96235807b213a207c005937aa123409c0a39090a7174f8c2c080e727155a461ea9690af4711b40a0800d0fa60204000800327112036237880ca9fb55143ed87d5091e459443d94fcaf43092c0ba941eab770f14add579f88323e92b3bc461083259da849c87b212621e20acc2150c7d03961b882df037603940ac545d8056039ca2e55eb8faa21ecaf556dd88c25b72bcec41b26115e562399794af37480c31f545d88b61054a2e53ff8bfe4ffc9d95155a2aa) (ReplayFast.packedGroup 6 0x2b0a50dcca11856333a0f4cca104ce07a250cca231a6d0a4e247916284cf286413380b70526482c50d8c4f1a5a3454698916d2eea1f4c3ec8c6b213a42dc9fe813f233e29fc6a1975d1f49286e05b8a1b04cd286613380b70526482c61c8b07197243c45488a190fa645b250cca19143745a48784a19a13a01e46968d1509f20f5423390a114da207a149c28f052606546468c4f005e02043e9909d143234c468a937527fa59346354a19a13a2b049bd48fd82c2468241bc28f05261444a8847eb8eaa3bba0f4cca103d2099c47e8cb883d3328402c86990d2a0af415d82b10fd6090450c94250bba196c3b181e924d91fae65087eb032a34f42468d148fd732845118ca114361fac133840b00f234dc5388a8b14f629f4546883717de4e64af348378bfe01e41ea88db106e510401e8579289a2ffa546cd2711b6300a53ec45b202d29ee27884f914f629f2545cd1d17fa520c6a94a7d97c2319ca418c7494f70a3c149973894e334b453d8a7109e634c250dc68f00b2286c5fa8d151a7a105cb504a1b80b2286c5564a7b97ea34546188d3c8fd7328402c86990d2a1a1c15e82bb0562112c2528c710bba1fac1f983f1002207a42e291a7289a05f43b3912f078a40723f5cca108162f9463884a504ce0a4414787eb046a07dcb618201154d1fae0148699057a17741468d150fd6010473685d510d22a3455987d1183128660ca8d15091a1fae6158d3c8d371d1c45443aba7824bdc3f54267a502303a02cc05904022a94133805904022a543384267944601641338cb90d0e1a642e28d3704021a5434d819518ae433c362951f195a12b43a08ca719821c4c24b8bb884cf1a1c34c85c51a6e01641008291051e0a341d58cb9032a099c1dc866906ae1a3c3cb8c0f03ee09ac11a8b4321e10fe6ae693f48757303c1048ca684cf0ee41d5405994f6099c02c82911d8e34da1d5c6950d0e0a3c146835706aa04c439c42bf88e216540b691f284cf32e415f861b143219b402c8a7b0756099c13980b7188a1a5415d81952d861d9c1fc8a1b17ca2b9460743f98d321a543438217089e00e487385c507ea0fe43a084d70b461e9a15fc61b143219b402c8a7b0756099c34780b7188a1a6434a86870576170c15f8a8b084a0654b6187672a3e2e9c5d0864716f50eae30d8a7b00b202dc6228a190cda0eac15f9267151617fc53e936921ba2f7253ecc1b15ca2fb215fca7b00b202dc15f8d02875732e48678c0f14321a3c53d8059016e31141d58a7d17de107c5724a7d88262d8a1d5c61b143219b453d8195078a06243b4868f00b202dc6228253051e0a342058ae517de17545ab8b5316b20d8c18c82d107562fac427835722361e5c16b8b6c8a37404c8dd405980b232e215fcc4514f619ac5fa97071a6d0166622823f0a3601645458cad006644fa02cc51b11fa303c15e82bf00b2300247eca1b21e1146e62288fd0a3629f2548c4131891146e11f8c0f00f243c420580850fb61f4c3ea916510f64eccb7295830b6a2a74660851b2d2232ca53ec8fd188a08fc2ff8cad2e522a4247ecc45047e186c34c86870b8a29f411f951f276622f443088fd2c7232ca622ca19199d310601493ea961315f4b4448fd988a2abc62446ef844e11b494e42d988be17fc45e88710d92231c0ea909d044e4224856809d04ba0b641b4956d0a9e587437788fc958300f46614ab988be17fc364909d044e4224856809d04ba0b6437483692ada153cb0e88fc94f7286465c823f0c3619c250cca7b17ca32e45848291051e286253dcc41157229ec5604c4198822c22638c19519713106620840b181631c4a4b8cb89883094c15e82b103ca01d465c80f7032930f64988b4b8ee624b2584cc071879286650c9528958330ac5604b0798d6319c20990f095830a441478cdf1882336c50c9486954f00a4a15841f154e348255cc61b0cce08fc66f4a99847e32e254acc0715292a4660d84192dd129ee05b8a7a950335dcb3d8d0294fb108c8454a7b9aee59ec66a4a79825a4392539ca812a4529c6147829309e213e4a888c6a94df00a46374a6d8bfa0884b9b4a6995220c6454c4a4da4a211fa522c7db1996459424792a70c5529062b3838901b61d8c34984bc946f0dc4062883091f717049c748f388365262476c5850b123d7a424c65d0ec11c6602980708c433d448908f4e875b0f5c1ed85c8868f58f40fd43458e0a48b21a1cac12c210ba61bc826d079d01a603482e921fd0b961be878f079d06fe02396a480d35584034411b88c2106ca2a408b806a022a034d5dd068a046c0348a35147617bc520419f86f60de4bb2411b85d21adc14f406989c657741a2834709be28dcaee819f077201a41a183450116102c0df811b05ca458c05b83ad1cce37e47238e5b09ab1184b3143adae3640dc2fb902c85cb57741dc8b4a833f133426f81bf2bba0d141a38a370e322c241d6819f075e15bc5268d4b05c90eb6aee8317068e0cd41a184df099a0d1451b871916120eb447d81bf023601a404584d4875b29bc53d8a6914e218841d68a7d11da1514bac4719abba0d1c1a284df146e23ec26681bf02360d0c19a831705d20b045228069079e022c3b484d514e629bc53d8a6914da0eb436684830d4e0a1c37688f30e3221242db849c948b57741a280f703ce44ca47dd5dd068e06fc1a288fa9463)))) (q (q (ReplayFast.packedGroup 6 0x10dc10c8cc0a6bf103c62b53539f3e10dc00b93baa5bf0f5c7c54f0387ae4d4c7818f8baa8e3e2a781d35f086e3c0c7319053237a34348cb840f20de3cac09692de9e074d7c1298419125619dc21b80171c6646f4686808f043a3f6c96f8f02a6bf0f5c7de535387ae3ef4213cfd3084e3f2297bc1db0fbd4bd62dd8cb2a17342e429252c7aae64b1a96fcfaf18af00cc62b48fb889a23ea8a4c2b72291185e21d86168e9708dc3a552dd8c1e0c24109977b03f94b6e09181612cf14b3e184821329694aae0b29238a1874e0486152a7a262510ca444c03980621ea950c49725b54a762799230a53713cc2bd9562a5231174b99528d839a448c32c5261a98e1212918c57b2ab148be9d6886289cb1b3c27250c99b86236c8174bc79f5e080c7cf4ba3998611341fa4b45b0162e8c5a285ed178d32a60e785dc983708d460d46efaa4e422c24785b51952149213dc2070dde089c00090c883c3092430a81ff03f20c0c10f41dfa1ee07840ef91e504f547ce21180371c2a11349ce84a9094246ac21f93d306265decbbe509fa13e45b287bc037084643da8f6d153238216143859717252146de31987970e7d0e1617983848f0b1bd435887850e750ab62a2914d21ea58bc1569550a2d30bb413a914e85b30b64b7245c38d66170a059c0510165459e28884712c2d20c61bd8379014d0d9e0628367106144fe35087770db544ee1bc8269079d44ce3cc8a9c852f0b4414b50258c6a409288ec533109544460878381151943c6176826f079143760d0922aa10b0bb413783c6a03f581c31c50178a0a14f2809c4a50a753bbe211919a97671ad454e49538af615e4795494da72202a2499c933129a02f44a94b91803e474251bc6cb037a28da0e6c659039a197a5c5cb9117660c6c5c54e678846390a723d3c7203d385622683f29c1b16c42ee83db004937e6230909308fd033e06795ca9acf49f4113846d278935661cc916696c35d644574b5d96ba2d8264cc6d5193129362c28a4d25511d2e30a91d12ee21d2a6a9c7072d190e160e083849a971184bb74d4397822f0c3bc8b929a4f1294b8c4d218b4258a268ed4bb2ad528662478a189a3742742ff881f001642b2433c5d510ce39b267bd22f2556127c3914cf38c1e084cb084cdfa4c2346a66dc70729f1335601d853c96ef199ca4a4b75856e0acc0c24b738eee1474af64b5f85e60bd42764b5d96e62d7c3b58b5c96e71dcc3b78b7296c32ddc5b0877916e90d0e39b8342999f1cb4109913a99875004be94cc18c7a1cce3908733245932ce42d90b710ba45943898525194f10c43114c7589e61c2c9af4bdd836e090cb214115842a183c239824b2c8607ec00d8023015204545ee4c71826633da62bc0ad09f2125c978885510b6426487590b729a1313609382170ae5311637b91ec81a7034c25e4c1f86ca447260dcd6702c200640504c19824659e22d3c6a70dd6169c33e409988c20264a21963e913f125c1e985211136227c40f90db0bfa4b742424c03a38220d4a39852287c313cc552411b9f4a046c7d38c03089e3e8460c8d9b016e3a6c1f096771e6d0f867d28c191b3602dc74d846100f6300c2278fa108aa3eac21d843502363e9c07b93e50b760f842ff8fad2cae083495082372fce04842d88e0c87c30f4c60d8fa90b320f8427c94571de50f861e983e0983715e4279944098333e94601844f1f42106c08d8fa718324b3c79b4c199806113c7d08fa5083611547d5811b1f4e4bc4016841b194e436c43e94851f5251acb4a4c039f464fd46cd92811f423e9420a845b02365fec7d3411b9f4a499c74d91fd1e6e300c77995a102524fcc6cd90e50026009c073811b1f41300e8fe8f3708a6300c9fa8d9a9807499c74d83ab18063e8208dc743027e046a601d3c108363e92600c42301bf166406f4bff8af213cc9a94bfd840e4ecc45e88c7213a1d6c85680012ad52fd6279955897df104c62646f1841e1bc485a4beda87654ba5f5c461083654fa5f2d2030c792f8667993fc97bb183c22a84488f1f1e3c3b04bb9aa2e292a5d3c1db2b6d2e8627f928c96f7325c3f04b6d881a215486d957310fa15dc0e54b6383f207ec0dc830b25a12d6692f8e1509092d5e113948696872d0c79e4b538af256525a1c5f71e752c1e2bc8b4095cb076c94d4ae38566094223cd1b708f12b0e10a964288ef106423b4ac18b6a4bd23efc03f2a5e1f7c8564ab7844e22f4463916505b221c40ea8881211209743ba958295671c4caac4aa788de19949184aa580f65cc2417c76d15c51a8e3518ab7105e1b6a54ec2f1225d1c0e3818111293d0e161c296a8852f1aac1928296952300dcbf2919a91ff0d44888488d818e03b21bac55106ea2adcb17888d11fd0bae35b82eb053d037606e9504951b0d04a064a8bafc6449431e4a7f88be5a0a53ec48f2ed529ee10e81330e6e5da2539c46108be37f2538c3c524c529b60fb8a6c823b048c08e4a23869a1cf250dc5c90c6d28662da8cca83ef07dc50c8ca08d1f02b49c642918bfe11b443b41f7997232840fb92672e52303a0fbd729181e0fe46508291051e08340fb822117ca106c53943f999420a44147868f041a0fe2347ca1b1942288c69b8a6d0c8602dc0f480590d321a1c2dd85c90d1e2f1c2ea8c1f2ae25c6a536c1e90b97340c11f861b00b21a6434385cb2a3e) (q (ReplayFast.packedGroup 6 0x1c8c3c24379888a10f41bc9746939b008c863427384e60f324dfc92b137e09b61398445004609b40fc495987b625624dfc1170cee24aa4c3d3c5124925f64be89c70be627d24c2d2d91f15260e12881f893031aec2564951929628443ba89ea92971dec3b789ec846308c4506877d13d5212626889d08e67283c3b78a0c8dc30e2487946538792178619d834b03f909564bc82ed136508c63bc877b13d1045e08b82311256178437086330e660f6c1eb89fd1306176489a865312f6261412a8f908e6724ac370863300b208c408b83db109217c44a586d10e6625444acc6510bb1254621b83d7002e2d1c4c0494b80b2109c4a88773129625644bb89872bc619d24c3c2ed2ef125661ed86d30bba1ccc15a90d692a30f6c500913512fd252e1ed938d135d21263178059084e0f6c4f786d30bb217743288733056a0b044fb83c90ee626b2370c5e1125608c408b842707b60f5c37081d3109217642ee865112962544193842512b217c44fa876b13ed256616082b5084e005c00e8a0d141e1dbc4da92d9079d25462f985f513e5252e222802307b608c449585e10dc221242ec86530c6207e2424c1d3084e0f5c00b801d13fa27fc2fa8777138250344f0479580da1092370c5e1125608c4213892507b617641ed91350ca225ec4be876b12fd17864958117084e111421b83db11a61b842ec91350bba1784328910d056a0b04881912f0c7e1ad43ca884907920d244ac8951129525d605e894692a317cc4a884e3126521264db896b135a26e42f9876d134a13744d54795884e0f5c3ca8849130e09647c84849884e1dec3b789ed13ee13742f98ab08f2b25f43b7897e8dc32494118c2310dc21e545ae82310dc21e544df85cf022e27c450189b305da25d4213844507ae10f4504876b25c6079450582c1038221224dfca1b14051e564fd82f113651b861188427137e1b3c3ca89fb139a1b845888bc913e225e431a85ed1412270c3bd84dd13cd2f262f38978937f08c44df8b5d8bc6280a4dfc9bf1405273617a89fa937f0e3421386d7285627c44bac6351c11259e11f8d02927f1b4437a922c912326d42f189ac84e35bc444895e2846308c4138892311db178c4964271822e09c411882f503ca0b04bbc86e50d6a1a0492288d303ce173c21384370cea578c3b1967312ce25d44df893f07ae03dc27088ed13bd26fe1eb85e5131a02f449d80f709c223b44de4975937617944e649678dca1ad446981e700d6241c48980bd123524fe4c98935926a2732138c23104e2179c2f585ed13e626fc46984d7132627342718935817a24fa138c9750bca178c4b6897b09ae234c4b4896f09c609c2118c23117564f12138c0bd126908c611883d71f6108c608b82312c0e18bc31885cf084e111421b83d7002e10f413889670cc65bc45ae8b47811e4aec7124967888a008c32a81f884e308c43188445004607e4110824b07ae005cb138270864f27144e3876b139109c61388e45290e37ca138c5f71f6508c633a811780462d1c99c8c93168e09c4317863107b608c42ec8117084e2eac5e4944112ce40542f58326a88351cc4be4327941a0c9c4da53c5a78a24325e4c023179140561eb90110baa4052649cb4704e218bc1ed82310bb2008c6499316a81b109426f806c97570f6c1eb8baa9927109c1ed83d704da51ac5d5c6b30b9109c65a383db0462176408b8427088a008c5d589ef04e2324c90181f903fa5394135826d140225dc4d787750ee617cc4f089fd09ba2702138c27304e218cc4d7897728d627fc2f9877b138213744f0533984d64c5a5d5c445086e2eac107863e97572d1c2138445004618cc0fc826b04da2eac99c8975135a27dc2f585ed0eea27cc4df84dd13bd4ce61eb8017003a17942f185e712da25ec688c4251a17138c0364b47841e382250dc5eb12f108c6118843d088a199ca99843707b60f5c3ca89fb056a1b842ee922d0cb21bd450d4b11886e0f6c1eb83d90b924ce24fdc445086e440c89786b30c6d1e561588687225d08c621e86672ec6045c1298a6d087a11143339533084e0f6c1eb89fb226a17745a382b5058207344f88231281a50ac97187950b320f2a118c445086e0f6c21e8b110dea446208bc427088a0f5c21e8231022e34443339532822f0f5c68086d10d9e0b2c3698443087a00842ea89fd14021dac3b9874713fe26bc68583b906760d348d9848d022d08c62228023288208c41359770a8d751ac4ff423187ae005c00e8231081601c4aa342318432111421b944100b21ccc31f83d707b6172435986670bb25264118842492cf260c4c085eb12cd08c602c84450046005c00e81f92cde08c49d7806ca93325b4a4ac9c50bd62702a39c96b0ef225eaa35c9fd0ef226baa2ac9a5138a1de44e3544184a629b466048ed91da40dc2c58f60a877110c21b84db09c214daa15ca0914061de44d9540d93ce28243bb8a02a7f726443ba899a884f3f242138e331fa6104ca848fd2a78b17ac49653bb802e007421e93faa75b110c21e954aa72313e4b48538fa26a19729c6d13512d54d4e20c90349bdf10646f74f47868207f26a4c14117c1109e9a984271e8e24ac1298677084e094c9c683cd1a923eba9c6c0172c4d3ef62c38df89e0700b45f583e50bce4612213c3d71f7a3c0c7cf8437002e4eec2138e32a6d309c48634cc1888a) (ReplayFast.packedGroup 6 0x13f2136c4190c0909961ea93e884ab24bc0d2c42704da06940118017003a008449687772c19069612a84df066a24c40d2826505ca09548b483d7002e00743ca42e584ca0cd4505837d05ca2654a4e895a85cb095417284df12850b9612a80bd1091095613682e514060b944e182550bea25e212ac265034a0cd4505837d0a5e270c174825507961114011913b2ee10ba6132833514160df40d2852f079e09562fa825485cb09b413281a5066a109c1ed82e522d244d450783270bd22802172c26d05ca2564174897b12da17a44bb42e992b252544ac85f50bda27f2172c26d066a109c50783270bea25fa137c92312320f7c48d426d84ca2ecc136826f1386069413282f1066a282c17286cf06fa0f2c08b825303ee33042e186a7022d09be27184d704da1e14136893513a109b613281a5066a09b413782e91562138c26b8949017a2752174d16912320f5c00b801d1a2109be13282f104de0cd4469899a84df09940d282e9088a008c1be914f2ee20f2a136d3e5022d099619a852f137209944d98bab12b226b44d785e50a5e09941378939068a262c4d284d704d9099629789b5084e0cd44dc8345131650ac3bb89ab075e0994a2a45c782a63baa1d7c4df09a209b449c434591a614bc213942b066a26e41a286c112b22244a3543458da20a34916942b12b251ac44883d725c509964ac882c834b2214469852f110a0694132826f975626b408b84db134e0f7c27189a484cb262c49c826504db02f44d34265975626b435a84d70dca26942f9896a834b221413281a309a60694469893284cb221419a844307b210f413282c305760df41bd8377068a0ebc4f689a312ca15c435b84bd1336277418f97a684cb099444282f1079209b41378265042619da137c335088a008c0fe83390b8e257a136c265110a0bc41e48445004609b40fe833912b509b6132888505e20f241a4895a84cb09bc19a826d14160ec444282f1002e007401082650f1e1d944478bcf2201223e221843d02d258d2132c445139a0994c07826f884e0cd41368a0b0772045c22183d70046005c00e8021119644241c182372c4205948639317023209bc0d0806d2102223c387870d1bc2104482b488f9f563e94385840d0836372a442c52f122e109c4968777110a068c48448858046005c00e80212c191efe35f863e8b8f11140118701066e5e240fc4335866a24bc213876b12590d162228443058a0ddc1a243358e8a171c3df828d06691efe21387bf110a134c4e8888f132924d605e8942910b28243b689e68f7f22143df84e309ae251c46989d3017a26623dfcbab110a1efc4e34885975601642e38745084e1db444289df066a13845d5899309a624d2442c4270eda221427184dd09ae24f446989cb017a2642442c4270eda171c442893b12962ecc4e5494b89a60f6c2f9896f226a17944e7493b937a134c4dd4885884e1db408b83df110a26f219ac6cf088a110c35b922d0e0a0cd4b0c4885822e0f7c27088d3127602f44c645c78e8a14bc08b84270b8e134c4d38bab09ba26b41ef89a4905b17a4a35452f8a5e24ba3dfc9f5022e102c1ef89d30d6a1b944be478591a62652399c9c913ee0f7c4ea452f8e66109c3bd878512a214bc3df882d1756277a416c97312b2179c4f047bf884e1dec08b960711a61b944ef89910d6a272c1ef89bd09c602f449e47858e661c8e26e811709a62464391960712360f7c491472389ba005c00e872307ae551a1b3c2db07b60d9c51b81bb124a44d44864733884e1de4496472389c201ca353c9f107be27422e3c951137226dc3b689aa8a5f28243bd89e6852f084446542318da21bd402c922c822f08c41758231143627fc4848117084e24b43bc892f084e14c41a886bd222e14ba118ca1b13fe24244df8117084e0f5c14b86a7285608c47dc8723141a1ccc38689ef1f420f5c098812b0266171c7d88f391dea38949ba8e9c8e471a9c2138a1b0ef224ba353c297143627fc48484270a621a9c4f3877d14051a9e2138a1b052e24244ff85310a5e1b4429989eb07b60f6402c87230d4e1df44cb852f086e0f5c7d0839d06323ce44d0946711951a9e4f486a70be225ca353c3db226a178c4f0452f8a5e27b43b989e88a5f1df43ba8a0e852f0a5c48489ff0a62286c08b842707ae32b435886cf07b60f5c1ec8723245a1e1437d93fb1f420c644cf877513450a5e4f585b5052e2664353897d13fe24243df852f13a650ec4ba47bf888610dc8a885368d4f27fc221843709ae137429b429793d6286c4ff8909084e110c21b87bf052e1a9c4a585370bce17cc4ac84d713811a9e26e89190be627aa14bc6a70ef614644ca89e7098e14bc4ec829713a2120c442882c8f7f286c213877b13fe24243df899513ce14bc4e8888f817a13844a147bf93d61a9c50d84270ef627fc28c8909162225a44b9852f098e25bc4b88483093a223c3df82969623045c011867726d219b24f5ca1b13fe242408b842713d62c442e189f513261dec4ef852f09c224d2588c3d707a227d43bc89f293d70f6c1eb853113d647244ef877d13e527ae1ed83d90d9e170c4ef877513e227ac4fb4a1b937e245a508c3870caa5f7a4ffc9ff022e109c1eb8fb90e163ed24ffc445125e242408b873f13f70d4c0118f4693df007421e80a3014a19542b045c387b60f5c2e149eb80b2))) (q (ReplayFast.packedGroup 6 0x8403483d90dea1572035c2b70046109c5a5892b00d21ae4118401d802e123c011802101e613aa00bc02109ba137c0348017003a1ae4491401d856e24ac011842700d20f6c1eb801d0ee62ea44f9401d92560164034893f075a27da00bc3db07ae005c00e842500da44d4476892480470084034879b1255008603589170046005c00e80212c1a01c403482750efa03ea038c07100d22424299891b07b60f6421387270e3a034c48982d101b60c6448a828f222243ec34e890b12621b54367891d0d4624b206dc06900e21c74393872f055a09c2069c06900e21c74393872f07b60f64146869d05721a92067d2f1092e4bd2038c069002e10dc069808f011a0d4c035844300460f6400e843d0042245cb06892b0c6646dc19c892d0ed21e1c36380cf122601c414282d70df644440f788dd223a242c2b8891121ea246c38b8367123a241c26688e8819f034c4958069086e005c046808f06721e1c498806b122e0d4c8db892d0ed218cc0118021003a583435e829d019e1d04483891b0dce0bfc88240d3925609cc21382e3121201a43cb8787056e0d8c173806b00d2110c1ec843d00e244440d7857101b6034c49689311216246c16e891c80e3008c00b801d004258344968931122a01c44898a5305ad0b9e034835105cd0b7616e86a286c70b8c00b83d7003a261217fc36911ba4534038874c84e701ac17f891704e6248217fc0690d620bfa19cc353223d0bfe13a892085c72424034813d088a27ea170c3531e8d0b3e1028f42856f01ac48b42ad80b224aa13ac06b122e01a43ba892b046308c449842738efa24b2138c0230042005c00e960d00d2110c1ed83d9087a24fc34e8931235e01c47d4426981623912035c06b1211095615c82c5078d06963ce827280d701a4035891b01b71aec067c3d707b214cc256406b80d601a4067837d01b624aa07dc6b11259036e03486f50da2074c1ed83d900b2194434e89250d624f12067c931125601a41ed83d7019e1ae45d440cf891e033c06d8921022e01ac0e983d7002e0074a06826e81e7045c5d584dd04dd036e21380690ee21a9c49640cf80d21e74495407181b60b8a035c90d00d624ac03482750f3a19d2035c90d00d211141ed802300d644d43ce85e104e101ae48682cf06f201ac1768069088a008c3c4865280d711141ed843d04ea09a49c7406980d62434495806b25be005c00e806d00e2137c271825500d21e9c4ac898680d301ac00b801d25be01b403884cd01e603ec07b84e309be24bc12a8769125617643c98069034a0bfc15b8443087a15ac17086db11ba237c41d8875019e0ce44c782ad1335033e221843d0ad6275c4f6837512c20dec06783c701fe0c5ca50899f021e255a19ccb7306c626744aa8377067243721b1d0f50e2e0ab44b289a312be043c06742ff80d6005c00e92df00da01c426c891a81b7150c2a280db12390ade15b892c85c7152448542cf888a005c00e843d004207347068658856f01ac442429986c620f417f426d816240ea035c92b00d624ba0f5c2b72a41036e1ec80db0979069635586a1132d01ae0d287690046005c00e802103d61d14171826d00d606242d187a709ae132cb06891b123a151428e82ad115e1632035c26d00d60b8c0f58745034a110c21b8023002e007421e802105321e9cb06852f09ae132c29b891b123a15ac28e85451efd0a660f582e3122e0da4136806b120e06943b485d9088a10dc3cf84d1125a246c88288dd121202f48a6891329360a64b1286430c7e19c2136c1eb07b644d402c8745088a0f5c00b801d087a249448c92df00de0b3c1b783850cc62444323826d2066104c81e436f924a1d141eb83d912164eb4069891d07fa1544817841920990b3e36782ce85c706941ed91350f420ea40d287a30f420bb40f586e90ed20f6c89a80590bb20f5c0118017003a0084212806b00b62494496960d120e0b8c89f88dd11ca45343de86b50bda242c488837b15da24742a2888d06de062448a83c7067224222f6c647295107ae0d286ed034a0f6c89a81eb12621e2c3c8852f075201ae1eb806a8a5f008c00b801d00421ff2035c06b084907ae0f58931034a1e2c2f6892d122e244460f8317064a567448943a9924a2464167c5e9125907ae0f58931087a007405280590da24eec96f41eb8bb2223c21e801d014a070405181a507ae008c00b802103d6109402d89310f161e4432a852f09d219c430d87bf03ca0b3c3fa83a90ffb245cb068191120d0ea63fe89a913b60ea44ce47fd911a24e449b83a912891fd60d287690fea1ff441d88e7174a26d417f89a08f7f111421b83db07b243ec0f787be911f0694376c79312610bfe376836306360bfa297c52f07b2036c25e85972b2114be29781a5136d17662ec892b088a008cbab45d98bb224b4442d2df002e007444245d9925e069449586d707b619a42ec8986910b342c038484980565dfa416c60f259d1e560169480855b1db4156478f826234823c2c21d18e11c0e3348a708d830864b0a46b784865a72174c02f05d11ad63b68ade83d707040f546a78d6244ca302c3390e0517d66158a9486fb0df48ba41a58e0e06922f6c26b1421170e00a930289fb119c89b43cb8a0e5afa1d7c43928050d16017946e866b108c9ce40bf805602fa193c45f1c050bc60c48d4e85d30824b8842e588d2) (q (ReplayFast.packedGroup 6 0x3d04bf485bb2c1d16a68988533a886310a153c533054d164e28285912406455a299c533081a3ce2153c4b508b60a9c74a8e890b260b3c5578e928b27116c744840d042a183c01996a70b6a4c8a21bc40d2ca90fbe0498f3f0b2608443778eea84df0fbc79d85a9086e12d47458e951d2609bc1ea814d18c916a625a85d887df0c5c01a84b5032a08748b781271dd60fbc3748609299617ec2d48c891d163dcc230858508fe21ec43c91c11d56191c1c045a989f2190c30d86ed0826116c46c836d87aa13e403e887b10f2200441a886124be53342a0836d0de616a492986068ddb116c74b84130b0a353423c45fb8c12115401a84b5032a3dac64a8e8f0bf63e1420986ed090215fc7bf842317451bb643d88791002427492e90a105f6088416946e99e7612d47418437808e10da2ecc5d91ed50fbe01a916f024e3bac03e821d08aa12d41f7860929961ba427c86ed1eba3a2c7b984610daa1614ad846ed8dda1bbe209845b08fa21ec43c8801213a4284110925f05f60b4a376ce891d2e1034b9046e99ed63d84747845b081a00cc23e96a710f216d484e863f21420d0411097da8db7125c0198419295d1b5624b83d32382215c41a8525090a17f4a0746c79e9612d42f646ab97de3d5228fc0171e7e147c230844f032a3d0c3528c891eb20b3c38986ab0816422ca9385b50d7e29343158f7322ca2204ac9847f1eda15dc2888be7270d1aae00b871308c2113c23e887b2382454c9b2862b11c23db42da84310af25ecca8146a588261184227847d10f6454c79b82cf0e2618ac2da8eec8a3f12d47458e8f1d0e3a4c1679549002e1c4c22791c122a6238431584310b6a4d94a818e91091e15e428f46a39e6e3d0c2098713059e118423e887b22a65f643154593896a3a2c744845b0b2517863518653190a3dc47ac85e11ed5194e32986a3896a3a2c7478e871d2a3a4ca1796e68bc317847b7465588263cfc46c887b10ae4bc479c465391b221e484e91311e89138e25a8e8287df12d432984e307de3dc47ae8419291221ec42b8c6287df104c46c887b10f2215c84e913107dd138e63084e31ed5194e63084b51d163a3c7448593881a5fea2b8c5931dd612d432984f90ca23d642b88f6e8ca33bac32a841308b611f4328861508b611f443c909d10c242842a082210b9e5d047a046a1840a1c4c3774633844218ca32ac4f91d0e15c474946538b263bac25a8f6b1d1e011c5f08413290e03ec0a982210b9e5fdc7bf46519d5621e2323ccc31ed918ce2e7974089fb182427e46218e2616ecb798a6689fb199427e45fb802e13c427f844908de3dfa2f6cf552f923a122f0d6e7040a2ada2b8c2050ae117667478b571f05164e01a813926b1163653f870f0b0a33d2299d2a71e8914be971948a854f3a1c7ad82a71ead1396957926e89c73d847478f83054f44c4a2182a6896b499c27184b5089e131c86744b589c64d1c27181bd1b1e12d405844e389ca14bc867821109b214cc7ac84e324163daa271d0cf0402138c2b8c7130a93108c377453389b214bc90583d509b214bc8678211040213942a485331e9e3e3c38996e5117a230c0a690b71dd64f7431093e71ea114ce272852f219e084426c85490a664f7479f8f372dce1c4c46190b71e82157627985790a45152686782011f063d6c389853327ba3e2427985790dde148c2058ce88a6704e4872452f89ca186c0588f388a27005c22997eb08e2141446291b889cb139401c93030d6e3dbc7c686710bbe596a272c4d9260a35dc7b244e389f213cc77593dd1ed913660de8d888997173c90644c784225e5225ac24b0b862b0a222c60f17c9110e369971c880f085c203443d88de14142c89572882b151ca5843efa5e23d9a03bd52917c20dc48c285d700822fbc03b887d22b222043db86cb082a09cc11681dd1042019c1f785fa8753077413941bd9e7606f446d8e10837b31ec63b83a904a63cec21e864308863a0ca949185037a09cc0ee802b2b65110e93383a8887b010421bcbef1e89109e2bc88aa87ff1d5494643db888e47da1ecc89509690f5e28384a32aa90f1e2828592875b1994bb343a99e762a2479a4381aa06123c22a93a70c7d0df666c8eea86f7005c22692e116ee09042398a252166330c37b912327a60b1c15a82c10a260ab21bcc24b108a185447c801b276d0a2e30781fe85130a2414587ae838b07148914375802e1bc21b7c72b08a20da6b0f820106cf450c9b3844715810d8e94c91aa867313e447742ff90f6479a173c48f2b190b8e20c96cc85bb17fc6b341cf808e119c9c4800326e90726a198326804b005c0e481cf0049071e00b8387038d0b4600b88f72f5e1d8a07dc45b01f6236215bc6b309525632158c6e323c90ab60c0894c853b54ec2dd8d9c850b4bbca0d427397c25ffca4380cb04e509d618481232d2e07fa139c371239d09c62ff8ab70c4909be0498eea84631b5427241cb87fa0ffcae0411788b6072c07dd435080903ce01688f281b70ac40fb8253078d034e78195b280e35d14714406b824e45ba034c38103fd008e113802180624cf200ec61b07a1005e01180210e46005c48d892b00b201a435d893f056e008c61e8426802f123c0118117002e008400e84e100d609ba00ec01700420074263807100d6123c15b8023022e109c491873307be1dcc4e240718046) (ReplayFast.packedGroup 6 0x259477982112fd5152653c90cf1de6080447087130862152223cc03508b613e44c3844f13164a5424786a108f226362c381bc8d43108c53c82f91d4e1a8474d498b91b221ec400925f05f6521c1108ebd08460d8a4c3c3d508b6236443d877d0bfa21e44308fb9059e3eec9a38e9d2eea521c2a086331f6d26165448d7f1512236443c886110f6200422d83d50efa533492f85fd027e0bec6d382cf1b5223e46b79775290e15043198da492ff10dc98297b9151236724bec12d22dd25ee3078215247525e6bda97c52fd525de2278a792f2910de22d8033280e25dc21b8c5f1b463f5c4b7c03512dd25de21b9217037925be22a962724b110deb3f843692db592c978443798be10da323c42514bd10de21b86471b4653747eb4571808e15c22d4cc572b720f141dc8fae886f116c21b96531f2d10de21b80b1260a368c4b780b0886f10dc2d486471df516a62d4896d260a3f5a4b6c0f7006a166466c8c57027e06a409693031f5516a63238da2886f10dc2d48ee11dc639fc62b8f0f1f5116a62d483911cf916a6b7b8ea2886f25dc21b8d87260a3cc221bc9770b5225b407b897908aa41f421b8cd918ae15dc09f8fab025a06a24bcc035232e023c0968fa9042a315c83e496d9bc637946ef896d086e532c652497792ea5fa44bb803526064bc47964977a5e236124bac04702a62e849834973a37e371a4b7cf0f1fce25ba4b8c2150c1e170cbcd496f9afe315c6cd496d9f52315c6c3496b842a183c2e18be492d3048492049658b0e251a14ecaa914be076c14e496189e211221ffc46f07fd1cf627e874d0e79257e6b880b11b59034e30d80d31f69256e389971711c12566287844892af11c4a18494d808200ac073894d2bc12556227865292a31444b9f494da4364df24a3c94714fa05c24a5c02d10152526184894e928f1c4c6539094928b11cc32a494388e624c62258930927f0fbc6bb482d8a1620b249ec5b51277183c109974c905b04ac416493988a6131cbf5493791ce367249ac60925e524ce782938b1fd924c62828654925f3b149c58e76925b114c282859129be59cc95b90d292571854303492584221322491c72b17624e8a3a8c7511f3e0e747c7492188a6247628284710891246e3b78aca9233114cbf54917833e421248ad24d2fd6074c10082608e631cc4bdd491388a61cdc0999016852716d4149491184160c24ad5490d9722047a474c2d303fa092412288e887f737fc1fd8e2c9217116c1ea8e312a0e37fa484c11b1f1d241e3298fa891e73534a2948ed8e26161caf2887b2382454c93548e9a75e5c9a330c45b29da011c61992170cc23bd2473ce9d016e3e42472c45b29da0fec46588db1aee19860498fa087f70f5422d858708fe21ec2798883103a21e4437880129da05340a183fb2a32198246fcfb711bb35dc75248db81263a6a465ce731aee3bd2462d0fd1fc6011c2c38df92f6e3bfc3298fdc8117085c093808a9187485c7dc48119d4e35dc7dc4271844e09c4408949691234a047cb488f87ba16ec446c3d1084a2aa2442c12721c921d6ba593c92af120f60498d9a8d971b2c3668400907756a40fd483588de54d48d747fd81ce5d4a3fad131044e348a3dfd2671af5034e058840d1b463a8c01680d28f7b004ca0c479b88de19443cd47a388aa086c98f47a18b6a115430790b08ea30e64bcb45cd8ea21c6c2e6479d849607e23cdc46f2a6642bc22447899bda011cb23932f08de38b22afc0350abd1df603e94268e9b11bc2f6473388324c221edc3db10191c8e056813f2c591c5e18581fc8df71614b6246f78442173cbfb46f5827e088493b40b3a582147a00bc01701651bce00b8e468de3005c62246ef802e2a4206ec01701b91bb600b97e48dd3005c85946ab802e4dba352c0171c31156600b85588cab005c8fc4653802e4d92328c0170ded181e00b94908bdb005c9e345e1802e42aa2ecc0172169112600b844886070c0c12381fa8a3f005c1098ccf0c1211cc859824b2cd60b4cb21830b037216c434e86630a1a0b42271c423089a0fd453586311559136662d8f84896b125ca5742efab3a0bba1f7c01718b906f60de82a796863842137d2030d021a4496641bd84de0a9c0de845327ea3622153c26f054e482c13782a700724fcc77584b5037a35b4b1b846107de11f443c86151d56505c6ca43ef837a364425a8d6d008e0a9c13796371b1617ec6cb42a79e76005c137845307de0a9c27186152922186c2ec8f38854f09bc22984d9232e04cc25a82a70bd90fbe00b826f08a61364ad08eeb006a12d41f7851f008e4c0c056861529223e1c2b8d517260d147e01a93031d250fbe137845309b2465c0998035011e0a9c10a8f5284df09bc940826f219e08441f78f4b04de136437485710c0e147a1f7c26f219e084413784e309b2181c1f78f3f0d4a3cd21f7c60707de09bc26c84b51f023d4c28f865087df138c02386ab07de186c32943ef89b200d498185e11ea509be271846109b200d413786410caa0fba363c5b10cc51a8e33495d287df3d74b318f6e859f51dca44426f8c0e09bc7ae8f6f09aa138a137c2cf07de09ba167c60709c611843518f4b1eba3d647b58f6f059e1882351cf350c0e138c3518f3e84df1364374826f0d8d1ba630385e10d8d191ea758c428c0f4c1426c45fb844e525a2ecc40d1e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ec421804717de116c1d496631b3a32ac045820d2fce3e8413982fb0e260a541cb832c88f3116cb3186611f210dce22780d3008e2fbc1b98fd901a6011c0de96470456194c7ea4373837a236443d9153238225940238bef04560dcc46c887b22a647044b2844f008e591c1158093120d09c606988d910fa4564ae381bc81a7011c115812101a64d5c8728bef07a2120c24e847904e246b451d4479824243949ab8478893b3f5c4b68fb8890708ac09090e526ae0f445f780fb0906187cb2b888f1b8d120e46c887d22b2016c2129423155111e6b2b8dc484e308ac090861f01a709c40238bef08b611e406983a9acc63eea069c479008e09c407d85cf292e08845f0813f11b221e430d822b02420ea40698d0d086a10ec99786630cee1e4c3c881ac87530ea402380fb0b9e525c11088d910f2186c115812108b6598c6ce8d0d0126185421a8fa1265e198c38986770f0e290a23cc2710752011c5f7822b1a1e120c23c8da8890708ac6878da288f3113c46c887b238208ac1ecc0930ca6366c6d287130ab90ea602380fb0bae5ffc36688d910fa45645f78a89193e00ac1d490a886e7024c7d64271845604841b982711512520c806935d045604841388a8907b20594b6091ca84e30dcc023822b08f2120c6868d0f04e1120e5f78db488f308ac9f78fe32eee36a2138d777086a10e4138437386e611e401c8a891f3608ac090935888f3016c41d822b08aa1aac54483d988b63e5c7c894211f310dce11583731a1e369c115812126b90dce30a837304560484023883b11b23434a4380fb10f210d411085cf213a4cbc33193fd0cee1e4c3c8970086e708ac0909359002a59745614271a00e3fbc97897e916da4022132d213037908ae115827108b6099446c8c3b1dea484c299426584ca0dcc887827086e708ac6bf426588f23bc4115c22b24261272115c22b0d5e09c422993f524ce35ba115c479093a120c73a86af00fa09c422d88d910f6220443c88cd10c21bdc6cc87bf0bfe2fbc132978b0baa4d0402580490a0219241b9822b07b220823dfceb70a26402a37bc4530c2a181c6d893471d651abe6a4849d84e2114c0de812f23f609c424e8533a1ce06f224ec49d08f2120cb708f908a07184467b449d84e206f48de84791b31120e138845311224fd413886f70a6622d4056889100fa146422d83d50f7e0104af0894d271600ac62f87c90f8e1fb44008861051202fca5896750d5e1b3424185d3093a221c87a87c11176140a45ac0ad28364f042b887e3213a378c43288792c722a0c8078de9095e0f1c6f5453391224bb4448821b29ba1bdc1388533116a499ca6e821b0a6623cc62f93d11d9123cea6e821b0a6635ba45ac21b29ba09c422987a307de4b842da88b518be24ba45acd7525fa35e2299c0ad28364f042b887e3213a219443c9639201e22d42998dc6916b0fbc9b08de6912309c4448920b08f222d444886f704e2114c22d92211b660104af0894d27164f443e3848f20124034430874d296212bc49648b5af72224637b847911223fbc33f85338a66506a448d3050dee11e44488fef18be36ca448c47904e2366462f93d112660fbc7f846f784e206f487382710dee06f233fc67f1d691fae10a86c488f309c423c88b5037a484c44887eb08f222d4138845b08fa21ec8a98801037a4f8c43c909d2836482c0de9213007248842da88f32be6366a479c2050c4a36946b785fd1241239e099919691bf076c81148b588f2116c3f5861b037a09c414e96631dea116cb31861b1cea352446f85131d390a761e88253084a079c14e47eb95121faa448d20b1afd1fae3f58d7f260a3bfa3f5c7eb007211e40de825304e23524bdc8e75112222d449c86b70ce2144c2ef965b210522d62298de3244224842d693a9252e59ca448d20b1af51fae23c82710fd606f4129845b112239d445a883b0162144c82348b5a60a1a946e18a6710f622d46d248919ade3a9c10a89188fd711e46a481bc88f309c487384790fd62244020845b08fa21f48ac861b04a63bd4058802d1ce63c0c03148918fd609c48de8d7e8fd72a2403e845b08f211f443c861b04e246f412983d50fd635bc8e195df016200446e1917b09fe53fc6e347eb88b611f443c8861213a011c2fd93fd15064c1c09f84af2cfe25cc6e1447984e21facbdc847903b646f4129812f03ce00ac9e78ae10cee3f8c01d923e90773ee462f8da68fd709c437bc12f237a109451a4479a37a369a21bc60f2c221112138c47904e210dc22789788c6718fc3968674859f484c6d14271859e10dc44882cf1df60b3c21b84790c6602b48678201089e09c417c8ea284e332fc22d847d10f2218484e82530c36011c1388571214215047ec86f71fa918ce21b82cf219e08547eb4479886e4a0423c45498e9a1faa23cc2cf1b462a247cb4437859e10dc7da426f8c82005410d860f04de54da167c47925020b3a23cc4371dea0b3c21b825308f208349fa843b11ce2364a43887b0442200441d4479815a13e41ea8d9d0082520c015820d1f7608dc30a928e859f11e4778847908b60f542a48f9b11b20b3c43d88791f3a20043be8861299a497c2fe813f05f623e474c80472eea525c2a086331f311526bdc85488d434704479454988f210dc7c84479886e236443d91c122a625fc4c284791dea113c77f8549037a) (q (ReplayFast.packedGroup 6 0x13c71083a304be0884846813f2a3100960128e0c8aeb17dc04c8413290a21ec42b8109268e37b42ba8e2111b6193a2bac0990bee011c209948510f242749838dff10c22a0c9fe8551027e1244719888110e615e4afb8c191c451246209948510f2218484e85790212182404c85f7181a304422d87690cca1244ab794b10b9e175c259857503ba076c7108a251bda1e2485081bd0d06168c1e28b928aeb104ca42849110fa4564293c02b215112462fb80991aba04243328413290a21e42bc86090bee02642488789037a168c55e449182121994209948510f221bc279857908b6149a084c5f70826026422d83d51c621754a418bef29123574000800900960124023887b110221e46f6887310c202dc9a08e21095e230c716934908e206f42c384911c66169c0ec81091bfe14440ba92dd0aea57e471145a7816e38841d18471291222043db917910f617e412f86d904420424639941e892302642fb8e3117de011c6f694831aba230c71684132912175443c88612682002447941098b0e20048e08c0d1822304c60788e528a613e43be957b1c4a042429184912d26561c2d348f3a69206f42c38e31291212bc43d88010b2e2aec9d892a51bfe576ca0f48c3813217dc71884132912520c6ae887b10ae230c327d2f11c49089611287490c9d239622691c10efa514c2fe848f264a500454948c58c1e231246dc4230cce104c55648c584265602461c0370826108c70a848f17fd22ee9e983f0916b141423785952bf902ce2268609042602ca448c44d1dd9223e2378575088e198a444d1630b664b42324cd69016e37f22a5c8d910f2218444088cd0826116c2ea85ff17de4d04324854b2ad91e6e22886090cce08dc1078c692c862ddc9b086b90b6206e43cd4887a8363bea41ec5a3289120ee2ce97dc8f3708dcbf3879b294d0ec63338237041e431cbf3827d0b620ec41e290c50cb611bc3808762906716c432e481181ee5e4a3fdcb7b27f91f068d091a7028e409c239816100361d2a3dfc46f2f7d105684e8861082a4ff21a3c20f068d03d607a87fa8f235c246bf46f7891e38520e8c25303d2074237ad2730cb90d1e1ae8ec7046a006c13e80a501420ee4629816126950c461078311068d03c607c80f11a710a6618d82988d5f161cb62467f8e2622248c64661848e19060b597648b9b454c8e08713111223822aed2bd188d14ce27f819b120a4922132c02f04c9149e0278c34866f185442288f90036015c3ce81e1043e0cdca2c833d035514563e9850188de011c84e886101364ff4110813f0cba49d48df44e38cf2047a24ec609154d120e27c819b015a0bec419447985f606cc14543d98a2a18242e643a9808e4274430809b0dea4ff21b9c58508fe21ec52691ed05cf16d417342cf8e1612bc63a8551091e1dfc36b84ea853b06dc9fc975484cb081c637409981320992139c013277908aebf693bc8133026409484130455099613292090131099620980990456568404c822b072e0dcc13982cf12be099416782730cfe08ac22d8fe72cc63ab2139c099045656841b98273013208ac094850b08a60a741d492330ce90ea62128099045604a457d429d86e60a72139c099045656841b980990456142c22982730dd20a72139c373059e09ca1cbc12908a608540484373813208ac09490e4859f026411581290a162f8409f811900264fca14acc8303790266209809884e313cc2bc8cf52b250266138809904563a8c7f381bd052a02dc1674295813209c47518f97052a3ed462f80b1260a368a14ac22b013209c47518fe7037a113c9098da327ba5ed47ea81270b023e9c2408399110245e4211891484e30dcc13880990456116c1d481bd287a21ec42b8397016e0a521d4cfe72ca63a721b9c27101320dcc1d4930510210ea61b9805b0456186c46c887b10ae0e5c7f393dd016206f47db88e5126d0e5e9788e9c86e708ac1398fe7037a0a56a4692171b3909ce74e8c5f1add09c61388039013208ac13981bd052a0dcca6e80b71d4d0dce320948d1b4d0a5622d822b013209c413981bd287a21ec8e08039089e0dcc1cb97eb052a080427142958ce20a52194c5270652030a1cbd347089e3a9c35597f91d490dce1158273037a00e4a4693031b4d0cb6a4681bc84e73f9c6878ea71ade4bb45448e9884e3236443d91530456026406981bd0b0e47044a3861b04e6484c1388671107a0a562118aac84e7313408d427184e24d1c46c887b22a608ac06981bd0b0e47044a388da84e308ac06981bd11b221ec8e09213089e0f62069c12121c9026611580d3037a09c404c82951fae11541394295808e2fbc14a92171f750a5622d943d10f6215c02396470456230c22a86ab25e23eda04cc099089e09c406981bd04563f5c14a8fd50d563f649f793d11f2e53746d1429581a65f340de4273808e591c5f78fd50d563f6204cc27101a606540de80470456116c04c943d2c8e04fc440887910fa21cc84e886122b2428454184af008e2fbc22795e104e6094c6268909052a3f8ca6e8da8852b161c14a94dd0d56369214acfdd0a2211bc2ba87450eaa4f347f24273808e2fbc11082731fc633448f98da884e7113c1398f9b0d563e62139c221089e23143558da5198e47ca138c0d3037a116c138837304e6598c7da4273808e03ec2eb822b08f2094cbff86cd11b2) (ReplayFast.packedGroup 6 0x28ba126c71d27250896228969883b31c442dc862282af11443328934822f55cc3e3869e8217054c01582f68213095c3c040fb85265bba04cc1c519523bba03bc4f92129012ea748862809318344ac4007813217dc0038d5d0082236443e91592bc20122003c049013217dc0038e2f11b221e4430909d110221cc43d91532382104c02580771c5a11bc07d8ded008e2f84a4b941b2ffe150409f82211bfe12bc2e7888f0a2215b43a287550aee38cc08485911c550426385877f0bc651f431140fb809602642fb80771c5a11bc0038d771c4a03ec4988e2a81f717dc04c80b700ee38b4025800711b221ec22d80fb1bfe05d41bc40fb9aee389401b804f016e20041ea84f90efa17f4980824b027e5d04085802480ef012404c85f7000e236443c909d2e9637b46bb8e25230617dc04c80071c5e236443c909d00925d2c6f680b71c42012c23985810a8621bc43d91c108b655e427983fb0c2a4c041258e23027e0c242aa8ebd2eaa1d1463c404b809202642fb80071c5e236443c886111022334209845b1c62152cbc58bef2b9e38b411080011bda507ca0381751c4a242c8c14049813217dc0038e2f11b221e4430888110e6104c22d81bd009235740209483230a52c471885cf095e012c716824f1bda2f84a4b813f044246fc4478e2b0e8a1d5471985850e161dfc2f5802b2b69012e04c85f7000e38bc0248d5d18be38948c285cf290638c446c887910c2104c22d94b107aa12c40258ded17c2055c2a68aa50c062a2404c85f7000e38bc0208413292e46142eb85d329063034608822d00ee21b4410404b8a8621bc6098c0f07aa11cc0258e2b2c92167c6ff87b10bfa52943e0824b066e142401d866302d61d8a025c4731826303c22d857909e618543e0824b0cc619743a286770aaa168c09f8336809302642fb80071c5e236443c8861110221cc43d9153181a304420980491c62012c71693491bda011c5f094972ffe150409f83710196088425785cf0bae223c8df87450eaa38ac71985850e161dfc3c085e30db218ac3e282572389012e04c85f7000e38bc22d804b2cc63892025c0990bee012471880071c5e2364440887310f6470420993471bda2f84bff85510a8e12bc07b920b084638ac1678e330b462e74276878b173d012604c85f7000e38bc46c887910c2104c2a595cf1c5a4d246f64007821206f404c85f7009238c40258e2d0b0251740034049800e04249e881bc800f17dc04c800700960124716404b8bee026407d83ef1c55012600385f7013204240de80fb1c5611442098581090221e484e974b1bda1ba42858e751bfd001e2fb80991aba03ec7158e31000e38b45f780470d4a37b2003c0990bee38c42ea8109037a03ec7158c0d1822104c22d83d50b025f342408ded241621ec4408879091a389442b9179119a21847108117044a4d04000800700960124258880b07c60b9430785b50d5a16dc043893b26461f0c711820103b255f2084c5f70132042471880fb1c5609341f78e2c849b02642fb832d1aba317c712824d1bda042471880fb1c56304c6078413075a59247198dff2522510c525432d813217dc1268ded021238c407d8e2b08260cb445a8e2c865b02642fb824d1bda011c07d8e2b08a2104c2cf920b1c4a310cbf48879213a4c1c6ff9467091e54f2126c5f7013209346ae81091c6203ec71583ef1c5a114437485070a12304c607841318be389425283ad27a638cc63f92910022009c43e91a722b21a7c710424d813217dc07d8e2b021238c422886e90a1637fc278847308b6478409f920b1c4a299c0568c9710f504262fb809902125f246f641098bee026407d8e2b0212520c6ae41098baa02642fb8c0d1822104c22d83d5269202dc7168e210b3e03dc9058e252d16543c019849517de220443c848f09365a9c003804b009223343db886105ca16dc1129341010e12bc3e184e903b21b5c2fc40fb813217dc084824d1c5a03ec1b6824f06590db607d805b021202642fb824d1c5a11bc30484131bda13f471996cd0b0a521c62f918510f2088471285cf265e198c22686671c42079c0ed855914c1093ea128a891c4103ee209845b0bee02646ae80fb037a50f443d858702120934716846f1826303c1ea92171c4a113447286ab1bfd03ee08480990bee0934716846f0c12190c30d841308b64d246f6804709fa38ccb668585290e03ec44088790442173c439932f0cc6199c3a28e212bee388cb84836d1bfd09360848609013217dc6068c110826116ca428579110221e4439909d10c212447198527049a3574ab794b103ae07740ed85cf0bd612cc7108a250cce37b43c493fd02ae15443e287830efe213c38783a4849b15d40de85f7013212447198413290a21e484e974b1bda02dc71083a3021211cc027852703a6220c40e8861110221cc43d88570af218246098c0f08b610042e785eb0bce1e0c3a28663049e09349d78eef1c4a0f94000864f080510062ba81bd0bee02642488e330826521443c909d2e9637b405b8e210746149c441881d10c22204439887b10ae20042bc810908b6101420080010012169c71283e50be21e0c327c5512a31169e2398c13181e0cd49cb8dfe8a4f17dc04c8413290a21f48ac85a70a4e35722d3c5f7013212447198413290a220c40e8879213a22048bc81090aea06f4ba58ded016e))) (q (ReplayFast.packedGroup 6 0x80c7d14099810e3efc24d8087076202647138fb10062167c7c98e9f27ca1184b8594af0406123c60b8fa28937021c04c8e271f623f049f293088133482c0438fbf010e3f0430d823f0a9a03dc21188910b3217042df80991932126a2a6c087006e15442118e15091e15322acc1f11fed15460438e268a9b07c47e1454b88ba11847674527806e108c2508e1489fb15ec2798cec89cb03dca6243af8c1211bc1d784488963474c72242a1889a0a8436185c1152511e61098716886f102c94343fb89f253ba0aac455042a0554090809082ab11544b5408782aa094c536879b010d0e3e2c191c682df119c023838e800715c4755800325d50556043815502de0fec0038ea103d71824125935b022905be0aa800703d610dc0f3840307f604a4872816e886f0fec01a97f083d711443048607000e10dc20181e7012a07ac0bf8a4703ae11e20f5c0071f9a10dc2cf80070806079c0aa81eb07f612c4aa384b3884a2b6a258c573202618d49104437800e05549828e28882b04bc1d243d9843a58421d2c451042a4d6400a843683d704bc6b090971c0d036e15d80da83af052c2e3415583ae0e940f5855102aa021c003920b1f660de4023800707b2080c7d2882d29ea1f841d643d9979a1f4c84e93fd027e0f64092934487b3011c3e9909d000e0eb677c93071f990e969a3815483d7055404381eb000e482c7d941eb82aa07ac043436d808e427a0f5c451000e182479e836d1d42011c30381ea86db001c22886e9127e13c42858fcd27563be20f5d09f1f9907762288737044a286431b41d787de021a0aac00702aa3e520b7d5470c8d05560038da102de05540438451000e18240eb8cb91e7a32f41d68ae701ce181c7e987cd1f9a0e8c40c85830331075e7af9547084a076c0738a5f143e07aca8a415582aa05be61293c282ab00a404380070b3e13f42528c171f4a2b9c6289222816705bc3ae40af84422b0c00a9358810f021c0038fca810f152c1b684b101660e941ec916d0fa602bc2378086815f427485082210cce1824272408788f245b43ad80af0fa601ecb27802f08ce011c9b8815509e6427485083710fae45641ea8289000e368465d841721524afc20a81dd03ae174caac94f10f861aa4375808688f3001c7e643d9896202cc1b6854b074a0ec41b6804708ce001c25984b101660db42a581e9008e119c003802f22da4dc43e9813f213a428411083d9213e32448f943d9a13a4284110844d0d56001c69991f2874b011c03d800707aa00bc8b687d30fae427485084791e120f646d78417074a4e6a23cc221213202b492f84790f650f6601b8ce303d211343558fff09e6149c2bd842311223e7c70a85bf07b24b422a5c4b1000e15649768e2889cb19742d89336896315342ac836d09ca551c00385a70aea12c4722826f88aa4d5c090826e8963199c3048007096201c410d935718a604842a545758cce011c30480070aea115410d92e116ee1ae439e85b91b823d7cbd690388b4f169c2eb85d9825a4d5a2ebc6670c12001c7d985b9800e12c42378f3d27c24fc46eb45a78432199c30480071c8a00cc24b84b1086a11bc62986c11cba1c1c94d8e628a971c1c2a545759c8a35849f08e1689cb199c304800729ba3914207803325e2125c258885508de42744308e5d27fa2a0c2798547297d0e3e0a084e486db0de41b68559016607a410780d8855b199c2398241282a1824a99844d0dd22894661838f0582071489188f7058e0ad493682ac8ab302cc2a8c0071f29149e01b94f1091e149a1b6c61b06da15360038fb3045f103c98440b3800e3f2c11797b901660fec1178609000e15347d28203261a368410180850fa642749fe813f000e42846058221008e01ec30483d5005e120c65e91f31df115368b68007197a084c60287d30fae42748ac90a115ce08846d08b63006e149e2118e14845f001c7e58007045e149c1fd800726123eca2a5c00709621004237867a8a4f094c0039305084a551c0f3840314bd08be2078fb2816702cc30d836d000e3a84117930d1b42001c9a38ea0845f11cc3048201049620ccb2140b3845e186c1b680071d42105c2058059000e149c0598da108e6182499284f10cca016401b82f91c2a123c2a58d2f1eea0cd45d18f2320d2050c471454b9fa6152c79e4527881e13f60038fb2845f186c1b6800709fa08bc750800700b202cc0038526816718241008203197a02ca2a5c58929e108be27e8007045e147e17c8ea0845f186c1b680071d4222442e0844d00b2001c11782030a3e3e92117c473112218c42118059045e5b5c19a422f80fe08ba28fccbd0a3d13f630d84fd06d9149e9868da089fb01fc00380711f6512ce79e95bf1df10dee1bd8d5c89634cbc6dd449b889a5f4c661874d0a1a476a1b6c36d06f10e3e9eb844886db0db41c744919f4a1d44b6a8f4c86db0db41fd4403874a36821b6c115043a0db2200c497081e531c97843fb800e38a21d2c1db1f290dee0ed8e2081b3289406c86d306f50e3e0038fce81673e943ce801501650de60038ea086db1154374860908e6092c2fa81152dae1e7428f9581003616c434286810a2e21142b2866285830b0489190d0866f1154bf5432d8c1a44a217bc44b0ca50b3e22383a881f7081c04287d9216e1f6c8b280fb0cfd0a4e386838e84af11d42ec424f8406) (q (ReplayFast.packedGroup 6 0xa063728fcd0dca213c1408fa50c8e3f2a13fc27f1595191e018864690db01ac7e8484f9f661b9603586e5109d219e97396312fb5213e13f8e2d2d6a38c2372c06b04fe1b947ef845f1f6e1ba601886fb1fa91b96b5a8fbb1fb215fc2d3427f8ed233ec3af91252c621a041f786e504fd0a063b482808d67292cb0294da8c8f1c3c94e45f99f423edcbae8fb48bd713e485d428180d617ac89283b909020ee410c85eb224e0a02038d3e500e117ae03585eb19f6191c35986e9109a17e415b8a9c909b079c2018a628dd301ac67d80070bf2113454e8bb30b820fc426e86e9157917ae0358647109a1edc2f5484d80d62e54bf1875f0dfe11d499246b3889a0864b46464780d6191c1f78cfb0bf1191e32386b2908b125c83646b3842601ac31c86b30b9244bc2d785ad056a0acc4c1464780d608641dc863925c61d7c5ca86b30c8d202e2c2880b1067556421486fa901700a40188db719ca16346e3463b8c763972191ca7706462a823e6cb0b0ee22c3a3e1c5850afe410212cca631542096454247b78eca1d7c1598681225d110621a84408f63165c5f346d989721b62374c6e9209615ec82647a388e642423cec43f2f310a4e10282928f37106c4a5478b8b3a248a3c4c46510cd1c9634987248db311c436c448b8026122a0aacf0f02a90936284824c8f07114491942c9857a0b222a5c6692df9116e22d854a88f3186423c473188a21cc215bc423056d06961a581a48ef30cecc04477380f6346a3b7d73716c51d8e95295c48ebb080c6ac473d88325e42392c6892ef91c7603597408e2f01ac99147118ed22bd2377c0530ddd0a4603d829085930b1c16447018a9641342358eca8dd7415478c8eab1d99035e27688b301ae0092374c5850afe415236cc16d10991b5e8298ed5206a126c72c46d3837a3da2361ce3f20364c2480846c1a75e1b8ca8646ad81ee13b22accff31c6e15647fa46ab87360c6a354d05b1cb24d5481a4685af3e4042245c48b01b919969a990528c8f2a74b03828081bb037425e40998132191c33297731eed1a0e0eb975b1d19199e3338ec51ec60504789466783ae3a240a18e76860f1c841838356813302646df8f7c8ccb160c2bd8f748c8f162c62d857f1efd18ee703951d1bed182681b857b207117e65638acb0ed62b222fbcbc517861dbc5c945eb9542246c56445db8dc645aa2b3c41d267d0c8e1918a8e89b32ad4547448195422b1c3b98aca87df2b24563877915410e067c781db1b190c6e5c48b81063e2e5a168c0312ab10aa681f8bcd1cc507ae0d497cb0361061e1c482d082e705cc5774115ad6e061c2b381cc8217176c534831b064a2a1a06cc7550b361eaa04cc2a909b101ae03585f6810f0bec5ac406b810e036403583ef1f86117404c8d9f083e07ac7c981db022a3a7c01f9647037a0e040858ef6870304bc28593431f9200ac2bf8bed090107aea2d87a32be206f474f93c11ded045606c81eb00d7036404c8087022a3f046cf94cb1f92161465a821d0c3608fc304841f2d9a21ec8e0880110ae4bc47d88039070225f40358cc3037a0ab677b93e31f85045604380991b3e036420f81151d3e0ab41d78f92855b3f0430d823f08aa086c1568b771f861c1c279857919ea52121d7c02b174d0cc6073803f27050ab622a860908de11243a68667043654cc1d7863b2232355a06cc08701b23efa0abcf111d863fac81c9513244503660438e270132367c65a80d908a2186c11f841f0bd63ec41568f932b5e3a7c37483ef0a12141c7e193d308ba055c1988fc88bd7021c04c8d9f083e389c01480d907ba10941568f9303ce076c59d866507de3f247e1857f08ba5b1224ecf9904063ea2213c14b071d0cc62bf88aa855b186c11f879a81b302640438d9f01b2021c7e040d9810e389c04380d90c8e3f0a06cc0872f3a3ec42268cb50c3608fc3048cc30bc2107c043924f0faa21ec22680d91f26026430481e703b65b342fc86651f91036604380d91d3e107c23082ad084e3f0a156d24f0fa61f5484e887b1992088424e8fc9083e5b3206cc029010e0cc47d882ad08ba15e406c42ad810e3ec430d823f1f862f641568fc8866311cc3338241282a1d14014841b06623f0c2bc84f308f604fc8d043318cce2f647e4858501021f643ea9367216e21ec19885eb04323e8a23dc45d11ea11ea32dc13f23d5193e00a83f281b3186c11f841f28fe0362323c45d30050ab62c2866708e61824226932501b20ab427882010c6e1c1c85d45f98c6e18ec87c8ae08bef021c7df4099a68e02622fac14102963bf22f8cb752c35110e2c5858120c102660438fbf088602640de8087006a08542f88fb10832320c7e083ef2a5a3f0c73a8ef68be332d401a861b047e4a5490584231746123c7e0887f1f85110e2218099010e3a7c0de861b047e182423085f1042632d471385f51f6200c420c96a728f616d4ba68fc08beb149c21188910426182447588e88be311840de8e27076217c2221c61b047e199c11b820f2fce110c98b85b10372431432d846f18a64b9438091090e4a172429393d28be3597c6f78fc124163ec22f5c5b52d61178e01a806a81334c1404c45d7890a2284b6545d38406457a2e3d1391dad16e624b92608b4f13ccbf04575aa264f0a2b8c13f2a9915461018dee8a9b3a6c1018e98893700c466243b19f26) (ReplayFast.packedGroup 6 0x50c0a590e115aa2c3c09480e71ad508a62bf8747178a08a46b9841b01ce2ed426f8ad4845315fc0a58229288a2fa225bd4dd080e322c1a180270b6a2fc4b534427912612da171d4dd08ba15fc7a2847f10f621e44418857213a207417184fb073a109c97c8d7c89f73afca058dbc85c7086c2038133004e0b8a20ac393081a223c065806b082a33cc0de820f09f50c6e1ce831a860315fc3b4830089f711443b487470afe01ac545845d08fe220443984fb1be20e746a9878089f71d1c3b4814b045216341ce8c14882b11742bf8e1d1bfa11fcbdb814b10f6220c0008857103a10541c78e40882b0f4c10c8c5905c617f409584fa8727103444780cb032a1da403584150e8e17e471a8f4919ae0e4c1a183cd0ea22e649738561163e50240a18f0486870f64099821d28be0d0a2fcc06b0196223c20a85f9091a499c72145f980d6032c447840d082a1d1c22881950ed217e4a6e821b151606f432086ab073a163409f963b0ccd1aae75c8db70296039c5948ad516ea5cea320c21b07b204cc1a1860d0c16001c68091288bf31d1c2bf87691be6384c0a58cf31c7a0e7437485f18b1a33ec2b08b1e8b1b2ca42f88b988aeb1d4410a97eb1b6a039c90e4557812a114403586492ea21e6a2aac45114f513ee90c8e0e882b001c819440d81961da42d2839287430f343a88b92872715fc55e4301978a1ba43b292e719f61d7c892839d07260e245c686e71a862c8c0a1818b0602001c569883f099e136c44a8bbd11a22eda181d703003e1c92114c45d0afe11fc43c886f213a001c3a387692f6e052c0a28045165255342aa855716ea586c11484fb0d9a12dc5cc8899074220e2171cc8b2c560d0a14dd115084d0a065e28cfb224a09fe3db8d428197032c7e6827f05360a040358cf90ed20e0c0928451161e167ca338b01094e1dd43e68a9d15e50a0614d80cb050210547164281819609fc03582e31f520a0410180071f6e2f343ea887b2d16417a140c30305020e7c20680b71f3110361a38db0873f106c9cc948885c733cc14dc0cb1f9a09fc14d8fe7019601ac171839f1cca39bcac48fe7081a394a1cfc06b04fe032c14d82e3073e3ea42ba800720a915d601885850e1e20ca1cfc27f25b60a6a171cfe71c9217e47d482e31fda57bc8ad839e85c73f9c72480b721910a6e0658fcd019609fc03582e3053615d40aa8e648aeb0a6c7ef81551f52382c27c858c86070d1c7f6429b9f520c0c1018007010a1f5443d839f053629fc82a439fab1e5a0c820430386060a041cf834720090e7e22f86fa86073ea47f69041016e1c3c40542e3819601ac78782e31cca39247378f0f1c16161453f942d10f50b8e0658fb72d9201ac83f8f330b0a13e4bf0429b85c641fa140c3472015032e2ba828101961da403583031f4a5ad43b292e719f61d7c89282b30d020a6c35543038aea1d1c13f876900d6183c10983030eca2b2a1b0c54724910a0606582811f290b0e33d84ff1e450a1e2129547176a4b9c67d91251715032e2ba874704fe1da4035857f116a0a1c46c876525ce1d7cb1882c306c205ac34986e7097a167c0654287918222d42ba827f0ed201ac46c876525ce5f8c89296310c8205ac46d857f0e8e001cac18dcb110221ccafb966b1b71032e3b486e9171a2df45918bbd07360e7c14382230d9a032c3dd48db88d200b420d96a70b6a110492548d9ad6a15d2461c0071b3d23060038fb0916b22d414081551c4122d62ba857f08d21d1c13f876900d6288445a83471b32190489e48b5916a09fc2ba84690afe288404a89368c831d94b188640916b15d413f83471f2e1064ac4457580d615d47e846e5afc239822bac57500d61b947dd857f08ba22d40aa8e30916b11fc43d87d5179a080c7d646e580d615fc22e8f0f0f8515d60358f9d05030d1c13fc2811f9a055413f449d8af63f2a13fc281093a09fc37285751d42089c6798fa5073638a4427c203109d174e3b296312cd515d6372827f05023a842ba8fa51c52174c7e545759c5217e42ba8ef88dcb0a047d9427f84fe0a047ca449d90da0a060aa86e51c5a09fc14086e500d63f7c7cc8ea5044e3edc6798fa9093a0e6c427c8c117991ba65e28cfb17251b96035827f05021ba4372884f1157001c713484f88ba15fc23f887b0faa213c74e8bcd0c1e0804b08854c909f11742bf847f10f2427444088cd10f61f5400382272296487c10085fd2c220ec2372c6e90e8e15fc22887691f22388474c80310dca352a374c57f1f3a38c47dd8ea90062352c2d3c20104065a3c7d6428180d60a042d38fdf08be1ba471646fb80621bea2d3c28108ba15fc2d38ded00625b122d3c27f0502213c3a3845d0afe169c113847f110221e4439909d269a223c7158dff2bee17e4711488f88ba15fcaca45a79f2e169c710484f80d611742bf87c3ab2a38c2140cfb700d6563c13f87c31f7611fc43c886f213a0a0443d45f98426183c9994281a3823e442fc8e9d27ee536c09f8c191de909fe0aa827f1c5209fc1408e2d0afe01ac718874708a21da4323913c84ff01ac3b4828108a2191c13f8fcd00d63f447df8bd12b8631a2372c201151644f213fc06b0502114413f86e500623f7cba896928dcb114420c9327252109fe13f8fb68c8f5f8c3af91252db509fe13f8fba85030a04372806b1cba398413fc74704fd)))) (q (q (ReplayFast.packedGroup 6 0x2f40a1876900d6072419182250e8e09e4892920b03ce100c5a8427980d61da41408143089a0a6c3af86ff18510896191806b0ed2072405e81431a7a34fc80182790b063dec90584a51bb6305c11281db03ce3e948928b5107361dc459886a7169909e603590030ed2050c13c87371f4a0e6c5c9920b1bb643640ed8b40839302f40e4806b0ed24494b5a886c8393050c12981e900d607243a3832305020a6c368827e85371da45eb877b0eee2e6414d8bd4864707243a380bd00d61274140427f894a0896226956918a9072643680bd817a050c19581c9044a18d48674225807231fc268908a83930cac0358769017a44940e48143089a08942d2873724160f340f38aa10902298c3a888d304fe0e0431a8322844b01ac3b480bd224a5ad419580bd0e0e167c22e857f00d65654112432b80d615fc00382810e8e3f1a193c52727a6224205ec06b0afe0c043a380bc84f31da45e1828104f21dac14d8bc0863701ac7e3430180d60b8e0038fc685372ecc54e85c118a907260e487470afe0a6a140c76905010a6e3b4806b05364494565429b80d602f655e8769017a2b2c67d83ee817b1edc46984e109a62e1456a80bd177509fe26984dd07e109e63b4827f0bed08961388e68839311742bf814300d64bb43e1414382863f340e48279072e1da406581c9053609e4112858b060213ea13cc2250b16072414d814301961da403585a50742024c13c858b08aa1da41d0821d13c6117c17183a31726183c31e834d067654ac8b742e39e163fb4171900484f3162c22a876920920e8410e97eb04f10c0622a860f042a0c6c1d242e389f2227a14dc1431f9a072414d814300d60894a6e8cf31f520e74180858b000e0c9c441881d0332039c6e641c9828607247e642d188da4efa114c02d05c507260a182d100d607247ef82291c5907267249049005e0722168c143019601ac1684301800e417a171c41b2d4d0b4670d8f892d923d8a14dc0cb0ed20a1e04c85a5157909e683f87f31bc908a601881c8844b032c0a181dd837a3dda0a1c0cb0ed2050c1148279050e077411283cd072e0a6a162c12908a2024214dc7690ea23e9410a84510ed201ac545944f0b06400c7948d1f27c5089639b832b06861b3c3b482b9058a1b441e78b9483bb050c065822904f20a1c1ec81dd19e61da43a883cd0e8e1144035839283bb01ac730806b20060a6c79483a31a7e34f43b482d1040207741e68aa083bb0894a2f81dc85a30e8c3b482d11f4a0f341018b5a85a3114439b82250256584431c83cb0d7e4cea14dd1152da50a1e13c84510452160c0a180cb0ed201ac6798fa5073a0a1ca6e821b06021d1c234829b091a024409488a91e2d0a6e228806b04362a2c14d812922e21d0c5ba961b15ed0a6e035868302fe0b8c168428784f2032c0a18229050e10340358cf31f4a538c14d440d80d6050c1148279050e032c6798fa505361d1c1ce8769041e11440358a8b0b1a052c75042e388a22a2c56c85312d190b46341817f05a233ec58e42d18d0605fc592429b873a160c730829b1dba02dc6ed93c30fb2206497c42878452050c3b480cb0b0609e4035903d0e8e0b447d2839d05c6103405b8286881b3b0c0a585f085c7050c11487690b0609e4035903d0e8e0b447d2839d0dd10b46035903d08d234141298a6d18b2183430588a91e2244a411242798452160c06587690b4a09e41d08229028609e406587690b4a0b443b4806b1f4a0e742c182e329ba01ac180cddb0602499c76e42d187b208a40a182791f4a0e7406587690b4a160c03582e30b0601ac8368e6109e61c3c16843d982863eca180c14b28164e041c74279828608a406587690b4a09e4035830107b21d1c2c185d317890f662c1806b20da13cc37284f30f42175a180c5830ed23fac81e83a305c71d1c374427981961da42d282290b06050c035821904f21d1c836903d06023984a6e82e2860313cc2c197e084f31da43748bc5071a4494b188d43203e09e2171c06b20da376c9f8841120a108a60658f3d0287032c3b4806b032a08a412982e308aa10541d181430e8e0c042d2840d07b20d0cbf182b9058a0f3c5cc440d879a10320a1c229082a001c1d182e304a615fc06581950ed201ac0a18d2906860f345fd8883103a4084b4284b71e3d13ee2aa83a0828708a420a83a305c61154129857f01961da403585a513c627941d08b93043a452427d8bfb10f6470404990431646050ca148f2e89f711742bf904509e6300cb4144b782522bca20ac0cb037910365cc821515150c6e298863c85c708a412980cb0ed201ac1718451037a0e8c460831b0e8e33cc1e683938c8e2e6218dcbfb10f61f54003806b1cae169c5e642e381961da403585a5037a2fec180887b0e8e1f548e082e322da50a473442e3a2da3932114c0cb032a1da4035888f081a11441c9822905c606f420a87470636328c1a14415837a114422e857f032a1da40358ceb068615d218dcf8f079a1d445cc876525ce5f8c89282b30c6e504418d42e3800e38da114c22924ce032c447840d072608a40de80b7012a0b8c2ab848d1c7e01ac3a380b70ed20a1a171c45d0afe06540358c591916183430585b50f3619245ef8747115244a41128d5a84530e4c206845108ba032c0ca876900d61054a6e821b15160b8c3a381bd096e08a41ce858d1732) (q (ReplayFast.packedGroup 6 0x1ac2988161009e5f3c0d780a1078615541ce8e391fe63ff4279840119021c1c1008c52873b3e94714843f040654e43da848f0b6a1104972879903de13a41ce811e8aab52ac21b45318a623e922a7c40f0a8b4bc496295ce8a6314c48e98e391cc2393c9f78df68a6314c429ccff3045e3ff2298c2030a2e3b2c825905126124d542f995a68a2f4f0c3e9909d081e54e427d9131108913ee24b8ed689c7309c6828ce317623c5464c872d091e102c7d282032a71137e75881531e11136e9e187d3213a3aac7848f1722623ca2268cd09010913060498f8e8007000c24ecf95090f001c7c94413882610647f44481806a168c07b97fd08465e4cb93805325fe037222ec12d09c9108609885a1077a44ac09f941d2d550ff620b94b0857b47548b1429d948a2f32001c2bd00060a74460438b919a09e206bc0d70f510bae75587d32d5d0a6e00384191caa37bc0188203053652ba14ec38b053a070206bc2eb01ad0f2e113873c87170a747e7437986f23b2a1c4d03b000e40c215ec2bd1f9d0deea768fa2857b0af414e800311810d6622e966286471cfc56440dd89de037427642c7aaca228497842bd80060a747d9409d8fc2027214ec0031e35037624380dc84a3001c72141ff96a640b20e4c1c92261072e8bd903c823b04743b940ed8b76171a001c0ed000607060038fc482271eac9748389035503b6089920b022603b4001833b252a123c003887f1f81044e07680030676044c91081c1037a001c6cf8bfb110245e42c0803903ce076c5a090232be616747d741c18b6a113c22e812f0ae608040f38007038211fc29c887b22a618ac38381cb1ba637442d08cd48397001c0ed8b410b423f220e0c45d0aee590409785730402102c1f4847d24a20702089c33b0006001c0898d9f037a2fec43e91590395044e0018007067603b453c81e10af2564c43d91c122a6044c7d141e1800e3f020e5c1db083e575a0e0d50323ba14ea08ed0890a9e4fda089d6ef14fa256a076c33b000603b4455845d0646482c00385791f8103b6001833b01da044c0038e59000e249c22e81bd1abe16045fd8abd10f2167484e8e5128160f2ca768df51cae0e2c71f4113800603b4003833b08ba044c0de8dd3088600a468e4113840e001c22e81bd0b02597c68e8abd005216746e540ed822638cc0898003067636ac22e80ec8227000c19d81e70b46001c08984a5164e087c71d923d1655044e003845d0226102c23e887b0faa047410391bb1b3d04760f38e5106f62c1a089c45d000e044c003845d0af22e7420f95951abd044e6e58e5101db081c155400380063f3a06bd2e706b1031e0918a3e8007000c4264073ab324252001c0370396108c07b8003252a53ccbfe97270942014c06e92ff090213b2001c33b0396482c24e848f09a2128407b8423006e0e4c001807316d22d9406385f30bca2cac0768b6a80e7108c0018617039603dc19d920b093a123c2688c99094200dc10f80c70d5a035c34c81b90b6603b403980531fa6177c0f086c081db2d7cb0140d78846326401b80d700e632a45a240d796be079415e81b703825ab496840c7898212f402880d680070e4c2118617093a072c94b90a30b5616bc19d920b091e134425080f7084600dc02d818907ba037435682eb00062d9c5b28ad116aa2dac06382d507fa03b4210886b0ff1000e19d920b05f2123c2688423006e16bc25080dd0d5a1a641f680f71932087c128881b08ea078408987bd2a1a1b8c00183090239044e10f960725fe59b41de82c70dda0a740ff8113225509462d5869901ee145c1848ebd2cda01cc3de8053060a1b043ce825089a315dc2d18e632cce41ba001ce6320a63b7c0018f2a893b458c2118037039603dc24084e709de0adc2e286970b5e0372240c5a31fa5072e79e848103960cec24e9641094a079c20184d109be4acc26d8acf032206345708b31162e04cc42c44db899a2cfc2a2854716a22c5c1c48802893b120419d84db0939137e0f3840309a22d0226dc40303ce13445a0857d1f95134626f8acf01ce368224ec481039600e484595270942079c2019297167616bc2d580dd16922cfc1fe8fbe8917067c86e410d88464a548728039009e4934bc990a529c21bb408698068903072c94a80390846422c0e28ac50902136c26084d3254601d45af86ef03c9120655685e9158d10560a5889c8397072c426440d83b60f660f38a628743011c9e541cb8396482c19d848f07263f2c7148f3d09e615f4aa241cba416108c01b833b22c60fcc21a843908760f640e582c1038a1974a70801900a206141d084e30231071689181c50e31072e2da920b0846570c4458aad1252249c56283931f9613cc9ff8f7b20a2072c76e43d98676013c211803707e610ec21a83d90496467432e85b1263600921ecd1630b6a482cae18fcb1fa20e4c2ff93b3117a231c3ad80851c9e17544fc964e879717fc49493a4871718548bd824b116e006c02a919d26424742187c30f07150e96850932d08110e86341813714550e7600f848a8727081c7144381892e32cc978434d88be32721a1c1db2bb2479a19dc2811f990cae2309594864700bc68e429b891e2c9c7d54281800e3f0a13fc227196d09eea80954484f317fc113846d17fa09ec2f3864a844b1f6c3ec9165216e18a201dc03b0ca907263f48290817b) (ReplayFast.packedGroup 6 0x336c3d4428fa0ee081c14742c39f4a080c06b9349051e0b0c76d904f20d6008c905903a8587035c9a48fa504060a3c16182cd9dae3b2c9058aaf1d850b0e101808505530e2c3ed428fa0ee4144836920b23e240f20e4c0b301ae4d241478f9f20f241ec8298e631dbe17fc1ea918d03923e9427c97091e550a3e05980d726920a3c8008e3920063fcc75883d505525c2478484f92cca0a42154d003200260147d2428f8166035c2cc934905865c241de828f1cbe37dc7278e61059a381a147c28f22da1f4c84e82a90fb623348b287d300f253e438387a90e8a422476593911cf50a3e017807920ee414476e8f29040e020c1ea846709f20a3c61b87d2859b13e41ea81c8858702cc06b93491f4a0b347d282e10a3202cc06b85992692080c042813b0fb61f4c1618c3902ca459443090771a7e414476e8713008e119c190903d0846089421a8a4f29a61d4c25784090b9e475444443218a324d2429842e18166035c9a483671f4a0b842fe8321059a080c04287db05864594470907686cf02cc06b859926925c241de912b027e0d9c80090031fe63ac478485ff07aa11941b493fc86cf035c2cc83bd225604fcb8480b326920d9c72f8df71c9e3984703846727ee0f542ff83698efa1f821b3c0d70b320ef4895813f2e124d248b687d3213a4264a668f2927ee39ea170c2e1064302cc8018fa51c72601480042e19f4a02cc06b859926920b3410180850fb60b0c4239077051e1c4c0b2923922560becb7642cd9cbe37dc7278e6122aa5b9a161c7d3213a1f6c8b296e705533b6c898904e851f02143e9909d005e01e48288edd1e520f5408cc047023102ce05980d70b324d2430a82a90eaa0a3c161906b1cb63ff48258ed708ce0ea43e996808587214c303819d0a6a498a154c0b301ae4d247cf907920de414c7318edf040e482c233851505510a3e30a846f26921d549328cef06ce0734124828f10a60f1c09f81151a2a34dc1fc8c4f1846081c268428f8eaa16648358e5b1ffa34b48258ed7059a081c527813f09a10a3623383a8848b111c0b4c7b1234902ce06b846f26921854059970905c23e7c83c90531cc63b7c795820707aa01e40178085008e1f4c84e8119a8c6120a059c6150a32035c2378599269202cc09d926529a6414c7318edf178e12bc2338085008e1f4c84e8861074902ce28c82c3084600dc06b846f269202cc0f882210232414c7318edf178e4bea08cc46f03e209241228fa50c2a16643aa81190872293c95b813f022a0a3414786870d2a34546278c230e820c84268411582d2166441a846f022a462437180d8823318541ff83f48167166407b851102ca499408c80b32256489c3de42c381ae11bc30a934905863f4c170c755077a0d9c32c92630b620b821b3c6150b3220d4237875519de0ef432c81cd225603642ee81690dc61a645df42c388de146422b86550a1a17b430a85e1027607c4110824504920b0c1668e63178e098a166c599106a1d542a483c32e260b32161cfa50a321a1c69b8d03095a1d0457f4263a07e414c73180211dbd07c630a83eb2401035e001815501ad05ae0038e5681af000c06b920b006e108c70a848f02d607c47388e6310fe39aa0f8cfd31fc207c47ed416b806e108c70a848f05f2482c07b806b0c36168c64c847502d6098c11f8007066a15646fa8e531cae3814113951c84c701ac6fb8c231c72398411383350c7505ae0358475112217042df844d0a4e482c30d816b047e001c19a869d26761c6c31e8201010a1f4c3ea86eb10f6564c7e1416b9d423f3430d8a9900d611d4226802f112217042df8527066a1a7499d871b0c7a080404187d31d563be2089cedd1e523aac83940d78226035c0b580071cb105ae001806b000e40d433290672d8e5222089c0d7000601ac445811304c603dc0b5825103ff001c0ff902e84c7000c06b81130e5a168c1de87ad0dc61b7403587a925ce03dc0b5888b2aae048c53a91d3000e394472996f71c09044e46081131156168c20c836e8227044c209806b1116001c7fb8cd31fe9044e08991d3000e394c1c88e50822701ac4458007022656542bc85511f51044e2a8901a81af000c7e980f700d6035c089816b88a2168c3c783bd02621424b7f901c8227035c7d985a308a21cac0898e391fe6103c1b441139f4a38a42d184510e565a7c5d880f700d6080c089840b2ae24e8c0b585b5009e332c21b848f0a6e13bc21f8d5704c602920b5c40f0739044e395845106cd035e2d180f70c36035c2718113077a1cb43d687a90dba1b8c0b589671c8a40e481590371e220b0c26d81af027e45ac27488e289b75dd4761416b89b605ac29c44dba3a6396cadc8e0682d7136c07b806b035e04fc0b5816728f21a4c88084bd095a139c205930928ca13a61008bdc89b701ac0f7839d9d96136c82641ef8a2e103c100961e82273e9409d81131fd6391481c8f11040647fc924411382763e940d4813f03de044c7f98ffd26be3c220f7d1d31cb6315c70341139f4a080ca329781147a413206bc5a301ee01ac0f783bd02461cb406b811283df3e940f78fff20723974826906904065e020f7cfa50b4603dc035861b073a3fac4b3903d1c8a40ac10185d5005e020c3e9909d0882058402797cf035e028421f83c3254a2dac0f794bd1a0a22fa220cfeb22623b0a1cec5a301ee))) (q (ReplayFast.packedGroup 6 0x187421941199cb6166407b81191c0e13e4200411982ca048c0e181aa822703ec0898131147d044e07d80b301765c24089870b206e4ddc8254113840e01ecb40802f0fb61f4c8c99165213a10bc2fe862b0b7640dc78881192055040638581c281f702cc05d859900f603dc3b48fa500ca0e6c102870d064603ec72283d30066044c0ab8e0700ea07ac91a819d05da5bc456483c90ef21c54730822728da2c6c0808b7883d72bcc17681ea82af166407b8165024a06a2089c40b02ad03ee05980bb1f4a0e6c102870d0b32025404287db0fa645948bc909d0c5609842dd85f320561efc14740bb9f9e02ec059811301f638a4b4087d3147e42640989069266a3c8a089c0c70225070e586834b15d1044e05987691f4a0e6c102870d0225055e2dd96ce82272a8453b8ac9147e0494ac240fb812a3e94089802f01f6055a089ce071cba25d472740fb9f4a0e6c04a968105d2213c3ed87d302260884423920105f60a4a06bce4f09620f8c9f78855265e3982067c5bb053902ee05980cf01661c2c28c80f70ed2289c56480bb0e7e0d4406b84d8817714643b48acd161a035c57e84970176182481c8bf51c89035e4c086bb2e45033e81d90711c3e13f2059c0b301f6035c06782250b3629e413181c2844b033c0aa8224848b3a0462b8ebe844b02cc0038fb1022b3c6c0e040cf8166033c07dc0071f91033e05980cf0c3608fc06b81150166001c07d80cf00d638dc7fd96c91fd103ee06b80b3019e186c11f80fb022b108c226803707ea16fc70a859b01ee326496887530e361e943d486e3076a4794bc940fb8166033c035800701f6390c06b934914e6474ca87848f092e550c72840fb8166001c067806b01ae4d2408a80fb1d824c244788ecc822b02cc00384191f61030e29280c3063e0a6a07dd54110f61f5407d85fb0002020207dc007278640ca067c0b3019e0b3c06780b301ae001c71b80071f3e016c07b802f022a482c7fa916d0fa6426407d8ffb2b163e3c16183bd04f23c1a07dcca101f5045600393491d5e1184b318fe8819f02cc0e080b3019e22aa07dd2650eaa11bc2118599269218541ff8cef039a46ac1248439022a293a067c0b3019e035c003934900b603dc905824518923b5476680fb22da3aec11287d305860ef476990991cf209e60a694cd128221444d84245a416081c003805b08c2091482d80fb005e45b4aca8faf0fb61f4c3eb87d92e12459484c910b216e3c8412d829a848b1664211920b000e0914b4087db0fa6233484e827920b21d5430a83ff19de46ac1108571149d09162308207000e016c07d802f22da56543ed87d30fae1f648b29179119a426488590b704b60a6c122926518ce0892122c007048a0b0c13c8f1e853713e405694cd24be149406080c315d60b5441f87f70df1096e247851d057909161038007204233c455c94f8844b45b42cc80f7084632649058207269211bc3aa926504b60ef493187070e5208941228439149e0734b048115822a4ada12dd2650eaa45b43e9909905b23c34afa8a4e819f02cc06b80cf04b6001c81880072692419414d905684b702cc06b934904b6001c72c82070dad096e06b80b32692001c16680b3000e035c067934905c240b467f8ec12d021f6c4668279206611bc3aa92650e2a214c1e3861504b50b8623b80b284b7073408a40cf8166033c00390310e663952067c5190166033c00386a90b7640d2067c0d70b3202cc9a48007019e0ef412d82cd9c86099626a8df484b7001c103825b010a1f6c3ea88cd10f60b340039541083209e4819425b840e001c9318707010a1f6c3ec916522f242dc3158627085610c42fe82650a4a33bc1ef82211d82096c0178c08819f001c03280cf2cc6390a067c51908ae081c06782d988de499404285490fb607c41c68828819f01940038519019e1a1436140cf840e033a167c0071ff10b3623b8ec085373b44230829a819f001c06790311bde3952067c0070e26188467e8ec105b240ca059c0b302aa033a131c03508aa023c07b889108465ff495186350dda4bfc8bb81e4819f033c7e9422f8b7616e2067c0b301ae033c53c859b038746f407b84232ffa5e4c84581c325fe07948749176819f02cc01a959b016646f406b8fcb1f663e94067904f0b7607be24b8cb30909033e2cd80f728ae3e942078c57019e3c9a059cf951c5202cc06b934903de5aec7d28203045e482c035907b1dbe089c131422fa4164d24b5d84510e56550c2478fa5040600bc911806b0fa642741478ccb0b6a30fa0f7cfd3059a02cc06b859b0e5a0ef45d887a90ea607bc602832683df035c16680b326921cb4035822f209607bc81b422f859e3b2c1178ec2859f01ac17082cf0fa642748988fbe85c341b4828822f20790b3e9e18fb2859b02cc06b8fa500d64d247e8802f0406020c3e9909d1f7e44c475042c38b36059407b94c0851f40f4220902a83931d542cd846709a2021409f87d3059e235a059c0d7269202cc0e4828f1f3e400471c90031ffa3fcc758920b1fd610849058feb2abe2aba147c1c90166035c9a4828f1cbe37dc7278e5b1cc2089c90584b124ad0a3e0e480b301ae16649a482c3051e41e483d906f20a63b7c103920b004640fa147c28f059a3b6c827906b241640ec70f93ee859b0ef410382cd1f7e089c2ff8047226219343f0874522a6) (q (ReplayFast.packedGroup 6 0x4cc433f40b985525a02028c02100e2014405c80f5112218c486788aa81eb02e402880210196168c038920b084603dc01b86711156113c845848100de433c3a690250eaa0f0c1b540b980a201c401080b9112218c48678e28817301c421180f70042032c2d18c99006e016433880b9089e4a5424097fd00de12a4250846f0de643342b18b5e817338a4028c0710042032c02c807f00a1014e003927880a3108c07b85a31932482c01b88112e4e014c0289189244a06c409d816502c60ac406e407180e2121c05c40cdad8e550205ccf9500e301c40ab8071019a46f4714825100e246f40668e23004201c48de80b9009e45ec06693490ce2032c395803301ee474c22885a12d3e198428c8e311826389c7168dff0baa13fc056815501ea07ac08c40f58042013c8bd867108a2032c39585a100b203d496c81d303da22e42da81e481eb03dc395804f002600540f883c301ea059c0ce88bf236202920f8c4510b421cacb4f81af03621e9c0b386e309ae22fc1268b39051507ae07b818900ea07b457c8bad17362ebc192882f171e067459041e58b664b0c0f287a707864d440ce9779300d079626b86dd2e8503d6330804f23c25d9421f824328ea12fc07a41558b421e4c3b381af049a04fc2479028819b033446080cd1f650466177807503da2e0a066c0b92692013c8bd888b019a01c40ab8154819b01c40ab8071019a008406580b91f4a080c22885a10e5600c4330804f22f64d2402c80f701061f5c86d811908160f8c8a1848f087e142478a883b014a47843b38243033a176c3d3411980625a7c0418fd10fa6218407b934900ea07b47df93e51df217549a08b9b06c23f3205cc0b9118201c405c8119039746f445541c3824a0c4c0d5d4b326390466066860f017201c40038031023208041d887172d764f942da845b2d4d04660038031198a3a7a066c0cd023102e67d980b9019b03344608fb3019b01ac066811583823f3a066c07100d6055c8de80cd0229055e010813109ca032a038c071118201c40f08157006a4c0c01081570196117403880650db5055e0ab807104a201c40d58157268e4d24ac781fe82af06ac058806b269201c40ab8ccd14ea38aa0abc15723a606ac9a4807125e2436c43e94851c5906ae0d588c100e106ae03881e102ae01c40d5806b14e61b6a0d5c15700e2001c6fa84d51ca9068610382a90105055e399807082ab001c1d88dee823319c40104115843e4a2207dcd811f56081c71f407180e200d498180fb1f6501be037807500a6079207dc0711f9600d4acd8fa5004219c406580fb24ca4f9462b8ef881f73e947e68fcf27ca0b1a065c67700d619d205dc3931f9d01c60388fb281733a8405c8fd08047008c75040218042121c7ca802180420be40654021804203ec059c0071d3d008601080b3019603ec0aa8007241602ea07dc0fb0a3e032a089c2032a4903ee01081551c5221b47df80d7aeda44c2065c02100d602cc06580fb01ae46f4b5d9349000e044c6fa8ec11da63aec22f855082275aec0898007237a389c1138007076200bc04187db22f209741cd8fa28227001c8de96bb1cae40848198203093503ee010815501ae001c059802101964d2474f80d7000e02cc05dce27000e02ec7e040d7804202cc065934900d60de47e88fb301733efc9f293ee8043008490580b301f602e401080d7016603ec05c802105f2001c72a8ed10176415a06bca7901ad03ee05c8fce8177161419540b98166008405d91bd0ed229e439f90e508465ff484596070172451c1f740b98846422c3b497fd2c0e03dc64c84ed01722e5452081ae817343940d090cf14f24a5421197fd09521284b9396f121e20aec1bb80b8817703ec05d848681f73e5405dc0bb11560084905842305f202ec0598207000e3f0474f846106e502ee010920b1f9602cc010870b072638a404280bb068a00bc3ed843122ca096caac40d78ed21cfc7d5800723ae2b22010c0d70166008408a91bd006a566c3b487110645035e06b80fb1f3504062dd880e81f7035c7c880d71c4235dc01080d72e0a3a6206bc0210382035c460802081af035c6bb802101db001c13240d788ee00860108f94819f16ecaad848481771c2c04283450fb210c4b924021804200d4acd8021237a02ec83580b30ed23e9438791bd064502ee01080bb006a566a05dc021016646f43b48fa50e7e5c52011c3ad008e3efa010c021004609b476d4023804202ec103802301ae04c4067859f01ee02c49a494511e2240e43469344819f081c76181310b3e033a06bc0210176008c10380b301ae03b405893490c1240dc788870b0bd503b67618ed71cf613ec38584f92172021206bc0f70166048c06b80b1206e04040d340d781da3b0a05dc2691bed008e0598fa5040a00840118ec3009e0ba40e540239aee47c4765402180f602ec06b8e5f2076413c1e9803108ce011c01097091e4e02b49e187d3213a42643d79131214206cc83b822123a2185428082fb24be41aa010ce5f2076119c7d2802104064f0c01187d320ee194c30a850108ad008672f8fa504060084011822120ee11bc0f840d78726044c05d80fb1c9e119c059807b1c8a0464019859902ae1c1cb8c848f0262166480b843b086a035c7224157826203dc0e181ab027e4ff48ef87e082330f4c72d870b092e0464b848e0709f2) (ReplayFast.packedGroup 6 0x1262388e4b0a1a1444226804900d608fc066807704a605b42cc96f9050e50043b185b302761a7457086750dba2b7215dc0cd11810566129840c8203107c0ed802b0fbd033608084612cc603340ac410182020aec12980b11ade033601680cd174e0b0a162c4530ca90b0e08080cd04a602c4059422984025b920accda70203230c18082c3020200b420d845f295e08a424785b50f0a0562161c0cd0586040416281bd000e106c0358e5708be52246438229110637d42da881d05c224ec71f42e1800e0e6435280e71ca616040cc42c58fd622aa080c2c5000e04047e042c5858a0bbc17c8007083601ac76982e120b10be606682c505de001c016841b08be321ca5784971d990bbe003841b00d63c3c7f382ef20b2408462b8f1e85df117c11485b505b311544b842c58586001c016841b00d6395c16c8e5082b3114430782150b860564162920282b3183c0ac42e197d64bc216cc45f09690b363a395f685870334003802d00d60b0c1cf8ba71da50b0e0668007005a106c03582c3059a080c16c902112761a942da888b2d4d0b66100825308be08a42da860f0e2d0b3603582cd11162c12166c6a50587001c20d806b073e4c2482c42bdaaa61d2a15dc0cd118509f6a23883d2e1a09f41c281ac85634d2c18a852f214d09963388002819b001c0668f928203106c14a40cd819a499c08042458cd61cac8a2859d0c7a355c5d885370b5a0cb2080c0cd020201dc132806b0d4a0ac4003888b048a110c871887b0faa4f0c45542b1837a0f7411a820f0c1e306c0fc835d0142006c0dc80a5087e167c158873726950ac6228863f0a6e129c2e44265800e01dc1588fc4819b033405940f38c1e1122066c077020203348fe81bd01ce03ca0b4c453025e4584a5186bb0b2a14142378607235e05a4378424588a20992066c077083622acb8d800700d60334b648ed2819b106c06641c78da2071a080c2bd24ce01dc080824500d6106c1ee852911190916166810100ee3a8c03596dd1fad04060f082bd00ee106c161810105760e44772410188360aec0808ee7048a320c74a4245a6ae17640908244820300b420d82d91d2a161c08042d9a5e2436c43e96cd1dd216a41e2859b1d020b3e090944a859b5fd403b42c380ee5fd40f042bd80ee106c455930903c10aee22f95768563546c4554077890e01dc461429da9865caa082c0ad02a6041445694da8503114c303874d0b22184489492b284e7428c39d407780ee4a0446041c987563bda0abc12904e61d0a03bc0071f6201dc14e88ab03921f040ab8943037a493c3ea887b17f60a020abc7c1037a001c0ab8a2920a9055e0ab80070f8206f4bd4905b249e1f5443d91e882af001c3e081bd04823c649278a290fa61f5482a909910f6107c807847d20b6055c85e42a9889625120e4c8ab039202ca132c72b0cd6099214ec007115645fc7e3427984123e8a06ad19127b608cc06a42318e5a09e20c2c5bf0b8212942268231291e4f4a06ac0d5030901de03b8486851f165c33a4287889a183c1098e4b28d25004319427b889a183499588ba80ef01dc46142798cd656ea0ced09d033909c64c695948457113c088419d829608ac0ce41ab82460ee4105830904920d5435e81aa84db0bec52b41ab8e7218640d5426982820ce2132c60f2ebd08ae322954c80ef2304115807684c700a4ac5425b827a290a126c1b903f10926091835a834f0ee40b081a7047251646738019060908ae8bf81d4844b4a0471341e5a50239520aac45f2b2901de03b81e5000e05541df4073841201ca03bc1e502aa08941158249037a26341269267000e381472984f923ce21ec8e08c7d00ee148c72c8e3f0e0e4572126d267000e394c0ba91a0849313cc4c68473234204fc1249267000e396420f866908f61d148fa42498e1609c20aac1e5044a05540de422b844a01ac0de800702aa499c72a42258f820b8a10fc235041632ba050c2351d8e006c05041ff82464a120f8c44f0ca244740f5d0e92a05079646080b30392075694088aa839357ac8b64111841a5f9c11581110ca9067627997a482cf048430f4163841e5f6a0abc13f07b5055692787d505fd0466056803309f2175c24280e3031a43ba05dc5bb07a22942038c0cb050d01be0278917091601b2029d6e7044e231c0ea80c880a315f40a590c32c01008e31586270b6a10c490a83f6804301c4010802300a229e445540218042032c02880530ce21cb4038844d077a016403781310f1e084c49d8cdf06be0ae487f406f8042014c33880cb00e2014405d859b0e5a0ef401b805901ee108c64c83270ea61e9c371806e8177008c029888b000e0784aca85791f85014e0298f93000e008a029d34700e2008c05d80530046001c0358fc50046001c035978f010a1f5443d87db22ca01c401b811908fe10a4215827a8233008c003806b2f1e02143ec90b70fae442c3e990990fb64594038802100a2032c932831700b6096c77b802f0535035e11085cf0e3902ee22d828116a6014a011cfbf004601c40288a791c51008e03882f91f2a3a8401080230ce2035c4364023a68e008406580231f9a01ac03f80bb03923a82011c0510042032c08c854322da1f4c84e80228233168c09183bd225604fc8b687d3213a4ff475040f5840602143ed87d922ca42dc07a4073a31a10c403940f5adde))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc07d82e3009200d4af9816b0162001c28281bd00de16442438e9f044e001c22f84531f4632c41cc8ab72bf65b940a087071dee062e094853c82d7000446040fb816600040b580071c6e390c05883cb1be902ce024910f115501ce2538be280d30004128400583960122000c04900024d1c0038e9f009201cc0028007000201ac905905701663954230806881670014000806b009201cc01081bd000e34940ca844f0846482c94a908b20ae123c35f84a110fe469482e85e11f7a3c72002c18b0166001c23080fb03aa00147e041d5800e01cc0348ff48317062c45581d501663ef400380931ded07560248007006e57cc7e0418b8166001c230818b06f6001c0398f92833b1854a0b8fc0816701240398021037901ce039800100d60702039c073009202dc059407383aa11840c5807304e20004b95801b10220122039c007009202dc74f81d5000e000413c818b0092099c03584612cbe06f4006857700e63e8a0c5c00724f201220aad7272e5503ee905804880030124905800080df3e4c1028fa28003001c7e0800700023f1a002c20705550006003845f0092000405b8021131a0014aca8e26800b01249828049000202dc002845f004206f403781552cbe03ecaaf8ff880df000402490cf016e0084002803721ca01bc100845f037a062c177867110563eaa0c5c049004206f47c788ed1ff105560248021037a38dc71f94ed1ca90016003845f0092000405b8021131a56540024069809200841384005953e389a000c1e105c600140008049004201a400380490c3608fc625814c80d300040248021000a01a4024845f0c3608fca44847f081615dc07b8c99029901a60038068829b083c01b860f2582224419381d104660c42034c87b0faa45b40248021041e4bb430d823f184201a407b842303a25c9cae8412382465d820a4c2190772108c4488327250e0744b12830680d3200402480211c0a02b44648423029900060028149016601a40de845f000e00041d8965e800306f422f80072bca21e484e888122f221ec3f691c100d2263402488ab1f263e8c11390ad07324a54000800904ba123c1944069931a06f422f8069000e32740248df52b06178c43d86a11cf101a60de845f00d206f40038fbd0092178c77b4149800a05241a681bc8293001c02494dd1c4d01a600380692bca3ef435788790002427459b8221118a3bda034c0070c3608fc02483dd184228547de88791c0a067472985111cce149c193833504f61c8418687050ad24b72006c03701ee108c4088c992e4e185c0779205046601a41ca400585c6001c0a481bd0092008400281e5000e055402482670af2300482e4005829206f402480212502001c0248149037a008413380051bea05542bc8c011d9d00160a48005037a0124010857904ce001c00694890816037c7e1414d81be394a006c049004217fc22f887b10f2092484e818b029a24a4006866d027e467a002c149037a0124010958310f621e484e827f000a062e10091530bfe001c02480211dee062c13c8224800b560c43c909d10f61f5400384f9029a55b40028929123e4c1c040866d0b36394a0c5c04900420ee40c581ab02460c24a7d87072b7a0d5431182210b6a5534549813f2ac249ea13fd58310f606f4124d1532dca1c4c38385ff08be001c7d1820b0316243c3be8ef683170ee4105824882930b8400381491ff63b4c83184611f7a53b478f90210126598472b4149800e0b842c3804902923fe47689583044e21ec44088790faa1fb48bc909d27ee42b401e80010012020472a8423252a123c06080e10316466c0e9825e8293001c0a48e9f04fe024c177427f8b0e560c22f909303b3001c77b414988be001c17081491d5e59846fa414985c2161c22f86712b2a01ec2c38929185e13d427b958308be424c2ff8881119a1b2443c909d10f6454c0038e37183a3814a76827f27ee076471f85d1029219f4184884105fa2a5a170c2e1000e3b4cbe392811cad0b8694082e085df117c2c3847f10f6454c8e08007128e3e8a170c45f0b0e565445542c388f20c2c3b781b72d360d5a155c0850faa21ec2c3847f085210ac15542bb87da1afc37942ab809200dca7e8084850f1d1c13240498092230a08ec76904c9040628296730f6257a2066d09d023901de18491d08093033403b800700920404ad78e9e8093033403b804903b6107c08082070556432c98c8459044200f4052410191560aec08080cd00ee0ebc1434101800e1b4c20f81010072033403b80070092186caf9806508fa22048bc88df1f4504060668077075e0404143c287000e25dc74f4101800e1b4c00381011f810a3e28687b0850f012430d80cd00ee094c33881588203033420f834300ed01260038d9f0382040403580071f8e107c066807700920aec22f845100d6001c11f8253050e0b0c2e085bf051e33cc41686752b9230847298e0520321e3c9c581bc851f033403b8007051d0b0e0668077000e24ec147c28f1c4d0a1e066807704a6079c0ed806b0d4a0a1c0ac8a5f127619d41f49542851f117c0038253076229ba143ca1708be001c1298df50a9a29ba024c04902035ee415d40498092001c0f08e2700d6222c00380291f8615e4b62404980d6001c7e380cd00ee04040038e9f019a01dc0f0825303ce076c15d806b009226340ac828f14c1) (q (ReplayFast.packedGroup 6 0x118401687fd06fa0c8a11dc02d0ffa0ca419182c705cd023e04794ad0009023e00297d7047502362298095011a4fcc047813308c205fcaff8459149108ee002823b09390a6e20e87fc84770cec0f091fd005a10743fe822483e74354ae341ef853659520e6c0ad02821fea0b4c59908a604bc0b485030a390016002823281c71d54334846f0cbe073411d83c10dc65aca002c0050489021eae0938322824f2a002c0870009022e9bb86d2810f0254b8d97291c3d01be0238467213a21849fe90a1027e088437a400580de021c002808b022902ce1ce839f08360e641b980b30749022e010822505c20084233804701c6106c0f284970e261274adf93cb06220cec288808b0b9a1f820d2c41b0e7e0f3428a8aa281c7011c23380330c2a084404980e301f756fc18840e3808e119c18380ad028250fc95687e1036620049d081fc81af0da49f18306817702b46fd408ba7fa04fc8fb873f079a1d44551401780f613e40a092b4800b04540438021044a114c49589250116167404587690006008401a841b01ae025424e83990176005c0d2800481af0254a9680bb8bea05fc05d408b8042025406583cd0ea212dc2fa817f163d005e01a80950252142ca9681f3002e54c419d814b15ad021e010840d079600cc162804723a616ec1f288550c2a4274430937b2142150406b836680df148c0f0811507a216ec071806f083607bc0f2406f8b7600d4045821700de023c21c81e5010e1b4c07d82fe810f121442a8861081e2a0c257973f0a4e021cbf340e38b76038c20d81e50e260cec27985b881c716ec03d80950116085c037817f08c22c640f2848501c6187442a830b2c9e0bfa294c5a501322afa293c48510b642dc24b80fb27da0c12230c5f508c1148e88781e08a3f215495c451d88a6181a28bd09705f91456386871306d514061aa97d7065513f62dd824485270e2c149836a89f7119c1ea807b103e17f499740d98e0619a41e280d90d6200a420d874108be184c28787d3101a235c84e96fa89ef008412844f580420d7a277c20905cd13b630a828d0fa513a601780ad03364a7c3d744e5ae2e138a043c0871dd5138e385862289bf0c2448642c1a51a0b04a4944dba2164df226cc70f0749135e014937489ab0c1c26a82aa85cf5a1c20d4171a4d20b9c0b8437f86fe582a260c4c105f911fe3f090ac819b21c40664103844204fc23f40d581aa040a26ac02f26e912fe09f82fb2dc512d613888850d1e0c02258c02106b512b68c5830089370814572449182a6354499a800b2525122e30782150b862622066c46d0199056602d815885035ae414041a796de069a074c58301d101ce2ce8072838718640e140bd8a8602f2086c0b70219121e0db934e8593143436c42b5856a0b22241cc2d23e51206ac5841a88ff24042238910834309440d083ae88fb4284369447ba4fa08ca23bc79106bd11960a1835088c3075c0ee445f8412020a22ec02d083a4bda22dc311075608ca079c51101e5001e003856c8003000426f44038002100a22cc0010921115e000867a888b0004540444380022fca220c00117b510de0009076886700045fc442f800231b2210c0011a75107e0008d2e883700047d244198002308a209c0011cc110360008e5e8803000469843ff8002345a1fcc0011a290fd60008f7a87db000469e43eb8002344a1f4c00119750f8e0008d4087bf00046a243db800235821e5c0011c2d0f260008e06878f000473143c38002351a1dfc0011a7d0ef60008d32876b000464843b18002163a1d7c0011bb10eb6000904e8753000483843a5800241e21cfc0011ef10e760009000872700047f543918002400a1c5c0011ff90e160008ce086f7000466e43798002338a1bbc0011cb50dce000906a86df0004696436b800241ba1b4c00120d10d9e0008e5c86c3000483a435f8002375a1adc0011b810d66000902a86af000481b4355800240e21a8c001207d0d360008f5e8697000481e4345800241ca1a1c0011bb50cd6000906c865b000483d432b80023ffa194c0011e990c960008f7c864700047ba432180023c4218fc0011cf50c6e0008f26862b0004794431180023be2186c00118d50c2e0008f24860f0004791430580023caa180c0011b050bfe0008f1685fb000478442f980024142177c00120990b8e0008dc885c300047df42c58002393a155c00120950a560008ff284ff000468c427d8002414a13dc0011ba909e60008ddc84e300046c94251800236ba124c00117ed09160008fb2847f00047e9423380023682112c0011e7907960008fca83c3000471441d980023f420eac0011971072e0008cbc8383000472241bd800238e20cac001184d062e0008e8c81db000476c404980023a82003c6e10ad5000600380ed0002012498288aa82d7083c98b826b0889001e003831b0001046e228824482330f1413e410bac32042a076d6c902d502ce38794c8800300040e0406f806a568a000c0012ace05aa034c12502be1d0a002c4530a16062a000c00102d60d6426a88dd00910006000800502d6078420c804900420a52000c16b00d201bc05981bd0b76012400093e50702046c04580ed119603ee24b811881db5f540ec40b38092094c1fc80df081600d4ad185bb07022422037c1e1000b1414002846f058a22aa034c069009202dc0764005800a) (ReplayFast.packedGroup 6 0xc6c1b9920b075e135c1d6418f83e6063c0e682ff04b723bc214836c83e7001412981e908de04fc0a0842f060e112c2c88505094a59cc2b6873509725f020e6c467256208ca0c7c00524161352071c06b01c60eb4088828f00865a1c20d87130a3201fc09e806b03e5038e088807f0086038cb43841b051e1464288806b08ce063c1d792b1027e47dc39f83a50e1e096a0c7c11100fe010cb43841b051e1464288806b04121c4c268813f23ee0732071c00500865a1c20d8111051e146403f806b04a607a40c783ad04fe08241b1808508761f6c3ec80e3108e206413e8aab097e48420c7c0050846010cb43841b02220a3c03f806b04a607a40b8842106c610ec07183a50e1e0b9a0b8c51900fe0824389808509a21f6c3ec813f108e42dcb7182fb065e063c0b8436da5620b8a08cc41b00d60dcc104851100fe5b8c8fb8118851f0444021828f05ee09ec01f930f0556105c13d42f785ee0012147c111000a010cb43841b00fe01ac12981e924160aac1b9841f04120d8c04284d108761f6c09f80e3108e5b8c08cc36b05f62aaa088c005008604641da83cb02224d8c227874d007201ac12981e9094a59cc86f8407125a5eac869411982320a3c1be836c83d7212c0f5437d800a14649b1436d851e0464021836d079107ce0f98a4286db0504035840d299a426444d86a318fa0f1a147c043051e0014088c44f08de0442147c36d07b60654035840d02321464002825303d2010c0739687027a106c509871314861cfc4a8828f01c6133426191a508761ae41f8436d800a4a04035840d0232010c002825303d206541b1843b01c60f1c385968705cd038e071895086c7108c01b85e107e61d349ea42e78a32073609e873f14850466002825303d204640e681de8457010c23789310009077e00281df06ee0c1c1d5827a83bf01ac021846f000a112c2c88505094a59cc8d781df0a3a537ca81874d0c22434c35c828f0d39077e1ed83c9058a105c9e041cda4164d8c1bb4119800a010c0e6846f023208ac1bb411980861444035846f000a164413983db058a105c08c41cd80d6108c9058377089e185c2f041c581ce0e8c8da4087a56209ea021c2250676021c021814b08d6427c958804705c5010e11280052416021c021807f012a05fc09b84611455010e0b48087000a010c8b687d9216e1f6c8b2806b0752108c01b81c5083608243898022838b45b43e9909d05de428411093fd027e10041de80050846071425484df087205748d585af00ed0716211803707e610e426f404380d6010c1b683ac80870db4964857d09e6052c23583ff07d600bc8b6909f0932124caac87d30016010c384886f07c22c24300842682d300140b3d20b03c9021e1738087044a0794198833a810f0b9c0358005010e0f6c13883af06be09ec171887508362214bba8300810f0b9c0028087252a123c0b381690da607747759775064505a60b48457038a4f2c004804725060bfa0e2c2ef039a0c2a0b4c2ab06d225d4183416782ce001494a8225091e01ac0b483a9075a0e841b94169891e024c20d81e502d20cea0b3c0050846422c227803700d6099ca38841b06c643a40e2868b03be152c0b38528810f001421182e700d60b14023837d07960ddc1b393cb2b82021c9c1848f095e1694070876909d61e7c001437d858a011c1b382e706ee0f2c0028423006e57049e59383095e123c07083f309ce13ac21a85a50f3e1e348fa42e7800a482c03581e12c8209cc20582c708c2085c92387e322b20b9c1be8381a12e07721bec3ab00090b9eae38eea858f0b8c180897506bd09ce2529221110a4acca5b86b90b3a09ca157c2071f2d0a6e3ff8fae85131f7421884e28503179420440e38976038a11dcb61076108be138827b297209e210bc09508ce1c020f9c6a30e7d06d642b90c1081905a620a93cb008e0a520b3c51509b20dca016c02d053500160358004829f25840e64117882e045a08cd8012b8d00160028244813f05a4850408fa3b2425c1904005822a0014a568005011e046402d9547013e16640a782c52fae0a540b382ff036a16a20a7d3e108de053a0dac5bb25e221748b2870b09c61874315409fa5e2215443093e1005a0f4c01f807b0da65354beb84af0652027c77580ad18ae1ebcb96841a813f125c978885d22ca216c85b85bb036a215484e846f0a2225442b68325027e1c2c271809f0c560e042fe82210402560420d41b58aee165c192870b09c9046602d9547036a07cc08c82c483e707942cc846f0a0a55cc78041b580b6551c237803f1e02427484c81f30a0a16440da91af0da60b149bf828105fd07ce0f98322836b016caa3843c82d30884274414f88224bc442a886129aa12bc23386cb10be1f44016803f00f60f4c144909d092e150c9fe90a10f2a54bc07294f702a2053c0dd80eb015a180415781b50f71046613f83f902d20aaa072d3fd21424dac072952e811f5ca40478005047604641b383690a0210740b3830b08ae16a4385822e82330014beb823b011e00140fb8119037a0e2c20e82c706fa130208cc02d007e430420e885b216e0b9c24b82c706fa31d420d968707920c1409682170cd2168c08c42e786ee059c173437d82a63362173c3d306ee0c1c05684ff0c2a08dc106928e8477023c002823b03ba5ef41b4423b811e0014beb841d0476))) (q (ReplayFast.packedGroup 6 0xef203bc005008601dc06397f3010e113c3a6802100d6027c20181e7018a106c38981eb14c9031606280c6813f010c2cc846f00420e2c13d802b0556105c08b869f088e1f1c04f932e818f010c03b8599010e00840378005079206f41ed82c503b6105c30a941706ee13e406387c7005654ba063c46f09f6027e14687550195025e51f8353159101de0438097008600840378005013e01dc1888021067602b4bba8bb905c503160218a790009027e22780390b3e129409790df246e518429d803b01960b0204bc043010e01bc1e483670042425c1ed4087800a4a040f04077860e0da484b827a80df01ac0218077010e008404b846f0b321444037839d075e0eb4017811680df010c04b859908de534c257851124ca01dc04380052c92027c8b687db0fa645e406586152e1201bc20d955f052a478c13e409f804213dc13d82e304f2081cb408467008e1f6c3e9916510c255cc14092a8812f01dc0218087004201ac04b839d075e076c9cd84170759025e03b8043010e0014b24806b013e025c06285a3042e185403f802122da1f5c8ac87d3213a1f6c4238029007e01ac8cc9247044204fc13a841b2abe480438982fb065e0e340d780e10806017a062c0cb00061c2c56480c70e7d025e03b809f005200fc0218087000a59241b4838b055e025cb4088d503b6168c3e987d7071a42748ac91870cb6017a04fc043010e00841194097804201fc04b806b06d20e2c157846b2d02146c3ed87d30442211c84e8615248e04fc13a841b24020bec1494097805e027a043c077000a010c035808708de16640b28511029e46cc0e88097075e0eb40178417258d025e002808708de010c2cc94d3095e01dcb24809703ca13bc8dd87d310c25c2420d918d08560ff41704097810e11bc02181650b3214448d98005029e0744119408780d604540028087042e108c205825300ee010cb2486430222168c119803f03ca13bc8dd851b2e1e1f6c3e987d701c2211c84e9159248e468c09f80c506e206ec16f94c1083659f4116882107d21f12043c06b022a01dc2778005008604642d183c50cd25c3404b8233005e0b8404187d5010e0cea04bc25303d2025a08cc00500ee010cb248111805e0794b43841b08be1f6485b823f24520cea071d6490355027e1af827b04f213cc3859230812f5ff40af8394810f1f848c3886308ce105c1fe8547173901de021800501a60782021c0430da604440358043073e038c194809f02d1010e0358087075a021c03b809f0222010c08c820702de02143e9909d213205dc30a875508de0b8c17f81412b5a025c17d82210d8e47420b7c08702dd0466088808700ee027c07182fd0282096a043c077013e0444035804308de00142338119063605040e78931010d046603b809f01c6044408c8207050a5944180411985fa135c1284077823201ac1d681190086144404f80e3022201ac2378171052a081c04287d3213a05dc3aa91f7027e0b8c95880970442185433185b100ee01920bbc1110a32027c07181cd045d05c608c816f808606740024119813e0444071806b02320e7c1948169aca209c208cc09f0222038c0358119073a4b5c1d741198222046428c80430a22038c0358169040e021426887d3027e42748fb90a10442137c20d8459079a1cfc3ff41698222046428c84670086144404f80e300d6094492792b10fa604fc84e91f721423e7c110870b09be1164a64411980d604640b78372823305a423380430a22027c0888005040e1854a0b827b239a146c3ed87d30442211c84e811927f905be17b804282d3038c02182f70715027e0888005241605a404f86d304d20aaa04fc169000a482c08880e300d601ec1ea804702de0e7c19183291dd6081c27c80850fa6427404f416f82d2001490580e3022201ac021816f039e0c6c17e94b9040e0c1404285970eaa13b20b7c37307160c1c103828482d30b84112806b022a05a4088816f008614440028423040e021426887d3027e4274850822109be05c420d416f8222038c0028169008e119c021851100d611bc0f4839d06f20d8c017916d08764dc43ed87d30fb204fc8b28873213a42dc8fb90a101963e7c110932f0cbe162438582890e8a17bc3bf4119827e137c08c4111844a00140b781770222063c0e4c1c905c5063e162811181c605bc03581110a32010c2378005031e43940f38403153e106c0f88a650e2604520e6c0cb02b105be1708177000a108c088818f008e119c0e6816f2b7e0c320e6d5bf085d05be0358467008e00140e69527095212842478043089e1d3484580e308de4b448d285ab0b5e112438e84f1044205ba0e6d5bf063505be023846701361f848e0816f0422533c20d416f83fa0bec0b78310831f011c2338177022256fc1e4417783c2010c4aa8004829f14440bb411181c6010c237800502220c8c194920b0b22141436982710056045a088c14f022208ac1b781de829f010c00286150ca6505c22783768223010c237800524160aac1bb841f06de113c94a8955094212a418391a5029d038e11281110086038c0c7841b039a09a4088804301c6063c20d81f3039b001403581cd000a082404287d3033a001484e828f08de506c18383010b221414b11428fa416221c155418f80860444071818f051e09a613482fe851f044402180e3031e07ce0e78310839b) (q (ReplayFast.packedGroup 6 0x56fa00ec0c7044a012c048841b00a6007407f40fb8fe2093434e401d81f6007427e8aa902934f9412240fba5021272048c09301fd012e08a80690096031c0a482248097031c07f806901f614640258139042a1154048404b818e089407f860f00d203ec20d82151a0e010c04a823329ba12740e582e1044e0e6402391310fce45e4025824511220c9c15095c3062617540fe81fb036e5a6c5c38b7f063a097207dc0ff012605340a880fb008e0bfc27c8141251620143f293f7052a537417140fb812603ea0a8c0c704490536063822501fe024c01f80fb88da03ea04ec1410efa0272091c3f506860eac18a40e583921b4a063c00500ee0782061d1d301c901de03b849d0b32010c06180c70621037e39f866d1591031e063807703ee166424b80330246106c62b840b01be4c4a091c0ad025a0ee40d681b1027e038421640c382ca04840a892ab029a0e0c527407784a60084063804325420d0c171804708fe150c8a980c306025b4403b84770835030e40087ed238200cc24b84f9015a5b64061925e81cb4bc442d90b721d6215484c8033092e315c0f740c7848a031c07f928101ca01a424e82dd0baa0b82072c04303b2039407fc00503c10396236803f0312150c091815d25da0a541bd838507aa39b420b802b10d21f443f4815f01fe03920afc97b05f90576940839c824749f43f188650245031e12280c70465055601f82270c9905461e282ce829f04848b88968829b0484a6b89688263160c34d40b98e624cea002c04303b200148b687d310c206fc1704005800a091200fd20b04650016002804705c10016034846d003e02e4002802f044a08cc0e58131062202049b887d3027e427404d8221090504c60179372803f010c0ec801f093a00145a180e7007e00bc85687e322b20cca00fd76d0086076400280b908da46649238221027e0534236924704a629b402d860f041e4c5c243801f002a06e4b5e92c1044a502c168813f008602540a78151083e04c41834151889a1294b39862f18fd053e09f8043012a0ef40988460829b094c5368005012a016c05c8043005e45b43e987d70fb242648ac88190c1e083c98b8163090e007c00a81b905f65af4960925f0cd605341da81311dd5053698b81b9002a083c28c825314da00fc07395c700be102c0e98e1504ee0e340cc85770b120264b7c830501c64b4205cc0b90229040e0218437044e42847e240b9808607640a680b9000a08940a785ff22da5e8c3e9831105c24274850810327f9053e0178480817302e424e414d800a0794112804303b2482c1198149a7a20b82002c043000a0762098c0e302ba4b4434e8e4b26f211d2002c00505c204be9178e6c824739b417040f780d60762077d77b0515038e340869106260c0a036c3d30521003660282130c1e1284006806d25a24f4c2d981b906fd01b6109860f09521c8423c82c3036e2b8c14f400d8426183c22696430ede193a002c233001a01ac0ec8021001a01ac04a806d000a031c23a80f708465c9cbfe920b1122094c536820f029a4c5c7258689193209ac6ab85a322310016002824480db0014006806d01c6102c1ac922f2b9d038e010974f01ee094c536806b01be4a1cb938479262e1d9c135823108c901b60108219077246a407b825314da031c448842302925ff4368841f19320ef4b1282310aee13cc1e18105024610ba006c00500d200bc321812f022a08cc122920b03ca031c19d85ff08da13cc07b84232e4e185c01b825314da00bc00685770b462acc20d80e32cde5dc40778221092210ba034c04303b1012eb52840f00950016119802102624f9400281e50a8a0b82002c3dd000a0254034840b2e3601b42858125268a059412b406d812a01a4205971b08a246a407b814f02a2006c00a806c82a346a4034809508165c6c22882e10622011cb5288630faa200442b8085266a55d4100833b0c1e164a0a7c3d3005e01ec1708311008e5a940568863001e06cc0b54069a352167c07b9729250e5c9c9518c9900d20454228816a80d3094c536806882630f7400281d8825f00840d08342823310dc24683ac822f0f2c20682f1082504461fa848d0da503660ee83452f620bba062c20f06ba3b1c050801b02c20ac204fc21d066d021e19e894f026d01de1d796e7068501be1fa96e7073d010e035811500ee031420d820900de01fc04380050086027c063806b00f604ec04287d303ca0c4438984f9046600fc84380d9046e1cfc4ae84e8818b0014021809f018e021c03b806f005e07940628201040e08cc24e831105c2185411b803f015a13e41ea928e818b027c021800500ee021c0f280c70b3201bc042831109f21f5c8ac802f0312045c01f80c50806079c02f8a55145a0d3c1a9833d069229645328a5b14ba0b543858298818b0444062411789f21f4c3ad831700f60b8c08b83d508ce1d5443b85fd0519045e3ec90b70fa642643ad807b04f6110c12482e304f213e492f94cd07aa119c38588770a4a054430086030932124c92a411185f6066a063c02104ce300204fc0770222106c04f80c68223031c088833b212e08ca088c043000a03dc010842302a9031e0378310818b082cbf34087800a5f4403b806f010e106c188809f85d60cea043c06f000a482c0218d2702621cd4397923f010e032c20183d8810f0a74219842f212e) (ReplayFast.packedGroup 6 0x482c13980e4805b000407f845300264fd41714017852a03fc8fe800080270144860924322e5001602180050826010c1c8800b00860d1400080510086186c17c801306965fcc90582730245004e0288043081e00cc2dd83e510be1f4488783432b8e47f41fa400b8016000600081e48017014400980ff08a6002c0218017007e0fd42ff959f005900fe07f8017006a57cc02181d9083603fc00b803f221e127201fc051073201da00bc233002e002c112402d87a611ac2a1846125a63baa00bc02d0027002c07f85430026091402880430c3600e408e808c802703fc2a18013002e443c1ad401780a2186c9058273058d004e01580ff0016150c00987fd08165904122401380a2186c1a6827307023baa005c0ff0016005c03d8013007e439c047403f8a8601440218391012a17fc3a387890529004e07f800b002e01ec01f801300a2010c1e980910722504c17e409181fe47f400b407ba37a47f41284017802611ac028804300020cd418385ff02a60aac1ea92d28017094c028861b0a86010c0098069050e01441299089119e1fa4005401381fe150c02880430c36024400b86730026000c0ec802100a217fc3a381550465005e03d80fe8027005c0fb805108d6186c00084f707163e7c01f84530b3e519cb4f849f094e1c1c04d8013067e4e149da4013aa5a004c88991868137014402183910bfe00041c583790fc21f9c8a988cd0c4e00341008221038603ea00bc54300a2010c30d8001013619cc0018017072659241c540178002026c01080510086027419a827b0bfe005a04ed6490489026e8ec80d306ad025602880430c360992048c54301fe1da402880430c36099403dc00123b2079203bc20500a25cf4066882280df111c305860d0c5a5b7a036d3d10555014e16582b901fa3c52028c053000a010c0f081d9022a0b84028822500da53749e8823280db01441128043000a078400081e505c2011c1ea85911226106c0ec807b093a42b43f087e3100201b409483111b9e02b405d823305f6482c10a860f03fa09140d980330f6501b62c889130836089424e83990a0a1e0c1e68a3280a3010c00281e1000207940ec945b237a5fcc24e80510465014e0008005008607840ec811506760794029945b237a127411990970622592402840538002079419d804303b200140f082250296014c24e96010fc21f944008819044a4f8c18881290a1602743c1841b071e08fa029c33b044a052c02181d9000207940ea800503c20254a6e821b0466046ca05823f0fca160c359881906220e3c06a841a80a300ac22e93eb1f61012e2ff8788808b186c12981890a321cfc1e6875116260a6a00ec50f0dfa112200bc74702a900362ff921e800303fc00b8001001a04549768244801b0f74000800d002e00741378114803b176408a401780d201ec2ff8017003a0f74022833b274a215427e8484808b01dc006401d80024a04122401780024a04022400d802e000428c801d001a4d8c1a6400d80d2003400b804b0bfe007477584f908da01ec1e9881f0a3d005e00e800d000201a4236851926c6012c2ff8045002e0bfc2a78320808b0f4c1ea8fb0801b0074230845700d211b40068eeb299a201440387e5008a491c1384045803a0004034851929ba4d8c1cf806d0699003600e846108ae00040348519001a0c2ca668805100e1f94168835f29ba4d8c1d4806d06a9003600e809502fe1184000806908da1464006936329ba15f40228d630621011619083890bfe4b4c27e83d112c50036198857d003a118422b800104a601a423685192dd60c041248443095a08344029099020a22a400685730fca204c3a48139287e05140cb8317096a011416d83a6803b0004940809308360894000801d00a2537408a40518126106c112801d009608940068053066208ca00ec01d00a1014ebde835e801b00341ad40518e2601a427e833b2af2228c8b2971e803b1c4c03485ff019e01a400e83590816011c92d886322a613f4b8f400d86620d52005c22724fa4fdc9a683010042075a000c49d001a186c000800b083601a4112805100960cea006c00b0836000424e800d117a4274081909d00d2089c029847c801b01a402196e700de014402583a88003000408a8021001a00fc119400d80d20034113809b01220c4204dc00d08aa0854867814f067601a485687e108da01ec27986d504890036000806908da01ec27b839d00ee00fc22a832b09e6145c09080af01361f8410a90cf0daa0e4a000c00b083601a423680950c3617fc389800d09ee01dc01f832b00020484071909d2fde031a071c32b0e2622f444d956507265a8c86740c786f229b4034846d0a3201ec84e93a501360f4c4ae822101c607ac1c9400d804201a4b7388bd213a11ea000c2fd00024b4c1ea82948017002c034849d044e003404980c71dd6012ca8e81dc818f024c0058069093a089c063831b00ee54741d440c7825a024c24e8455043a15cc03b80c708ae01a4236807b09ea0d5493e86d50fc1031e03482272a3a0c42006c09300190276093957e801b002c025818900d2127423093f70fc24704400800b00960624230845700860254945831b061610bc19894292dd60c84211800d2529002e24e800b01260c440348227012301dca8e833a8017002c0498310801701a42ff849d044e11b4112809d0016)))) (q (q (ReplayFast.packedGroup 6 0x4cc12281e708064c4c2594033870e029a018c41b08aa3c3c0f28005800a0892012c0b70085008e034841b0466010c011809f1aee2a7c1224023804608cc034841b004a00cc02184710a2205d48d9804f12ae02dc41b803106124b741238243297a047c6bb8d39275e12241228eef0576108c0f682f50ce222ca019c1e100d2106c1198025011e0794018848f0065023e021920b0121009601281e503c208cc021920b011d00960f0802f01021f5c3ec910b216e0c441198031091e0092011c233008601ac6bb8245004611140f084232dae157a011c2330062010c0358d77048a482c24780b700460e741c5802f22da1f5c3ec910b216e426c9f6832b1f3e5ea401282fc804708cc021806b1aee0914018920b091e00bc8b687d70fb2442c85b809500460dcc012831a804708cc021806b1aee0914905802303c900969be9453031a0ce2011d4b9040e08cc03580431aee09149058423088a00dc239803122da1f6c8bc87d321321f5c88587d9216e025404d9165005e1284254848f009e008c383809d26fa03042178305015646943aa802523dd0276119804300d635dc1228423006e00c4247804f01c24604777954507f6074c278830504c25cfc2cb8755071a481a04dc02f008635dc12280370062123c02780d708ae426ca78830b07524df41039180812b02541198031008601ac6bb8245091e482c8b687d9216e079484d833a812b08ccbd08042812309144168d76811f00c42478069083609146bb8077927a4b2a03ad2cb048901a61198075008602dc24e8031091e01a40f08203094a09140a4953880d3010c05b95a1268e144c982831103b201a419d4075808602dc24e839903ca07540e58317031201dc09e81e11466093c02180b7033e48ac100908521ee01d4122840b190101de0f2804300ee0434122408d88e608d415a90a7014e006c15e4077808606241ee8d7708aa00160218245000a01dc0484005848a125c00281e1006759a419d4005848a0014019808d011d024611997bd0489023e05882f10229023623880f280670764122806b008635dc0474005848a0014021808d0122125c04685191aee01ac4b7803308250246119931321d90236046831500d635dc11993df05fd00160028310811f5ef411940058a3209140478233008635dc4b780c30c8608cc002848f006700cc27c93c311de53c43eb818d09b5023e122841d21d901ee03d8350800300040ad408d80020c7a023c001031500d600080ec8063011c021800500d635dc1224005806a00c40028043016e008409e8005006a02340218031016e008409a8047038235dc352850b28ea023a046c095000a00d402180b7004200c409a841b011a011c0278203005e020c3ed917901221a944ab8d770712088406440918062001401a8043016e008409a850b008e09146bb9475012208fa04ac005006a010c05b8021006204d42858047069a35dc352947500f60c92048c76900f5001601880470086025404d82451aee4f0c3e99099012204ac02186a5000a0cea04dc047048a079402180b7012a00c401a8021044a4f0c3ec90b72852010c05b8021026e4f7419d4095806a0782018c03500620782047c07b078d00c60ec808d012a106c101808f0062010c05b802101061f4c84c87db10e635dc04e81e50136089204ec2250eba4d542f9930881371144352833b27c60c44285853f0e0e1cac074823e812b011c12280952f0a079204ac0431aee02dc679883b0195024602180b700422d0a047c0470489023602180b7093901ee0658142806b010c01a8077a60a35da034c4690262099201ac04700a200d49828388806b010c05b8021006a1adc30d835906960f4433884fd0bbe5962028d347008501261e5857d06cd011e94a8043006e02dc0249163084616d470a81e1093a04541038046809307842118043016e12740358115040e059c01b83f70b6a008411280850fb64594312843108561f4c43780f508364c0409f86152dae092cb3d804900a20c440ba830906763af4baa857d0aa617149d784af056e13aa028c13f06710126021804f02e60ce41884047822a4e540ec40438002012201fc2e100d6062424681d8805b4f3c209401785e20be2009c1dd05e20d12005c01b265100169f183108003000407f80050026002c2828591083604cc9078244800b004c005800504a6005c01697f3096100b600b801300d20014028861b005a482c13980e50fea09c2016c00500a20d343fa8358802f0014034849b00a1004e170800500a2011c9ec80690026106c0288005040a2aba009c00500a201a4005859108a604cc80b91310e0e1f84119915304521322005c00b06750016002801700160caa002c001005a1294247801701fe114c002800b00a20d542dd803307ce21748b290bf04021b140ee80132fd60d7a016c00101fe114c9fa8017000203fc229800508da002c016859f03ba0d7c01f9247027e055c2fa403f802e001400587e310ca39b4177402d81fe0004959801701fe000400594d91f5247f400b8005001607741af802d0615005e00b804701fe000400280510c3600fc02182452fe6482c139845b0449010e019840f2e9100fe07f800100a216d491084fc805b02b407382d1005a1f843f68801017e0c6405d402d828212ac1684017852a005c07f800100a2186c369802d06b2) (q (ReplayFast.packedGroup 6 0x4e01c81e10086005401c80cf0836004c05b8233005200b40358033048a022c04087d91032014c09f8175295a0e941c783a880a7010c016806b006600e400a8245011602dc1198241211a00f4aa3930e806723f4021402d808602dc1198029002a033c20d8013005a00040b08c1b047200cc33682352d7a080404187d9216e0334b94805305d20d2a019c043019e0054062802d808602dc1198015048a044464d82e0802b0054019804302c246840008039002602dc11983c708260d9c3a380a1005900ce021801502c2028402180b7046600a400a8161234208e400080cf0836004c3368033046a5af410080830fb242dc066805305d20762029c36b2b160cb2019c0431836005602180330a16112c4a280390222005406482f103b1005602180330a16112c4a28053016a08d4067801304a629b43528ec706ba083c30780d9002a0c4c96080fb07ae128c63f8e15098a14dc0c180bc8067010c06380cf00261cfc20d8039012a00cc1d283730e1e035204ac043002615dc04c8471012900ce021801301ae00cc2d240d78026033c20d85152f850356021813d112e169404c8b0281a750e413e40cf843e010a066c3a506e65d741d440538086004c029832c816b03340214053891a09f200bc043002e0322009c0430026167401c805302c2049493f40538086034c009859d0a16094c53680b70466035c39380d5048a129402980cf0796045c07384732f5200aca528367234a02d416284af0082105c231918f07f9033e02180d3016e08cc06780430026142c06a82a90489035e009850b01ae091406ac0d301aa022e1e5808b073d035e252844b2725035602180d3016e08cc06a8c9b295a0eb206ac043016e08cc16280e70086034c05b82330f2a06d43e440d38026142c1ba403f807e0322063c03f0449004e02180390026031c06997a901ae035402180b70466105c17040d78026031c069806b022903560f084ef008602dc119807923761f4c430833b03ca0b84b27804108c610142fe84ca818f010c1298a6d02c20f142d182392e1a06bc063945881a700e40698043022e02dc067823281a7010c01f81108027010c01c80b7046619a433580130002045c067c11101920bc40694013808619ac334803900260eec067816103fd033e0678043022e0354178811081ab010c05b823307ea034ea1c82f8819f010c21081a70191004e021841b0cd619a401c80b70466033c0698117002600a422f87d9216e0354ac5957907e90356021832305e20cd2069c043007219ac33480b7046605841e285a3035e034c19a8377055644b4b5740d3808602dc11980d309e60d14131836681a7010c0b0823904a629b405b823301a6065401694590e8a08f418740d3808608e41298a6d016e08cc014958b15660efc0128d2b28b1033e3358114819b09fc24683be8193046402140c7808602dc11e83b317a5030e0c88a32812b05d4053824101290306387870b1f5502fe35280428177010c000894f0cf2225a055c945008500ce0ba847124e1009e03c83d32376159c20e88d521961f4c3eb85bd0b6e54e41b2822305ca456424a8c8f0cfa03ac700401d849645ec30a84c728090066278844703f207ec00d82fb020e02a2000c04303aa0004b7a816d08e2009c1c18599017651340bc96c300660064008801b038e007437e81fd01f202240d4404b8bfe4652016c413058a012c206402780025cd406597352692100c15f816d0b324b5428791672e6a4d2400081890a86079c58b8b4115c22d440138b4f11fe2cb401683b1047622c4597911b151a0b5c1599103169900b63b88775169a2cc43588a22804f1db435a954f076100060ea8001015605b42cd84c32df211c4aae4001ae6a166c3b4934902da06242a180c1004e100c0f384252a8e2cf458a8b3516660ec445888af2236202432b82a3054a0002013d7352dea4d24013844f017d009eb9a93490806030405582c9095e05b42cd96f92dea11c406197b911f631fc11983f1004e102c0ec80c7005a0b12063c2e10aba423a061c0c3099a5572061c67103ce0fc4ae1817c818302ac0b6859b2df211c4267955c815705b42cd96f908e202acaae40bbadea4d241199735017502fe11980bb85c202be24e81e118820762055c16d0b3615bc3ac84712df203c204ec6050ca9026e13c802300420c9204ac94f0706459a048c4a5030a0fc2023c24b22f6029c00d80552aa6539c0c040338ec205ec0194035961a2e5caff8b70804b00c40128091006a15f4023409180620254012809108e6026c1324025812a00c4048804308e600940f08115013a13cc19d409d80f2008411981d918620b82012d26704c900860128020812b0254018809d000a02bc0559121065502be177857d0da502ae018809d00d60124055834503ba310401140ab813a15f4112409d813a027e00281e0813b0b8404a849d00d6076404a8021188208ca04ac04300d600c4048802504660d7417d809501360d1c050866b027e0d8413e816112a639b49dc926e813703642be8110812b010c035803101220d14196857d0cd60d1c0884091806215ec19d408f89ea00941af403188e2010a002c0052f7200c418b82d925c6122a002c4552f72010c7f38005072e079201cd267008500c601880392c4e106a034c27f06f24fac1df40318062106c22a88e729b2) (ReplayFast.packedGroup 6 0x44401b81290ded016e0038023009e080402d800100e7032c07580f306461c8c775405b81161da4023805b08360e6c57880210145016e3b480470426013c3b48b0101c200b2023c0070042026201dc00700421692019c0330e0e025a019ca9f07de00cc0138a3e8067022c3b484dd09a6138401d82590066029c3b496311236025a01dc2f52c0e0fdc1f88011086a016c05a80a4804f001c0008086803f2a8404b877b1579001e003807b000e02c4122844b018a007c3b48615020a030c013401f800e01dc0458079008e007c19283c7074a0004b24820700060d8418281070059007e003801f0002040c03c844b0076007e0238077003e001c1cf83cb023a1b4a023c07700f21294225800721ce540c1928073008d01e6003810c80e7041428280732c7900260738205022e002203bc07703120914252844b011a001c0478079008f011c0814079820a1644b3994610e5e01e2047c08f01a6007a047c077048a1294225808d08320f1c0ca808f02020624023408f803e0234009c02b002502362298007003a01ee00f80b7024d01de00380b0809b081c46a4027819a061c88480c8803f001c058801f0489001e00380270b3a030a013c02700ee01340104077804e0ed40118027009b00140f0806b04fe04bc1df402f822e28b2013c02f00ee00140f0806f009a009c20d4077800e129441d80c2809b00bc39b853b091e404c122800500ee0782017c00503c201bc017850b017e14b4295807b048a4f0c3e99099009a5c641128c9b0559013600281e1083601bc03d8027848a013405f806b0116080c0ec83e9004e0cea03dc02f0a5a022c00281e100de141c00380590122337c0ed840b04024c6403ac04105c101be0108023044900be01780050042010e01182a6805f001c02c806f005e1294247808b000a078402182010406106cba685b500e9010e00281e1005e12942478245083a54e2017c00728ea030a009c41302420b12003ccf30026062403d80f9005e001400384510b3a010c24784a5093e129c12280db0f164cec2da863d0402332c0f0407b805e001c20d80bf00d640742ce92e702161eb2017c0130312022c20d839901462a82009c07b0b6a00bc045800508360234000808f06ce080c2b383550b3e004a046c0a1005f00bc2cf822480f7001c2288c3e805f00140f0807b00270014035800708a2404c252853718aa2f2c01785090a0e04d4010801303aa4f4a03dc08b0836080c05e8005000e02342da807b0136010c12285670041026e045841b0406123c665824480f701ac2a1809b07c60f7c196802700f5023605e806b08a218dc62a860d0c16127c253808d0d3a1e2c1e1408d8506172c22083ed191a009c01040078e5601ac002800701360f1c196812f04f9001e04680bd017203d4035872b08a2008c0478c8d076a001c0ee40b9800a01ac3958451083206541b38007820a141400384b9017103d620d808b07362a8404680bd00d61cac0518001068a04bc17740a1817e0772046c71f0e5601ac05f875f0b3e03ec04580a30142008c04681db14b901e603c81348143028c07d81dd07ea513c1924047808e02aa033c0f501410026015839904c2209441387ed22b2019c02f840b0012549c247884881e7008c1e54095800200c450980f31465016e02d8094811b016c0464129884608ca010c021046500de01b8232809f013c1194027804e022a059c0fb01650246226809080df10ec0374087810e04f200cc43f0031001e0188006824f05640454125818a1fba091c8d50115011e21f80468077031401d4121822e4f3a08fc11721510276062809c823b5944045406580ca022a00bc0c5002d023e000808e8237029c1694119806217b208bc1db0115028617680a08223008c1cf40d98dbe1e9a03cc079006203640fa808280a3014411940f381ea03ca07fc207022902ce07f80b2821b02c41224043a86e1cac6aa40198032010a023c047008501a64a480428027004c0344035802600d2057c013015d002e0058042820f14cc0214105923a010a03dc01300f5040e0098264810f021c02140b3802602ca07fc013034901c600980708007004c00140fd8f46010a07dc01308b1007600e804281f3004c12a40f78026359207ac831008503ce009922a81e35e5402140d181a2010a076d315008503aeacb804281d3301c02140e582f2010a071d39f008502c60218013016103868bd804281b3253c02140d79fce010a06ac1470085033e8138042819b229c02140cb912e010a064c8f9008502960528042818f423402140a98152010a02bc0570085015602a8042818b11cc02140c38026032a05bc0130ce102d61218042814f092c02140a380260f32050c013079d025600981e2809f013c021408d8026079a045c0130939020e05380428103028c021407982ea010a02ec161008500ce50e8a9b00ba2972016c0130cdd005eaea8042802b1d3c02140138086005c3e081d9008600cc00b8001002a01e400980b704660454188833b005a0b8201fc45706d213fc18340338086005c0008013016e08cc0ec831106760b8427f8e6d10c6200498880a0802f089401f80f70066005403f80170086005405b9439046500fe02180150c8601fc178803e80a728e40618a12802f010c00b811080735b5c02140338086004c046402d89fe30c200ac03903c1))) (q (ReplayFast.packedGroup 5 0x2ea008c2250022027c001c00d0002000c08180c30042029c0068001000601640ca80d5019e0d9c0628083014a0b1409f805d00360f5423183c925a6168ca2c85fd01ed008606b80cf001600cc06a80a7052e084409287ca8023001c112802d018a01ac00b801106e60084155811d009e0202010c00700020da409f805d24920c1a008c225002200b200bc06b01fe022a008c021000201ac00883a9023a0bba008c00d000201ac00180c300b2004436786e301f90046006838d000201ac00180c3006a0164010801722da1f5c8ac80290b4645f43d380370da21d5c008801b007a015ca2c80dd0816045c0314017801a45b43ec90b7000201ac00180c30e0e1e5c3c39645091e005c006802122da1f5c8ac8029000201ac00180c30b46441c01b8011007a015402b91230bba0fdc34b840b097a542c0304037a2da1f4c84c806b018a031c076813f299a0c6c08e82fe806b01ac086402d844a0084013c07f015e0b82012c007004601b419a401f81a20bcc518400d804a00340358001003e1da4433802701862b2a013c06b06761d1c0ec4025800e0034002808b0ed20a9c01183a300e2001c01880bb026e28cc033802e801b001c00683730116009c1bb8207003e1da453b803300590036013808b001a103401a8111004a0e7a01ac00d00020ea400f8769006600b421b874715964424b1897e303f500363858027001a00d401b82a70e16022c3b485892972008c1d180e7008a34d427c8069079100de04583672972077201ac08b0af613cc15380230746039c69a400d804e0004385801f011600cc010802b001a0d9c0258344801b00349144033802a006c070400d804215ec385808b114622948b288cd10e61d6c8e684132e5e00343a38108804f007c867810c803f007c51f8769018500962c481c4803f00ec00f80370116084c20d839b004a088408981e0804b001c01b801f042604f409d805d083601ac01380350402022c041843f004a03bc17d95a5108e210c3ed890323760d9c1668412803f001c01b801f018a00cc09d813d00ba00fe05380828067007c19e800b8016038200fc769006a0434016803f01820d24019801e807f1da40168097000e1da406f4037800e022c3b4800501120844078841b0e7e00b41cd80370002035c01f803b0182281c5028b9703462f0c2bd8065075259c41a2403b800e079201bc007000a1da40594035800e08040458769009e00dc002821101c2106c39f802d03ca0e6c3878021006900de0038023009e08043b48037007600040138072806f080402d80270042001c3b48047004607740798323010a13cc3ec90bb2f1a42dc38582450a42) (q (ReplayFast.packedGroup 4 0x5c011802b00320844170800b002e008c08b80ad00fa00ac04583d50082047c3e487cf1002003c8bc925f036609b412f4019802a024c00b8023062a048417f40158016003400b80930006001408682110ae6113c08c801d006203a40538015023602ac01c801b036e06e404e83410a1a02a4071869d027e156c2b28193102a200400c80d90609007600b80e70045005e001800104490046001800100fe010c00580030002022c008801f009a0e7a009c021026e002c519800301ca000404a8a13076e28c2001c06f000600140f08003002301ac0134003801a040c0868003089e0072001c00d0016000c0088103018a00ec00983cb0092029c08b802b01ce06640528817007a584a009c00d0016004408180170245000e0068103014e00440628003002a006c05240038016022c0ed820104c2209498580028023003402881028017002c03580050022008c00980110046007e073924f0fae4564014808b03b601d402f400b801a004404583990836008c0868a9f0016034c1e3400b801a002c01880c50205002e006801101160e6420d810d153e00b408180070022062404583990836043454f801f026e00fc087800a803f007c008936d0045007e00880230312007a016c0070022008c0c4838d0b2e008409b8053003f007c0174021800e) (ReplayFast.packedGroup 1 0xd000e000c0008011002e008c00e800500260f1a002c0170046022c002810d0016106c00480050229002e00a8017004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41053 : (runProg 6 (evenMask 217) (s41053,get4 s41053 0) p41053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h14 h18 h38 h52 h56 h72 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R Z7664 u104 104),(R u1 Z3 1)⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨Z1786,Z6018,Z1786,Z1786⟩,⟨(R u37 Z2706 37),Z6920,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3694,Z7836,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z4816 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6305,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z7066,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z634,Z3886,Z634,Z634⟩,⟨Z1470,(R (R Z5174 u14 14) u56 56),Z1470,Z1470⟩,⟨(R u37 Z2294 37),(R Z6536 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3144 121),(R (R Z7318 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z773,Z4352,Z773,Z773⟩,⟨(R u91 Z1591 91),(R Z5604 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2444,(R Z6770 u99 99),Z2444,Z2444⟩,⟨(R Z3288 u56 56),Z7476,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R Z7703 u99 99),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z4742 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1840 u44 44),(R Z6068 u99 99),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2771,(R (R Z6947 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3746,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2145 108),(R (R Z6354 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,(R (R Z4024 u8 8) u72 72),Z699,Z699⟩,⟨Z1509,Z5272,Z1509,Z1509⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6582 u99 99),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3193,(R Z7369 u99 99),Z3193,Z3193⟩⟩,⟨⟨Z815,Z4504,Z815,Z815⟩,⟨Z1625,Z5774,Z1625,Z1625⟩,⟨Z2477,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2477,Z2477⟩,⟨Z3308,(R (R Z7512 u18 18) u82 82),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7754,(R u1 Z92 1)⟩,⟨Z1184,(R (R (R Z4765 u8 8) u14 14) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1896 101),Z6122,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2805,Z6990,Z2805,Z2805⟩⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z3813,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u91 Z1387 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),(R (R Z6378 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),(R Z7128 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z726,(R Z4107 u56 56),Z726,Z726⟩,⟨Z1536,(R Z5399 u56 56),Z1536,Z1536⟩,⟨Z2381,(R Z6625 u104 104),Z2381,Z2381⟩,⟨Z3209,(R (R Z7406 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4572,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R Z5847 u56 56),Z1650,Z1650⟩,⟨Z2584,(R Z6840 u104 104),Z2584,Z2584⟩,⟨Z3341,(R (R (R Z7533 u18 18) u82 82) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3642,(R Z7790 u99 99),(R Z163 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4792 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z6245,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2857,(R Z7014 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u27 Z1403 27),(R (R Z5084 u14 14) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),(R Z6463 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3094 108),Z7158,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z752,Z4228,Z752,Z752⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨Z2418,(R Z6723 u104 104),Z2418,Z2418⟩,⟨Z3259,Z7447,Z3259,Z3259⟩⟩,⟨⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R Z1733 u38 38),Z5966,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2646 u99 99),Z6871,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3384,(R (R Z7560 u18 18) u82 82),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7679,(R u1 Z9 1)⟩,⟨Z1115,(R Z4716 u56 56),Z1115,Z1115⟩,⟨Z1791,Z6038,Z1791,Z1791⟩,⟨(R u101 Z2729 101),Z6926,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4827 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2100 121),(R Z6316 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),Z7072,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z643 u14 14),(R (R (R Z3980 u8 8) u14 14) u72 72),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u85 Z1481 85),(R Z5184 u14 14),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2310 101),Z6550,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3166,(R Z7335 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z777,Z4424,Z777,Z777⟩,⟨(R u91 Z1598 91),(R Z5659 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,(R (R Z6779 u18 18) u82 82),Z2451,Z2451⟩,⟨Z3294,Z7481,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7725,(R u1 Z36 1)⟩,⟨Z1168,(R (R Z4748 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1879 37),Z6078,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R (R (R Z6951 u18 18) u82 82) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3752,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1368 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2157 108),(R (R Z6360 u18 18) u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2952 57),(R (R Z7093 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,(R (R (R Z4035 u8 8) u56 56) u72 72),Z706,Z706⟩,⟨Z1518,(R Z5309 u56 56),Z1518,Z1518⟩,⟨Z2361,(R Z6596 u99 99),Z2361,Z2361⟩,⟨Z3197,(R Z7375 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z825 u72 72),Z4524,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1629,(R Z5779 u56 56),Z1629,Z1629⟩,⟨(R u57 Z2499 57),(R (R Z6804 u18 18) u82 82),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3314,(R (R Z7517 u18 18) u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7761,(R u1 Z103 1)⟩,⟨(R u85 Z1189 85),(R (R Z4773 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6134 u99 99),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),Z6996,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3818,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),(R (R Z6390 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7135,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z732,Z4120,Z732,Z732⟩,⟨Z1540,(R Z5408 u56 56),Z1540,Z1540⟩,⟨Z2392,Z6654,Z2392,Z2392⟩,⟨Z3231,Z7424,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z977 91),Z4588,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z5854,Z1654,Z1654⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6848 u99 99) u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3352,(R (R (R Z7538 u18 18) u82 82) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z182,Z3651,(R Z7803 u104 104),Z182⟩,⟨Z1232,(R (R Z4801 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1972 37),(R Z6261 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,Z7025,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z577 10),Z3866,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1423 91),(R (R Z5098 u14 14) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z6486,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),Z7172,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z757,Z4264,Z757,Z757⟩,⟨(R u27 Z1560 27),(R Z5495 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2428,Z6729,Z2428,Z2428⟩,⟨Z3264,(R (R Z7453 u99 99) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4664,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1752,Z5985,Z1752,Z1752⟩,⟨(R u52 Z2655 52),Z6881,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3390,(R Z7643 u99 99),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z7688 u99 99),(R u65 Z19 65)⟩,⟨(R u85 Z1129 85),Z4732,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1822,(R (R Z6047 u18 18) u82 82),Z1822,Z1822⟩,⟨(R u101 Z2738 101),(R (R Z6932 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3716,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4836 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2122,(R Z6320 u104 104),Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z7077,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,(R (R Z3996 u8 8) u72 72),Z654,Z654⟩,⟨(R u85 Z1488 85),(R Z5191 u14 14),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2317 101),Z6564,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3175,(R Z7354 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z796,Z4444,Z796,Z796⟩,⟨Z1614,(R Z5713 u56 56),Z1614,Z1614⟩,⟨(R u108 Z2462 108),(R Z6784 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3298,(R (R Z7502 u18 18) u82 82),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7738 u99 99),(R u1 Z42 1)⟩,⟨(R u85 Z1175 85),(R (R (R Z4756 u8 8) u14 14) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1885 37),Z6096,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2792,(R (R Z6957 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z417 1),Z3760,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1378 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,(R (R (R Z6365 u18 18) u82 82) u99 99),Z2181,Z2181⟩,⟨(R u121 Z2973 121),(R Z7110 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z713,(R (R Z4048 u8 8) u72 72),Z713,Z713⟩,⟨(R Z1525 u14 14),(R Z5369 u56 56),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2371,(R Z6610 u104 104),Z2371,Z2371⟩,⟨Z3201,Z7389,Z3201,Z3201⟩⟩,⟨⟨(R Z829 u72 72),(R Z4539 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1640,(R Z5783 u56 56),Z1640,Z1640⟩,⟨(R u121 Z2529 121),Z6824,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3319,(R (R (R Z7522 u18 18) u82 82) u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7774 u99 99) u104 104),(R u65 Z116 65)⟩,⟨Z1199,(R (R Z4778 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1939 101),(R Z6140 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,(R Z7003 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z3830,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R Z4962 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R (R Z6396 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7142 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z738,(R Z4152 u14 14),Z738,Z738⟩,⟨Z1545,(R Z5414 u56 56),Z1545,Z1545⟩,⟨Z2401,Z6665,Z2401,Z2401⟩,⟨Z3239,Z7429,Z3239,Z3239⟩⟩,⟨⟨Z985,(R Z4608 u56 56),Z985,Z985⟩,⟨Z1658,(R Z5865 u56 56),Z1658,Z1658⟩,⟨(R u52 Z2595 52),(R Z6854 u99 99),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3359,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3665,(R Z7809 u104 104),(R Z190 u72 72)⟩,⟨Z1240,(R (R Z4806 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u101 Z1999 101),Z6270,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7030,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3875,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1427 91),(R Z5141 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,(R Z6497 u99 99),Z2276,Z2276⟩,⟨(R u57 Z3118 57),(R (R Z7308 u18 18) u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4284,Z761,Z761⟩,⟨(R u27 Z1570 27),(R Z5504 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2432,Z6736,Z2432,Z2432⟩,⟨Z3270,(R Z7459 u99 99),Z3270,Z3270⟩⟩,⟨⟨(R u85 Z1072 85),(R Z4680 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1759,(R Z5996 u99 99),Z1759,Z1759⟩,⟨(R u52 Z2662 52),Z6890,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3417,Z7650,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7697 u99 99) u104 104),(R u65 Z25 65)⟩,⟨Z1136,(R (R Z4738 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u52 Z1830 52),Z6060,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6940,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3724,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z4847 u8 8) u72 72),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u10 Z2136 10),Z6340,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2943 121),(R (R Z7083 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4012 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1501,Z5216,Z1501,Z1501⟩,⟨Z2329,(R (R Z6572 u99 99) u104 104),Z2329,Z2329⟩,⟨Z3181,(R Z7364 u99 99),Z3181,Z3181⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4464,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1620,(R Z5749 u56 56),Z1620,Z1620⟩,⟨(R u108 Z2468 108),(R (R Z6794 u18 18) u82 82),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3303,(R (R Z7507 u18 18) u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7743 u104 104),(R u65 Z68 65)⟩,⟨Z1180,(R (R (R Z4761 u8 8) u14 14) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1891 101),Z6110,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,(R Z6974 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u10 Z473 10),Z3799,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u91 Z1382 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),Z7118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4080,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1529,Z5377,Z1529,Z1529⟩,⟨Z2377,(R Z6619 u104 104),Z2377,Z2377⟩,⟨Z3205,(R (R Z7401 u18 18) u82 82),Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4552,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1646,Z5805,Z1646,Z1646⟩,⟨(R u52 Z2552 52),(R Z6830 u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3327,(R (R Z7528 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3635,(R Z7785 u99 99),(R Z139 u99 99)⟩,⟨Z1206,(R (R Z4786 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1958,Z6233,Z1958,Z1958⟩,⟨Z2853,(R Z7008 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),(R Z5072 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R Z6457 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u52 Z3070 52),(R Z7147 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z747,(R Z4168 u14 14),Z747,Z747⟩,⟨Z1549,Z5459,Z1549,Z1549⟩,⟨Z2411,Z6688,Z2411,Z2411⟩,⟨Z3247,(R Z7435 u99 99),Z3247,Z3247⟩⟩,⟨⟨(R u52 Z1007 52),(R Z4636 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5910,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6860 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3376,(R (R Z7555 u18 18) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3689,(R Z7816 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1249,(R (R Z4810 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6294 u18 18) u82 82),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2918 57),(R Z7059 u99 99),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 Z610 108),Z3881,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1446,(R Z5152 u14 14),Z1446,Z1446⟩,⟨(R u37 Z2285 37),Z6513,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,(R Z4300 u56 56),Z768,Z768⟩,⟨(R u91 Z1584 91),(R Z5528 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6743,Z2437,Z2437⟩,⟨Z3277,(R Z7465 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z4693 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1763,(R Z6000 u104 104),Z1763,Z1763⟩,⟨(R (R u52 Z2672 52) u56 56),Z6895,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3436,(R Z7657 u99 99),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7665 u104 104),(R u1 Z5 1)⟩,⟨Z1109,(R Z4712 u56 56),Z1109,Z1109⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨(R u37 Z2708 37),Z6922,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3696,Z7846,(R (R Z270 u8 8) u38 38)⟩,⟨Z1254,(R (R Z4820 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z6310,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R (R Z7068 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z639 u14 14),Z3888,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u85 Z1475 85),(R Z5176 u14 14),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2296 37),(R Z6538 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),(R (R Z7319 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z774,Z4360,Z774,Z774⟩,⟨(R u91 Z1592 91),Z5612,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2445,(R Z6771 u104 104),Z2445,Z2445⟩,⟨(R Z3289 u56 56),Z7477,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R Z7704 u99 99),(R u65 Z33 65)⟩,⟨Z1155,(R (R Z4743 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u108 Z1859 108),(R Z6070 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6948 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3747,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1363 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2148,(R (R Z6356 u18 18) u82 82),Z2148,Z2148⟩,⟨(R u57 Z2949 57),(R (R Z7089 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z700,(R (R Z4028 u8 8) u72 72),Z700,Z700⟩,⟨Z1511,(R Z5294 u56 56),Z1511,Z1511⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6590 u99 99),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3194,(R Z7371 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z819,Z4512,Z819,Z819⟩,⟨Z1626,(R Z5775 u56 56),Z1626,Z1626⟩,⟨(R u108 Z2480 108),(R (R Z6800 u18 18) u82 82),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3310,(R (R (R Z7513 u18 18) u82 82) u99 99),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3599,Z7756,(R u1 Z99 1)⟩,⟨(R u85 Z1186 85),(R (R (R Z4766 u8 8) u14 14) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),Z6125,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z6992 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z3814,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,⟨(R u91 Z1388 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),(R (R Z6380 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),(R Z7129 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z728,(R Z4108 u56 56),Z728,Z728⟩,⟨Z1537,Z5403,Z1537,Z1537⟩,⟨Z2382,(R Z6626 u104 104),Z2382,Z2382⟩,⟨Z3210,(R (R Z7408 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z970 91),(R Z4576 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,(R Z5848 u56 56),Z1651,Z1651⟩,⟨(R Z2588 u116 116),Z6843,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3343,(R (R (R Z7534 u18 18) u82 82) u99 99),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3644,(R Z7794 u99 99),(R Z164 u8 8)⟩,⟨Z1228,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1228,Z1228⟩,⟨(R u37 Z1969 37),Z6249,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R Z7015 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z566 10),Z3861,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1404 27),(R Z5085 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),(R Z6464 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3097 108),Z7164,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z753,Z4231,Z753,Z753⟩,⟨(R u27 Z1554 27),Z5468,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2421,Z6725,Z2421,Z2421⟩,⟨Z3260,Z7448,Z3260,Z3260⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4657 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1734 u38 38),(R (R Z5973 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2649 52),Z6875,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,(R (R Z7564 u18 18) u82 82),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z7680,(R u1 Z11 1)⟩,⟨(R u85 Z1123 85),(R Z4720 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z6927,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3710,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4828 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6317 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R Z7073 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z644,(R (R Z3984 u8 8) u72 72),Z644,Z644⟩,⟨(R u85 Z1482 85),(R (R Z5187 u14 14) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2311 101),Z6552,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3172,Z7338,Z3172,Z3172⟩⟩,⟨⟨Z783,Z4428,Z783,Z783⟩,⟨Z1603,(R Z5668 u56 56),Z1603,Z1603⟩,⟨Z2455,Z6781,Z2455,Z2455⟩,⟨Z3295,Z7482,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3551,(R (R Z7733 u99 99) u104 104),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1169 u21 21),(R (R (R Z4751 u8 8) u14 14) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1880 37),Z6082,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6953 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨(R u27 Z1369 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2160,(R (R Z6361 u18 18) u82 82),Z2160,Z2160⟩,⟨(R u57 Z2953 57),Z7107,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,(R (R (R Z4036 u8 8) u56 56) u72 72),Z707,Z707⟩,⟨(R Z1521 u14 14),(R Z5323 u56 56),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2362,(R Z6605 u104 104),Z2362,Z2362⟩,⟨Z3198,(R Z7376 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z826,Z4528,Z826,Z826⟩,⟨Z1631,Z5780,Z1631,Z1631⟩,⟨(R u121 Z2516 121),(R (R Z6805 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3315,(R (R Z7519 u18 18) u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R Z7770 u99 99) u104 104),(R u1 Z104 1)⟩,⟨(R u85 Z1190 85),(R (R Z4774 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1936 101),(R Z6136 u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),Z6998,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),(R (R Z6392 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7137 u99 99) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,(R Z4128 u14 14),Z733,Z733⟩,⟨Z1541,Z5409,Z1541,Z1541⟩,⟨Z2394,Z6656,Z2394,Z2394⟩,⟨Z3233,(R Z7425 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,(R Z5857 u56 56),Z1655,Z1655⟩,⟨(R Z2592 u82 82),(R Z6850 u99 99),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3353,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z187,Z3656,(R Z7805 u104 104),Z187⟩,⟨Z1234,(R (R Z4803 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1973 37),(R Z6262 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2900,Z7026,Z2900,Z2900⟩⟩,⟨⟨(R u10 Z579 10),Z3868,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1424 91),(R Z5115 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z6488,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3110 57),(R (R Z7293 u18 18) u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z758,Z4272,Z758,Z758⟩,⟨(R u27 Z1564 27),(R Z5499 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,Z6732,Z2429,Z2429⟩,⟨Z3265,(R Z7455 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z1040 u116 116),Z4668,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1754,Z5986,Z1754,Z1754⟩,⟨(R u52 Z2656 52),Z6882,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3412,(R Z7644 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,Z7691,(R u65 Z21 65)⟩,⟨(R u85 Z1130 85),(R (R (R Z4733 u8 8) u14 14) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1824 52),(R (R Z6048 u18 18) u82 82),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2740 101),Z6936,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3718,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4837 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u10 Z2124 10),Z6325,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2940 121),Z7079,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,(R (R Z4000 u8 8) u72 72),Z656,Z656⟩,⟨(R u85 Z1493 85),(R Z5192 u14 14),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2320 101),(R (R Z6569 u99 99) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z7357,Z3178,Z3178⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4448,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1616,(R Z5734 u56 56),Z1616,Z1616⟩,⟨Z2464,(R Z6785 u104 104),Z2464,Z2464⟩,⟨Z3299,(R (R (R Z7503 u18 18) u82 82) u99 99),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3574,(R Z7739 u99 99),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1176 85),(R (R (R Z4757 u8 8) u14 14) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6098,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2794,(R (R Z6958 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3763,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R (R Z4871 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,(R (R (R Z6366 u18 18) u82 82) u99 99),Z2188,Z2188⟩,⟨(R u121 Z2974 121),Z7113,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z717,(R Z4052 u14 14),Z717,Z717⟩,⟨(R Z1526 u14 14),Z5373,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2374,(R Z6612 u104 104),Z2374,Z2374⟩,⟨Z3202,Z7390,Z3202,Z3202⟩⟩,⟨⟨Z830,(R Z4540 u56 56),Z830,Z830⟩,⟨Z1641,(R Z5784 u56 56),Z1641,Z1641⟩,⟨Z2537,Z6826,Z2537,Z2537⟩,⟨Z3321,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7775 u99 99) u104 104),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z4783 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1940 101),Z6145,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,(R Z7004 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R Z5038 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6452,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7143 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,(R Z4156 u14 14),Z739,Z739⟩,⟨Z1546,Z5438,Z1546,Z1546⟩,⟨Z2404,Z6666,Z2404,Z2404⟩,⟨Z3240,Z7431,Z3240,Z3240⟩⟩,⟨⟨Z989,Z4616,Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5869 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2597 52),(R Z6855 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3372,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z191,Z3666,(R Z7810 u104 104),Z191⟩,⟨Z1242,(R (R Z4807 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u101 Z2000 101),Z6272,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2909 u104 104),(R (R Z7054 u18 18) u82 82),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u108 Z600 108),Z3876,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1428 91),(R (R Z5144 u14 14) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),(R Z6498 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3123 57),(R (R Z7309 u18 18) u82 82),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨(R u27 Z1571 27),Z5506,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2433,Z6737,Z2433,Z2433⟩,⟨Z3271,(R Z7460 u99 99),Z3271,Z3271⟩⟩,⟨⟨(R u85 Z1073 85),Z4684,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1760,(R Z5997 u104 104),Z1760,Z1760⟩,⟨(R u52 Z2663 52),Z6891,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3420,(R (R Z7652 u99 99) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,(R Z7699 u99 99),(R u65 Z26 65)⟩,⟨Z1137,(R (R Z4739 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨(R Z323 u8 8),Z3742,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1355 u82 82),(R (R Z4849 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u10 Z2137 10),Z6344,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2944 121),(R (R Z7084 u18 18) u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4016 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,(R Z5231 u56 56),Z1504,Z1504⟩,⟨Z2332,(R Z6577 u99 99),Z2332,Z2332⟩,⟨Z3186,(R Z7365 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z804,Z4468,Z804,Z804⟩,⟨Z1621,Z5769,Z1621,Z1621⟩,⟨Z2471,(R (R Z6795 u18 18) u82 82),Z2471,Z2471⟩,⟨Z3304,(R (R Z7509 u18 18) u82 82),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3589,(R Z7745 u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z1181,(R (R (R Z4762 u8 8) u14 14) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1892 101),(R (R Z6113 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,Z6977,Z2802,Z2802⟩⟩,⟨⟨(R u10 Z474 10),Z3809,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u91 Z1383 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),(R Z7119 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4084,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1530,(R Z5378 u56 56),Z1530,Z1530⟩,⟨Z2378,(R Z6620 u104 104),Z2378,Z2378⟩,⟨Z3206,(R (R (R Z7402 u18 18) u82 82) u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,(R Z5813 u56 56),Z1647,Z1647⟩,⟨(R u52 Z2553 52),Z6834,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3331,(R (R Z7529 u18 18) u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7786 u99 99),Z141⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4787 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),(R (R Z6237 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2854,(R Z7010 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R Z5078 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),(R Z6458 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R Z7149 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z749,(R (R Z4176 u14 14) u56 56),Z749,Z749⟩,⟨Z1550,(R Z5460 u56 56),Z1550,Z1550⟩,⟨Z2412,Z6715,Z2412,Z2412⟩,⟨Z3251,Z7442,Z3251,Z3251⟩⟩,⟨⟨(R u52 Z1008 52),Z4640,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5923 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2642 u116 116),(R Z6861 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3378,(R (R Z7556 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3690,(R Z7817 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1250 u72 72),(R (R Z4811 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6295 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2925 57),(R Z7060 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 Z611 108),Z3882,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,(R (R Z5153 u14 14) u56 56),Z1447,Z1447⟩,⟨(R u37 Z2287 37),Z6524,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),(R (R Z7314 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4304,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5545,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3280,(R Z7466 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4696 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1772,Z6005,Z1772,Z1772⟩,⟨(R (R u52 Z2673 52) u56 56),Z6898,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3437,(R Z7658 u99 99),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,Z7673,(R u1 Z7 1)⟩,⟨Z1110,(R Z4713 u56 56),Z1110,Z1110⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨(R u37 Z2714 37),(R Z6923 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3706,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2086,(R Z6313 u99 99),Z2086,Z2086⟩,⟨(R u121 Z2933 121),Z7070,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z640 u14 14),Z3891,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1476,(R Z5178 u14 14),Z1476,Z1476⟩,⟨(R u101 Z2304 101),(R Z6540 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,Z7333,Z3155,Z3155⟩⟩,⟨⟨Z775,Z4412,Z775,Z775⟩,⟨(R u91 Z1596 91),(R Z5649 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,Z6773,Z2449,Z2449⟩,⟨Z3291,Z7478,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R Z7707 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z1157,(R (R Z4744 u8 8) u72 72),Z1157,Z1157⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6071 u104 104),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6949 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3749,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1365 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2154 108),(R (R Z6357 u18 18) u82 82),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2950 57),(R (R Z7090 u18 18) u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z701,(R (R Z4032 u8 8) u72 72),Z701,Z701⟩,⟨Z1513,Z5297,Z1513,Z1513⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6592 u99 99),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3195,(R Z7372 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z822,Z4516,Z822,Z822⟩,⟨Z1627,Z5776,Z1627,Z1627⟩,⟨(R Z2485 u104 104),(R (R Z6801 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3311,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,Z7757,(R u1 Z100 1)⟩,⟨(R u85 Z1187 85),(R (R (R Z4767 u8 8) u14 14) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1899 101),Z6130,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,(R Z6993 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z518 27),Z3816,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),(R (R Z6382 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2998,Z7132,Z2998,Z2998⟩⟩,⟨⟨Z729,Z4112,Z729,Z729⟩,⟨Z1538,(R Z5404 u56 56),Z1538,Z1538⟩,⟨Z2388,(R Z6627 u104 104),Z2388,Z2388⟩,⟨Z3211,(R (R Z7409 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z971 91),Z4580,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R Z5849 u56 56),Z1652,Z1652⟩,⟨(R (R Z2589 u82 82) u116 116),Z6845,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3345,(R (R (R Z7536 u18 18) u82 82) u99 99),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3645,(R Z7795 u99 99),(R Z166 u8 8)⟩,⟨Z1229,(R (R Z4797 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1970 37),Z6254,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2887,Z7022,Z2887,Z2887⟩⟩,⟨⟨(R u10 Z567 10),Z3863,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1421 91),(R Z5092 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z6469,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3100 u116 116),Z7165,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z754,Z4252,Z754,Z754⟩,⟨(R u27 Z1558 27),(R Z5469 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,Z6726,Z2424,Z2424⟩,⟨Z3262,Z7450,Z3262,Z3262⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z4659 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1735 u38 38),(R (R Z5974 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2650 52),Z6876,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3386,(R (R Z7565 u18 18) u82 82),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,Z7685,(R u1 Z16 1)⟩,⟨(R u85 Z1124 85),Z4724,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1819,(R (R Z6045 u18 18) u82 82),Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z6929,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3713,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4833 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2112,(R Z6318 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2937 121),(R Z7074 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,(R (R Z3988 u8 8) u72 72),Z645,Z645⟩,⟨Z1483,(R (R Z5188 u14 14) u56 56),Z1483,Z1483⟩,⟨(R u101 Z2313 101),Z6558,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3173,(R Z7344 u99 99),Z3173,Z3173⟩⟩,⟨⟨Z784,Z4432,Z784,Z784⟩,⟨Z1606,(R Z5689 u56 56),Z1606,Z1606⟩,⟨(R Z2458 u44 44),Z6782,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3296,Z7486,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R Z7735 u99 99),(R u1 Z39 1)⟩,⟨(R Z1170 u21 21),(R (R (R Z4752 u8 8) u14 14) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1881 37),Z6090,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2781,(R (R Z6954 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3757,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1372 27),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2168 u74 74),(R (R Z6362 u18 18) u82 82),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2954 57),Z7108,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z711,(R (R Z4040 u8 8) u72 72),Z711,Z711⟩,⟨(R Z1523 u14 14),(R Z5348 u56 56),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2365,(R Z6606 u104 104),Z2365,Z2365⟩,⟨Z3199,Z7385,Z3199,Z3199⟩⟩,⟨⟨(R Z827 u72 72),Z4532,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1634,Z5781,Z1634,Z1634⟩,⟨(R u121 Z2519 121),Z6819,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3316,(R (R Z7520 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z113,Z3615,(R (R Z7771 u99 99) u104 104),Z113⟩,⟨Z1193,(R (R Z4776 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1937 101),(R Z6137 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),Z6999,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R (R Z4917 u14 14) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R (R Z6393 u18 18) u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7139 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z734,(R Z4140 u14 14),Z734,Z734⟩,⟨Z1542,(R Z5412 u56 56),Z1542,Z1542⟩,⟨Z2395,Z6662,Z2395,Z2395⟩,⟨Z3234,(R Z7426 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z980 91),Z4600,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1656,(R Z5859 u56 56),Z1656,Z1656⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6851 u99 99),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3355,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3661,(R Z7806 u104 104),(R Z188 u72 72)⟩,⟨Z1236,(R (R Z4804 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z1974 37),(R Z6264 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7028,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3873,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1425 91),(R Z5125 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6489,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3112 57),(R Z7298 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z759,Z4276,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5500,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6733,Z2430,Z2430⟩,⟨Z3267,(R Z7456 u99 99),Z3267,Z3267⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4672,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1755,Z5990,Z1755,Z1755⟩,⟨(R u52 Z2657 52),(R (R Z6887 u18 18) u82 82),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3413,Z7647,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z7695,(R u65 Z22 65)⟩,⟨(R u85 Z1131 85),(R (R Z4734 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1825,Z6057,Z1825,Z1825⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6937 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R u10 Z1319 10),(R (R Z4838 u8 8) u72 72),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u10 Z2126 10),Z6328,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2941 121),Z7080,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,(R (R Z4004 u8 8) u72 72),Z660,Z660⟩,⟨Z1496,Z5198,Z1496,Z1496⟩,⟨(R u101 Z2322 101),(R (R Z6570 u99 99) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3179,Z7359,Z3179,Z3179⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4456 u56 56),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1617,(R Z5747 u56 56),Z1617,Z1617⟩,⟨Z2465,Z6788,Z2465,Z2465⟩,⟨Z3300,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R Z7740 u99 99),(R u65 Z62 65)⟩,⟨(R u85 Z1177 85),(R (R (R Z4758 u8 8) u14 14) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1889 101),Z6105,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z6972,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),(R (R (R Z6368 u18 18) u82 82) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),Z7115,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4060,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1527,Z5375,Z1527,Z1527⟩,⟨Z2375,(R Z6617 u104 104),Z2375,Z2375⟩,⟨Z3203,(R (R Z7399 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4544,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1642,(R Z5785 u56 56),Z1642,Z1642⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,⟨Z3322,(R (R Z7525 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7782 u99 99),(R u65 Z125 65)⟩,⟨Z1202,(R (R Z4784 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1941 101),Z6149,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2841,(R Z7006 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z5053 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6454,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7144 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z742,(R Z4160 u14 14),Z742,Z742⟩,⟨Z1547,(R Z5439 u56 56),Z1547,Z1547⟩,⟨Z2406,Z6668,Z2406,Z2406⟩,⟨Z3245,Z7432,Z3245,Z3245⟩⟩,⟨⟨Z995,Z4620,Z995,Z995⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5870 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2600 52),(R Z6857 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3373,(R (R Z7552 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3668,(R Z7811 u104 104),(R Z192 u72 72)⟩,⟨Z1245,(R (R Z4808 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R Z2009 u99 99) u104 104),Z6286,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7056,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z608,Z3879,Z608,Z608⟩,⟨(R u91 Z1429 91),(R Z5146 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2281 37),(R Z6500 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3132 121),(R (R Z7310 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4292,Z765,Z765⟩,⟨(R u27 Z1572 27),Z5507,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,Z6738,Z2434,Z2434⟩,⟨Z3274,(R Z7462 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u85 Z1083 85),Z4688,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1761,(R Z5998 u104 104),Z1761,Z1761⟩,⟨(R u52 Z2667 52),(R Z6892 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3432,(R Z7654 u99 99),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,(R Z7700 u99 99),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z4740 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u52 Z1834 52),(R Z6065 u99 99),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2760,Z6944,Z2760,Z2760⟩⟩,⟨⟨(R Z324 u8 8),Z3743,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1356 u74 74),(R (R Z4852 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2138 u44 44),Z6345,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7085 u18 18) u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4020 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1505,Z5261,Z1505,Z1505⟩,⟨Z2341,(R Z6578 u99 99),Z2341,Z2341⟩,⟨Z3187,(R Z7367 u99 99),Z3187,Z3187⟩⟩,⟨⟨Z806,Z4484,Z806,Z806⟩,⟨Z1622,(R Z5770 u56 56),Z1622,Z1622⟩,⟨(R u108 Z2473 108),(R (R Z6796 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3305,(R (R Z7510 u18 18) u82 82),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z7746 u104 104),Z88⟩,⟨Z1182,(R (R (R Z4763 u8 8) u14 14) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1894 101),(R (R Z6114 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2803,Z6982,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z475 10),Z3810,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1384 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2222 u99 99),(R (R (R Z6372 u18 18) u82 82) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),(R Z7120 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4096,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1534,Z5379,Z1534,Z1534⟩,⟨Z2379,(R Z6622 u104 104),Z2379,Z2379⟩,⟨Z3207,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z954 27),Z4564,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,(R Z5819 u56 56),Z1648,Z1648⟩,⟨(R u52 Z2555 52),Z6837,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3337,(R (R Z7530 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3639,(R Z7788 u99 99),Z161⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4788 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),(R (R Z6238 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2855,(R Z7011 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),(R Z5082 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),(R Z6461 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3090 108),(R Z7150 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z750,(R Z4183 u14 14),Z750,Z750⟩,⟨Z1551,Z5461,Z1551,Z1551⟩,⟨Z2414,(R (R Z6717 u18 18) u82 82),Z2414,Z2414⟩,⟨Z3257,(R Z7444 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u52 Z1009 52),Z4648,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6862 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3380,(R (R Z7558 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3691,Z7834,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1251 u72 72),(R (R Z4812 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6296 u18 18) u82 82),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z7062,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z612 u74 74),Z3883,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1468 u21 21),(R (R Z5161 u14 14) u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2290 37),(R Z6533 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R (R Z7315 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z771,Z4308,Z771,Z771⟩,⟨(R u91 Z1586 91),(R Z5568 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z6746,Z2439,Z2439⟩,⟨Z3283,(R Z7467 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4700,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,⟨Z3439,(R Z7661 u104 104),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3449,Z7675,(R u1 Z8 1)⟩,⟨Z1111,(R Z4715 u56 56),Z1111,Z1111⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R Z2722 u21 21),(R Z6924 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3707,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4826 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),(R Z6314 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z7071,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z642 u14 14),(R (R Z3976 u8 8) u72 72),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1477,(R Z5180 u14 14),Z1477,Z1477⟩,⟨(R u101 Z2307 101),Z6546,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R Z7334 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z776,Z4416,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5658,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2450,Z6774,Z2450,Z2450⟩,⟨Z3292,Z7480,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7710 u104 104),Z35⟩,⟨Z1158,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1878 37),(R Z6072 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z6950 u18 18) u82 82) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3750,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1367 27),(R (R Z4860 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2155 108),(R (R Z6358 u18 18) u82 82),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2951 57),(R (R Z7092 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,(R (R (R Z4033 u8 8) u56 56) u72 72),Z705,Z705⟩,⟨Z1515,(R Z5299 u56 56),Z1515,Z1515⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6594 u99 99),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3196,(R Z7374 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z824 u72 72),Z4520,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1628,Z5778,Z1628,Z1628⟩,⟨(R u57 Z2493 57),(R (R Z6803 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3313,(R (R Z7516 u18 18) u82 82),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,Z7760,(R u1 Z101 1)⟩,⟨(R u85 Z1188 85),(R (R Z4768 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1901 101),(R Z6133 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6995,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z522 27),Z3817,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),(R (R Z6384 u18 18) u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7134,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z731,Z4116,Z731,Z731⟩,⟨Z1539,Z5405,Z1539,Z1539⟩,⟨Z2389,(R Z6628 u104 104),Z2389,Z2389⟩,⟨Z3219,(R (R Z7410 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z973 91),Z4584,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,(R Z5853 u56 56),Z1653,Z1653⟩,⟨(R (R Z2590 u82 82) u116 116),Z6846,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3351,(R (R (R Z7537 u18 18) u82 82) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3649,(R Z7796 u99 99),(R Z167 u8 8)⟩,⟨Z1231,(R (R Z4800 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u37 Z1971 37),(R Z6258 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2889,Z7024,Z2889,Z2889⟩⟩,⟨⟨(R u10 Z576 10),Z3864,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1422 91),(R Z5095 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6473,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3105,Z7170,Z3105,Z3105⟩⟩,⟨⟨Z755,Z4256,Z755,Z755⟩,⟨(R u27 Z1559 27),(R Z5484 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z6728,Z2427,Z2427⟩,⟨Z3263,Z7451,Z3263,Z3263⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z4660 u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1737 u38 38),(R (R Z5975 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2651 52),Z6877,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3388,Z7641,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7687,(R u1 Z18 1)⟩,⟨(R u85 Z1125 85),Z4728,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u52 Z1821 52),(R (R Z6046 u18 18) u82 82),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6930,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3715,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2117,(R Z6319 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2938 121),Z7076,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z647,(R (R Z3991 u8 8) u72 72),Z647,Z647⟩,⟨(R u85 Z1487 85),(R (R Z5189 u14 14) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2316 101),Z6562,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3174,(R Z7353 u99 99),Z3174,Z3174⟩⟩,⟨⟨Z787,Z4440,Z787,Z787⟩,⟨Z1608,Z5712,Z1608,Z1608⟩,⟨(R Z2460 u44 44),Z6783,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3297,(R (R Z7501 u18 18) u82 82),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3570,(R Z7736 u99 99),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1174 u21 21),(R (R (R Z4753 u8 8) u14 14) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1883 37),Z6094,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2790,(R (R Z6956 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3758,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1377 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R (R Z6364 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u57 Z2956 57),(R Z7109 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z712,(R (R Z4044 u8 8) u72 72),Z712,Z712⟩,⟨(R Z1524 u14 14),(R Z5359 u56 56),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2368,(R Z6608 u104 104),Z2368,Z2368⟩,⟨Z3200,Z7386,Z3200,Z3200⟩⟩,⟨⟨(R Z828 u72 72),Z4536,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,Z5782,Z1635,Z1635⟩,⟨(R u121 Z2523 121),(R Z6821 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3317,(R (R Z7521 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7773 u99 99) u104 104),(R u65 Z115 65)⟩,⟨Z1194,(R (R Z4777 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1938 101),(R Z6138 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2831 u56 56),(R (R Z7001 u99 99) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3825,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R Z4948 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R (R Z6394 u18 18) u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7140 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z735,(R Z4148 u14 14),Z735,Z735⟩,⟨Z1543,(R Z5413 u56 56),Z1543,Z1543⟩,⟨Z2398,Z6664,Z2398,Z2398⟩,⟨Z3236,Z7428,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z982 91),Z4604,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,(R Z5863 u56 56),Z1657,Z1657⟩,⟨Z2594,(R Z6853 u99 99),Z2594,Z2594⟩,⟨Z3357,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3663,(R Z7807 u104 104),(R Z189 u72 72)⟩,⟨Z1238,(R (R Z4805 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u101 Z1998 101),Z6269,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2907 u116 116),Z7029,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,⟨(R u91 Z1426 91),(R Z5136 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z6494,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3117 57),(R Z7299 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z760,Z4280,Z760,Z760⟩,⟨(R u27 Z1566 27),Z5502,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,(R (R Z6734 u18 18) u82 82),Z2431,Z2431⟩,⟨Z3268,(R Z7458 u99 99),Z3268,Z3268⟩⟩,⟨⟨(R u85 Z1070 85),Z4676,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1758,(R Z5994 u99 99),Z1758,Z1758⟩,⟨(R u52 Z2661 52),Z6889,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3415,Z7649,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,Z7696,(R u65 Z23 65)⟩,⟨Z1135,(R (R Z4736 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u52 Z1828 52),Z6058,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6938 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3722,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1329 u18 18),(R (R (R Z4845 u8 8) u56 56) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u10 Z2135 10),Z6338,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2942 121),Z7081,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4008 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1500,(R Z5204 u56 56),Z1500,Z1500⟩,⟨Z2325,(R (R Z6571 u99 99) u104 104),Z2325,Z2325⟩,⟨Z3180,(R (R Z7362 u99 99) u104 104),Z3180,Z3180⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4460,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1618,(R Z5748 u56 56),Z1618,Z1618⟩,⟨(R u108 Z2467 108),Z6791,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3301,(R (R Z7506 u18 18) u82 82),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R Z7742 u104 104),(R u65 Z65 65)⟩,⟨(R u85 Z1178 85),(R (R (R Z4759 u8 8) u14 14) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1890 101),Z6109,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R Z6973 u99 99),Z2800,Z2800⟩⟩,⟨⟨(R Z455 u74 74),Z3794,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1381 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),(R (R (R Z6369 u18 18) u82 82) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),Z7116,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4076,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1528,Z5376,Z1528,Z1528⟩,⟨Z2376,(R Z6618 u104 104),Z2376,Z2376⟩,⟨Z3204,(R (R Z7400 u18 18) u82 82),Z3204,Z3204⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4548,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1645,(R Z5798 u56 56),Z1645,Z1645⟩,⟨(R u52 Z2544 52),Z6829,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3326,(R (R Z7526 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7784 u99 99),(R u65 Z126 65)⟩,⟨Z1203,(R (R Z4785 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1957 u104 104),Z6158,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2850,(R Z7007 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5062 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6456,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R Z7146 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z744,(R Z4164 u14 14),Z744,Z744⟩,⟨Z1548,Z5449,Z1548,Z1548⟩,⟨Z2407,Z6669,Z2407,Z2407⟩,⟨Z3246,Z7434,Z3246,Z3246⟩⟩,⟨⟨(R u52 Z999 52),Z4624,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5871 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2604 52),(R Z6858 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3375,(R (R Z7554 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3670,(R Z7815 u104 104),(R Z193 u72 72)⟩,⟨(R Z1248 u72 72),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2016,(R (R Z6293 u18 18) u82 82),Z2016,Z2016⟩,⟨(R (R Z2911 u104 104) u116 116),Z7058,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z609 108),Z3880,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1430 91),(R Z5147 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2284 37),Z6509,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7311 u18 18) u82 82) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,Z4296,Z766,Z766⟩,⟨(R u91 Z1580 91),Z5508,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6739 u99 99),Z2435,Z2435⟩,⟨Z3276,(R Z7463 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4692,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1762,(R Z5999 u104 104),Z1762,Z1762⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6893 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3434,(R Z7655 u99 99),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R Z7702 u99 99),(R u65 Z31 65)⟩,⟨(R Z1147 u82 82),(R (R Z4741 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u52 Z1837 52),(R Z6066 u99 99),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2762,Z6945,Z2762,Z2762⟩⟩,⟨⟨Z326,Z3745,Z326,Z326⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z4854 u8 8) u72 72),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2144 108),(R (R Z6353 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2946,(R (R (R Z7086 u18 18) u82 82) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4023 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,(R Z5264 u56 56),Z1507,Z1507⟩,⟨(R Z2350 u38 38),(R Z6580 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,(R Z7368 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z809,Z4488,Z809,Z809⟩,⟨Z1624,Z5773,Z1624,Z1624⟩,⟨(R u108 Z2474 108),(R (R (R Z6797 u18 18) u82 82) u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3307,(R (R Z7511 u18 18) u82 82),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7747 u104 104),(R u1 Z89 1)⟩,⟨Z1183,(R (R (R (R Z4764 u8 8) u14 14) u56 56) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1895 101),Z6121,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R Z6983 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z3811,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u91 Z1385 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R (R Z6377 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),Z7126,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,⟨Z1535,(R Z5393 u56 56),Z1535,Z1535⟩,⟨Z2380,(R Z6624 u104 104),Z2380,Z2380⟩,⟨Z3208,(R (R Z7405 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4568,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R Z5839 u56 56),Z1649,Z1649⟩,⟨Z2573,(R Z6839 u99 99),Z2573,Z2573⟩,⟨Z3339,(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z7789 u99 99),(R Z162 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4789 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),(R (R Z6240 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2856,(R Z7013 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨(R u27 Z1402 27),(R Z5083 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),(R Z6462 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3091,(R Z7151 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z751,(R Z4188 u14 14),Z751,Z751⟩,⟨Z1552,Z5462,Z1552,Z1552⟩,⟨Z2416,(R Z6722 u99 99),Z2416,Z2416⟩,⟨Z3258,(R Z7445 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z1021,Z4652,Z1021,Z1021⟩,⟨Z1726,Z5956,Z1726,Z1726⟩,⟨(R (R Z2645 u99 99) u116 116),Z6869,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3382,(R (R Z7559 u18 18) u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z247,Z3692,Z7835,Z247⟩,⟨(R Z1252 u72 72),(R (R Z4815 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6301,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z7063,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨(R Z1469 u21 21),(R Z5163 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2291 37),(R Z6534 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R Z7317 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z772,Z4312,Z772,Z772⟩,⟨(R u91 Z1590 91),Z5603,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,(R (R Z6765 u18 18) u82 82),Z2443,Z2443⟩,⟨(R Z3285 u56 56),Z7474,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4704,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1775,Z6010,Z1775,Z1775⟩,⟨(R u37 Z2703 37),(R (R Z6918 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3441,(R Z7662 u104 104),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41053 ok41053)
