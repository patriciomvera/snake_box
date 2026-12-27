import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265096207105371308084) (lf 57349) (lf 57349)) (lf 1433647) (lf 6778806307) (lf 3318163)) (node (node (lf 147336437276676) (lf 1212436) (lf 147336437276676) (lf 147336437276676)) (lf 139100905971885) (lf 7449976939) (lf 1144001176099864606)) (node (lf 828750302635262088) (lf 15906480269) (lf 7852564533) (lf 1135030264486920288)) (node (lf 123705863954589) (lf 16846135515) (lf 8389533761) (lf 138553498501216))) (node (node (node (lf 1204359) (lf 9150593984532266614870) (lf 1204359) (lf 1204359)) (lf 1098979476296204436) (lf 1099005867797004452) (lf 13087506460)) (node (node (lf 95668115988618) (lf 8707755003485306273824) (lf 95668115988618) (lf 95668115988618)) (lf 17114325167) (lf 9298240007368016167116) (lf 126456924831846)) (node (lf 6241361933) (lf 131956429430988) (lf 16712007864) (lf 1144052856904466556)) (node (lf 1351717) (lf 139103322218653) (lf 3326221) (lf 8855392002071987912728))) (node (node (node (lf 9463472261) (lf 127552476479496) (lf 9463472261) (lf 9463472261)) (lf 12953526425) (lf 1908841) (lf 15436636262)) (node (node (lf 99516071190675) (lf 1900648) (lf 99516071190675) (lf 99516071190675)) (lf 98531217821735768159698950) (lf 140203773452463) (lf 1144021519816441908)) (node (lf 121506572181645) (lf 6376054855) (lf 139105067049149) (lf 138549740404776)) (node (lf 15503532199) (lf 123710025162911) (lf 3227941) (lf 1144008873956327454))) (node (node (node (lf 13355835527) (lf 114358605185036) (lf 13355835527) (lf 13355835527)) (lf 68723570860085) (lf 66528037642281) (lf 1135014318682636312)) (node (node (lf 14429708439) (lf 127557308317776) (lf 14429708439) (lf 14429708439)) (lf 876635) (lf 132507192107217) (lf 1144021520621748288)) (node (lf 122606218043535) (lf 8120885273) (lf 140204511576254) (lf 123157785346106)) (node (lf 128105521160357) (lf 6510321745) (lf 3162443) (lf 1080969475228827712)))) (node (node (node (node (lf 155655) (lf 9298276011418640646208) (lf 155655) (lf 155655)) (lf 104465350049934) (lf 1876069) (lf 3309933)) (node (node (lf 774704907278172292) (lf 108861583835156) (lf 774704907278172292) (lf 774704907278172292)) (lf 9298023808194401697964) (lf 15906726115) (lf 963877533915988008)) (node (lf 1270064574955225106) (lf 6375989319) (lf 16712114357) (lf 1117018065000661092)) (node (lf 106113677893785) (lf 1810525) (lf 8120967233) (lf 136355548954736))) (node (node (node (lf 1597579) (lf 9150666049822886068324) (lf 1597579) (lf 1597579)) (lf 1515671) (lf 61029942616135) (lf 13087604776)) (node (node (lf 10134659219) (lf 103365099356196) (lf 10134659219) (lf 10134659219)) (lf 106115691421857) (lf 9298226494919463764140) (lf 139651064365182)) (node (lf 33537319477261) (lf 14430134419) (lf 16980598971) (lf 138548666662936)) (node (lf 99517413499043) (lf 9298167940976811344028) (lf 3227925) (lf 9150548914451132366872))) (node (node (node (lf 11074117765) (lf 5903624713299868942348) (lf 11074117765) (lf 11074117765)) (lf 16711622809) (lf 66528037642343) (lf 16644595832)) (node (node (lf 6641530511650192507012) (lf 108864268189756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 126457193447558) (lf 1144046262788341934) (lf 1116999922454822970)) (node (lf 990895282853224596) (lf 122060220809366) (lf 139104127525053) (lf 15033794656)) (node (lf 15503581351) (lf 1144037465621479638) (lf 3162411) (lf 8412670153098246389800))) (node (node (node (lf 1122313) (lf 129751768203276) (lf 1122313) (lf 1122313)) (lf 68723570810909) (lf 128108608659625) (lf 1008892087766876188)) (node (node (lf 1677893641) (lf 129757136912476) (lf 1677893641) (lf 1677893641)) (lf 1925325) (lf 132507124990160) (lf 1117009268907638868)) (node (lf 999903581619609750) (lf 991317) (lf 8523849825) (lf 123158187999296)) (node (lf 1044936279962468488) (lf 6510321697) (lf 3342667) (lf 1008922876307046484)))) (node (node (node (node (lf 548899) (lf 9371909876321398472788) (lf 548899) (lf 548899)) (lf 1071961176664227982) (lf 128108474425509) (lf 3342703)) (node (node (lf 7527046286980775231620) (lf 129752305074196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12953575611) (lf 1639378441399517284) (lf 1080971124227833896)) (node (lf 2214830101) (lf 6375989263) (lf 16443547861) (lf 1117019164512288870)) (node (lf 864779649745649816) (lf 68725718556701) (lf 3227907) (lf 139654620758136))) (node (node (node (lf 7158066364012550996100) (lf 76974940848136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 104465954029718) (lf 128108608413863) (lf 13087752250)) (node (node (lf 46731190542357) (lf 127554355527716) (lf 46731190542357) (lf 46731190542357)) (lf 106115624272032) (lf 110621361578709332567834702) (lf 1135014320159031342)) (node (lf 51129237020685) (lf 121510330785941) (lf 16846250171) (lf 131951865233436)) (node (lf 125906229469349) (lf 69825498701855) (lf 3195163) (lf 810742501396086812))) (node (node (node (lf 4764803079) (lf 87970325725196) (lf 4764803079) (lf 4764803079)) (lf 137451705696443) (lf 7047274537) (lf 17047249022)) (node (node (lf 7822230220957683957892) (lf 127555966140476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 860231) (lf 7584211053) (lf 1008911878976176192)) (node (lf 2214846479) (lf 712789) (lf 1139548160517701820) (lf 116559910174766)) (node (lf 10920940896786378440740) (lf 1843297) (lf 3309867) (lf 9150620980841263448104))) (node (node (node (lf 83572078723204) (lf 90169483231246) (lf 83572078723204) (lf 83572078723204)) (lf 139100906021045) (lf 136905372803301) (lf 1135014318951071772)) (node (node (lf 88520954912905) (lf 130857722298476) (lf 88520954912905) (lf 88520954912905)) (lf 1925339) (lf 2007267) (lf 1008923977362178134)) (node (lf 18144022470681) (lf 794649) (lf 8523817025) (lf 139650862661696)) (node (lf 103915460010125) (lf 6510223393) (lf 3342673) (lf 1117015864433901664)))) (node (node (node (node (lf 1204357) (lf 9371954912317672259668) (lf 1204357) (lf 1204357)) (lf 103916265447573) (lf 134705812644005) (lf 3219847)) (node (node (lf 1216014783430770703) (lf 8707601881097975398432) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12819325103) (lf 139104396091621) (lf 107214062059566)) (node (lf 1946329101) (lf 132506252353741) (lf 16712106216) (lf 1144046259834699888)) (node (lf 1008911880453062808) (lf 12839492372788973043740) (lf 3195149) (lf 1008900884732313624))) (node (node (node (lf 2483101701) (lf 114358336749576) (lf 2483101701) (lf 2483101701)) (lf 12416622761) (lf 1071984270166999206) (lf 14362435670)) (node (node (lf 83418980732527781374738436) (lf 1622086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1630403) (lf 132507192090855) (lf 1008913530995081268)) (node (lf 121506840682645) (lf 134154714497172) (lf 8389369917) (lf 116558836432926)) (node (lf 8412526037914533249156) (lf 105785658228184424664121374) (lf 3326235) (lf 864785697058848798))) (node (node (node (lf 11208302727) (lf 120955675049996) (lf 11208302727) (lf 11208302727)) (lf 35738222026805) (lf 8121032805) (lf 1008889888743620632)) (node (node (lf 10268893319) (lf 120959567364166) (lf 10268893319) (lf 10268893319)) (lf 7047094281) (lf 7584194665) (lf 1116998270033264704)) (node (lf 88521357582479) (lf 8120967255) (lf 140204578824415) (lf 123157382692916)) (node (lf 92919941079177) (lf 794719) (lf 3350935) (lf 1135006073687605300))) (node (node (node (lf 92369178402948) (lf 87970862596116) (lf 92369178402948) (lf 92369178402948)) (lf 106115557073053) (lf 1080992019110461608) (lf 954870333990141982)) (node (lf 720660063086346376) (lf 15906513101) (lf 1859795) (lf 1026943873429831776)) (node (lf 53330676293657) (lf 761947) (lf 8389599345) (lf 139652204838996)) (node (lf 129754989961380) (lf 123709890896033) (lf 3342685) (lf 1135043457082949752))))) (node (node (node (node (node (lf 155653) (lf 9298185939426093072448) (lf 155653) (lf 155653)) (lf 7449468943) (lf 15504023779) (lf 3457381)) (node (node (lf 17985282052) (lf 120956211920916) (lf 17985282052) (lf 17985282052)) (lf 139100905971869) (lf 893035) (lf 1144021518340046878)) (node (lf 3959676957) (lf 6376005711) (lf 16980582645) (lf 1144037459983581280)) (node (lf 106113677910169) (lf 14967070931) (lf 8389402689) (lf 139653010145376))) (node (node (node (lf 1335431) (lf 9150666042126304673878) (lf 1335431) (lf 1335431)) (lf 466983) (lf 1099008066820260004) (lf 10604339230)) (node (node (lf 783713206178758790) (lf 8707854082677108604960) (lf 783713206178758790) (lf 783713206178758790)) (lf 17114325151) (lf 9298240007368016167084) (lf 131954482970736)) (node (lf 6241624093) (lf 16107962577) (lf 17114833147) (lf 85772107743256)) (node (lf 55528894308389) (lf 139103053717661) (lf 3162383) (lf 9150539907251877609496))) (node (node (node (lf 10000343173) (lf 129751499767816) (lf 10000343173) (lf 10000343173)) (lf 16711688377) (lf 62129454243941) (lf 16107266160)) (node (node (lf 117108525703317) (lf 1933420) (lf 117108525703317) (lf 117108525703317)) (lf 127008023044231) (lf 1144046262788374758) (lf 878307492936286266)) (node (lf 121508719730837) (lf 122609976631495) (lf 139104664527069) (lf 139649252048936)) (node (lf 11745419427) (lf 140202833862815) (lf 3326245) (lf 7896161313535881281566))) (node (node (node (lf 13355901063) (lf 120955675049996) (lf 13355901063) (lf 13355901063)) (lf 68723570860061) (lf 7584161833) (lf 1144021517937393688)) (node (node (lf 14429642887) (lf 129756331606096) (lf 14429642887) (lf 14429642887)) (lf 1486246157188972610) (lf 132507192074449) (lf 1008922877850550356)) (node (lf 122608365592719) (lf 794709) (lf 140203706269886) (lf 131953878499386)) (node (lf 128104447385737) (lf 794717) (lf 3195211) (lf 1116998272247857216)))) (node (node (node (node (lf 286727) (lf 8265105231896812109908) (lf 286727) (lf 286727)) (lf 130854635823270) (lf 59930430971941) (lf 3342701)) (node (node (lf 918820095354028164) (lf 120956211920916) (lf 918820095354028164) (lf 918820095354028164)) (lf 9298023808194401697948) (lf 16846266603) (lf 1008913530189774888)) (node (lf 1270064576834289692) (lf 7449731143) (lf 16980549861) (lf 1135032463510175844)) (node (lf 123705863938201) (lf 68725987057749) (lf 7584096321) (lf 138554572243056))) (node (node (node (lf 1335443) (lf 9298276037806919712880) (lf 1335443) (lf 1335443)) (lf 1564839) (lf 128108608643271) (lf 1597612)) (node (node (lf 14161191059) (lf 108862657576996) (lf 14161191059) (lf 14161191059)) (lf 106115557171361) (lf 9298240007367613317292) (lf 1035935128356700206)) (node (lf 51129505521677) (lf 8043744303020015894674) (lf 17114816747) (lf 11544002588)) (node (lf 99517413531813) (lf 9298167940976811278492) (lf 3277077) (lf 9150593950447406153752))) (node (node (node (lf 11074183301) (lf 81373255860236) (lf 11074183301) (lf 11074183301)) (lf 499771) (lf 62129454243881) (lf 16912572540)) (node (node (lf 7822122132367603810436) (lf 114361826410556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1035945575395639430) (lf 1144045712696983726) (lf 1144021520219095098)) (node (lf 990895282853224588) (lf 118211594469526) (lf 1139548161054703836) (lf 16644407416)) (node (lf 8486285992611741450374) (lf 1008928926708973726) (lf 3195179) (lf 8486529186987256873000))) (node (node (node (lf 2751668233) (lf 130851279847436) (lf 2751668233) (lf 2751668233)) (lf 11658900736126696767516) (lf 136905372803303) (lf 1008913529384468508)) (node (node (lf 2214797321) (lf 127558247841886) (lf 2214797321) (lf 2214797321)) (lf 1679499) (lf 132507124957392) (lf 1135023667417153620)) (node (lf 999903581619609742) (lf 696345) (lf 8523849793) (lf 131954281152576)) (node (lf 163831125229602) (lf 794705) (lf 3178833) (lf 1117009267364134996)))) (node (node (node (node (lf 9518817198302440767492) (lf 8412724220483030745172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1071961176664227982) (lf 130307497681061) (lf 3482023)) (node (node (lf 1171471) (lf 8117459186528457113620) (lf 1171471) (lf 1171471)) (lf 12953575599) (lf 139104396091627) (lf 1116999921246863400)) (node (lf 2214830093) (lf 7449731087) (lf 16443547829) (lf 1135033563021803622)) (node (lf 1008894837821505688) (lf 12839492374438441861204) (lf 3260675) (lf 139654889193596))) (node (node (node (lf 1089541) (lf 78074452492296) (lf 1089541) (lf 1089541)) (lf 4362543157) (lf 131407143526599) (lf 12886040640)) (node (node (lf 46732801155093) (lf 129753378816036) (lf 46732801155093) (lf 46732801155093)) (lf 106115490054304) (lf 110620845065368920025317422) (lf 1144021519413788718)) (node (lf 51131384569869) (lf 134705007206549) (lf 2072701) (lf 136349911810076)) (node (lf 125906229436549) (lf 69825364418591) (lf 3244315) (lf 837764099160358940))) (node (node (node (lf 4764852231) (lf 8117288045344570212364) (lf 4764852231) (lf 4764852231)) (lf 16778756283) (lf 66528037642341) (lf 711652313336627224)) (node (node (lf 7822230220957885309060) (lf 129754989428796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 581641) (lf 62129856946257) (lf 1008913531800387648)) (node (lf 6375612447) (lf 8120885333) (lf 1139544861982818492) (lf 138550143057966)) (node (lf 10920940888539839889416) (lf 6510338141) (lf 3326251) (lf 9150666016837537234984))) (node (node (node (lf 92368171745412) (lf 1163278) (lf 92368171745412) (lf 92368171745412)) (lf 106115557138605) (lf 136904835899561) (lf 1144021518205829148)) (node (node (lf 101715631349909) (lf 8560280150977884684358) (lf 101715631349909) (lf 101715631349909)) (lf 1794187) (lf 2007251) (lf 1026938375871692886)) (node (lf 35736342749209) (lf 8120967193) (lf 8523751521) (lf 117661971955796)) (node (lf 130304812884133) (lf 123710025212113) (lf 3178845) (lf 1117024660526923888)))) (node (node (node (node (lf 1335429) (lf 8486529211176512684116) (lf 1335429) (lf 1335429)) (lf 103915996881045) (lf 134706081079461) (lf 3178881)) (node (node (lf 9961593105864873598982) (lf 1310752) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819325087) (lf 132507057823917) (lf 107215270019136)) (node (lf 4093878293) (lf 131956429430988) (lf 136905574121656) (lf 1135043458626453624)) (node (lf 303139) (lf 12839492374438441811996) (lf 3244301) (lf 1116987275789402136))) (node (node (node (lf 1409392645) (lf 103363220307976) (lf 1409392645) (lf 1409392645)) (lf 12416622745) (lf 1044962122311188646) (lf 15033524320)) (node (node (lf 83418980840616371656237074) (lf 1704016) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1728707) (lf 140203907735783) (lf 1080971125033140276)) (node (lf 103914654638221) (lf 1098999269653364884) (lf 68726792364093) (lf 123155906297886)) (node (lf 8412526040113556504708) (lf 105785658228184424395685918) (lf 3178785) (lf 954857689606422558))) (node (node (node (lf 13355786375) (lf 103363488743436) (lf 13355786375) (lf 13355786375)) (lf 35738222026781) (lf 66527500738601) (lf 1008913529116033048)) (node (node (lf 14429659287) (lf 122059079008326) (lf 14429659287) (lf 14429659287)) (lf 860169) (lf 7584194641) (lf 1116999922857476160)) (node (lf 105014166282383) (lf 6510272537) (lf 140203773386943) (lf 131953475846196)) (node (lf 128104447402149) (lf 6510338081) (lf 3547567) (lf 864793394579767354))) (node (node (node (lf 1155211) (lf 7305631310497920057364) (lf 1155211) (lf 1155211)) (lf 139101174472877) (lf 1117020816129425576) (lf 1008893187278503966)) (node (lf 828750302635278484) (lf 14027432077) (lf 137455329886418) (lf 1080987068958376032)) (node (lf 10625756950164884652056) (lf 778331) (lf 8389599329) (lf 136353804124246)) (node (lf 129753983254668) (lf 123709958095056) (lf 3162463) (lf 1144050656337707128))))) (node (node (node (node (node (lf 286725) (lf 9150666030031676768320) (lf 286725) (lf 286725)) (lf 131403384938639) (lf 15504007331) (lf 3539301)) (node (node (lf 17985404941) (lf 103364025614356) (lf 17985404941) (lf 17985404941)) (lf 139100905906333) (lf 909419) (lf 878307491728326696)) (node (lf 6107389981) (lf 7449747535) (lf 16712114405) (lf 1144037463741677664)) (node (lf 123705863954585) (lf 16846151899) (lf 8121098337) (lf 131956831289446))) (node (node (node (lf 1597575) (lf 9372026971011221946454) (lf 1597575) (lf 1597575)) (lf 1564857) (lf 1099008067021611172) (lf 13087522846)) (node (node (lf 1204243) (lf 1343524) (lf 1204243) (lf 1204243)) (lf 1581121) (lf 8855504637150434525356) (lf 136352529481848)) (node (lf 18143888187405) (lf 14430150867) (lf 16980599019) (lf 116558433779736)) (node (lf 10773348921001831055364) (lf 9298167940976811344076) (lf 3211535) (lf 8265105198911463276568))) (node (node (node (lf 11074084997) (lf 7674737322161552801800) (lf 11074084997) (lf 11074084997)) (lf 12416524441) (lf 66527500755045) (lf 16107724912)) (node (node (lf 99516071190661) (lf 1949806) (lf 99516071190661) (lf 99516071190661)) (lf 126458200121538) (lf 1080995317913796782) (lf 954870335869190202)) (node (lf 121508719730829) (lf 122609976533143) (lf 139104664527037) (lf 14228488276)) (node (lf 15503515811) (lf 140202699612375) (lf 3457321) (lf 8265096195010743402526))) (node (node (node (lf 13356032135) (lf 122055186694156) (lf 13356032135) (lf 13356032135)) (lf 35738221977629) (lf 8121032745) (lf 107213927710748)) (node (node (lf 1253401) (lf 122060555403356) (lf 1253401) (lf 1253401)) (lf 1679555) (lf 132507057856721) (lf 1026937276360065108)) (node (lf 855771900802154638) (lf 8120967253) (lf 8523849849) (lf 136351925076026)) (node (lf 128105521160329) (lf 6510321697) (lf 3260747) (lf 1135012670757371968)))) (node (node (node (node (lf 286739) (lf 9150548947436481200212) (lf 286739) (lf 286739)) (lf 130853629116558) (lf 13134604255219359170596) (lf 3285391)) (node (node (lf 918828891447050372) (lf 122055723565076) (lf 918828891447050372) (lf 918828891447050372)) (lf 9298023808194401632412) (lf 1639371844329750628) (lf 1026927928699289640)) (node (lf 1270064576834273298) (lf 5302181903) (lf 16980549845) (lf 1144039662764933220)) (node (lf 123708011454621) (lf 53332555767837) (lf 14167666970339759226976) (lf 139654083887216))) (node (node (node (lf 1597587) (lf 9372063014101892137072) (lf 1597587) (lf 1597587)) (lf 1564823) (lf 131407277777095) (lf 12080734260)) (node (node (lf 115458788458643) (lf 114360215797796) (lf 115458788458643) (lf 115458788458643)) (lf 106115624304824) (lf 1957999) (lf 1080959575597277230)) (node (lf 51131384602653) (lf 1744981) (lf 17114816731) (lf 116558702215196)) (node (lf 95119098552453) (lf 9298154428528259072156) (lf 3326229) (lf 9150666008041444212760))) (node (node (node (lf 1105927) (lf 81373255860236) (lf 1105927) (lf 1105927)) (lf 12752224443) (lf 8121032807) (lf 16913031292)) (node (node (lf 7822230220957885309074) (lf 120958896275516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 663623) (lf 1974385) (lf 954870336271843392)) (node (lf 990895282651824268) (lf 122060220711062) (lf 1139548161054703804) (lf 16912842876)) (node (lf 1384489) (lf 1144037465621479582) (lf 3244331) (lf 8855464068462118993960))) (node (node (node (lf 92919001325703) (lf 8191345237617185357836) (lf 92919001325703) (lf 92919001325703)) (lf 106115557187765) (lf 132506789404841) (lf 1080971123422527516)) (node (node (lf 88520954929301) (lf 129757271130206) (lf 88520954929301) (lf 88520954929301)) (lf 1794243) (lf 132506990739664) (lf 1144030866671910996)) (node (lf 999903581552427150) (lf 8120868889) (lf 8523817073) (lf 136352327729216)) (node (lf 163834346455074) (lf 6510223393) (lf 3211601) (lf 1135023665873649748)))) (node (node (node (node (lf 1106053) (lf 8486511196778003169364) (lf 1106053) (lf 1106053)) (lf 33538661720085) (lf 134706081112293) (lf 3252619)) (node (node (lf 1216014782356905990) (lf 90170691190816) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 12953575583) (lf 139104127639781) (lf 1135014319756378152)) (node (lf 4093911069) (lf 1712209) (lf 16443416757) (lf 1117024662070427760)) (node (lf 1008911880453079196) (lf 12839366271999406669852) (lf 3318163) (lf 7822122132363240767512))) (node (node (node (lf 872488965) (lf 90169080578056) (lf 872488965) (lf 872488965)) (lf 4362543129) (lf 131407143297191) (lf 13087801408)) (node (node (lf 46732801187861) (lf 8191246171619522560036) (lf 46732801187861) (lf 46732801187861)) (lf 1597507) (lf 110621361578709332567638062) (lf 878304193998700596)) (node (lf 88521223348365) (lf 134155184283858) (lf 8389501021) (lf 138548935098396)) (node (lf 6641602578041397330052) (lf 105785658228184424664186958) (lf 3277083) (lf 864785696924631068))) (node (node (node (lf 9597689991) (lf 90169349013516) (lf 9597689991) (lf 9597689991)) (lf 16778772667) (lf 7584161893) (lf 864774700667502616)) (node (node (lf 10268893331) (lf 8560181066288524214332) (lf 10268893331) (lf 10268893331)) (lf 860241) (lf 7584211049) (lf 1026927930309902400)) (node (lf 52229017165839) (lf 5839167513) (lf 2089087) (lf 102266661453876)) (node (lf 89464347826474012186542088) (lf 6510338141) (lf 3473717) (lf 837768498280611892))) (node (node (node (lf 756688309476966532) (lf 122055320911886) (lf 756688309476966532) (lf 756688309476966532)) (lf 106115557138589) (lf 136905372803241) (lf 878300893987373086)) (node (node (lf 101715094446217) (lf 8191345275000580702288) (lf 101715094446217) (lf 101715094446217)) (lf 1053962173263921290) (lf 2056419) (lf 1080981571400237142)) (node (lf 53328528793625) (lf 991257) (lf 8523751489) (lf 123159530176596)) (node (lf 130303739076749) (lf 123710025212065) (lf 3277149) (lf 1135039059036438640)))) (node (node (node (node (lf 1597573) (lf 9298185950421209350228) (lf 1597573) (lf 1597573)) (lf 1098981675520925860) (lf 1099008067021611234) (lf 10201686040)) (node (node (lf 86871016292486) (lf 120957017227296) (lf 86871016292486) (lf 86871016292486)) (lf 17114325179) (lf 139104396091565) (lf 123156846174304)) (node (lf 6241361941) (lf 15034097868) (lf 16712106168) (lf 1144050654123114616)) (node (lf 11208532131) (lf 139103322218709) (lf 3260685) (lf 7896161310237346398232))) (node (node (node (lf 2483134469) (lf 108860778528776) (lf 2483134469) (lf 2483134469)) (lf 16711622837) (lf 1071984270166769830) (lf 15301959780)) (node (node (lf 83418980840616371454885892) (lf 1802332) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1859779) (lf 132507192058031) (lf 1116999922052169780)) (node (lf 121506840682637) (lf 134155184283796) (lf 139105067180253) (lf 136350046027806)) (node (lf 6912548903) (lf 123710025195679) (lf 3211553) (lf 963864888861179934))) (node (node (node (lf 10134610055) (lf 8560136003903971360780) (lf 10134610055) (lf 10134610055)) (lf 68723839311931) (lf 7047258153) (lf 1080971123154092056)) (node (node (lf 14429642899) (lf 127556637229126) (lf 14429642899) (lf 14429642899)) (lf 745539) (lf 7584161873) (lf 1135014321366990912)) (node (lf 122606352326799) (lf 991319) (lf 140204511707358) (lf 138550545711156)) (node (lf 128104447402121) (lf 6510338129) (lf 3162439) (lf 954865387127341114))) (node (node (node (lf 1171595) (lf 8117288049742616723476) (lf 1171595) (lf 1171595)) (lf 139101174472861) (lf 1117024664621465768) (lf 1080971123556745246)) (node (lf 828746454143238280) (lf 15906611405) (lf 8389566565) (lf 1117015862219309152)) (node (lf 88521357631641) (lf 14967087323) (lf 8389599297) (lf 131956428636256)) (node (lf 129754989961356) (lf 123709958095008) (lf 3211615) (lf 8855446057362144362542))))) (node (node (node (node (node (lf 548869) (lf 9298239982621621616704) (lf 548869) (lf 548869)) (lf 131404458745999) (lf 8634112179769926238370) (lf 3178861)) (node (node (lf 147336437276676) (lf 8117414150532183326740) (lf 147336437276676) (lf 147336437276676)) (lf 7084401006900703232156) (lf 16040960235) (lf 954870334661230632)) (node (lf 1270046982769180690) (lf 5436465167) (lf 16712114389) (lf 1035953271707844708)) (node (lf 123708011454623) (lf 1126021967399051474) (lf 8121098305) (lf 136354877866086))) (node (node (node (lf 1335435) (lf 9150621013826612281444) (lf 1335435) (lf 1335435)) (lf 1515687) (lf 1892455) (lf 11275427880)) (node (node (lf 172051) (lf 108862657576996) (lf 172051) (lf 172051)) (lf 4362575905) (lf 9298240007368015970476) (lf 138551552737404)) (node (lf 33537319477269) (lf 14698602707) (lf 16980599003) (lf 117657945423896)) (node (lf 95119098552483) (lf 8265136760400524181660) (lf 3260687) (lf 8855401009271242670104))) (node (node (node (lf 10000375941) (lf 78074720927756) (lf 10000375941) (lf 10000375941)) (lf 16711622825) (lf 7047274597) (lf 16644137080)) (node (node (lf 117110136316053) (lf 120960238452816) (lf 117110136316053) (lf 117110136316053)) (lf 117661100425350) (lf 1144046262788374702) (lf 1008913531397734458)) (node (lf 990879889489035404) (lf 122060220809414) (lf 139104664395965) (lf 14362706006)) (node (lf 11745419399) (lf 140202699579551) (lf 3522857) (lf 8265096200508301541416))) (node (node (node (lf 7305658333200028598407) (lf 127552744914956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 68723839311925) (lf 136904835916005) (lf 878307490923020316)) (node (node (lf 2214797333) (lf 127558113624156) (lf 2214797333) (lf 2214797333)) (lf 1794253) (lf 132507124990184) (lf 1080980471888609364)) (node (lf 999887088878010510) (lf 6510256153) (lf 8523849841) (lf 138550948364346)) (node (lf 1044936279962468516) (lf 6510321745) (lf 3293515) (lf 963886880033259604)))) (node (node (node (node (lf 548883) (lf 9298122900026426048596) (lf 548883) (lf 548883)) (lf 130854635823246) (lf 130307766132963) (lf 3309935)) (node (node (lf 918828892453707914) (lf 127553281785876) (lf 918828892453707914) (lf 918828892453707914)) (lf 9298023808193998979228) (lf 1639378441600868458) (lf 1035935127954047016)) (node (lf 1286173) (lf 7449862223) (lf 16980549813) (lf 1080990367493259366)) (node (lf 123708011454617) (lf 68725987057693) (lf 3162371) (lf 138555109113976))) (node (node (node (lf 1597603) (lf 9372081028500401651824) (lf 1597603) (lf 1597603)) (lf 1368215) (lf 131407277777063) (lf 13087703092)) (node (node (lf 1220629) (lf 122056797306916) (lf 1220629) (lf 1220629)) (lf 106115624304800) (lf 69826572574823) (lf 1080971124630487086)) (node (lf 33537050976269) (lf 6241820693) (lf 17114816699) (lf 123155772080156)) (node (lf 125905692598437) (lf 9298167940976408625308) (lf 3162395) (lf 9372062965723380514840))) (node (node (node (lf 1006706695) (lf 8117234002149041668108) (lf 1006706695) (lf 1006706695)) (lf 137451705696443) (lf 66527500754985) (lf 17046790270)) (node (node (lf 7822230218758660702340) (lf 122058407919676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5436399625) (lf 62129856946281) (lf 963877535526600768)) (node (lf 1302559) (lf 6510272597) (lf 1139548161054572732) (lf 17047060606)) (node (lf 57727112224777) (lf 1144037465621446814) (lf 3260715) (lf 9150611973642008690728))) (node (node (node (lf 756688309476966532) (lf 8560280119092047478796) (lf 756688309476966532) (lf 756688309476966532)) (lf 106115557187757) (lf 136904835915945) (lf 1116999920441557020)) (node (node (lf 88520954929289) (lf 129757942218856) (lf 88520954929289) (lf 88520954929289)) (lf 1925315) (lf 2056437) (lf 1008923973604081750)) (node (lf 1318945) (lf 991329) (lf 8523817057) (lf 138551351017536)) (node (lf 163834346553378) (lf 794657) (lf 3293521) (lf 1144030865128407124)))) (node (node (node (node (lf 1138821) (lf 9150593983432754987092) (lf 1138821) (lf 1138821)) (lf 11363716799950966136868) (lf 130307766132901) (lf 3187075)) (node (node (lf 1216014783430647814) (lf 8117306070738196004896) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 17114341567) (lf 130307900350637) (lf 1144021519011135528)) (node (lf 6241394717) (lf 1513271053890756686) (lf 991337) (lf 1135039060579942512)) (node (lf 1008911880453079192) (lf 12839492374438441861148) (lf 3178765) (lf 954857689203769368))) (node (node (node (lf 1409359877) (lf 1114120) (lf 1409359877) (lf 1409359877)) (lf 12953526453) (lf 1071984270166999238) (lf 14228217940)) (node (node (lf 83417800140907063963435012) (lf 1540156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 581699) (lf 110621361578709332299202606) (lf 878307492533633076)) (node (lf 103914654638229) (lf 120960574963860) (lf 8389500989) (lf 139648446742556)) (node (lf 8412490009117514285188) (lf 105784551419033653416149022) (lf 3293467) (lf 8855392004271011168284))) (node (node (node (lf 10134560903) (lf 1146892) (lf 10134560903) (lf 10134560903)) (lf 1548349) (lf 62129454227497) (lf 878307490654584856)) (node (node (lf 10671562903) (lf 114362497499206) (lf 10671562903) (lf 10671562903)) (lf 663561) (lf 7584211025) (lf 1080971125838446656)) (node (lf 6375596047) (lf 794711) (lf 8523735135) (lf 105565196386356)) (node (lf 10920940896786378424328) (lf 53332690051105) (lf 3178813) (lf 864790096044884020))) (node (node (node (lf 92369178402950) (lf 120955809267726) (lf 92369178402950) (lf 92369178402950)) (lf 139101174472885) (lf 9150666052579048063144) (lf 864777999202385950)) (node (lf 101715631349897) (lf 14832771277) (lf 2056403) (lf 1135024766928781398)) (node (lf 53330676293663) (lf 6376104027) (lf 8523620417) (lf 138552693194836)) (node (lf 130304812884109) (lf 123710025113761) (lf 3293533) (lf 1144046258291196016)))) (node (node (node (node (lf 1138823) (lf 9150666041026793046100) (lf 1138823) (lf 1138823)) (lf 1098981675520925844) (lf 1062977070778040484) (lf 10470121500)) (node (node (lf 95667109314694) (lf 8117459193125526880288) (lf 95667109314694) (lf 95667109314694)) (lf 12819226783) (lf 139104127590573) (lf 123158389948512)) (node (lf 4093878285) (lf 16107839692) (lf 136905574121656) (lf 1144050657881211000)) (node (lf 15235063971) (lf 123709890928797) (lf 3293453) (lf 8265096191712208519192))) (node (node (node (lf 2483200005) (lf 114358336749576) (lf 2483200005) (lf 2483200005)) (lf 12953526441) (lf 1071983720075411622) (lf 15436177510)) (node (node (lf 83418980840616371656237060) (lf 1818718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 6912925767) (lf 140203907735727) (lf 1135014320561684532)) (node (lf 103914386137229) (lf 1761367) (lf 139105067180221) (lf 136350717116456)) (node (lf 11745435815) (lf 140202833862871) (lf 3277089) (lf 1080958479173025822))) (node (node (node (lf 11208351879) (lf 108861046964236) (lf 11208351879) (lf 11208351879)) (lf 33539064504349) (lf 8121098345) (lf 1116999920173121560)) (node (node (lf 10671546503) (lf 129755660517446) (lf 10671546503) (lf 10671546503)) (lf 876611) (lf 132507192107241) (lf 1144019867797536832)) (node (lf 122608365609119) (lf 712729) (lf 140204511707326) (lf 105565599039546)) (node (lf 101716168319113) (lf 53332689952801) (lf 3260743) (lf 1135009372222488634))) (node (node (node (lf 1155085) (lf 90169885884436) (lf 1155085) (lf 1155085)) (lf 103915996946589) (lf 1117024664621449384) (lf 1116999920575774750)) (node (lf 828750302635278472) (lf 14832738445) (lf 8389566517) (lf 1117015865977405536)) (node (lf 106113677910173) (lf 14832853203) (lf 8389533793) (lf 136354475212896)) (node (lf 1062952877763625100) (lf 6913040483) (lf 3277151) (lf 9150666020136072118318))))))
set_option maxRecDepth 524288 in
private def p14392 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c231bc6370195187603d82ff0c3918de010806e80f301ec17f813d0c6d01de03b801500f123d629d839687df010c1f741e183c208c204fc07d00be081404f48c784720322453c37f09f521d60f2823090db16542db45b18c3216c223ec47f08fa100c21f45998c3216623cfc3f706391e6e15d82f48e0714d446646ef823e048c43646d98a5a1582368c3f706451a7603d89288d030bec19040a1814212fc1e643e987d20e5a33dc023036919de100814f0c8519a617d831e8cb3035c122465581d605ea329c2fb0639193e1f982f70639192e271831a8b5318542d44647837e082a2d7c5af0c2e16ea321c07d014118fe09c83a68ab7156c1e6463d808a03dc0ef80788c770bdc1fc831c8c730af427d46378082022a135c24b04d50f561ea83968b4317642d0463380aa24822dfc60d0b7d18b61be83cc8c3f01ec30f4627825a0e5a311c07d0c3f015404e461d827a022a304c035010517c60ef80748bd3044c04080a712b916d630685b48a67016c38e452f9202123a28fc42d0e390f661ec83eb07c623d2246c8fd0e390fbe0f280f500e9020601d8125010109160398071048a03ea164c15902b608c214ec03b010e240424641798c0218220bbc0dd069105d614e852e82e708ec10f416d845208940b641718bd20b8a0b3c5a10bb217c200bc643002e05bc31e862282cb0bcc1e681650791005e00b864b02e205bc31f8167122a255a0b8c1670c66005c327857102e6191c061864a82cf059c0ba816f128e05cc319416782de05d44a380170c46192c43a83bf0186191c1ae86388187092448a40178c4e0fbc00b86d102ee0fbc31380170da215ac3814017802e09040b782b1052e030a00bc3ef002e189c0b3879b02f205bc32c867b02e219a415782790d39059e31383ef0dde0d7c32c40178186005a0b2c07d052a03840b24017802e189c0b782f300fa05e40b3863f079203841758029003e1b644b1852109e60d2c164846b063505e60bc86d112b619620bcc1790ca619520bcc1790ced0e2e23a851e82eb05dc31940c38c4e05bc179863d079a21d433d85690d01009e14b82b0802f189c31d88a7002e030c30e401782ea009c453862702de005c1c5417582de01f40b3896a818701f40b781750c460a540b280e106b618e200bc241002e030c07d40278c4e14cc17982eb0c3e0eac31640178052009c00b801f01b61e7a1c5c6270c7614cc17982eb074a18dc1c583ed118d229e313863b0b0618ca313c6270c87054403e88728c4f189c311462d80f618b2313c16f0c4e18f4319463f80fa08a411281648c7b01f44af462d8226045c42c46278052009c00b801f12d225b40b985810ad615f4321864f0c8e0efc12489230c72147423a847108d6142431381b90c7a0b2431f862d03460afc453496d92d225ae311887580fa054c0a8887492d305bc4a3856b0c9d259e1bd8157021125960c682ae92c7147436c4961814e04224afc295056208a40b2495d82120f1e4838596864b0c941a5417782de00a40138017003e01f40bb8167078e0a8c0b2879f0c7605e430e41778c4605dc31d41738c4605cc30e465382ee194a4adc17302f219ea4acc29f0411255e31986470ae2193a0e0c1c10875255643c81131099254e123887c92a30a54158494f854213120b5c50b02d5253611f86df852e0ab236cc6df0db1250e28782208dbf250c36f494b8a4615724a4c277046e143c10f45c58c2617124a3c07d0786059a4a2c23705591b7e36f85890e05153e285854e8cef05d433b49438ade15c436849418a4615320b5c4990a99059e0b3822d02d524fe0bd893d8b3218642de493b89ea152a3cdc2a30f35221e09088869273143c2a7424d852209323cdc07d01c21e6a49ac505126a089c28d49378a1208f428d4935880610ea297c52f0ac1084e25e8212887b072425e843c90fb140c28d482d8a260882415c121022621f23cdc3c702d916ae46185351179083e0fd827303710836106822b041d154e09c81988aa31e6c1b28796839706740e544f18c1a16aa212c55309de154220fc52904a5101619283488567141428f41c5838a101421c4101883e13c421240f9820208a407c42af856608941574805900a20ac2b5882c926704d4498c07b008e022a497c07b03ea0c04024808c925b08fc0f4892b84560ab2494c2ff008e050404549278486148238ec2b905911bf612385208db31c7437e85770db11e8e3d1822d0ac50cf611f8245032d0cde19b84f30679249627784f7066903fe06d80fe8f470d2427b855c8a3f091c28f479f81ae03541e582f300610d3e3cf87a30f520d3c3d54923849214823cfc79d0f4a0d4c3cf479d86b20d943ce492180fa027a48fc5050a31247603e809d013e01cc03880e1053e091447e45c180f617022e4c6170b9117d62ce85d18c1a17d22cac5950ba1246e24382f48b9718642e549039206172a2cdc03d0b36020a48cc4e3063d245e27284a4922b140c28e45dd8c2e1772489c5c90c2e165a488c053012d243e0f18072921b0be4270831e91ff0a8c29188fe9217165c2d1c6170b4524260778230920f185c2d749058b62240e30c85a492031824300859e8b830bec046459b834a166c30a85c091ff0f0c2b048fd838208c2128c29d0a5e094247dc4c111f3072421f48f7838210e20d6c0db0691069e0d381ad0061) (q (ReplayFast.packedGroup 6 0x27da2a3c54709f527f6030871c93ef01244fb49fb85f624ca0f8c04903e202320f5c379049627b400681ea93f30bbc26549f783e202424fac0610c2a0b1c0a7833f076d12c6073817a877301842f783b90c020b842584751865e1d424f9c12b010927c601181c50e3918462e9861093df0b4446f45fb86f2054408545b7808217022cac3790bf50b7e16e800f05be27b412585b70b2a07ba4f6c24b024604324f5c121021117d62fa8084896f106c20984fa877317bc2f586010bca0ee41da814f067e028c1658201084e12da4f4c1810c29279e1818316938f0b9c4e340fd8476031c07e49e5860a134c18b45e186360efc4bc44ab89ca0be418f42e38906092c17185e10b6a1654086800d0955023e18081f7011d19de02a86590c450f5e1bc8117021104b609683d706ee23d20f5c9070b92042c33b81ea93c3105c251424580e20b1c06d8244930b0e5c4c285f89363057430a49ab8256269e4f08084933f0bec4d3406380c626aa3f8c7f106da1fa24c7c061058d1f9606d834a8fbf00544d8472f8e660d9439747db936201ba2c7c0e70e490146028858e8faf11b438e47b5873a14342a542a387860a8c2b1434f86920d3a3d9c75b0ed609643b147b18f661f5c3d882590f691f5e3d9825b04be1f5a3eac42d098a0824030834905951ece3d987d504ca1f6a3ecc98f0fca1f6412c87de931f263c3ed82610fad263e12e82670fa9211616b82d311ad1e9606387a481b30b4c46e40d581b203540184829860e025a3d5c4bd0e391ea620588668c33241c2d183110c310d6e4cf835b0b4a000c4c747a58a2a08823a3c7490e8e0d643a543718f560dc43d2836f0f510dc61ba837110411eae1ab835d06be1eaa3e9c3070131026e029830d01351f36031871c8bb3012c064445f815203221b0c2d105aa0b6c422435b933e24144b3434f869e0d8422f835b06aa205a22fc80d06ce20821b0c36d0bb20d84405445588be1f3423184550f9d1f3622f87d308ba20a222fc45f08ca11643e649e3865e278a1ddc14f067e0eea4f1c13112d627862fa8394875f016c16343a987520b9c1d749df853e082a06fc2fb0115035e06f80d700e114be297808693bb23f4039498186f226024bbc32f12ed276e180893082cf059c18b49d981ea275e10c80c88957120c0f741b5836a06dc23889368947128c17484aa887312f40e4843893ab00c40e182308a4b149429382f4840f081c0ad864293a7016c28f49d185fe04f41d349cf85ee0fe419049cd80c224824e5c5230ac10f561bb83d486fb0df417a432b8656182a4e4c5c50ba9271e17884a4938b0bc41d349c3806a270609580868bc704841bc8394820b172c2cc84830bc602140418105000a07ba4cbc2e30ba20e4a305c4ab094a14944cb409582a202522e1c5c30c1506960cd81a4937f0de42f149bd801607b24ddc341076d264e185899282c3058404e49b980a60c3404a404f81d6013a30fc1630c3d07b624181ec8c07016c38e8603058d26b6117820a923b174417146598cb201c243ac1511239013e02789ac83bb077443a49b7861e164a2d6c5ad0bf126d61988998936705840b182308b5f0de40a881090b5e05ea4bfc37902a225fc08449b1804606e24d7c9030131246e15c891a935b05541ed89a99352169e0bd85bf0b4d26ae032823093530c444d4472381f21c8a4d4c1550129242e029830d02a2044c485809486670bf42a183330759269e020808a934b0c040fa80490121268e2d485b281a7142406949a182ae17ea4c1c0451305267e1888157013126760ae86229337027c16486229333122c4cbc48909f5265606480cb0a2a08724b7c485033625ba4c9c4850bc5251e24384df128d26460cf842b080d034e11e851c819b034c00c80cc8f37150c29e88a70f3613ea4c7c599010d18362cf85970b2a168c306498d921201da4c5c5a50b320212485c90b010d2626201843892230c4c10189109227244c0f64987813a0174118490981ee24224bbc37712ed26162d080869307078c0374981814e0474084497f8b6a169c04a497d804201c24bdc19b03d925e621682c492ef0f4c1ca4975802a02724b9c0f100ed25c627b834a92df080c0f6496d80aa183a4b5c1310076021a4b4c32f0729258e21382c092bf016c039495d920e0de4084800f0b25256e1bc80a70219255e01a8086928f10b4262493586f617ea48ec04f012903ce07680f304612446027809690570184051479d8106000404b461982ae259c00480948c2f018428f461580c20272309c04f0b2e168c04b460d812e002c0f6460380aa24722fdc03b128d176e08c882a8bb30dcc3ce42c1856e0b022e3c5db0b8d174e2ec85d28b8717642e145b98bb216e22d6c5d90b59178e30c85e28bcf184c30145918c2a16422c9c6170b25163e30b858e8bcb185c2fd42e38bca0b8a2f1c5e305c517862f382e28b27178417140138b26004a2c8c5910025163e2c7801288e70c344884177865205da233c46712690b1615c82c4814701f4051432b85760caa047c07b011d024603d8090811301ec04442cb85720b2a163c2b9058d101e15e8406813b01f404e408d80f60232045c07b01150ace23982b28bff18342ff49478232029c4ae8086914f0e04453492980b6183e078804300e11806300860e9203155c25a463781e218da47ec05700b2) (ReplayFast.packedGroup 6 0x534104419780ee283c1b8414d85260a7c0cb41058f2607744028105029907762b685750ace202203ec53300b60b1c17c82f705ca0bac03e890f008a18f4038807301de1234149829f054207741fb8319140605dc0d681a709e613dc2a5874f05160a1a0eec2e706460f3421c818189f206b203ec07d05f60be40fd41058b0e15c4082414d8ada159440341058afa20ba03ec07d0a6607740c0822d044a0a4c14f8299020a062c19184bd0419041602d82c712520be417b82fb032e0fdc1a4814d09e613dc11081048303077403e8533039208e40c082128473077403e82f712520cdc02d82c70a6608e403b833d031a0fdc18c87c114061e5c3dc84c10f451f060e4842d04211e5e3cb87e30aea1fca3cbc36906ea1e5a19ec323067a11b450c42398a66072448441dd80fa14cc0e4805b058e24a40ee814f047224243e0421384260c8a3e0c05b00ee064411f82110a3e079a3dfc23f13cd08e617b833705f2089414982a1047206540c883f7063206b421284f30a3a0a1c14587b98fde0da43fd428b8ada15d43f142878fc21fd42b587f6847308941548299050d077603e8533039208341048959097a130414987bf0f7215d43e0407d8a66072402d82c712520be417b82fb133a188c19481590692053c03e84f309ee13e4118890900ee077411f823908720c8c2a589e903f609543ec828b126b216c4428935119d211e42f8053108d12c602a820887b70f6c258490582ae260448289b893c70ddc4f145fb8bf617ca201c05b0e3a100c0394931827e24c24e6c04114351eae4e687ab063d284e30a831d0782263a4e4c0550145210e0a889b883ab085c4e481d48fb7012c10d81ba8ef71224203477394261692194c921053e027206ec0450fb502b619480dd015916e647688df068216e4169884301e201dc39381e506d60dd43b9877b0ba7141c28e45b991be0d34071860f05a6210a086c5b90ba60432082c54b0511001e2cc8083000e0412529c33501a1294628e8476949f04ec047475f890e0bf41be47598ec21d6413087808eaf1d5c3af82610edd17ee48385fa8c170bf4305854309452936422883c94970b5c16a884094930b6c470421f8476087a1f8c3f109ae0c5a523c55710c90fa61bc811707d1221e098896b110e16724aec95d0be5291644782d111110a76205829c943b234416888c881b7036c1a6486d90da213401f885490db00f401d887e820f21b408348878ba225da412c5571049129615e82e505de129c50e84a48a8f047c443429d8902133c14e45418a82151a0b3c1670105290e19880ab019518fe17e863e9483041c085800d05c207ba13fc27f019d271e117822701f50436086800d03dd0f5629c83d48657271c1954a3f8a920bf42544a3d81a6147428281b894770a5c2634a39922a147428383ac86370bdc18d49b3936620aa49ec93d010d250e02f81ca851b10b44bc87cd098611a41a484f70ac10a1e1468943050d28de211847a80c7018c1a282ca946b0fe417b83aa94670864118402b8056006c0684a3181a606e2517c2030c1b1834041455381e2154a1f4c53507d128b602180d780aa18cc06b862280fb01542f88045133a01f20bdc11302f528ae02a890e933701542f8899a945304c429a852e944f142c2114a21860a2882512c23704610586030871d139a07240b040b981d2047405c4a2381560cd2510c481096527560d580cc931b1c7430a843102b605640ee898c859314ec0918396843f145410f850f075101f603e82b9139a18540ad82c913aa07240bb82ca8be3011407b85f0943306fc0f349e785260ab24dbc481136d14c614b856283d7048c0f542538a62094a4d6c4350595054e08a824b02a503fe0bb80d1019608ec07f497b86ee28624b0c27f0371170e11689ac87af000c1eb41df83be0764118429b85360a2a248c48312f50b8e1bc812305c510be0888960872b0de41ca41a5890606942e18490872b045c1ca41e183b607820e5c42f0395277e10d80fa82c318544ef89cc80bb01740b0437b86f204841cb415386f6054c08543df87be279a4c3c2c9130d287e27784f5084124061878900943b142c21049ed8aae1e324bfc11712fd16be08b85ae814301f4050479d860e1e72289c2030a250f1e09083c693430dec4d045fb86f227b216fc1170bf5004600882de81b30b6c06c49d98086276250dc3011435256e08e895a93ff0bfc4ff47a584761e92192c0db06491e4e3c887710afa1e4a487c045121d253e149821089e3078c03b43b786ee0eda234c94f0985100e201846911ed0f9e1f38316802713c40094a1b83ee023250cc3db06820c241db4a178492147231bc0430c6d0916020805b0489030606080308c730aec31c4a15856e0ddc18485929427172c0f64047808e024218dc3f3063528460c28070936f0ddc4db49a982aa26a24bac97501bd145628a80c702e50596179816503060f32425c1211095283e23a86fc843b143c10e4a0d84862452505c5030a312826150856293d70a2c4d7c29904a9144e18989af12dd0f1e1bc89eb078e02120d8c2390a2606c41104a07847a087a36fc23d0a12087232cc2b905761f9207ac2430dbd035e14f807100e6035c32c80f5037e08c2502c2e7063927be4f788ee9407248c37e80768137055c4b389050135280613c82ae93770ddc4dd49ff828a))) (q (ReplayFast.packedGroup 6 0x6a639a87370aca1cca033c0670a2a0abc0c781890e5a034c397416591960b3c41d406780ce03060c782ae80cf0abc28a806712920594087821f01810596087838f0735030645b811b1105019e12683c908e611ec14a806701a614540608165079e19640d681e90352087413185251271098e3bb83650f1d08762bd81030ec907a6069877f0f060f341c289390aca1e020d6c2e70799030608781ad119e03044ed89fb084a0f643b082630f0106b60d6876102061cea0d6c1a907621e441b2877883531ce41b2873c81831bbc467406781a6043c28a823b0752143c10e862d00ce06a40cf88a70c7e0302033c10f0a2a18b41d486430a1e1a7406980f100ce18fc0fe80c18a9a13dc0d6874680cf08ec087851507520874287845b06ae1a7406982f305ce149c1bf88a70182153425b840700ce10ac219831d03d213ac209c455082511ee11d82ac88e708ec4f3418383060a540b4446d80ca26b20dbc85d024621ba0cec19d036d116e17282ed074d04be097843c88af0c4c2408a2e859f0b3c464443d919a216c09888848873292c470441391a2047c4334405880a1c0c46944058a7214dc47443db9082237416788e087930a5c51243b9889e1e121d9c44b0f0d0e4620483b3072104be097811b0246213a097c12f0a8d0ede1db844708ba11643e843b7876e113422887ce876f1f2c23288268767116c229869087231a4c38a84570e110e3e1c8838f0ee9093e148824e87371cd43bb838d0f01031646284d31175030606280c0817300dc19780b884ab01dc05788c704a90dee1f1853506f50dd603087aa86e311a44e5436f8a32247c28184a086bf0e7419b435d8a5615721abc2e913890d361218a388587036442040e382ee00c416180e306990d2e22e81a31161011e09f8046854704342fc421187ee057402e864306420a8c108834a867b0a54156431982aa0f6a162c2fb0f3d011e18081f7008d084627b838304220f32151c3cb079e0e1410841db83b6250a0e5c1db03950a7e15b8992832f104c0cb4299861e0ee2147c2a31412190a145c53305f6010418f846d12bd0a1e1f0896884ab01dc057899503560322118c09f040e261a0f2c4d31441072602d890e832f067c219877a831711a41044157898611a436c414d89c6273a07bc3d1063903be16287cd080902be00c897c80fb188c02a8a1080db03c409b819080af01b407b814d063201f417c82f705f6280c1fb8057015e0cdc0ab818b01de0b44433418b865e0722077c0ef05a204c4473415782ae230a077c7b7103e062c1ba87a080af280c461815700ae0d04475888d0a2e03ba0abc4d91181015e501805705a2223a02bc60f00ae0d3407880ef06ea1e9a07bc06d07ee0f4403e82f905ee0bec07b886911d223b44f185b9112103de17b88bd029a01b418c83f707a201f417d82e901ee0cbc0ab81310a6a0e6c2fc85a112d5055e432853506ee0c241a083930be617742f283b7076a053c2aa8a470c4621ac4238963098503de0a6806d07ee01f417c82fb110222fc078860f068201dc02a805900ae078c0f28231069a0a4c14f8191026e03dc0ff87bc829b01f445c40ef81e2183c3d6805706be0d34411406d8646008e011814d05ee03c419b80ef00fa0b9c036829f05420f341a68195141e065a07bc8bf02ae21ca036c14d004606fc484402380fa01b4011804505ee0534078833701de0b9c0398055041a280c12a829f0ab60d3407b425580b212c20bec961036d03de0cb836306a20da4410406d804628ac271820c8047053407b807d05f20b9c036802302fa138c143851d04aa23e451b425589f213d412a428789e613bc12ac7e504220f220bec07d0046053407b80ef01e20bdc0be819591020cbc45e417d85ee0cdc17c82fb05ce06541a584f309ee08842a58211079a0a7c0be818303f6095414787b1116d084625f82a10abd06564918196804701b417b814d01e20cdc03e82f905f6230c011843d020229140ee832f042223ac457840b0329084619783d3110e204c3d4885483bb23640e4c2d111cd008e0a680f105ee0bec01182390046053407882fb10da01f417b82010392188c0ee812110ee222c4d088e483bb021c2cb85a303ba0cbc44041dd91b211cc43b41c989c605340ee807d029a03bc07b84e300da0be414f81c903060d3417b80f105f611ec4168287051607fc3a341c9839208c20eec0f701a6030c28e84ef030605f414f814f01e20be417d81fb051609543d889348047138c504806d05f20534077807d069a0bdc078833705f6065c235847101a6030c0ee802303060844145c2f905f608340fd862302fa0a3a108c1ff04221fa20cbc19706ae0dbc40642878a1624ec211421186ae1f9a0eec1dd102a204c40c87c71002202c15f81a3076622d20eec357102215a440740238f8a0d5c3e1401b8046006c03941958f92114440d406d829a03dc078807d05f20bdc17d82e700da06fc50c84e302b20844149829f054206541e6810f118621b445e81dd10d6084e432885f109a0c2c24083d306ee0adc29a832f132d0776043859d0ba222fc4bb8880832f202c1ae881682b30ca4105414d80fa01dc0df814d032e11d42718211133a188c0ac834d06e1065e03e814d032e084c114834d133a077211cc863065e21320eec1dd00ed084e03b8a19008a23f403841dd837e) (q (ReplayFast.packedGroup 6 0x72e016827905da09ec13982a905ca007401281d7075610dc25f808d033a07ec06481cb01e5070615481b505da007415d802d09c611cc51a81c103ae10dc2af819d09de294a0e0c2ed146a007401683f7031e158c064819d0ce219bc2b28672836b00a4176801d005a06d40468927069610a427684330c5609cc13d8a3508b6063c06481c0886f19c4337857b0cd510ce13c827d031a1a94353857b0d3d10a60da842904f218aa214c927036a18ac046842184e609ec00e802d0c9219343108565080e19440648241004d07060ce8620836b00a41a584e7036a12fc4f38243038207f431541c1855e0b9400e808b0c3a259421281d6836b0af415c83a908760d2c01484e7036a0bbc26580f51182108432041b5857a0ae40e081b509cd0d2e01482e50c8a0c7c1a584d909b623821a5c8ef09ba238a111c6950e160d2c35f419d886606720ebc1d704461c142b28700844715bc2bd872083af1c6c38f85690dfd074e0eb822303a500a601488c1085212ac45d442985720efe16688b88307060c38d85890e010ee6462820310e50e46123891486df22dc153889a84ff1914324856d0ca1060e2be85830dfd00a62208183005209fc1b7849d0d4a11641c843a9844e24aa1c8c499057a0ae43838437087612ec1dc822704561c3415685710da90dbe13f836f072211742328708872300a413f849b0d4a11941b7c27f0052060c2208641057a0ae421b82bd0572070425d86930d2a159434b427f88820af415c827f0876089c29042a58d2a15ac34b427f8306190211fc3bf068d00a622082ef05ca0dbc322844103060af415c823f098613d41dc802904fe07041c882a50da909fe38884530e0d08fe220864509aa231413f84dd1176060c15e82b90752089c11f843b091a1c4213fc2ef057a0ae413f43a9803a00b415882ad08e60ee41d488570a160f9c13c84bd031e0fe406484328307060c222844b088611040c184450896113421382ef089e1374224842911761b6c3848469098a08fc15681bf075206bc0f3444f8306111422585170e291136253844f0e29112e220851d08a2090c36b844b0d0911160c1844105de0b941b78183054a110e22284430e290a96152851708991146123851c889b110415d871509861c2427a849f0949111e2918638842f08cc10b41b58f7e25344fc4183836a11342238182889b283c22881b58936113422081b508411496059887e89631934324857d0c691136159849b084e1132214c2b9118a10a445c4421896218a20dac2bd005e00740da85050841114622384510d19113e22786908a3b0bbc172887d0a361414250402985de0b9415e80290f36148c2a7444d8d4a113435044c389861c5c38a857d0dad142e28586ff0e0215e437d45158ce219b42bc866e8a17142c38b85850e35142e2bf857b0e29142635c85770d8113d627a85750b0e1c7a27cc4f90aea160439044f98e3215ac38b44f58dc215b436d44d380d61982261c4c30dba15e436d44c38b0e160438d44c18c9215e432644bd897a15e42c0866f031a1b6a25ec6710e3606342c386dc894b129429184b687530bbc17283b9075112c62278648894f11242258692891b1184347447b8cce09a420f86dc811b0b9400e808d04f2022a239c13b01bd116e172831c8057050c015428786f204741434435819a288c064443382320484445427f845610ec23440cf819e09fc36f442b8a46140c2a643738232047442c43678aa20d9c1b987ea84ab010c12a44158a0e0d82203c9550232044442843e7846e09cc15643db81da019a1e1c48709be130a07fc51f12f2005407f402b843600ac1e1416789b60c1c1f581668047008c19143cf85f2245a13fc27f01950f2609f89f6878b08dc11f81b8878707cc3ed43bd8a1a0cd21dcc53f0a8a18e21d4c4e1094d07b61bb830f132d06c62408307040618340028001036207b2193c327078a0e1a1a1c34305950e0e1c182f4870b0be42728415070a129a199c2f1066626d21cdc32902d1019603284350e3903be21680ee81f70bec48c40d581aa03ea1c7c53b13090e1629f84fa86c3090c28d430b8486174a10bc4ff04ce085a179c507142d08f62848a068443142411e8220859f0c1426b83e6811f0514047414b8196033c10d814a82e31214185817084eb029c2d740bd840600f430640b7817a0dac05b40b9814e02e2131c96f12062442126c6130c11008e3198023063908ee1de831c83e306f40ea41b385f607c20d8c9031051060e226870881fb1d7412c8766818f0f1436c406780ce031c0c1826304e603f412640c780ce031c13a80f1047620b40d981b10552277213ac0670476277c13a427787721e2213ac7a5059d09b62b287428307019c139827503061caa10fc2930561060e0c7821f04c6019c139827703061fe41b487ec8307098c03382730e960da40c7821f04c6019c13987eb030615943f74183831e087c033826d04e61f740c181030f75060e1e18182843b176c179884f0222214a0cec863023a2132063c2cf01fa019c13982cf0f4a031c11d819d043a03ea0cec04503390d5e1b083da85e7045c08e88488113010404442cf80ce09cc131874b06d21d12131c50904761472126c7490e960d943a241d98e9a1d2c2b2874e833b07640ce421f8476031c07d421d855224220f4c2f90639019e11d892b00cd) (ReplayFast.packedGroup 6 0x28c415e850508e21072035c0a3030e04bc310802900d60e8421580cf0b1615d4382406b818a00940d0818700520af4017801d0572034c0dc80b30a0a119c2c0841d142e1c3c35d865d0d2211040de823304ce13fc03581d4818b283c0c381cd018a13e4012812f0c4202cc2c085830381028e0c380a302fa059450784f882fb061c31080a3004a034c059858104ae068401482bd005e007415c817d0a0a119c20e8a17088205fc32e86bb0d221c3c035823509fe07c20b2c0250c42063c0c386210146009405985830b0207040974025825e188401281650dbe050c1104165804a061c0a2c12f0c4200a4324857d0c9a0e84141850f12820142012c187025e1884014802502ca1a940d1814503f505960b281870afa19320e5c58b0b121c520b2c187004a188409783a1074600a415e82bb0a8205942c486a5034707fc09e836e82cb1b8c37f836d06a6196c32c86f080a3014438285710dfd01462c485770e3d00960c3812f0c4200a401283a10a060144051842b018a0e2c34585770d2d0316310812f0742061c1c880c4819f1c642bb86fa818b1a442c5868a814704bc046c2bd05761502028c0250c4204bc1d0808d030e00a428182bd0576150431c842b0a5214240d188a904b21b1c2bb86ca804b02342048187025e188401480510d7e08cc28080a30d2a088c0d1845d116600942358713037a0ffc20686050b8e0742012c2b90d2a068c4558409057a009427c871708f2162c26d88fb0e021a9c4568921073e03141fc83f310e2039444a88af00a626a2051c187025e1884051839f0dd6283c27c8165019d028e17682e50e020e942c5850707161c5a028c0a30052230c29b808d030e04bc310845d0c5e13f415a82b9034622ac4548217028605142ea887f10da21542f385c5014e021c20681d30b2e100402840a3830e160c2c0812f0c42028c27c81c18df605941cf86f506a21b9a051c1870b0604bc3108a0f0d160a941cf81650d0e0d44344408d830e04bc310802903820af41d0808d144e1be42c48708811b0af415d80a30df215dc046870c8383061c097862103821c2c2c1856b0df21c341cf81650dca0d4437941c18052028c3248029030e0af42118511036b15f41b486ea831f05fc37e418986d21b320c3c0270c6905fe017801d08e211d40be412f805216ac097416585760ae411f412f8c4219340148425050a18aa067c3510ded0316330801d005a1bac067852481470af405140b3803a009405982b30a0a1a5450b84d300ea20da059c02f003a034c0dc82470ba61bac059836b0cc102ce15d82b9124611bc3f287130dee0afc45c40a38a0a108a046c5410855009e17682e5004e028c059818d018a0a5c097808d07ea0d344e58514811b04bc05180b3031a02340148425080a19c2097c027011a028c059818d005a0314322829705ca0074045818f00520ab411b80c9039606741fa89ca818b028c059818d05ca0234013802905da0314212834d04fd031605180b3031a00b4172801d0116063c04680270052031420287170ce21c84097856d01960c2c38d40c5831a0b9417683ad0616130438a87190aca1c5a059c02702ca06d40c3817f018a02cc37d8719074615a438b417f836a061c04680270052109420287170e0215cc39040b3814605940bf82ed036a061c1e68189011a009c09c823d018a1bec33e865d0dce1aec38c80b307622232062c1b505ca009c1908029038203120dac027014605940c4808d0052142c21283a3036a07e437f865b06da1b8a0fcc5850c9106d637d871506ca1b9a0c3c08d005210ac12182e505da174c1d284050c990596013802905ca0c840c380c502ca02344a2802905ca009c1908187018a06d400e802d01920904046802702ca0ab20dac08d00520bb417282bb036a10941d381d78a1a0ce20e0c08d004e059412182ac836b023401382ed05ca007428583ab047a022c0e0866d0e2e1aec134843c811b028c0138029030e18ac139827904f606d404681cb85da0b940e583ad061613020e5c19d0b5619c20e0c2ed05ca0eac0ce86710afe19aa0dac01d005a0324068818f05e6142a0c3c0270c89059617782931475031606288e309ae23c2060c2e5003a022a051c027003a00b415780c1140209cc13d80a30562090c12085150192023420341119136044444040a385de00941498297052a131c05183b90d5e1acc2b386b08183009c17782bd004a0ae406082b104560a4c14b8295098e028c1dc843f0d5e1acc35584af1189030615780270486090411b80c105ca007413e8091030d030635386a50af21a8a013c0c102ca009a0c3c2bd003a0aec016827d0a821994064821c804f030401382af0c5628042104027818205940128243043e24840da847508d611c4014802f003a0abc01389f90772083c34c4165811a0aba060c1b500520b9400e80c1048611ac0b2808d011603d44f3896513f20c7427441658c5600a406081fd005e06d4238801d08ea083a060c62b0052061c0608425003a18740fe40c1830e00a4172801d0182116c0c6808b03f903060c381b500520b94017801d057613a406081d7052e253415683e7045209040fe89330c3a07e40dc84190c720cec2ac834e8183230c00e802505720304038864d0a6e05920c3c029036a09cc13c826f04f6070427481cb030e188431881030c49)))) (q (q (ReplayFast.packedGroup 6 0xe12063c04b029502364d88210805f031c046841709be00bc0f1847f011a031c20b802f03c6034c3ef890e805f061c0178a4c82af0fec0e3410d8b1615cc3b840c38186064207ac045126e21f43ef824900dd03763ef85f081af24dc37e892301b902360ce802f818e055c046842d0786148c26f848708d2105c0cb80d7005e078423b80d30a061f7c1a184fa81af137c243842d01ad02360ab84df090e031c20b842d0786040c1288469011a00bc0f0847701a603d40c2408d82ae137c24380c7082e128417589e1085a0f0c21684690ac213dc27781d1085a11a4030808d05961f540bb8229021a29420e9c7f10f3102b605681d30b02161c3c741d38eda15e43b741c38e6a1ccc2bc87308377070c0dd41c78ed21df42ba8782838707043c685690f1507062c285730f2106ee0ea878082cb1dac0b2878a836b06d40dd85870aea1e420ddc7890ae21e32056c78b0f1215f43b54031815a00c20c9c193067a06620dbc74104da1cfa0dac76b0eda15b43b8418581fa22da097c12f119503f63ab80fd04ba099c3aa417382e606da0abc1a3117504be41d82d911a1031e063812f0375031e0e1807b0602246c243815709be10b41e18469018e25e20abc1b5025e20fc0da82db087104be0da812f030e20f4422812f838601ec0c2812f0602246c0e9848709be10b40ab4185838206d40e181c7030a292a0e3c1b5038601ec180891b00c2075c525418580f60c0448d8487128e137c21681d7038e06120ebc42d07860b2c296832683a30614117834908d9070e0e881c3037507460eb81d109be121c2168469128e019410441d78c2e07460e181b5107e29240e1c1b505ae20d416a82d703a2070c01e81c1036a20cc1838841128e080404185970b46147c026809683ab1df42bc877e83a706d452541d1838206d430b8a4a83970cfc1da41c385ae06d441841c1836a061c16b883c837b0e6c04e41bb830e235a0c5c8b7117a062c44041b5917606840d3c9d303470b5446041a1830e22e20cec18711ae0b5446e418f84520d220c5c0a7031503b6025821b026e03b422f418b8bf60a1a0c4c077015e01644ec81e6830f0b3445d415f82be156a0c2c18b0989060e4d1898082ff09dc23083b282fb0cdc11c872c82eb086c09b85d882e7239c09988d082b30564490417186f20b220a1c13307a9048e07889d50c6d01f6091807c805707cc0158a3f02860cca0b5c5b10b9629020b4c2a7116d0076020807b0c3e1a7402a86330416191c11381c3003a01ba0b2c56b0f19051629d862681ab0454135401d803a0352071c01d01c504be00e875e823f00741be4119803a0bd2086c01d034d00c600e8030820707cc4f0401180220b8a001c5a90005035e1b883c280fb12141bc824b021a01f2067c0e910f1031609988f4817f080c3e940bb86f217a2001c0bf000602ea060c053061a25fc001890a816b044c4c5884281670ee40f240238046035a058c0230ced028e15d838280fb0adc0b8402380fa008a048c4111321023610281da811724a4516406b8a060d82031c90703d500ee01d8a28805f08a4031402d860a0fc2014c96d1459009e27185e0804b0f040b4401d804e0074012810f005200bc035401d805a00a4012810f05ca0af400e82bb01161504028c0510232046c42d4051910a047c426402d816200a60148027004a043c00e802d01a20bcc064402f85da0b9415d83ad0a0e0ce2014c0d3004f00a401384b080530094017808d0a1e111c05180290ae20144048819d025e0e74331836d0dd9024608780c08053143c2238025021e009c01482e5003a1b842b786d301660244140842502e60e7432b836d0d9902ce013850f088e1b842b786d3004a0aec15c819d080e04bc1ce83f50cae1b341a383550d9d028e01480cf004a009c05984250502028c2b8869a816718d42878447005a043c00e857100a21b2c1ce80cb0146040c06286828147143c22382810d510236012810f004e007401682b9011a0344064850d064a028c1ce80b3088e0142059c6cf06b21b4a051c025021e007401680d10a1a0aec19a408d804e028c35b808d066e0622046c027004a043c05986e10ade1b4c1ce86cd016a0234442825f08f61b0a059c523057a0aec2a086390a1a1b3405a888504be094436140a3857615c40eb80a3016301ac01240a3804a043c17682e5074e02340518885054e099412d88790d821ad41fa81748147028c47f82510162040c35a80b50d8902c633a80b50cf1028e37680b50d8100be012810f004e0af400e82bb005a1b6c01780a3073a1ba405886bd01a2099405a81448163009401386db005e0e743748029057a0aec06786c904b602cc097865f016205162a08884825f143c15e82bb0a8205ca059c10f003a00b405980ca819f143c29482710a9902ce01786c90166040c33f80c5830a0dba051c2bb077a00a42128025014602ce14086a48147043c00e802d01a201ae08782e5003a022c0ce402f821e0bb4172801d005a014437f85230c72143428783a701a21ba435e838d016a222a012c02905da0af4017801d057618840978187004a01ac05180c507420e8c0288523019e1bfc0e5854102d602cc0dd40cf8c4204bc0c3806b018a0e841d1858906d21b8a062c183073e06d432440b386de27440fe40a3830e0514035c025005200bc00e80c500d6) (q (ReplayFast.packedGroup 6 0x2294440803f117d002618988b711861204004410791820b6c41b40d181a2041646080f585a222e2004c1150011038e0c088f681a30ebc29989f10c9e038a001c127042a000c4b74081917a01ce44d863b000f001c45d406b800e20e2018c007115900b60038860803b01ec020805b0061001e035800700e6007401683be803b121403983bf117e135c07a800703460fb44fe8431084e007402a8305062e17b42f785990c020204259888104020fbc4d940bf866e06543ba401d81ea0344003c873062a001c017801d118902ce45f81550a25007626b801d00d7001c18a806a803b01cc18383ed062e17ac2d1807302a202fa003c8c301ea0efc00e8315003e226c1f681a313a62314182800713c9007600e885710e602cc07a401d803a024c26d81a3059a01cc0aa83df0bd6168c3e980f50772274c45c407381ea0c5400f889a803b22fc0d1801d117a01cc07a80d190ae02ce06883be80e703d41f082cd1172016c4e9871d118a109c4f285ef0c0202ca033c067116d007600e810501e900760838857118a03d400e889b10e60fb44f285eb0772168c2e48072820f03d418a801e812b05440bd401193e618340028912801700444794009849605440b585a5012a002c004810703dd048e2e181bc8237145c2ab858c80cf120c033410d84c6229205bc1510a2500fe053803f042a046c4b385b30b5202da04bc773012d02b60a885a710e9019e08b8379015900b601684d700cd040e1c483731095036e2cc85b107ae270205ec4850179000e00185cc8023004446a40ad828a092c151408981d61c8a039c9bd1051007e45d801f021a01ca037c04503be01ba00fc0ad0112273400f40899176007c03c80890315007e00f80ad005e22ec4398307099a215c1f583170bda17ac2cc85a307721e72056c073003e068406d80410159036e46180730342274c46288bb10e606c442b40ad80b61f5c4af4073803e13b401784ea803f01cc017801f133a040c1fa88bb015a036a081c8bb00e600bc0568073005e007c4ce820d1176231445e83b9060a0b3c24286ad137e17b206dc20d07720fac3fe4073918622ec03983bf0392068a039c07300f216ac45d84db114a120c24786070b9212441008633020a0ee2039c8c31176136c0918857034604bc439899d02ee266c08188bf01b6231403988b906822092097c2cd1172274c0d888c4824722ec42b88a5007a059c43981a3021b040c1df4105834e0efa018c2c713e200c2061c53b056e0de42c985f30185040e02a898c800f001c2f640fd910e2202006c00d078d03d616b8836811303c409a825501110376098897681af060c05c40c5826617d406240d386ee0f4c29d8392801b00342cd40d18082180a061c17106c60e62055c5ad07310246078817480cf01842ab830307ba17ac03382990bca0804213882b07760b2a00fc8bf003e22ea033c06109ae0f7418785570bde17ac14c86010bca109c48082cb05c2072a00fc2d700d6007c017883700ce01ce2b18a0902b6272200fc01f117501ae01788c4803f22fc00f802f118a155c181887309ae01aa00fc01f114901ae242820312de184425a406789ae27b200fc92f003d01461b381d2803f019c022801f00a203c4035853d0a92150c09c8a4309f612dc0cf860b02460e742a983c5032501ae00f806700d600bc039406b80d602440f1891501a60372048c95301e901ae0228417093e0acc43e8937032d019e03380510096007c2a1853d00d6030c055899909f602440d040c3803e00bc4a581b501a6030a035c549009604e42a1853d005e252c068806b015624b406b84b70825034628c81b480a3007c0338549005e252c0688a0d00a1034600f80670a9200bc4a581b5047a030e017801f129606d40338549116e107c3d9810d038e0e8448a816d018501460c283a100a2035a033c01f005e252c0b98a0d005e252c03340ab8272290c055833107b6034206bc7330e6215b439b4073929605ca00fc02f003e105c03982fd09420d74245810301ae093c45b88c501fa135c45d40fd8f161e340bf856501a61e2206bc165117602b626b88c480e7007c0178103116e08341dc88bd0a721d4a033c3d902ad007e033801f027a269200fc06705fa041401780ad0a6204bc06b841501fa063400f84a1030e070c1998050803f01140d7849700e6007c08c418d815a019c17e812f01ae10540c8412f85fa0bc41c0837f096e128207ec3a9129e24b40db843908ca118c1dc87fe81af0e940c683ac815b02b407e891f01ad03f60178067020a063c49b82fd123e1284097825301f9019e03381a0832f19ec2f8417f8ec61e2c130875a82e70fec0c240d781ae0d5a033c92f020a065c0b9805b02fe17c41ec83fb055a22dc116829100ce06ac3ac4067808a01bc033875882ff05cc022802f0806128a0b9c02f020a065c493892d02e605fc22a41738a62061c0b981a882ff065c082892d075200bc4938531131206dc0c381a902fe05ca0c7c91f0dfa24dc022805b0372071428c8521059613cc0c74197815a00bc1fd81970ac6157411284ef0a35065e1ec81c6820b04140f984a308360d840c8c02f0a6207620c3c18d037504160f984a308360414112851b01590416017856303e6128c20d8519020906160c281c10f1215bc3c641858f061dfc2b6877c82ef01544c1414b881e) (ReplayFast.packedGroup 6 0x101445288c108162072015c00d000e0bec000813b133e009c00f85351232229441b80391181009e00380271179007e0068007000227ec024861d066e06cc2128405032a1dda00bc32f015602e2008c32f01a50036461800d000e004427181068023215c0068011106e18242ce85d106f5004645e802d000d00364618001000e003401583f710ae00ec00888bd002e0c3415b848306f224741bd401791ba0f8c29a85170079004601583f71252016c1d7833700ca007c5018345121201bc0fd8050801b004401888bf06220004006800712320ba42718057098e1554262842706460f440a680111172014c1a082c10bbe17fc1da83771179003600889ef0022215c00380d9010620dc000863b03ba00041bb83d3001a0b4444380c5111e2344078860f002e04dc0c4400d87a60ddc000804501e2010c30780c500ee02bc02c88c9012200340f34045910e2222008c857000e00440838027000224a445e803f81fa22fa008c4e3002100f63c08a0b0efd00ee0138006805b273c000402b89c61b42013c63b0001007e1fb8a0502bd005e078804b026e03b410d8175019a10d4010850d00de0aa414d806c80230c7c174828c801b04dc4eb400b865e21e2000c89b000a00bc000400385f624c2000c001118a002c00182ff001a007c00383f30c950036008800b0006005c0a0801f001a00c200fc011020d005e0088837117e044402740118016000c003899f0282091407d8104801b03bc07f400b917a001c00080030016231407d88c1118616dc4cf82fb07ca280429a800d027e00442128169114a04042058802801b091407a400b80060f9441b80eb001a002c45f83110075002e41b88c305f60f9400888a50016049a008c3c900cd002e00088c509c60bec16988b9004e10b426482010922002c2e7400d906e03ac1f282751101002e2e883e88007215c4618007000a004400182f7002e044c05a80851172165c2998619117e0c6c25c811e800700140088151022601fc45e83e501820de400180bb11720394440805b13a6010c03a88c1039a003400588a4801b102c0064011800e20dc008801f07ca0bdc45e401f81ee0042005c3c70016269a008c11301d600d449e80948017029419680c6801324fc042400580022312001c15101b616f404a40018016226c00f8005000e00040048837110216dc07381f503ee229400888b7032a000a00fc005000e0004004800b095a024c41b88c3110209144cf88b9021e007c32780a70772026c45f401f8002120418988bd032a0f940164005800a001c45e801f0c9e22fa00fc09310ae00044408125062612b40aa83190b76168c1dc809880030024000801f008e22dc00388370b6e267c0fa8141114a22f44b7824b0b9e16d416f401f80020024003801f106e22f40a0899e803f001c000800906260f9441b88c3133e1204087813f003e22da000c017001212b40498001000a215c0038837117a010c01e83b901a2139420b831b005622fc45b812906b500f60048001000a001c41b8043117a005c25680d1114a139418d80b2800b215c18984ad01260ee400240018002215a004c00b1136001c16d88c1095600f4086803f117a27fc004403f81d60c4c1f2803a807b01cc42b4011871202da000c00111850016242801080030c4c1018457000a000404b403b822e02b2016c11702a225741ca401f82e205444ae401b865e163a005c09300760c4c25683b9049a20dc0b7803b00fe01ac016800b003e12b400d84ab020900ee005803b125e215a01dc00b000e05bc01e8a4f13f6007c01f4031906e007616988b8803701140e480708017024c0b7800b01020e2400389fb095a0cdc10683b90ea22202005c8c310ae002c41b803508ad002e003801f02de006c4fd8081001600741458030803b002c00d800702de02044fd801f095a0074018c8ed1122241446f400b800e006c4cf810f008211cc0b7808113f6007c189848100160a2c01888db0186233a005c16f00360204003804108e601e44fd801f095a0074240899f021e0c4c01d837707a6287429d83970bee17cc0bc8a15091e133c005403b91b601f4467401b803e05bc01680bf003621a44768887112203c449484f113dd006e05f816f005a011400f84ad0902038c0f181c909e2243c00d863d01e2016451e847d099a084c01d803187a612041c488b9032a00c201dc03b1119038e0b7802d008a007c256810500e3016c1d7853312be038c03840838106236a05fc16f0101020e16888ea803f007c16280068073102c01c81cf0349007e00f88570626024c256883707720932039c035017e020a00fc16f00e60b1400f412f861226ea017c90d005d0456270802e8207052c1e740bf8b2e168c488407380e6040c08a8389003e0fdc27880f107c602fa081c01f095a040a08ac01f0c7622f2081c79f0da20be42734073805a00f408a8894807b2144016c073005a04bc42b88bd07c622fc1bb8557007a22e449480fc807b22fc1898341076a0a7c2fe402d820600b4039803c825f043441b403d8da212ac42b84cd1186229445e84810a6a00f4090852e820700b40398103020d049e16d88c082070fdc42b81e9114a22f408289291186040c460829d110102f6169889280630adc29a81ec805b0c4c01880bd005901ae00f806a822b0c4c05e40b7810202dc452403f916e))) (q (q (ReplayFast.packedGroup 5 0x17941bb82f9005e03dc012830f11890006010800080730dd4000403786520002011c023000100a601480008067022c000403182c20002016c975000100964fa80008037018c00040178c2a000200ac6230001004e02a80008017000402f81bf12410026000800900160104058400b80020024015883701f2002c04e801501be17040a4828503ee00940098001066e185400b801b1179005e44880bd0a6a1ca2009c0010056002441b800b0c2a190c100809d002a170406f8149036607dc087804d005a00dc05380171146228444c80b9056e066c0094017805600c444b8535002d00c60538037033612442e685a90b2202e415b889e804b03ac067400b80120bec18e800b000200ac41b80eb01d20094016c2d310f5002e01580f9066e002c392802b078203e41a887268017194c004c02b028e08740be8001001200ac00588370c46053c44e859510f1002e0158009019e00ac004889d00560024005802b0bb601fc0a3806901f200b2004c07f005622f40a38009006220da004c8bd0002188c0a7812b07ca0de44d5836b001100c6095802b00d20222002c12b000900861188207013e0082016c3370f2900ae0158000802f0de400b402b800e01741fb89b1005a057404682e7035a0f2c4b8802a805b001c01682e7011900b600383f702ba0284368402580c218544c7832901c20092010c2ab026e03cc10c8199019a008449289210f6a27aa015c55f02c600aa00cc019116e122c27b830103ee14fc2548007125e040c50f40198032023c45b4019803222da015c2a10c850066000802b090e293c50d80151242048c00080070602284c003800114360054490802b135e000450d80151242122424388f9065227340238a4f03ee24bc0ac8647044e00b400c84e50926087c1448221076e0b0a00cc0011436005404e8019008e07dc180868109460f042a2835f065500b60008487143600540ac8227013a011c52781f7125e12544168951051100ae003830100f600ac05188b70002293c50d8015037a08bc0168a4f07fa1a02016c11502b100ae180807b023222dc0008301143600541c3823b0139003e00782dd021100164e1859d0b7e0012010c021002a032200fc8bd003e00060008872803f18ec01180290066010401588811136215c32786330402230c09280870b3e180400f88be80570bdc18e84ab140600a4256864f051e18ec02a83290c6623042568517117e220444d855701ce1ebc4e3820a803f120400f4027819603340548a32803f1344480400d82660e3a002c3e50ca90006002802f1186001c00682fb1232009c1c48007001a000401589fb003e04042128337032a) (ReplayFast.packedGroup 4 0x1400c400b800e0bec49880108013001c00a8837000200ac44d800307120024002885705f624c400d88b68003000c2f288bf07a6000445c82d3025e20dc0a78014800322fc1e9801310ae001c005889b004604841bb8003120e0e2400b8033029e20dc00780350042230c4db800d118a000445b4023802600fc42b40138016226c0018907000e27ec440895b1302053c016813b0023092c45b400b800e000c45f800b10ae0bec4838011002620dc16988b9002e053c06b88808027002c42b80070082008a008c93102a622da005c00b000a20da005c0030bca00540a7897b117200cc07e400585a6001445c814f002d000e2f985970006215c01288bf07a6037444080111136050c09085e3116e0cb40058957106d002e09b801312e603c402180370016009a008c5f30006215c01288bf01ba22040088597000e270c41b84ab00660412012c0070006215c2cb83890056009400440118006215c2f98010804b226c4e18019805220da008c37b1185000e2f980070032230c01288bf002222dc0018881023a25da008c025117e001c0968011113627ec4404025800e0bec1c4802b0012226c49883e502e222da00cc5d70032009445f802b11360a9c29c80d4804b006430d800707a6009426684e5022a230446285390235009633480068043)) (q (ReplayFast.packedGroup 1 0x164628005106e000c00e40058002007c0034003800222f400382f7007200c2000c0090006241c000802b1136053c1bc842f1102045c085800b10ae) (ReplayFast.packedGroup 0 0xe000445e82f7000a2464460800301e9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14392 : (runProg 6 (evenMask 217) (s14392,get4 s14392 0) p14392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h22 h24 h34 h36 h38 h44 h72 h77 h85 h88 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u13 := (R (R (R (R (R Z7333 u24 24) u34 34) u77 77) u88 88) u98 98)
  have u21 := (R (R (R (R (R Z7568 u24 24) u34 34) u85 85) u88 88) u98 98)
  have u64 := (R (R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98) u128 128)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s14392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5618,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1148,(R u57 Z2497 57),Z3756⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R (R Z7228 u24 24) u34 34) u88 88) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1544,(R u37 Z2703 37),Z4250⟩,⟨(R Z617 u108 108),(R u101 Z1941 101),(R u57 Z2955 57),Z4668⟩,⟨Z807,(R u101 Z2310 101),(R u64 Z3279 64),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1357 u89 89),(R Z2591 u98 98),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z7458,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u91 Z1597 91),Z2800,(R Z4352 u22 22)⟩,⟨(R u13 Z680 13),(R (R Z2061 u72 72) u103 103),(R (R (R Z3103 u108 108) u123 123) u128 128),Z4732⟩,⟨Z883,Z2371,Z3380,Z5025⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6844 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1426 91),Z2647,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z488,(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),Z488,Z488⟩,Z1791,Z2850,Z4468⟩,⟨Z715,(R u44 Z2175 44),Z3194,(R (R Z4797 u8 8) u72 72)⟩,⟨(R u91 Z971 91),Z2415,Z3491,(R Z5221 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6993 u34 34) u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1507,Z2665,Z4116⟩,⟨⟨(R u91 Z557 91),(R (R Z7744 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 Z1885 37),Z2888,Z4552⟩,⟨Z768,(R u44 Z2233 44),(R (R Z3260 u123 123) u128 128),(R (R Z4842 u8 8) u72 72)⟩,⟨Z1030,(R u44 Z2446 44),Z3661,(R Z5460 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5750,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1195 u85 85) u88 88),Z2541,Z3816⟩,⟨⟨(R Z294 u72 72),(R (R Z7248 u34 34) u98 98),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1548,(R u101 Z2732 101),Z4284⟩,⟨(R u13 (R Z640 u5 5) 13),(R u37 Z1969 37),(R u121 Z2976 121),Z4684⟩,⟨Z815,Z2329,(R u64 Z3283 64),(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5857,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1381 91),Z2600,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),(R (R Z7512 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1635,Z2804,(R Z4368 u22 22)⟩,⟨Z685,(R u121 Z2106 121),(R u121 Z3138 121),(R (R Z4749 u8 8) u72 72)⟩,⟨Z914,Z2378,Z3415,Z5033⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1430 91),Z2652,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z506,(R (R Z7688 u34 34) u98 98),Z506,Z506⟩,(R (R Z1814 u100 100) u103 103),(R Z2857 u103 103),Z4504⟩,⟨(R Z720 u77 77),(R (R Z2219 u108 108) u123 123),Z3204,(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨(R u91 Z980 91),(R Z2429 u103 103),Z3517,Z5384⟩⟩,⟨⟨⟨Z141,(R (R Z6998 u34 34) u98 98),Z141,Z141⟩,Z1519,Z2677,Z4162⟩,⟨⟨(R u44 Z580 44),(R (R Z7756 u34 34) u98 98),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u101 Z1892 101),(R (R Z2909 u88 88) u128 128),Z4612⟩,⟨(R Z773 u77 77),(R u44 (R u36 Z2237 36) 44),(R u64 Z3267 64),(R (R Z4852 u8 8) u72 72)⟩,⟨(R Z1040 u88 88),(R u64 Z2451 64),Z3670,(R Z5474 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5795,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1199 u88 88),Z2571,Z3825⟩,⟨⟨Z298,(R (R Z7254 u34 34) u98 98),Z298,Z298⟩,(R u91 Z1580 91),(R (R Z2778 u22 22) u38 38),Z4300⟩,⟨(R u13 Z672 13),(R u37 Z1973 37),(R u121 Z2980 121),Z4700⟩,⟨(R Z824 u72 72),Z2348,Z3321,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6721 u34 34) u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2630,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z472,(R (R Z7527 u34 34) u98 98),Z472,Z472⟩,(R (R Z1657 u88 88) u128 128),Z2827,Z4416⟩,⟨Z689,Z2150,(R u121 Z3149 121),(R (R Z4764 u8 8) u72 72)⟩,⟨Z924,Z2392,Z3443,(R Z5089 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6936 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1496 u77 77) u89 89),(R u36 Z2657 36),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z510,(R (R Z7693 u34 34) u98 98),Z510,Z510⟩,(R u44 (R u36 Z1826 36) 44),(R u64 Z2861 64),Z4526⟩,⟨(R u13 Z726 13),(R u44 (R u36 Z2225 36) 44),(R Z3208 u128 128),(R (R Z4817 u8 8) u72 72)⟩,⟨(R Z1011 u24 24),Z2435,Z3524,Z5409⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7085 u34 34) u98 98),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1533,Z2684,Z4184⟩,⟨⟨Z602,(R (R Z7766 u34 34) u98 98),Z602,Z602⟩,(R u101 Z1901 101),(R u121 Z2932 121),Z4624⟩,⟨Z778,(R u44 (R u36 Z2241 36) 44),(R u64 Z3271 64),(R (R Z4858 u8 8) u72 72)⟩,⟨Z1138,(R u64 Z2455 64),Z3696,(R Z5491 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5801,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1345,Z2582,Z3868⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z7408,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1590 91),Z2790,(R Z4316 u22 22)⟩,⟨(R u13 Z676 13),Z2051,(R (R (R Z3099 u108 108) u123 123) u128 128),Z4720⟩,⟨(R Z829 u72 72),(R Z2354 u38 38),Z3373,(R Z4959 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6821 u24 24) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1422 91),(R Z2642 u123 123),(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z481,(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),Z481,Z481⟩,(R u101 (R u65 Z1698 65) 101),Z2833,Z4444⟩,⟨Z710,(R (R Z2167 u98 98) u108 108),(R u64 Z3174 64),(R (R Z4775 u8 8) u72 72)⟩,⟨Z933,Z2406,Z3449,(R Z5211 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6976 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1501,(R u36 Z2661 36),Z4094⟩,⟨⟨(R u91 Z546 91),(R (R Z7735 u34 34) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u36 Z1837 36),(R u64 Z2870 64),Z4542⟩,⟨Z755,(R u44 Z2229 44),Z3251,(R (R Z4831 u8 8) u72 72)⟩,⟨Z1018,(R u64 (R u44 Z2441 44) 64),Z3613,(R Z5441 u22 22)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z7192 u34 34) u98 98),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1540,(R Z2696 u100 100),Z4220⟩,⟨(R Z613 u108 108),(R u101 Z1934 101),(R u121 Z2942 121),Z4652⟩,⟨Z796,(R u37 (R u13 Z2285 13) 37),(R u64 Z3275 64),(R (R Z4875 u8 8) u72 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z2476,Z3749,(R Z5506 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5741,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1164 21),(R u121 Z2516 121),Z3780⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z7232 u24 24) u88 88),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,Z1545,(R u37 (R u21 Z2710 21) 37),Z4252⟩,⟨(R u13 Z621 13),(R u37 Z1960 37),(R u121 Z2973 121),Z4670⟩,⟨Z809,(R u101 Z2313 101),(R u64 Z3280 64),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5832,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1364 27),(R Z2592 u98 98),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),Z7476,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u91 Z1598 91),Z2801,(R Z4356 u22 22)⟩,⟨(R u13 Z681 13),(R (R (R Z2062 u72 72) u100 100) u103 103),(R u121 Z3132 121),(R (R Z4733 u8 8) u72 72)⟩,⟨Z898,Z2374,Z3382,Z5026⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6845 u34 34) u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1427 91),Z2648,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z498,(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),Z498,Z498⟩,Z1811,(R Z2853 u103 103),Z4472⟩,⟨Z716,Z2207,Z3201,(R (R Z4798 u8 8) u72 72)⟩,⟨(R u91 Z973 91),Z2418,Z3496,Z5277⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6995 u34 34) u98 98),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1510,(R u36 Z2666 36),Z4120⟩,⟨⟨(R u91 Z558 91),(R (R Z7745 u34 34) u98 98),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2891,Z4596⟩,⟨Z770,(R u44 (R u36 Z2234 36) 44),(R (R Z3262 u123 123) u128 128),(R (R Z4845 u8 8) u72 72)⟩,⟨Z1031,(R u64 (R u44 Z2447 44) 64),Z3663,(R Z5461 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5789,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1196 u85 85) u88 88),Z2554,Z3817⟩,⟨⟨(R Z295 u72 72),(R (R Z7251 u34 34) u98 98),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1549,(R u101 Z2734 101),Z4288⟩,⟨(R u13 (R Z642 u5 5) 13),(R u37 Z1970 37),(R u121 Z2977 121),Z4688⟩,⟨Z816,Z2341,(R u64 Z3284 64),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5869,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1387 91),Z2623,(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z7522 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1644,Z2805,Z4404⟩,⟨Z686,Z2112,(R u121 Z3142 121),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨Z920,Z2379,Z3417,Z5039⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6905 u24 24) u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u13 Z1455 13) 21),Z2654,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z507,(R (R Z7689 u34 34) u98 98),Z507,Z507⟩,(R Z1815 u100 100),(R Z2858 u103 103),Z4512⟩,⟨(R Z721 u77 77),(R (R Z2220 u108 108) u123 123),(R Z3205 u128 128),(R (R (R Z4810 u8 8) u22 22) u72 72)⟩,⟨Z985,(R Z2430 u103 103),Z3519,Z5403⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6999 u34 34) u98 98),(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1524 u22 22),Z2678,Z4164⟩,⟨⟨(R u44 Z583 44),(R (R Z7759 u34 34) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u101 Z1893 101),(R (R Z2910 u88 88) u128 128),Z4616⟩,⟨(R Z774 u77 77),(R u44 (R u36 Z2238 36) 44),(R u64 Z3268 64),(R (R Z4855 u8 8) u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R u64 (R u44 Z2452 44) 64),Z3689,(R Z5478 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5796,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1200 u85 85),Z2574,Z3830⟩,⟨⟨Z300,Z7259,Z300,Z300⟩,(R u91 Z1584 91),Z2781,Z4304⟩,⟨(R u13 Z673 13),(R u37 Z1974 37),(R u121 Z2981 121),Z4704⟩,⟨(R Z825 u72 72),(R Z2350 u38 38),Z3323,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z6738 u34 34) u98 98),Z35,Z35⟩,(R u27 Z1395 27),Z2632,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z475,(R (R Z7528 u34 34) u98 98),Z475,Z475⟩,(R (R Z1658 u88 88) u128 128),Z2829,Z4420⟩,⟨Z691,Z2162,Z3158,(R (R Z4765 u8 8) u72 72)⟩,⟨Z929,Z2401,Z3445,(R Z5090 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6940,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1498 u77 77) u85 85) u89 89),Z2658,Z4054⟩,⟨⟨Z511,(R (R Z7694 u34 34) u98 98),Z511,Z511⟩,(R u44 (R u36 Z1827 36) 44),Z2862,Z4528⟩,⟨(R u13 Z728 13),(R u44 Z2226 44),(R Z3210 u128 128),(R (R Z4824 u8 8) u72 72)⟩,⟨(R Z1012 u24 24),(R u44 Z2436 44),Z3525,Z5412⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1537,Z2688,Z4188⟩,⟨⟨Z603,Z7783,Z603,Z603⟩,(R u101 Z1902 101),(R u121 Z2933 121),Z4628⟩,⟨Z783,(R u44 Z2242 44),(R u64 Z3272 64),(R (R Z4868 u8 8) u72 72)⟩,⟨Z1139,Z2463,Z3742,(R Z5503 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5802,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1350,Z2585,Z3887⟩,⟨⟨(R Z326 u5 5),(R (R (R (R Z7424 u24 24) u34 34) u88 88) u98 98),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1591 91),Z2792,(R Z4328 u22 22)⟩,⟨(R u13 Z677 13),(R (R Z2058 u100 100) u103 103),(R (R Z3100 u123 123) u128 128),Z4724⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2355 u38 38),Z3375,(R Z4963 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6829 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1423 91),(R Z2644 u123 123),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z482,(R (R (R (R Z7644 u24 24) u34 34) u88 88) u98 98),Z482,Z482⟩,(R u101 (R u65 Z1703 65) 101),Z2837,Z4456⟩,⟨Z711,(R Z2168 u98 98),Z3178,(R (R Z4777 u8 8) u72 72)⟩,⟨Z934,Z2407,Z3469,(R Z5213 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6982 u34 34) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1503,Z2662,Z4096⟩,⟨⟨(R u91 Z548 91),(R (R Z7736 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u44 (R u36 Z1838 36) 44),(R u64 Z2873 64),Z4544⟩,⟨Z758,(R u44 Z2230 44),Z3257,(R (R Z4834 u8 8) u72 72)⟩,⟨Z1019,(R u44 Z2442 44),Z3620,(R Z5443 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z7193,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1541,(R Z2697 u100 100),Z4226⟩,⟨(R Z614 u108 108),(R u101 Z1935 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4660⟩,⟨(R Z799 u8 8),(R u37 (R u13 Z2291 13) 37),(R u64 Z3276 64),(R (R Z4880 u8 8) u72 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z2482 u108 108) u128 128),Z3750,(R Z5507 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5747,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1193,(R u121 Z2529 121),Z3783⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z7238 u34 34) u98 98),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,Z1546,(R u37 (R u21 Z2716 21) 37),Z4272⟩,⟨(R u13 Z628 13),(R u37 Z1961 37),(R u121 Z2974 121),Z4672⟩,⟨Z810,(R u101 Z2316 101),(R u64 Z3281 64),(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5834,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1379 91),(R Z2593 u98 98),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z406,(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),Z406,Z406⟩,Z1606,Z2802,(R Z4360 u22 22)⟩,⟨Z682,(R u121 Z2093 121),(R u121 Z3136 121),(R (R Z4742 u8 8) u72 72)⟩,⟨(R Z906 u22 22),Z2376,Z3384,Z5029⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6848,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1428 91),Z2649,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z499,(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),Z499,Z499⟩,(R (R Z1812 u100 100) u103 103),(R Z2855 u103 103),Z4480⟩,⟨Z717,Z2214,Z3202,(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨(R u91 Z977 91),Z2420,Z3512,Z5278⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6996 u34 34) u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1512,(R u36 Z2667 36),(R Z4132 u22 22)⟩,⟨⟨Z565,(R (R Z7754 u34 34) u98 98),Z565,Z565⟩,(R u101 Z1890 101),Z2897,Z4600⟩,⟨(R Z771 u77 77),(R u44 Z2235 44),(R u64 Z3265 64),(R (R Z4846 u8 8) u72 72)⟩,⟨Z1035,(R u44 Z2448 44),Z3666,(R Z5462 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5793,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1197 u85 85) u88 88),(R Z2565 u34 34),Z3823⟩,⟨⟨(R Z296 u72 72),(R (R Z7252 u34 34) u98 98),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1550,(R (R Z2776 u22 22) u38 38),Z4292⟩,⟨(R u13 (R Z643 u5 5) 13),(R u37 Z1971 37),(R u121 Z2978 121),Z4692⟩,⟨Z819,Z2342,(R u64 Z3285 64),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5870,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1388 91),Z2626,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z7523 u34 34) u98 98),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R (R Z1654 u88 88) u128 128),Z2806,Z4407⟩,⟨Z687,Z2117,(R u121 Z3143 121),(R (R Z4759 u8 8) u72 72)⟩,⟨Z921,Z2380,Z3420,Z5051⟩⟩,⟨⟨⟨Z88,(R (R Z6907 u34 34) u98 98),Z88,Z88⟩,(R (R (R Z1494 u77 77) u85 85) u89 89),(R u36 Z2655 36),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z508,(R (R Z7691 u34 34) u98 98),Z508,Z508⟩,(R u44 (R u36 Z1823 36) 44),Z2859,Z4520⟩,⟨(R Z722 u77 77),(R (R Z2221 u108 108) u123 123),(R Z3206 u128 128),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨Z989,(R Z2432 u103 103),Z3521,Z5404⟩⟩,⟨⟨⟨Z175,Z7022,Z175,Z175⟩,Z1527,Z2680,Z4176⟩,⟨⟨Z592,(R (R Z7760 u34 34) u98 98),Z592,Z592⟩,(R u101 Z1898 101),(R (R Z2911 u88 88) u128 128),Z4620⟩,⟨(R Z776 u77 77),(R u44 Z2239 44),(R u64 Z3269 64),(R (R Z4856 u8 8) u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R u44 Z2453 44),Z3690,(R Z5479 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5797,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1324,Z2578,Z3854⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z7401 u34 34) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1585 91),Z2784,Z4308⟩,⟨(R u13 Z674 13),Z2011,(R u121 Z2982 121),Z4712⟩,⟨(R Z827 u72 72),(R Z2351 u38 38),Z3326,Z4912⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6796 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1400 27),Z2639,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z478,Z7534,Z478,Z478⟩,Z1659,Z2830,Z4424⟩,⟨Z708,(R (R Z2164 u98 98) u108 108),(R u64 Z3172 64),(R (R Z4766 u8 8) u72 72)⟩,⟨Z930,Z2403,Z3446,(R Z5091 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6949 u34 34) u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1499 u77 77) u85 85) u89 89),(R u36 Z2659 36),Z4078⟩,⟨⟨(R u91 Z541 91),Z7701,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u44 (R u36 Z1835 36) 44),(R u64 Z2864 64),Z4532⟩,⟨Z733,(R u44 Z2227 44),Z3211,(R (R Z4826 u8 8) u72 72)⟩,⟨Z1013,(R u64 Z2438 64),Z3568,(R Z5431 u22 22)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z7113 u24 24) u88 88),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1538,Z2691,Z4204⟩,⟨⟨Z605,Z7803,Z605,Z605⟩,(R (R u101 Z1904 101) u103 103),(R u121 Z2939 121),Z4636⟩,⟨Z784,(R u44 (R u36 Z2243 36) 44),(R u64 Z3273 64),(R (R Z4869 u8 8) u72 72)⟩,⟨Z1140,Z2465,Z3746,(R Z5504 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5805,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1355 u89 89),(R Z2588 u98 98),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7447 u34 34) u98 98),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u91 Z1592 91),Z2794,(R Z4342 u22 22)⟩,⟨(R u13 Z678 13),(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z3101 u108 108) u123 123) u128 128),Z4726⟩,⟨(R u65 Z859 65),Z2367,Z3376,Z5021⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6839 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1424 91),(R Z2645 u123 123),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z484,(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),Z484,Z484⟩,(R u101 (R u65 Z1704 65) 101),Z2839,Z4460⟩,⟨Z712,(R (R Z2169 u98 98) u108 108),Z3192,(R (R Z4781 u8 8) u72 72)⟩,⟨(R u27 Z945 27),Z2412,Z3470,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1504,(R u36 Z2663 36),Z4108⟩,⟨⟨(R u91 Z554 91),(R (R Z7737 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 Z1882 37),(R u64 Z2876 64),Z4548⟩,⟨Z759,(R u44 (R u36 Z2231 36) 44),(R (R Z3258 u123 123) u128 128),(R (R Z4836 u8 8) u72 72)⟩,⟨Z1025,(R u64 Z2443 64),Z3642,(R Z5445 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z7196,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1542,(R Z2698 u100 100),Z4240⟩,⟨(R Z615 u108 108),(R u101 Z1939 101),(R u57 Z2951 57),Z4662⟩,⟨Z804,(R u101 Z2304 101),(R u64 Z3277 64),(R (R Z4885 u8 8) u72 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z2484 u108 108) u128 128),Z3752,Z5568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5748,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1194,Z2537,Z3810⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z7242,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1547,(R u101 Z2729 101),Z4280⟩,⟨(R u13 (R Z639 u5 5) 13),(R u37 Z1962 37),(R u121 Z2975 121),Z4676⟩,⟨Z813,(R Z2325 u77 77),(R u64 Z3282 64),(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5854,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1380 91),Z2594,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z7503 u24 24) u88 88),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,(R u64 Z1622 64),Z2803,(R Z4364 u22 22)⟩,⟨Z683,(R u121 Z2102 121),(R u121 Z3137 121),(R (R Z4743 u8 8) u72 72)⟩,⟨Z910,Z2377,Z3386,Z5032⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6891 u34 34) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1429 91),(R u36 Z2650 36),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z501,(R (R Z7661 u24 24) u88 88),Z501,Z501⟩,(R (R Z1813 u100 100) u103 103),(R Z2856 u103 103),Z4488⟩,⟨(R Z719 u77 77),(R (R Z2217 u108 108) u123 123),Z3203,(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨(R u91 Z979 91),Z2427,Z3515,Z5383⟩⟩,⟨⟨⟨Z139,(R (R Z6997 u34 34) u98 98),Z139,Z139⟩,Z1513,Z2675,Z4148⟩,⟨⟨(R u44 Z578 44),(R (R Z7755 u34 34) u98 98),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u101 Z1891 101),(R (R Z2907 u88 88) u128 128),Z4608⟩,⟨(R Z772 u77 77),(R u44 Z2236 44),(R u64 Z3266 64),(R (R Z4847 u8 8) u72 72)⟩,⟨(R Z1037 u88 88),(R u64 Z2449 64),Z3668,(R Z5473 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5794,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1198 u85 85) u88 88),Z2568,Z3824⟩,⟨⟨(R Z297 u72 72),(R (R Z7253 u34 34) u98 98),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1552,(R (R Z2777 u22 22) u38 38),Z4296⟩,⟨Z671,(R u37 Z1972 37),(R u121 Z2979 121),Z4696⟩,⟨Z822,Z2345,Z3317,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5871,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1390 91),Z2627,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z459,(R (R Z7526 u34 34) u98 98),Z459,Z459⟩,(R (R Z1656 u88 88) u128 128),Z2811,Z4408⟩,⟨Z688,(R u44 Z2130 44),(R u121 Z3144 121),(R (R Z4761 u8 8) u72 72)⟩,⟨Z922,Z2381,Z3441,Z5055⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6911,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1495 u85 85) u89 89),Z2656,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z509,(R (R Z7692 u34 34) u98 98),Z509,Z509⟩,(R u36 Z1825 36),Z2860,Z4524⟩,⟨Z724,(R u44 Z2224 44),(R Z3207 u128 128),(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨Z1005,(R Z2433 u103 103),Z3522,Z5405⟩⟩,⟨⟨⟨(R Z188 u72 72),Z7023,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1528,Z2682,Z4180⟩,⟨⟨Z596,(R (R Z7763 u34 34) u98 98),Z596,Z596⟩,(R u101 Z1899 101),(R u121 Z2931 121),Z4622⟩,⟨Z777,(R u44 (R u36 Z2240 36) 44),(R u64 Z3270 64),(R (R Z4857 u8 8) u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R u64 (R u44 Z2454 44) 64),Z3694,(R Z5480 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5799,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1329 u25 25),Z2580,Z3866⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z7405,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1586 91),Z2786,Z4312⟩,⟨(R u13 Z675 13),(R (R Z2035 u8 8) u38 38),(R u64 (R u44 Z3069 44) 64),Z4716⟩,⟨(R Z828 u72 72),(R Z2353 u38 38),Z3372,(R Z4957 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1421 91),(R Z2641 u123 123),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z480,(R (R (R (R Z7633 u24 24) u34 34) u88 88) u98 98),Z480,Z480⟩,(R u37 (R u1 Z1672 1) 37),Z2831,Z4428⟩,⟨Z709,(R (R Z2165 u98 98) u108 108),(R u64 Z3173 64),(R (R Z4767 u8 8) u72 72)⟩,⟨Z932,Z2404,Z3447,Z5161⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1500,Z2660,Z4080⟩,⟨⟨(R u91 Z544 91),(R (R Z7733 u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u44 (R u36 Z1836 36) 44),(R u64 Z2867 64),Z4540⟩,⟨(R u13 Z739 13),(R u44 (R u36 Z2228 36) 44),(R u64 Z3219 64),(R (R Z4827 u8 8) u72 72)⟩,⟨(R Z1015 u24 24),Z2439,Z3598,(R Z5432 u22 22)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z7131 u34 34) u98 98),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,Z1539,Z2695,Z4210⟩,⟨Z608,(R u101 Z1933 101),(R u121 Z2940 121),Z4644⟩,⟨Z787,(R u37 Z2278 37),(R u64 Z3274 64),(R (R Z4874 u8 8) u72 72)⟩,⟨Z1141,Z2470,Z3747,(R Z5505 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5811,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1356 u89 89),(R Z2590 u98 98),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z7455,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u91 Z1596 91),Z2797,(R Z4344 u22 22)⟩,⟨(R u13 Z679 13),(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R Z3102 u108 108) u123 123),Z4728⟩,⟨(R u65 Z866 65),Z2368,Z3378,Z5022⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6840 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1425 91),(R Z2646 u123 123),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z485,(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),Z485,Z485⟩,(R u36 Z1773 36),Z2841,Z4464⟩,⟨Z714,Z2170,Z3193,(R (R Z4796 u8 8) u72 72)⟩,⟨(R u91 Z967 91),Z2414,Z3472,(R Z5218 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6992 u34 34) u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1506,(R u36 Z2664 36),Z4112⟩,⟨⟨(R u91 Z555 91),(R (R Z7738 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 Z1883 37),Z2886,Z4550⟩,⟨Z760,(R u44 (R u36 Z2232 36) 44),(R (R Z3259 u123 123) u128 128),(R (R Z4838 u8 8) u72 72)⟩,⟨Z1029,Z2444,Z3647,(R Z5452 u22 22)⟩⟩,⟨⟨⟨Z247,(R (R Z7205 u34 34) u98 98),Z247,Z247⟩,Z1543,(R Z2699 u100 100),Z4244⟩,⟨(R Z616 u108 108),(R u101 Z1940 101),(R u57 Z2953 57),Z4664⟩,⟨Z806,(R u101 Z2307 101),(R u64 Z3278 64),(R (R Z4886 u8 8) u72 72)⟩,⟨(R Z1147 u88 88),(R u57 Z2490 57),Z3754,Z5581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14392 ok14392)
