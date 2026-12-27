import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s41540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 90170691190816) (lf 57349)) (node (lf 1351717) (lf 1116979578335592478) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 139649252048936) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 891811144321777712) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13356032135) (lf 3547567) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 163831125229602) (lf 1008913530592428078) (lf 163831125229602) (lf 163831125229602)) (node (lf 98531217785703672605851654) (lf 139654889193596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200706608) (lf 5460875831733246869512) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417811) (lf 1116999922857476160) (lf 417811) (lf 417811)) (node (lf 131955422773448) (lf 1144019870012129344) (lf 131955422773448) (lf 131955422773448)) (node (lf 13872528070710259515448) (lf 7305550241306580729868) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521223348365) (lf 878300893584719896) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 1080989264223535204) (lf 16711622825) (lf 16711622825)) (node (lf 2056411) (lf 936847138179645452) (lf 2056411) (lf 2056411)) (node (lf 70926889590881) (lf 8707583856803861233678) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1204359) (lf 3211553) (lf 8707755003485306273824) (lf 1204359)) (node (lf 125906229469349) (lf 954870334661230632) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 131953073193006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 893035) (lf 1062952878165819452) (lf 893035) (lf 893035))) (node (node (lf 7379454317793297612932) (lf 3342667) (lf 140751448047696) (lf 7379454317793297612932)) (node (lf 1062946280693858444) (lf 954870335466537012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1477224663142154248) (lf 7084360458003596869660) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 811059) (lf 7305577260705321746440) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 10470121500) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460757) (lf 1080973874818842696) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 1144052855360962684) (lf 1745107) (lf 1745107)) (node (lf 16980598971) (lf 7305631306099873546252) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214846479) (lf 1116999920173121560) (lf 2214846479) (lf 2214846479)) (node (lf 68723839311931) (lf 1135039060579942512) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523620439) (lf 1112497969141694478) (lf 8523620439) (lf 8523620439)) (node (lf 141304358904001) (lf 7674728318260832927758) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 107763145932836) (lf 2483134469)) (node (lf 11342766215) (lf 107214464712756) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 139650460008506) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057873125) (lf 16577511494) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1216014782356905990) (lf 3318163) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12819226767) (lf 878307492936286266) (lf 12819226767) (lf 12819226767)) (node (lf 1925327) (lf 6862999530218191224862) (lf 1925327) (lf 1925327)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 13087752250) (lf 10268893333) (lf 10268893333)) (node (lf 1515687) (lf 1080980471888609364) (lf 1515687) (lf 1515687)) (node (lf 5839052823) (lf 806221308240166920) (lf 5839052823) (lf 5839052823)) (node (lf 141304224768189) (lf 103363488743436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53328528793625) (lf 900805696709787676) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138605) (lf 92369446043676) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821457) (lf 9932529684) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3359031) (lf 8707746005082144538672) (lf 1105927)) (node (lf 10920724719606218129416) (lf 131954482970736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 16175128751) (lf 17181335680) (lf 16175128751) (lf 16175128751))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 1144021520219095098) (lf 132503030849705) (lf 132503030849705)) (node (lf 1712335) (lf 7379535391378320605224) (lf 1712335) (lf 1712335)) (node (lf 16980549845) (lf 8707745983091911983112) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270046982769180690) (lf 16107724912) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 3825639449) (lf 1135024766928781398) (lf 3825639449) (lf 3825639449)) (node (lf 16711950549) (lf 16577003528) (lf 16711950549) (lf 16711950549)) (node (lf 14093889002893577470014) (lf 5903624714399380570126) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 106113677893785) (lf 783713205909569566) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1062947929088426016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 7674638256163890004000) (lf 155655)) (node (lf 10773132748219717271556) (lf 1144021518340046878) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1581121) (lf 12886310976) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 11812134960) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 40134926082057) (lf 3293509) (lf 114362363281476) (lf 40134926082057)) (node (lf 103915728511141) (lf 1080971124630487086) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007083520135) (lf 8412616101106624823320) (lf 127007083520135) (lf 127007083520135)) (node (lf 17248952529) (lf 6936615357632695353352) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 1144021520621748288) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 1080973873275338824) (lf 5704933395) (lf 5704933395)) (node (lf 17249018101) (lf 9445372553860781031436) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805813389) (lf 900803497686532120) (lf 10805813389) (lf 10805813389)) (node (lf 499771) (lf 1144039662764933220) (lf 499771) (lf 499771)) (node (lf 16980336853) (lf 9396215820) (lf 16980336853) (lf 16980336853)) (node (lf 70926889394241) (lf 7674584203072756809742) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335435) (lf 3195173) (lf 9445669802431304302624) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1008898681950724136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 105565196386356) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906726115) (lf 936856486645727300) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171595) (lf 3260753) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 1026919680415924276) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 8855337961075482624028) (lf 14027399367) (lf 14027399367)) (node (lf 2056437) (lf 6051252706886319079432) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 10603749406) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 1135017070347386952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745093) (lf 8265042167208377647162) (lf 1745093) (lf 1745093)) (node (lf 16846250171) (lf 9445453618654073847820) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 1144021517937393688) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 1144050654123114616) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523472927) (lf 9530433550) (lf 8523472927) (lf 8523472927)) (node (lf 141304224686305) (lf 7674737325460087685134) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 8707755005684329529380) (lf 4630814725)) (node (lf 15503581351) (lf 107215270019136) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 125357211287616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091621) (lf 13959299123) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 3375461) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695688745) (lf 954870335869190202) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 8855301933377975222302) (lf 1925339) (lf 1925339)) (node (lf 8121131061) (lf 9445471630853560107016) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466535) (lf 1135023667417153620) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 806225706286743560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293661) (lf 963877533110681628) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 105563585773596) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101206689) (lf 1062947928283119636) (lf 15101206689) (lf 15101206689)) (node (lf 3260675) (lf 6936714443421567451156) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 8707800048277673082928) (lf 4764803079)) (node (lf 101716705222821) (lf 138551552737404) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940559313576148996) (lf 125359358771296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114456239) (lf 1153057310131617900) (lf 17114456239) (lf 17114456239))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 954870336271843392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695887) (lf 1144009974407479342) (lf 1695887) (lf 1695887)) (node (lf 16443416757) (lf 8707754990291166740488) (lf 16443416757) (lf 16443416757))) (node (node (lf 155035032076306) (lf 16913031292) (lf 155035032076306) (lf 155035032076306)) (node (lf 8120705081) (lf 1035951068926492768) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 1153057303420731400) (lf 16711852185) (lf 16711852185)) (node (lf 2105473) (lf 7231790287708884205582) (lf 2105473) (lf 2105473))) (node (node (lf 1008894837821505688) (lf 864777999202385950) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523358271) (lf 138549069316126) (lf 8523358271) (lf 8523358271)) (node (lf 55531981545509) (lf 882803944261713956) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178765) (lf 9445615752638705991700) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3522841) (lf 7305757417884556427296) (lf 548899)) (node (lf 10773348927599102173188) (lf 878297596123529256) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738356162593) (lf 16107536496) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1153019922709741616) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 140750642741316) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 837768496066019380) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 8264852999531353325596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419347121) (lf 78074452492296) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838675991) (lf 3539325) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 963880284506996808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1026943871886327904) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315))) (node (node (lf 12684861589) (lf 963853892469833752) (lf 12684861589) (lf 12684861589)) (node (lf 104466222637234) (lf 1117019164512288870) (lf 104466222637234) (lf 104466222637234)) (node (lf 15101239453) (lf 1153019920293822476) (lf 15101239453) (lf 15101239453)) (node (lf 70926084087873) (lf 7231916388498450808846) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597603) (lf 3375401) (lf 7305703376888051138596) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035935127954047016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 131953475846196) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 13154312260) (lf 1941613) (lf 1941613))) (node (node (lf 17985404941) (lf 3391829) (lf 17985404941) (lf 17985404941)) (node (lf 3154436111) (lf 1080971125033140276) (lf 3154436111) (lf 3154436111)) (node (lf 114912455598217) (lf 9371909845535072895004) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 7305631303900850290696) (lf 2023651) (lf 2023651))) (node (node (lf 31337759285257) (lf 1409163) (lf 31337759285257) (lf 31337759285257)) (node (lf 466967) (lf 963886881576763476) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 9371954901322555981888) (lf 14295802005) (lf 14295802005)) (node (lf 70926889607277) (lf 90169349013516) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 104464343359638) (lf 94568470110236) (lf 104464343359638) (lf 104464343359638)) (node (lf 11658900736126696767516) (lf 85772107743256) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843297) (lf 806234503185203220) (lf 1843297) (lf 1843297)) (node (lf 141303956250817) (lf 8707800029585975410702) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 129753378816036) (lf 13221568645)) (node (lf 22542605918217) (lf 117659288035414) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 138551351017536) (lf 1597507) (lf 1597507)) (node (lf 1135039063399416036) (lf 1062963873282097232) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497448) (lf 1026927929907249210) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1695823) (lf 810742502201393192) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 96766150443016) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876937) (lf 14362894422) (lf 10268876937) (lf 10268876937)) (node (lf 2023615) (lf 1008923977362178134) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 1112479277041090568) (lf 14430150809) (lf 14430150809)) (node (lf 141304224653501) (lf 8707754992490189996044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756967207516225564) (lf 1080949681804935196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 131951865233436) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 882803943993278496) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 90169885884436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 107764756545596) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 878300895061114926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954873085387358340) (lf 139653010145376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144046262452601006) (lf 6051162634893771505672) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 1008913531800387648) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716473473078771784) (lf 1135006073687605300) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974951) (lf 9445669789237164769288) (lf 974951) (lf 974951))) (node (node (lf 4093911069) (lf 878287699444989976) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 1080987068958376032) (lf 12953526453) (lf 12953526453)) (node (lf 16711753881) (lf 806234502648332300) (lf 16711753881) (lf 16711753881)) (node (lf 70927023841345) (lf 9445399576558056931342) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1008911880453062808) (lf 954870333990141982) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 98967321215016) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426180) (lf 11006271524) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293453) (lf 9445624759837960749076) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 8707745996286051516448) (lf 1204357)) (node (lf 125906229436579) (lf 864783496760524840) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 98967723868206) (lf 70922862567457) (lf 70922862567457)) (node (lf 15503777959) (lf 12617932860) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3195211) (lf 129755660517446) (lf 110512261243017)) (node (lf 130303739076749) (lf 878307492533633076) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 837764099160358940) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007733) (lf 6051198663690790535176) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 3211649) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 1026930679290298440) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1117024660526923888) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 8707529812508821061644) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214846487) (lf 1026927927625547800) (lf 2214846487) (lf 2214846487)) (node (lf 137451705688242) (lf 1144040762276560998) (lf 137451705688242) (lf 137451705688242)) (node (lf 123159933780124) (lf 1112485874513608718) (lf 123159933780124) (lf 123159933780124)) (node (lf 141304359002305) (lf 8707655914397899292686) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3506473) (lf 7231970443788607258660) (lf 1409359877)) (node (lf 6912548903) (lf 1135014319756378152) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 109963645616186) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639371844329750628) (lf 1153057307447263300) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 94567463469188) (lf 3424599) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 1135014320561684532) (lf 105015240155279) (lf 105015240155279)) (node (lf 876623) (lf 963864888861179934) (lf 876623) (lf 876623)) (node (lf 1859795) (lf 9445453616455050592264) (lf 1859795) (lf 1859795))) (node (node (lf 10330428900450345598984) (lf 12080734260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 974871) (lf 1026937276360065108) (lf 974871) (lf 974871)) (node (lf 16443416725) (lf 9150611991234194735176) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227553852) (lf 96766418878476) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 18144022470681) (lf 878297595318222876) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 109961363914776) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010214945) (lf 882803943187972116) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171569856) (lf 6051252713483388846100) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 103365904662576) (lf 11074183301)) (node (lf 31339370061833) (lf 125357413204068) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 131954818023496) (lf 1614019) (lf 1614019)) (node (lf 1135039063399366828) (lf 15839158380) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 679955) (lf 3506535) (lf 679955) (lf 679955)) (node (lf 97318524526761) (lf 1116999922454822970) (lf 97318524526761) (lf 97318524526761)) (node (lf 647239) (lf 6641611585233067819048) (lf 647239) (lf 647239)) (node (lf 16712114405) (lf 103363220307976) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 15302418532) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 1080981567642140758) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868617) (lf 1112497968739041288) (lf 16711868617) (lf 16711868617)) (node (lf 16980549821) (lf 9445669791436188024844) (lf 16980549821) (lf 16980549821))) (node (node (lf 106113677910173) (lf 1134992877333479452) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697948) (lf 92369580261406) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 106993846205060452603936802) (lf 10737836064) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3547567) (lf 8707655917696434176020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 9445624781828193304636) (lf 10134610055)) (node (lf 828759099802173576) (lf 954858787842981934) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 70926084186193) (lf 7674476113383164837896) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1035935129564659776) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 900825490133680192) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023655) (lf 5903597691702104670220) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 94568201674776) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 1135030264486920288) (lf 12953526441) (lf 12953526441)) (node (lf 1117010369560772760) (lf 882803942651101196) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023743073) (lf 7231844330904412749838) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 811043) (lf 1026907585788018718) (lf 811043) (lf 811043)) (node (lf 17114341567) (lf 123156577386536) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 1062947929356861476) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244303) (lf 129752305074196) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 8707601881097975398432) (lf 155653)) (node (lf 55528088969251) (lf 1116999920575774750) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 11678351406) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 936847140595564592) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7305658333200028598407) (lf 3178821) (lf 108864805060676) (lf 7305658333200028598407)) (node (lf 163834346455074) (lf 1026927929101942830) (lf 163834346455074) (lf 163834346455074)) (node (lf 98531217821732469624815622) (lf 6641530511643681980440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248952557) (lf 5903597689503081414664) (lf 17248952557) (lf 17248952557))) (node (node (lf 7822230220957885309074) (lf 3506553) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482931) (lf 1135012668542779456) (lf 1482931) (lf 1482931)) (node (lf 131956429430990) (lf 954873083708735560) (lf 131956429430990) (lf 131956429430990)) (node (lf 13872528070710259515448) (lf 7674485122781442850828) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914654638229) (lf 837753102903230488) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622809) (lf 1080989267981631588) (lf 16711622809) (lf 16711622809)) (node (lf 15101288661) (lf 1112503466565697548) (lf 15101288661) (lf 15101288661)) (node (lf 70926889590849) (lf 6493992582353198022670) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335431) (lf 3277089) (lf 9445624766435030515744) (lf 1335431)) (node (lf 99517413499013) (lf 963862688562855976) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 136351119769646) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 876643) (lf 1062952874139287612) (lf 876643) (lf 876643))) (node (node (lf 900812294652502150) (lf 3178833) (lf 140753327095916) (lf 900812294652502150)) (node (lf 1062952877965025420) (lf 963869285632622644) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455614661) (lf 8264952078723155656732) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987))) (node (node (lf 10671546503) (lf 10469531676) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 1117002668079775816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 7084387489496965791790) (lf 14295916741) (lf 14295916741)) (node (lf 17114816747) (lf 7674566187574735667212) (lf 17114816747) (lf 17114816747))) (node (node (lf 253967) (lf 1134990678310223896) (lf 253967) (lf 253967)) (node (lf 33539064504349) (lf 1144046256076603504) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510272543) (lf 936847138313863182) (lf 6510272543) (lf 6510272543)) (node (lf 141304358772929) (lf 107761669537806) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 15503532199) (lf 102266125246522) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 109964048269376) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091627) (lf 1062958375723958342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1216014783430647814) (lf 3342687) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 855780697969049742) (lf 900822189384204346) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695883) (lf 7379562407478526738462) (lf 1695883) (lf 1695883)) (node (lf 8389599349) (lf 7674584199774221926408) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 12886040640) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 1117009265149542484) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 1112466082901360648) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599021) (lf 7305793435686459179020) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293663) (lf 954848892238331932) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 11544002588) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101206689) (lf 12013699092) (lf 15101206689) (lf 15101206689)) (node (lf 3195139) (lf 87970862596116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 7674737344151785357360) (lf 1006706695)) (node (lf 97318121824421) (lf 136350985707640) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042054213) (lf 138552693194836) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114734799) (lf 17180917879) (lf 17114734799) (lf 17114734799))) (node (node (lf 15944596496403) (lf 3260781) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607919) (lf 900825487919087680) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448463) (lf 8264979106917989695528) (lf 14027448463) (lf 14027448463)) (node (lf 16980549813) (lf 9445615746041636225032) (lf 16980549813) (lf 16980549813))) (node (node (lf 155033153011730) (lf 16644137080) (lf 155033153011730) (lf 155033153011730)) (node (lf 8120639541) (lf 1144031962425442390) (lf 8120639541) (lf 8120639541)) (node (lf 15101239449) (lf 1062947927477813256) (lf 15101239449) (lf 15101239449)) (node (lf 17249067259) (lf 6051198666989325418510) (lf 17249067259) (lf 17249067259))) (node (node (lf 123705863938201) (lf 810734803673841694) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 123155906297886) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1112518861070893088) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7674728321559367811092) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3424537) (lf 96767761055776) (lf 286727)) (node (lf 10773348927599102173218) (lf 94569275416616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35738356260913) (lf 13423181896) (lf 35738356260913) (lf 35738356260913)) (node (lf 1099004218327990436) (lf 16577331248) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740061028098481635332) (lf 3342661) (lf 8707800059272789360708) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 1116999921649516590) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489772093634) (lf 6641539521041959993372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952497) (lf 7231763262812585050120) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 954873081494143048) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1117002670294368328) (lf 14430150867) (lf 14430150867)) (node (lf 16712114361) (lf 5903624713299868942348) (lf 16712114361) (lf 16712114361))) (node (node (lf 12684894365) (lf 900827138058944536) (lf 12684894365) (lf 12684894365)) (node (lf 516155) (lf 1080990363735162982) (lf 516155) (lf 516155)) (node (lf 14698586269) (lf 16577036300) (lf 14698586269) (lf 14698586269)) (node (lf 70926621089889) (lf 90169483231246) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597579) (lf 3227941) (lf 129753110380576) (lf 1597579)) (node (lf 8412526040113757855906) (lf 1008913530189774888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 109963242962996) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 1112503470323793988) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3293521) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1026927929504596020) (lf 4228259887) (lf 4228259887)) (node (lf 114912455614601) (lf 9150485866255372320796) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 6493974564656153624584) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 13087522846) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 1144024265844047944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2007253) (lf 8412616123096857378880) (lf 2007253) (lf 2007253)) (node (lf 16846119099) (lf 7231862344203410636812) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282383) (lf 711654512359882780) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 1144050657881211000) (lf 68723839311901) (lf 68723839311901)) (node (lf 1576329145255379022) (lf 16577052686) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 141304224686273) (lf 108861181181966) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 114360215797796) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 109964250415176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 126456722931776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507057823917) (lf 13960110160) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837190347636870) (lf 3391845) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446959) (lf 963872584167505978) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794187) (lf 9298023791147809767454) (lf 1794187) (lf 1794187)) (node (lf 8389566565) (lf 7231916385199915925512) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349909) (lf 14228217940) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466519) (lf 1144030862913814612) (lf 1466519) (lf 1466519)) (node (lf 15101255893) (lf 1112470480947937288) (lf 15101255893) (lf 15101255893)) (node (lf 17249050869) (lf 9445615748240659480588) (lf 17249050869) (lf 17249050869))) (node (node (lf 53330676293657) (lf 1008892087766876188) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 109961632350236) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821409) (lf 1112518860265586708) (lf 17248821409) (lf 17248821409)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 129754184122416) (lf 1543626759)) (node (lf 97318121808009) (lf 139649520590974) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144046262452797646) (lf 5239505895649074839560) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607913) (lf 963875882702389312) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 837768498280611892) (lf 1712209) (lf 1712209)) (node (lf 9298276040562678857908) (lf 9445624753240890982408) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 17046790270) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1035951072684589152) (lf 3825541145) (lf 3825541145)) (node (lf 16711950537) (lf 806222408020246540) (lf 16711950537) (lf 16711950537)) (node (lf 70927023841401) (lf 7674512145478718750734) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8265006124671624773784) (lf 878307491057238046) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 139648580960286) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918533) (lf 891811143516471332) (lf 64328745918533) (lf 64328745918533)) (node (lf 3195149) (lf 7674737328758622568468) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 103364830920736) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 810740301231980584) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222010401) (lf 16644407416) (lf 35738222010401) (lf 35738222010401)) (node (lf 1612353544697692198) (lf 882808893070671932) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 9740205152083657170950) (lf 3457353) (lf 114362497499206) (lf 9740205152083657170950)) (node (lf 130304007577741) (lf 837768491234181172) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 9371657643955939688476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057660081) (lf 8707502788712033533960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838659603) (lf 3359103) (lf 5838659603) (lf 5838659603)) (node (lf 93091568007182266614972436) (lf 1008916277022687304) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8043744303020015894674) (lf 1080987067414872160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523849851) (lf 7305577262904345001996) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684861581) (lf 1008889888743620632) (lf 12684861581) (lf 12684861581)) (node (lf 1126004373065261234) (lf 1135033559263707238) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980385949) (lf 806225706689396750) (lf 16980385949) (lf 16980385949)) (node (lf 116061638510497148122693696) (lf 7305703364793423233038) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 7158066364012550996100) (lf 3408169) (lf 7674638258362913259556) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 1080971124227833896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171361) (lf 138550545711156) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722712165) (lf 16577495108) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 147336437276676) (lf 3490133) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228243471) (lf 1116991672963498036) (lf 4228243471) (lf 4228243471)) (node (lf 13490495625) (lf 9371954881531346681884) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 7674566185375712411656) (lf 2056419) (lf 2056419))) (node (node (lf 10330320810210796666888) (lf 1597612) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 417815) (lf 1008922874092453972) (lf 417815) (lf 417815)) (node (lf 16443416725) (lf 9298276011418640646208) (lf 16443416725) (lf 16443416725)) (node (lf 70926889492541) (lf 9445471633052583362572) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 104464343359630) (lf 94568469520412) (lf 104464343359630) (lf 104464343359630)) (node (lf 11658900734477227950108) (lf 92369177608216) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8657838161) (lf 806241100255068180) (lf 8657838161) (lf 8657838161)) (node (lf 141303419248833) (lf 9445669792535699652622) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 140748495257636) (lf 10000375941)) (node (lf 26940786663433) (lf 123156846174304) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 139650862661696) (lf 565315) (lf 565315)) (node (lf 1080994218402152620) (lf 1112518864292118608) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 1369155863667154990) (lf 1035930178205564986) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5436465223) (lf 837764099965665320) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 8707655911099364409352) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 15033524320) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 1026938372113596502) (lf 1368215) (lf 1368215)) (node (lf 15101255881) (lf 846775145363636232) (lf 15101255881) (lf 15101255881)) (node (lf 17249050813) (lf 9445624755439914237964) (lf 17249050813) (lf 17249050813))) (node (node (lf 10625756967207516225560) (lf 1080971123422527516) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905906333) (lf 136349911810076) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181475939) (lf 891811143248035872) (lf 7181475939) (lf 7181475939)) (node (lf 3449251) (lf 7231916391796985692180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 7674737350748855124028) (lf 10134560903)) (node (lf 828759099802173604) (lf 837765197531136046) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026930679425286276) (lf 131956697071716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144046262184165550) (lf 6936606350433440595976) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880044) (lf 1026926277485690944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513262256791076936) (lf 864793394579767354) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974935) (lf 129751499767816) (lf 974935) (lf 974935))) (node (node (lf 1946329101) (lf 711652313336627224) (lf 1946329101) (lf 1946329101)) (node (lf 12416622761) (lf 1117015862219309152) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227720) (lf 806241099718197260) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023808625) (lf 6051252710184853962766) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1335331) (lf 963857191004717086) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 102265856147496) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382426148) (lf 12013830180) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326221) (lf 114359142055956) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 9445615759235775758368) (lf 1335429)) (node (lf 99517413531813) (lf 878307491728326696) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 102266258800686) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108012517094375590) (lf 12617441340) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 756688309476966532) (lf 3244363) (lf 140750776959046) (lf 756688309476966532)) (node (lf 130304812884109) (lf 900818890849321012) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453641) (lf 864785696924631068) (lf 44535120453641) (lf 44535120453641)) (node (lf 958563) (lf 6493920521460625080328) (lf 958563) (lf 958563))) (node (node (lf 10268893319) (lf 11543863363) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 1035937874786959432) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531287650685304900) (lf 1144046258291196016) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114833147) (lf 6493974566855176880140) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214846479) (lf 1035911486507892760) (lf 2214846479) (lf 2214846479)) (node (lf 1548349) (lf 1117024658312331376) (lf 1548349) (lf 1548349)) (node (lf 138553499271324) (lf 846775145766289422) (lf 138553499271324) (lf 138553499271324)) (node (lf 141304358969585) (lf 7231970431693979353102) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 103365099356196) (lf 2483101701)) (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 123157785346106) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639378441600868458) (lf 936857586157355078) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 94568470126730) (lf 3162463) (lf 94568470126730) (lf 94568470126730)) (node (lf 12819243183) (lf 1144013270727770164) (lf 12819243183) (lf 12819243183)) (node (lf 181426532761666) (lf 1008900885134966814) (lf 181426532761666) (lf 181426532761666)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763))) (node (node (lf 10330428900450345582600) (lf 13087703092) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730989123072213014) (lf 1035944471856726100) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134704470204565) (lf 8855464099248444571744) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020102025498824900668) (lf 8707655913298387664908) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 35736342749213) (lf 837755301926486044) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 125354526933016) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843409) (lf 1112496870032703508) (lf 1843409) (lf 1843409)) (node (lf 9482770506746634698944) (lf 6493974571253223391252) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 126456924831846) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630403) (lf 136352864600136) (lf 1630403) (lf 1630403)) (node (lf 17114734827) (lf 15838666860) (lf 17114734827) (lf 17114734827))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1135009370007896122) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302181903) (lf 6862972514117985091624) (lf 5302181903) (lf 5302181903)) (node (lf 16712114389) (lf 7305793433487435923464) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 15436177510) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 936847137911209992) (lf 14430052505) (lf 14430052505)) (node (lf 16980484285) (lf 129751768203276) (lf 16980484285) (lf 16980484285))) (node (node (lf 123705863954589) (lf 1135014318951071772) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401632412) (lf 11544018974) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 12013797408) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 7231970434992514236436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 114361826410556) (lf 11208351879)) (node (lf 828759099802157192) (lf 954870335063883822) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 56630687899719) (lf 139654083887216) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084186161) (lf 76974940848136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 1080969473014235200) (lf 434227) (lf 434227)) (node (lf 132506252353737) (lf 1080969475228827712) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023639) (lf 6493893502061884063756) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 783709907374686232) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526425) (lf 1144037459983581280) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253129368) (lf 1112496869495832588) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023743041) (lf 7305631307199385174030) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11208532131) (lf 1035914785042776094) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 125355600674856) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 846775148047990832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260687) (lf 140747421515796) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 9445471644047699640352) (lf 286725)) (node (lf 29139809902597) (lf 1134993976845107230) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 12081004596) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260036) (lf 11811577904) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1122313) (lf 3195205) (lf 8707755023276515573828) (lf 1122313)) (node (lf 163834346553390) (lf 1035923581135798318) (lf 163834346553390) (lf 163834346553390)) (node (lf 127008023060679) (lf 774711505085333528) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177937) (lf 6051171642093026263048) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 1135014321366990912) (lf 1532083) (lf 1532083)) (node (lf 131956429430984) (lf 1008916279237279816) (lf 131956429430984) (lf 131956429430984)) (node (lf 1693419988264583224) (lf 78074720927756) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805813397) (lf 864774700667502616) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 1117018065000661092) (lf 1531963) (lf 1531963)) (node (lf 16980386011) (lf 9395658764) (lf 16980386011) (lf 16980386011)) (node (lf 70926889525345) (lf 6936714440123032567822) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597575) (lf 3326241) (lf 114359947362336) (lf 1597575)) (node (lf 125906229502117) (lf 963877533915988008) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 138550143057966) (lf 106115691421873) (lf 106115691421873)) (node (lf 1007723) (lf 891820490371940420) (lf 1007723) (lf 1007723))) (node (node (lf 900812294652502148) (lf 3211601) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877763625100) (lf 1008905281906409524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13490512069) (lf 7379535384781250838556) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 81372987424776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 13087506460) (lf 14429708439) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 1117002671837872200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 8412616113201252728878) (lf 14295916741) (lf 14295916741)) (node (lf 17114816731) (lf 87970325725196) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080563215) (lf 1135014318682636312) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 1144046259834699888) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620383) (lf 9529876494) (lf 8523620383) (lf 8523620383)) (node (lf 141304224751857) (lf 8707745986390446866446) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 9445615761434799013924) (lf 2483200005)) (node (lf 15503515811) (lf 102266124656698) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 116561118134336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639781) (lf 1153030368271532102) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014783430770703) (lf 3514795) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1450033) (lf 900827140340645946) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 7822284265248361283614) (lf 1794243) (lf 1794243)) (node (lf 8121131109) (lf 90169080578056) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 13087801408) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 1117009268907638868) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 806222407751811080) (lf 14430134471) (lf 14430134471)) (node (lf 139105067180221) (lf 7674728317161321299980) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342732825) (lf 954870333855924252) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 98966515908636) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821409) (lf 9933086740) (lf 17248821409) (lf 17248821409)) (node (lf 3227907) (lf 8707583860102396117012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 108863462883376) (lf 1543577607)) (node (lf 92919941079177) (lf 136352529481848) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910847266882) (lf 123159664394326) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17114734767) (lf 17181892736) (lf 17114734767) (lf 17114734767))) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 900827140743299136) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695943) (lf 8412616109902717845544) (lf 1695943) (lf 1695943)) (node (lf 16443547861) (lf 7674737322161552801800) (lf 16443547861) (lf 16443547861))) (node (node (lf 155035032076316) (lf 16644595832) (lf 155035032076316) (lf 155035032076316)) (node (lf 4362543145) (lf 1144031966183538774) (lf 4362543145) (lf 4362543145)) (node (lf 16711852233) (lf 1112518859460280328) (lf 16711852233) (lf 16711852233)) (node (lf 17249067199) (lf 6493920524759159963662) (lf 17249067199) (lf 17249067199))) (node (node (lf 123708011454621) (lf 878300893987373086) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 125354929586206) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 1112485875990003748) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3473689) (lf 8707655924293503942688) (lf 286739)) (node (lf 10773348921001831055364) (lf 107213927809064) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260897) (lf 15033794656) (lf 35738356260897) (lf 35738356260897)) (node (lf 9003074083391570215076) (lf 1062947930162167856) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205143286557491204) (lf 3162439) (lf 9445669822222513602628) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 1135014320159031342) (lf 130304007577765) (lf 130304007577765)) (node (lf 7896134315035445444742) (lf 6862900449926877265948) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16174948529) (lf 7305550239107557474312) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910035) (lf 3416479) (lf 1677910035) (lf 1677910035)) (node (lf 33538661720085) (lf 954873085252239432) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 1008923975818674262) (lf 14698586323) (lf 14698586323)) (node (lf 17249018041) (lf 6493920523659648335884) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386137229) (lf 954846693215076376) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007675) (lf 1080990367493259366) (lf 1007675) (lf 1007675)) (node (lf 16980336797) (lf 1062926485121556492) (lf 16980336797) (lf 16980336797)) (node (lf 70926621089857) (lf 8707601871202370748430) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335443) (lf 3309861) (lf 140748226822176) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1026927928699289640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 123157382692916) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925347) (lf 13153894451) (lf 1925347) (lf 1925347))) (node (node (lf 147336437276676) (lf 3342673) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719375) (lf 1035926879670681652) (lf 3288719375) (lf 3288719375)) (node (lf 13490512009) (lf 9371846795140289593372) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 6936696422425988169736) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 11275427880) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 1144024269602144328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745045) (lf 8412724209487914467392) (lf 1745045) (lf 1745045)) (node (lf 9372081034554964132026) (lf 7305649320498383061004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 855771900802154638) (lf 711654507528044572) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810909) (lf 1144052853146370172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1576312651909808158) (lf 1062947927880466446) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 141304224555201) (lf 8707754993589701623822) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 8707800041680603316260) (lf 10000343173)) (node (lf 1384489) (lf 116559776407636) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 131954281152576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 13959618640) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310794) (lf 3457381) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62126769446953) (lf 1008908580441292858) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925259) (lf 8412724190796216795166) (lf 1925259) (lf 1925259)) (node (lf 8389566549) (lf 7305703361494888349704) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780629) (lf 14228676692) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 1144030866671910996) (lf 1564839) (lf 1564839)) (node (lf 14430150857) (lf 806232303356608520) (lf 14430150857) (lf 14430150857)) (node (lf 141304224719037) (lf 7674737324360576057356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625612834976808796184) (lf 1026906486276390940) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 116558702215196) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345375905) (lf 1153019920830693396) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3178813) (lf 140749300564016) (lf 2617368583)) (node (lf 101716168319113) (lf 139651064365182) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 136354475212896) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144046262452797614) (lf 5460866824533992112136) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912544936) (lf 963877535526600768) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 62127843434569) (lf 864790096044884020) (lf 62127843434569) (lf 62127843434569)) (node (lf 991351) (lf 114358336749576) (lf 991351) (lf 991351))) (node (node (lf 2214830101) (lf 17047249022) (lf 2214830101) (lf 2214830101)) (node (lf 8120639529) (lf 1080987065200279648) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 806225706555179020) (lf 15101141145) (lf 15101141145)) (node (lf 70927023841393) (lf 81373390077966) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880453079196) (lf 900806796221415454) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 11544100904) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 936847139790258212) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 7674728328156437577760) (lf 1106053)) (node (lf 99517413499043) (lf 878300894658461736) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 16912842876) (lf 35738221944865) (lf 35738221944865)) (node (lf 1612353544697462822) (lf 891816092325429308) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 9740205152083657170948) (lf 3490121) (lf 8707800060372300988486) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 878304193998700596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 6862945485923151052828) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 9445372551661757775880) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 1008916280780783688) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1144037462198173792) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 7674512144379207122956) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413179532) (lf 1008913529116033048) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1126004373065261234) (lf 1135033563021803622) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980287645) (lf 806232303759261710) (lf 16980287645) (lf 16980287645)) (node (lf 141304359002361) (lf 7674638246268285353998) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1089541) (lf 3424553) (lf 96768029491236) (lf 1089541)) (node (lf 2751782947) (lf 1116999921246863400) (lf 2751782947) (lf 2751782947)) (node (lf 141300197728441) (lf 139650057355316) (lf 141300197728441) (lf 141300197728441)) (node (lf 68726792478821) (lf 1062957276212330564) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907278172292) (lf 3539285) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142112670088899641358) (lf 1116999922052169780) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027399305) (lf 783720903766032414) (lf 14027399305) (lf 14027399305)) (node (lf 2056403) (lf 87970057289736) (lf 2056403) (lf 2056403))) (node (node (lf 10330428900450345598996) (lf 11678081070) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516119) (lf 1008922877850550356) (lf 516119) (lf 516119)) (node (lf 16443416773) (lf 9372062987713613070400) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658419772) (lf 7231916387398939181068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 104464276177038) (lf 107213927710748) (lf 104464276177038) (lf 104464276177038)) (node (lf 11658900736126696718364) (lf 102264782405656) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6510223393) (lf 1112485874916261908) (lf 6510223393) (lf 6510223393)) (node (lf 9482770506747171700960) (lf 129751902421006) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 9445795905419894161444) (lf 11074117765)) (node (lf 26940786647049) (lf 123158389948512) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 1135039063399415980) (lf 1153057308252569680) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 172051) (lf 3408231) (lf 172051) (lf 172051)) (node (lf 11216124835161333678120) (lf 1080971125435793466) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 663631) (lf 900814494748966952) (lf 663631) (lf 663631)) (node (lf 7852433461) (lf 7231970428395444469768) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 1026938375871692886) (lf 2023591) (lf 2023591)) (node (lf 16711950551) (lf 882803942382665736) (lf 16711950551) (lf 16711950551)) (node (lf 16980549869) (lf 114358605185036) (lf 16980549869) (lf 16980549869))) (node (node (lf 10625756967207516209176) (lf 1116978478823964700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 138548935098396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806307) (lf 1112497970349654048) (lf 6778806307) (lf 6778806307)) (node (lf 3482023) (lf 7674638249566820237332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 108864268189756) (lf 11208302727)) (node (lf 792726454291169416) (lf 878307492130979886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412670170696942895236) (lf 138553766936676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144042963649282222) (lf 7231754255613330292744) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080969475564880040) (lf 1026927930309902400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513271052884099144) (lf 1080966176693944378) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2040055) (lf 140746616209416) (lf 2040055) (lf 2040055))) (node (node (lf 4093878293) (lf 756688309610414104) (lf 4093878293) (lf 4093878293)) (node (lf 12416622745) (lf 1117015865977405536) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 792710508217499660) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023808609) (lf 6493974567954688507918) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 303139) (lf 1008893187278503966) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 105564391079976) (lf 12953575599) (lf 12953575599)) (node (lf 13134604253569890156580) (lf 11006828580) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162383) (lf 8707800032884510294036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 7674737335355692335136) (lf 1597573)) (node (lf 95119098552453) (lf 900827139132686376) (lf 95119098552453) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 105564793733166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 16577429564) (lf 1925227) (lf 1925227))) (node (node (lf 900803497552822404) (lf 3260747) (lf 9445795924111591833670) (lf 900803497552822404)) (node (lf 846773498580074636) (lf 900827139937992756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120437257) (lf 1080958479038808092) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 6936642379230459625480) (lf 1007735) (lf 1007735))) (node (node (lf 14429659287) (lf 10201686040) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 1035937878545055816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685304852) (lf 1135043457082949752) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980599019) (lf 6936696424625011425292) (lf 16980599019) (lf 16980599019))) (node (node (lf 270367) (lf 1080947482781679640) (lf 270367) (lf 270367)) (node (lf 35738222026805) (lf 1117024662070427760) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553096568988) (lf 882803942785318926) (lf 138553096568988) (lf 138553096568988)) (node (lf 141304358969537) (lf 103363622961166) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 11342766243) (lf 107214062059566) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 136351925076026) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 1112503470458011718) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3211615) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 1144021519816441908) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 1144008873956327454) (lf 1695939) (lf 1695939)) (node (lf 1728691) (lf 6936714436824497684488) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929301) (lf 12483387450) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515699) (lf 1035944475614822484) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 141304224768237) (lf 7231970430594467725324) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53328528793629) (lf 864776899690758172) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 138548666662936) (lf 139100906021037) (lf 139100906021037)) (node (lf 2105569) (lf 936847138716516372) (lf 2105569) (lf 2105569)) (node (lf 9482770504547611443392) (lf 6936696429023057936404) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 131952939196528) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 16175161519) (lf 16577822828) (lf 16175161519) (lf 16175161519))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 1135014320964337722) (lf 132503030849709) (lf 132503030849709)) (node (lf 647183) (lf 7379508369780556333096) (lf 647183) (lf 647183)) (node (lf 16712114357) (lf 7674728314962298044424) (lf 16712114357) (lf 16712114357))) (node (node (lf 6789122479188201341064) (lf 15436636262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 1117010364661170262) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 1112503466297262088) (lf 16711868569) (lf 16711868569)) (node (lf 9445872513900345131196) (lf 140746884644876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123705863954585) (lf 1144000076588236828) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 102265185058846) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 10738393120) (lf 15772459235) (lf 15772459235)) (node (lf 3178761) (lf 7305757411287486660628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 129754989428796) (lf 13355835527)) (node (lf 7181033507) (lf 963865987097739310) (lf 7181033507) (lf 7181033507)) (node (lf 98531217821735768226848834) (lf 138555109113976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129722499121) (lf 8707493781512778776584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 1080971125838446656) (lf 483379) (lf 483379)) (node (lf 1080987069898670280) (lf 1116998272247857216) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2039929) (lf 6936615359831718608908) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 878297595049787416) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711688377) (lf 1144037463741677664) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 891811141905858572) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023611969) (lf 7674566188674247294990) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15235063971) (lf 1080950781316562974) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 131952670539816) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 882803945067020336) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293455) (lf 6493992592248802672672) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 548869) (lf 3375385) (lf 7231916398394055458848) (lf 548869)) (node (lf 55528894308389) (lf 1144001176099864606) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 12483657786) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 12013928496) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 22541666164743) (lf 3227973) (lf 9445624786226239815748) (lf 22541666164743)) (node (lf 163834346553378) (lf 1035935128356700206) (lf 163834346553378) (lf 163834346553378)) (node (lf 118210990497927) (lf 900814493675225112) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177905) (lf 6493893499862860808200) (lf 16175177905) (lf 16175177905))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 1144019867797536832) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 1026930677746794568) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623416) (lf 8707502790911056789516) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 103914654638221) (lf 878307490654584856) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228358203) (lf 1135032463510175844) (lf 4228358203) (lf 4228358203)) (node (lf 15101288605) (lf 12013633548) (lf 15101288605) (lf 15101288605)) (node (lf 70926889525313) (lf 7231862345302922264590) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1204363) (lf 3178789) (lf 8707800039481580060704) (lf 1204363)) (node (lf 125906229436549) (lf 1008898684836642856) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 102266661453876) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941739) (lf 1112497972765573188) (lf 1941739) (lf 1941739))) (node (node (lf 1155211) (lf 3244369) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1008913530995081268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8265006121918684200988) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 8707529810309797806088) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 10604339230) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 1135017066589290568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 8412616116499787612212) (lf 14295916693) (lf 14295916693)) (node (lf 17114816699) (lf 8707583855704349605900) (lf 17114816699) (lf 17114816699))) (node (node (lf 4228112399) (lf 1143997877564981272) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977629) (lf 1135043458626453624) (lf 35738221977629) (lf 35738221977629)) (node (lf 8523538463) (lf 12013649934) (lf 8523538463) (lf 8523538463)) (node (lf 141304224751809) (lf 9445615749340171108366) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 108862657576996) (lf 4630683653)) (node (lf 11745419399) (lf 105564660129856) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 123158187999296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127639725) (lf 1153057307581481030) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598982) (lf 3309923) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416622121) (lf 954865384912748602) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 8412580075608140677150) (lf 1925315) (lf 1925315)) (node (lf 8121131093) (lf 8707601867903835865096) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893321) (lf 13422911560) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 1135023663659057236) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 1112467182413004808) (lf 14430036119) (lf 14430036119)) (node (lf 16980598973) (lf 107761535320076) (lf 16980598973) (lf 16980598973))) (node (node (lf 53328528777241) (lf 963856091493089308) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557073053) (lf 102265050841116) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821457) (lf 16577101844) (lf 17248821457) (lf 17248821457)) (node (lf 3252619) (lf 9445453623052120358932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 114361021104176) (lf 2617319431)) (node (lf 97318121824393) (lf 138550008963196) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953868501719538221060) (lf 139652339056726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114652847) (lf 1153051258992459884) (lf 17114652847) (lf 17114652847))) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833321) (lf 954868683447631936) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893165199) (lf 9298275998224501112872) (lf 13893165199) (lf 13893165199)) (node (lf 16443547829) (lf 108860778528776) (lf 16443547829) (lf 16443547829))) (node (node (lf 155035032059922) (lf 16912572540) (lf 155035032059922) (lf 155035032059922)) (node (lf 4362543129) (lf 1026943873429831776) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 1153019920025387016) (lf 14295834777) (lf 14295834777)) (node (lf 1153061709118619838) (lf 6936642382528994508814) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 123708011454617) (lf 837756401438113822) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520101) (lf 846775147242684452) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326217) (lf 8707745989688981749780) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3490073) (lf 7231970441589584003104) (lf 548883)) (node (lf 10773348927598900822020) (lf 783718703467708456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862583869) (lf 15302230116) (lf 70922862583869) (lf 70922862583869)) (node (lf 1099008066820014244) (lf 1112518862144634928) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 129755526299716) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 1144021519413788718) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 7895918118056491204636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303419347153) (lf 7674485120582419595272) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 963880280748900424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1144031964640034902) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 6936642381429482881036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312397) (lf 954870333587488792) (lf 10537312397) (lf 10537312397)) (node (lf 138001528627387) (lf 1117019160754192486) (lf 138001528627387) (lf 138001528627387)) (node (lf 16980386005) (lf 1062926485860220940) (lf 16980386005) (lf 16980386005)) (node (lf 70926620958785) (lf 6936768483318561112078) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597587) (lf 3326245) (lf 7231916400593078714404) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1035920282600914984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 125356405981236) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056427) (lf 13154803780) (lf 2056427) (lf 2056427))) (node (node (lf 17985282052) (lf 3375445) (lf 17985282052) (lf 17985282052)) (node (lf 26941189316623) (lf 1080962875944468532) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 8265105201110486532124) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 7231844327605877866504) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 13087604776) (lf 18143619751945) (lf 18143619751945)) (node (lf 466983) (lf 963886877818667092) (lf 466983) (lf 466983)) (node (lf 16443416773) (lf 9150593972437638709312) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 7674584201973245181964) (lf 2072701) (lf 2072701))) (node (node (lf 87971601760398) (lf 756690508633669660) (lf 87971601760398) (lf 87971601760398)) (node (lf 11658630518499585720348) (lf 1144052856904466556) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1576329145255313438) (lf 1153019920428040206) (lf 1576329145255313438) (lf 1576329145255313438)) (node (lf 141303956250849) (lf 114358739402766) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 9445669804630327558180) (lf 11074084997)) (node (lf 26940786663461) (lf 116561320181844) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602263833815416992) (lf 136352327729216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 16577593424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600842271574514024582) (lf 3506533) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381430824) (lf 1008913531397734458) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1053962173398139018) (lf 783720904437121064) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8389566517) (lf 7674638242969750470664) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 14362435670) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 1008923973604081750) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 806234502379896840) (lf 16711868629) (lf 16711868629)) (node (lf 17249050861) (lf 108861046964236) (lf 17249050861) (lf 17249050861))) (node (node (lf 10625756950164884652056) (lf 1035913685531148316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 123155772080156) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859683) (lf 806234503990509600) (lf 1859683) (lf 1859683)) (node (lf 3326211) (lf 7674584206371291693076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3195197) (lf 7305793462074738245692) (lf 4764852231)) (node (lf 101716705222793) (lf 810743599766863918) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276696404162) (lf 138553498501216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080992568866095278) (lf 5903588682303826657288) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 1008911878976176192) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 62128917192777) (lf 900818893063913524) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040503) (lf 8707800026287440527368) (lf 1040503) (lf 1040503))) (node (node (lf 2214830093) (lf 702645114081869848) (lf 2214830093) (lf 2214830093)) (node (lf 8120639513) (lf 1080987063388209219) (lf 8120639513) (lf 8120639513)) (node (lf 16711950489) (lf 806232303625043980) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841377) (lf 8707529813608332689422) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008911880453079192) (lf 954849991749959710) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228243487) (lf 95668786282536) (lf 4228243487) (lf 4228243487)) (node (lf 64328208785445) (lf 1112503468176310308) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260685) (lf 8707754996888236507156) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 107762877497376) (lf 1138821)) (node (lf 125905692565667) (lf 837761898996252712) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 17047060606) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007367) (lf 12616958003) (lf 15504007367) (lf 15504007367))) (node (node (lf 110512261111943) (lf 3162443) (lf 9445669823322025230406) (lf 110512261111943)) (node (lf 130304812884133) (lf 864790093830291508) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 810742501396086812) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011597390000) (lf 5903624711100845686792) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447573) (lf 1026930675532202056) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1080989266438127716) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523833451) (lf 81373255860236) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302559) (lf 1026904287253135384) (lf 1302559) (lf 1302559)) (node (lf 137451571470514) (lf 1144040758518464614) (lf 137451571470514) (lf 137451571470514)) (node (lf 138553499271380) (lf 806234502782550030) (lf 138553499271380) (lf 138553499271380)) (node (lf 141304359002337) (lf 96766553096206) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 872488965) (lf 3457321) (lf 8707655926492527198244) (lf 872488965)) (node (lf 3154452519) (lf 1134999474403246120) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 105565599039546) (lf 106115557105825) (lf 106115557105825)) (node (lf 68727060930661) (lf 1153029268759904324) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85771370446980) (lf 3359063) (lf 85771370446980) (lf 85771370446980)) (node (lf 11879702695) (lf 1135006071473012788) (lf 11879702695) (lf 11879702695)) (node (lf 936859236700815496) (lf 837764099294576670) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056371) (lf 8707583853505326350344) (lf 2056371) (lf 2056371))) (node (node (lf 10330428896601853558792) (lf 13087653934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 319511) (lf 1026937272601968724) (lf 319511) (lf 319511)) (node (lf 14295802005) (lf 9372081002112122585152) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227619388) (lf 7674638245168773726220) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1318945) (lf 783712106397941788) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 105563317338136) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838113) (lf 846775146168942612) (lf 8657838113) (lf 8657838113)) (node (lf 9482770506747171700928) (lf 140747018862606) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 7231970450385677025328) (lf 13221601413)) (node (lf 31338833158153) (lf 125355869429860) (lf 31338833158153) (lf 31338833158153)) (node (lf 811075) (lf 125357748158536) (lf 811075) (lf 811075)) (node (lf 1135037413930598572) (lf 15838576691) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 188435) (lf 3457383) (lf 188435) (lf 188435)) (node (lf 1369155863667154984) (lf 1116994971498381370) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5436465167) (lf 1080958479844114472) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 7305757404690416893960) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780617) (lf 15301959780) (lf 10805780617) (lf 10805780617)) (node (lf 2023575) (lf 1035945571368353878) (lf 2023575) (lf 2023575)) (node (lf 15101255833) (lf 891811141637423112) (lf 15101255833) (lf 15101255833)) (node (lf 139104664527037) (lf 8707800028486463782924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357631641) (lf 1116999920441557020) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697964) (lf 139648446742556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181492323) (lf 936847139521822752) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 96766955749396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 8707755018878469062716) (lf 13355786375)) (node (lf 828755251310133384) (lf 900815592314437678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276495052932) (lf 136355548954736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863656) (lf 1035933476740448320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1513271053890756686) (lf 1135009372222488634) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2089207) (lf 9445795890026731372552) (lf 2089207) (lf 2089207))) (node (node (lf 4093878285) (lf 878294296514854936) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 1135030260728823904) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227672) (lf 846775145632071692) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023808577) (lf 6936696425724523053070) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 319523) (lf 1008913529518686238) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 109962437656616) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 16577232932) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211535) (lf 9445669795834234535956) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 108862389141536) (lf 1138823)) (node (lf 125905692598437) (lf 954855489308098600) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 123156980039726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8255283307) (lf 1062952873400696883) (lf 8255283307) (lf 8255283307))) (node (node (lf 900812293645844612) (lf 3293515) (lf 129756331606096) (lf 900812293645844612)) (node (lf 1062952877965025444) (lf 954862086377865268) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1477220814650114056) (lf 1116987276057837596) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974931) (lf 7231790284410349322248) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 13087473688) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 1080973871060746312) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 1144050656337707128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980599003) (lf 7231844329804901122060) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022421519) (lf 1080971123154092056) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 1135039056821846128) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553499222172) (lf 891811142040076302) (lf 138553499222172) (lf 138553499222172)) (node (lf 141304358904033) (lf 7305793436785970806798) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 11745435815) (lf 98967590363188) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 138550948364346) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639378441600868452) (lf 13289021510) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1215997190170861574) (lf 3277151) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11745419407) (lf 864793392365174842) (lf 11745419407) (lf 11745419407)) (node (lf 1794255) (lf 8264925058224903012382) (lf 1794255) (lf 1794255)) (node (lf 9224480056518695862450) (lf 7231862342004387381256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84122774184073) (lf 12482797626) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 1080980468130512980) (lf 1564857) (lf 1564857)) (node (lf 5839151175) (lf 9372081032898448162936) (lf 5839151175) (lf 5839151175)) (node (lf 17249050875) (lf 7305757406889440149516) (lf 17249050875) (lf 17249050875))) (node (node (lf 35736342749209) (lf 878307490923020316) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 86871887822876) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843361) (lf 1112503467102568468) (lf 1843361) (lf 1843361)) (node (lf 9482761497348356702400) (lf 7231844334202947633172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 107763951239216) (lf 7231862348606289805445)) (node (lf 10920724719606218145800) (lf 131952938975299) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1859779) (lf 139651399532616) (lf 1859779) (lf 1859779)) (node (lf 17114734823) (lf 17180917811) (lf 17114734823) (lf 17114734823))) (node (node (lf 945853788350218387) (lf 3195245) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751783081) (lf 1144016569262653498) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448519) (lf 7084387486198430908456) (lf 14027448519) (lf 14027448519)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959676957) (lf 16107266160) (lf 3959676957) (lf 3959676957)) (node (lf 3825639465) (lf 1135024763170685014) (lf 3825639465) (lf 3825639465)) (node (lf 15101239497) (lf 12013600776) (lf 15101239497) (lf 15101239497)) (node (lf 2089087) (lf 9445795892225754628108) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 756691608145297438) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 105563719991326) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 16577200160) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 103364025614356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 140750105870396) (lf 13355901063)) (node (lf 7181131811) (lf 1008901983371526190) (lf 7181131811) (lf 7181131811)) (node (lf 98530627489893313900199942) (lf 139654620758136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926083956785) (lf 9445363544462503018504) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417827) (lf 1116998270033264704) (lf 417827) (lf 417827)) (node (lf 123159329751240) (lf 1135012670757371968) (lf 123159329751240) (lf 123159329751240)) (node (lf 1693423836756623476) (lf 7231763265011608305676) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 33537050976269) (lf 810731505138958360) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 1035953271707844708) (lf 12416524441) (lf 12416524441)) (node (lf 1794259) (lf 1112497969007476748) (lf 1794259) (lf 1794259)) (node (lf 70926889590897) (lf 87970459942926) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1017911383462019235) (lf 1080971123556745246) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 138549740404776) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 1112496871911751728) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 7231862355198526914592) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p41540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218419d43338dea24b4013801f002e1f4c387838306ee0ccc2b085550ad604145978aa313222c3c050916686671bd43e9870f0c1e0cd4199837707060df41ad892d066e15942ac8b2f15462bac4c88b4f0daa03b456587910efa072c1ce8b5916c60c4442b87d10cca21e453f43378dea1f4c387860f066e0cd41bb838306fa0d6c496801f002e02844f1854f15462bac4c88b4f161e2b2c3c8877d039602241ce8b5916c6199453e82c7083a097c6e2c87b106b23fc41a49e38dea1c3c1bb8383004e005c08289e3154a2ccc4c991671625278e37a870f07060ddc1a1833f01522d5c6e2897f021e06d44f14dc5802e009c37a870f06ee0e0c082837d1b8a2b9c4c28ae322cf03b48b04dc5802e009c37a870f06ee0e0c0828343067e02a43be9167021e37140da89eea2cf1df41c1833f0dea45968ac89a6a2c724544694dc581da45648b08b2a96af132c2cb4a91968e1e245734a6f956e1e2454b47d389961b5c36d86dd0fa629bc55147d38db61b5c26587d314df15542cb498d931a2cdc585820701123b123e9c6db0dae24b426585970db22d4c10386db165e00a436e8017045e009c00f856f0ad604144c880a1161e03b40448e988c1f24b41ad837d070629bc30785650a9e15845878aeb13222b2c5a7808907c60e743c8877d03962d645b1813910161f4c332887b14ff29fc53e460f925a29bc1c1837d06b60cfc19e860f131a2cbc57385590aaa2c2c59980890f221e243be81cb167e2d1c5a581390e36202c1cc87d3158e199443d83e3073a29e453fc2c7083929be1bb838306fa0d6c19f833d12fe2a5c55185590aaa2a6c55280890f221e243be81cb155e2adc55d81390e36201c1cc87db1522199432f886105fa0f8c5378aad046e1bc419d460f804e005c1bb8383020a183c378916701da3712307c37d125a2d5c53f8aeb1596183c11b8a7d0cc2199c5ac877b16c529fe496916522ce03b4013801706ee0e0c082837d003e15640509163002e007c1c18559014215544968b5722ca459c07686d5004e0ddc082835b06860cfc0548a7f036a45a43c8878922d61c6c32f8b9ea2d32c4c8b489f4a2d71e243be8adf0e422eb25abd165004e005c1bb8383020a0d0c19f80a9036a2d5a53fc33f067a0e642aa892d22ca459c07686d506b645ac56f8b7b159a1dec3078b6d046e198453f4adf85f61df40e58adf026a0e7440783110fae21728b5c33f0dea1d9a8b3c38306fa26144cd89910aaa264c3c8877d133a197c4d35165804e005c1bb8383020a0df419f833d04724594307916715970cfc19e8acb07321c9c3908b630ee22d7a5abc01f002e266c5ab89fb01da15640508b1b22d302248aa51678aaa459c4c191410e420e628b3c0ed07060cfc19e801f002e15642aa80a122c22c4c561877d07321c9c595516587060df400f801715d626142ac80ed0142458e571916181123a92307c6d505f60e0c385837d06b600ac00b83e3073a0cec43087db10aa0c4418780ed0402081c4c88979132e15642aa84712282193c307515f826a0cec86a8806a2bb1b5c387515b87f2456638d8766a2af1b9c8a1487790ee10728aac0a903463a028a9c2b706b145460ab80a0a29f125c6ab514d95fe1e445b9514b88f618528a4c7d7101d3b0e76184971d7d42b618290aca28f0c1437b87270d7d295e52b8207147d45161818326a2870c0c19551419326268c3c48984a27f022448e513d96a6118c597513b82a20282856c727215944e64698915100d44de4698915106144d6310863aa267245445b51319cf239d424b8e76a25f16fc0a6818503e10c961818324a25b0c143908396a2571acc3035129860a0e42893c3e508460cec304d0d510ed113e30486ab0c1d112e227833f0895449619f834d04ed448e0c285370b3144860c48057016d447e3728604a23b1e8c88dc3f90ecd446602a90fca22f06040538053016d44563b287bc887f10fc21683588173029c14c805501712386470888791ee221a889c37904f244461a68446a21f014c0c780b690cb015c2394847856a0cec42388ff10c9123e22d848ea21b029c02b80b8a2172ea45b9877d15fd44261bc837f03dd212614580b884f723b4424427584ea0d0413d51078152032a882c041015e0b44881c7eb12122132880c0a90192032c04f809d024a10041bf90aea1ff076c0d850fd814e02e287dc90710751f1e05787ed0f8e221c23450f986e2112287bc4530bda11a2421c4530bda012423447cd8f9a210a87ac627099d43ce0a480fea1e31a4c28150ef8092114c234820f21db2224416c8c1105943ae34286270ca520f6484883ca1d3030c85dd0bb1079439e2718500a16f010485b80aea1cb138433750e38092095424c90e180d2023a86fc37f04e5437648688f0911b241c44650db905224243ef50d98c4218e286bc33b10aa435648a8860a1a70aa433b82f0a1a309ac04f50cf9076241c3f450cd80de030a865c6852193138428050b1880a1c6c85850c78186431625c8282a1871fa4860c9070fe9050e0a18358a17f241c40950bd902a42ee48487f6a173239446087f0a16f083485ac7ed105723dc41550b389c6032a858c6f70f2e1d9a857c6f904860d62856c3ff07310e561ff8727072942ae27480cea15317442f9441f86ba0e7420f50a78ba2184a852c213043a00ca37fc6ed0dfd) (ReplayFast.packedGroup 6 0x2dec3b58b76933b1e043ba8bac8d371c1434d8612930b2db43b98b7a840b0ccc2658027002e08142cc8985032206144ce81049433254c3ba896a933b132c2cb86e3133a26c451f8a5315de2dec3c6871b152e2db24cec44b06e211241fc89530f161dd45d182e914d5261619986fd040a15dc26585970b32029c4c28195148e254c3c58931014e2864151875513ea2672523c9b1147e2dec4c481ee947f029c01480170f1e272c52386e30dbe1d5411782a4930b0f2c1e98af6827304e44bcd14912050cb6181832c840b0ccc29685290a5608144c2818b15c625e40f849b18eea1ddc577497987360ccc37683c5079226c451f897901d20bec1b186c9123529be1828a6e94cf1c6c3ae4985930a254a52bc25f0e0a282e41b88ed12012616265878b0f021dd44e589f5130a05ac2cd8a0b12622866174895e941744b4014801713261c6c3ae899d141625e45218a5d147e08a407483a30c92295c7e4499d814e00a400b829d0c9e08ba4c9c0a7174626745354985930a264a4fac30306e20ca24e5cb0315cd264e05389930b2a27444d8899d8c9a0a8a4c9c0a70052005c5338b9f053a0a8c325822e930b272c2ca8a6705d22e7a102c4cb014e08140ca859b225a27d44c2878b1606112c4c9899d1432272e4e882e9136126764bc82e91339264e51f82e9155d26160538195154a264c4e58acd01d20e8c4c2816f1e1d27d689680a7032a02a41818329067e0d0c1b881ad13ea2c0e3c587750f1e2c1c5238afb0e362a5e326875c944f19243ae49f593962b340af89f49433071c0748985814e3c2c0bb8fbc840b145457185950eb60814513878f14320f24505420587361bb41b68b03040a2a944c989cb05f61b24074891b8622202642b87d111f61c12102c36d0e5e00a400b878b0eea1e3c40483c9136225e448d8a3f0452071c0748fb91f7e3f1410282070c4218ec470846a90130e6c0548a97148e2c1c4c289bd05f61b241de80e9038e2afc188885702be1f444f48809080a06b4085813496070f141e78af7948e1e3c5294ae38996166c57583c715c52bce30788fa95d72b9c5bb878315dd2b9e3c0878f16052b8e529878114cd2b7e08c8405035906ce2968106835f06bc1a781b295971bdc8ad4ac38a0e1f5c459851c956f073c556c7eb121220824c4c40513112aa65b9837108920fe41fb8ba90b4a280254dc017003e027a548c5bb0b3129fe2dd8596901723fc4054a6f87e60e424c4c0a912ff04940da460986e21ba4181860886670ccc4b14609878a14b41944337813612da199c92d098600ac00f80170dea0ccc29e8337083a26242b285690db615842468a9b12fe02843878aa501120df43048a97155a1e443be8aaf0cbe2aea4c4c41d066e0ccc37a892d13122a9453f86d90e1e0cfc1be8a9714de1df48ac8aba94ff1074552853d0056009c26585130dea13340148a7f0e1e0cf41be8a9714de1e443be8aaf15761c6c35f865f0bc129fe37a86a90dae29bc55b876f22362aea4cbc8ed11ad262620e8a9f0a7a130c015801f002e15bc2b580a1091a11c44bf8a9b01121824556898d13122aa24c6c6f50db22a8c1a0870e9313118c76f441d8dea1b741bb870e866f1bd4496802b0052009c00f801706160cdc38786d90db611dc1178a910ade15ac08280a1131a10744cb9167162d1076103841d14fe2622548c6f5066e1c3c36b86db16ad29fe0768fd0883b118c8204337925a0ccc37a833f06fa1c2c1c183370ad6159420e8aef0b422c1c8ac8b56883b009c00b830b020a0d0c19f8a7f083a2ccc07680a91eda068c0da89f491df1f6c47786a4883b04441a0833f067a0d7c379853d03961e443be841d15220e645618b3f0cbe2d2a561c1110daa03b43b38ade9523044437986b31522186c28380ed08f204d42a18a79a266201a20ec77d0056009c265851306be10743598a910daa03b453c914722d52a46548871b169529e63c481cb06be0bec36a80ed026a2b7c403871b0fb62e4c56d8861047229e220ec77d06be0e643b3841c94ff45044c9877d22c929e61f1833a94ef20243e889a79162147243cc60f101110765a586d501da2b7a19bc38306fa0d0419f833d06160ccc379853d0dea24b4261802b0052007c00b80a1091a0cdc2b08879022210740448609134e2bdc551822f14ee2bca4d3c0890986007c015848d06860d0419f80a914f2269c0da8a7f15462da43be8b969547176c30d4a7f861600a400b822f01523a4476281a3040e27e253cc4c30056005c27e8a790f222da47738eed0c36125c2ed84731dbd29e61858029002e2e2c30d85db045e2e0453bc2071d89269e19f833d06be0bec32f8b6903961e2409c8b93100e1c6c3ed839910c22b4c33283e3150a08dc19d460988f63b9a20ec35f05f62b8c58987890f221df40e58b27163e2cac38d83991586197c33283e3073a2c6c53b8239058e0cec304841c90f314f4261801f005612344c2899313121e443be899d134e197c4cd847b227e3b9a19bc333003e005c1c180a106fa24b418586f5004e041419b891c8fa721e4307c90d10ad0cde19f835f05f61bcc088833716162b9c044860f0fa604e440387db10c20cec1f483e316962b1c4f1c7270ecd1f4e1a1833f015206dc0df81ad13dd183e11c8237167629e43308667167e1dec5a5433781da45844a343358fb6)) (q (ReplayFast.packedGroup 6 0x1e2c57748098e1e202453149018f1a1e3c5b648fd8dbe289a46bc34d067e09e2387c70f0216234e45b89630fab1f544a948b786f20fe417584468e1f1c3c0858029002e1f441bc82eb0896111c1a688b103c215f48898273096a1a5c324864d046122c626585988fa31f44885470f8b2a1c3a3ecc34d04e51f5e4c2878b0eea2e8a387c6e1225a042c3eb87d912c61bdc38747d982161f64885885f8dea1c3e1c0870e8fb3042c1bc87d910af1bd438747d986f22dcc56b89d517521de45cd82eb088e0fdc0af8a008faf042c37087d9014e1f5c38d874310ae2dec3b98b6d05d60a8c5294857814e1e2c3ba8ba305d60a8c53547d78dc21f64085875d10ae1f5c3c5877517460bac4c947d796f61dcc3eb485782160de41fc84470d0e0b94404ca5d0fb71e2c4a947d98fa21c6c3ae89cb15de1e343ebcb6d0c9a294a199c0fb0b31081612d833b21aa20c2085c10b040a254a085c33302161f563c789428fa326c447e46c5957603bc5a5410b821608141998acb14310c4601580170aa2156c238410b86660814575899d07f2042c1bd84cb0b3607845718448840b042c199820503c60c442c980a7032a2c3c1f0c3c712610c462ab856301c203e418886c70d922a7a188c3e10dda0c4450f897514450c461f089390dda0bec18886c50736246a362c2fb0dda164c362880906251b163768201040e25d40538b5f14a22d4c3bf82a50c962d62188c2fb0dda029c38288fb0fa2215c1888313073608041038a4d166e164c152864b1605147e3ec885e87c30db41b18a1286570bec1884205840a1b1408585630656270c2ab89c70a0e0ccc36389af06da1bb42b689c10e0a23ec3e888b10a3e23e43ed88b711a60f840a6896f0fae2764573847b0ed6273c32f89dc87c31f541f0420586660cac4d7836d0216158c4e186c70dda15b44e0870511f21f6c45b8557138e05641bd896f04091f560a281190d4226aa1f0c56d1382155c261801f005612341f087d491a7042c2b68a9a8fab05748aa81dd13550f860428499093a05742e48fea8657042c2ab856d0ac60ccc19581dd03ce0f84376892d124e253c4a1894b128e0db408a85070eee1b1c4b5870511f2197c3ed895b116e11ec2a143e187c2250a195c6c50216155c2b68563066625ec3ea832b0b7606ec4a78017005611c44a58947106f045437680a90d8e141c28e88af0fb622dc2a181a311ad06ee0dd89428657042c19985630ada155c37680a9035e277c4f789ed13e627a4195836d0d8e1ddc3828a0711f21bdc38d87db0ece234c201865f13c227ec11b914a8fab1b1408585570ac60ccc37680a90faa06bc496836d0d4227bc363870511f624344f98507134d1a860ce86a08fab042c1bd897b0ac6005c0138107078a29bc22483f70faa285c0af89de8fab009c00b810b0ac6041c181837b0dc60f14193820108920fd422582c50d8a155c199894b06da1bb4363870511f624043e887d5116220dc28e825b0a0e08dc53e497b8216158c265859c92eb141c382851d11f625ce48688b08d8b042c362892092df141c37687d708f6273c37c8af71356169c4ee871b223a197c4de878d13a1235e7be84971ef11f5e0548543022a06bc4d546c58ac6005c015856d08e2155c261801f091a02a405385bf0b7606bc0b681731df23c8478f8f230346125c4f6420593b21e0c4de410b821608144b5460992f204da102c333040a1dac4b34205923a0814362859306661bb41b78609101e235c0db81df12721b24490892701d2043c3eb813491af1b14304880f040a164c0548921035e24e407488d7124d18261028593004e005c07f86c5040a009c00b85930c12040246bc1b90d41203e18183c506e21b8c19447d7901e1f5c481870490c31be455146c59286042c19981c58eee25aa085c20506660714085469b81d61a821f0c78d12bd0cae4f4878d13f907162df81c50d821b1436386c90e361bdc01380170b26163c3b38101166e2a7c19f83470656089452641c58c2a2bdc38d86f7004e005c2c9858f0ece04041f083ff08061a6c0e289731306057c4b741c590c227a44f789ab038a03ac7e1486190c206fc0dc89bc90c31a8443089bb01d62b1a430c10f05fa057c1b686ed136e08dc55746a18152068c7b0469b942e277c0af89ae8c2b1c6c37b911c82171bdc10283330dda2c4c1fc87270b7e2bdc88e86b5148e199432f869b0d861a844ba897312f6266c4c1836d046e0fac17e870511f21f6c43088d306761854085811508f215244c846a18dda1a844ef89e113f6279c46b823707d60bf43ed898911a6042c54b861508f21522350c6ed021e268c50b8a7315a6235c11b83ef0fb6262446986a10c25268e087836f0dda0bf41f68989141e28bc11d8aae93130dbc37688d70fb6218419d8239046e2a1246bc36f0dda2a9234dc6ed146e268c4c48b1715b628145c9836d05fa0fb419d886110ce1f6c3ea88f911ae1a6a523ca4706652c5e11c865f1725295e1b686ed14ad2c4e1998b0f92ce1e0c4a14b0b91da20da581cb470efe2cfa57bc0a9035d1c9e182872707312b9e4ec877f13a12abe19d88610fb62a9647c8704952f044408789f2947f029c1748a3f0545291e4b3877f12bd28fe0538029002e0ba4325822f05392626088810f16be262450248fd960e1e3c5bd487b90f623fc47e499d933a) (q (ReplayFast.packedGroup 6 0xec4569c8e910e12afe05484d1097229bc484884d140e105454dc2d30552033c0388a9b1cee283c7744a9b89722a6c7a88abf0c752a6e5528a9a940f29cc5038f208fe721d43f94acd8a521662411c8e910452b2e3a6863a958f14b4082474d8e9a237255fc8e311d221c455dc38907612ace84e8aa51ea52a8e0548aa2955f0e241424a97814e2a5a554c0a9152d2a9601b8a5c9547032454fc01515092a6e0549077058a13447a88a6f1212213416982d7055209340678015004601c4774803704aa02bc82487f1118221cc0bb83b506160a8c1144a6f815213445378a9780e20322542c0a914fb062405b4a73897218ec8104a6f8fd6237c25c863b1dd23d44535c037015d298e27c82d713e622aa52ec4b9143d294e2d8859a94a3062c0f84a4d82e626724c4c1731311291e185822e946f00dc0474a2f82ee02c24c1c16f13da03544c1481991d22062513c0b10fd21d364838813071205923a0c7410e9a1afa511c2c30ce9287e4fe80ae9433053450bc5310201284e14482ec941f18ec503d0b901612816217844106b128061848307006527f685c863a93f7441c3308c5893f30e2460349f39182214a43fc04310fd27be02d853708e127b601f8179015927a60d481ab06b1279e11c90a693c700fc05990b90c71198e46088e48cb7198c32d84ce87ff1bdc1ff89e28ecf1bdc3b3447580a212cc23a49df870209e24eec7130dde1db43b049d9860603e41ba832887230c141c849d58d12140a4e8c1f5216d1fd63fa89070fb9273e05489cd86860cfc0da49cb961e258a450c8a10975271e44288a49387010c4d5c0af12d713cc381c7f310ea22b2266c5bf0b350e461fe839087c326ac2df8967099a41b426589530e061dbc1be896b07f2111c1f0859a935f02bc3f6808f121723dc3f0470392c61e044a944cd935610ec53784cd014e259c49e89c3135e0764493890b074a24e4498829d0546089432887b10e06258a485c927087602a40d18f8e8e071b0c376843b14de24f438a876902be24840f0891d06de1c0c47d890d12160e2439b49c394de24f40f281df1242057c49349ab935602a47ba81a3015206bc49349c18fee26f648488de82171da408547d38fa60caa4dbc6db10bd26c61fc87a1089926be265859a9357067449381b715ed24561a1833f0359244e48a8912934f068c0b149a3869e11324cec0d502c5266e42c80ae93271fdc442c9091109262606a80ad1307058c47ed0bf0fd121fe056846710b31fcc43a888a901f224447b87f88e1f21fc44089108e0f054404e46a181da3fea34dc8ff10b10c9e076832a83771bb4383410b8e1e16fc35083270e1e042c27d89468217042c193870f13121a6c05481af0b2606ea34dc0a9035e249c38785930d42203c01380171242252c4a3856d02021a6c48e46a1901e0c9c387810b015200ac00b849508e216fc2dd8593035e26240dd86a11306249a350c70f0b2616fc05481af02160c9c2dd89890376253c4078963002e00ac24a84710d42270c4de84630eee27344ee86490e3642b434b844f11fa0b9c11083d4837706ec490498985d6112c3ad8696837706ec49346a1815206bc00b802b092a11c401386a113de118c4fc8989061603bc0838fc28d431a84231894a906f02a405381a31df11a864a5894f12c6005c015849508e2009c35080e10202041c41b85570616262489e46a18d4203bc4ab89898c92113c1108938930702a40d18f7892f7419c832849720bd203e2c7870e838b250c0e289628fa3090c30d4327864e257a362c027002e053408043278e1e163c193461587ea25ea193c7d10e1e185408587d106f21c3c2c984cd098600ac013801f002e253c36283030dc60f144078989064e040410d856d0aae079c329848d089611243ae826306a20fdc359861b14d61dcc4c146c58b26264c0548027002e041c2df81af13361dcc36286a1140d266e05481af16862acc50080ef0d41264e4ea877313b926461a7815c93131b7c1bc8303078a0884193495b9f7e05bc78847d18fa21c3c085894f15fe1dcc4ad8b06930b03b47f24115822a141c2a1495ba16227a48568abf0b26057c4de491b95e60caa3e8c70f02161e343e886f7123616fc8568ad715ee28042c9895a9307007c261848f01522c8c5c78b5d140211ec80f819b1f55240637b8767069e15223e8c77b0f1a042c4a78ba88e1f042c38787d1129e24024bdc23f05be0b0a3e8c70f0fa2042a4bac01f002e234e0ab809c8fa30de44af87d10fb71bd48ae47d18fb6258a387c70f0eb61c3c3e8810b05d60de426684c30d2e234c213897504f20d5411f824322b219d24bac4c312df12d427f48d382161f4417586970e1e0f141e48379099a130c0158029002e11341a683f907ea09cc13c8675046212d436f85db0c0a14a423847d582ae07aa3e8c7d50fa11f5e29086be8fa3042c4a789628e1f1c3c20e87d70216234c3eb870f02160c0c1b986e3064e086c194912d0fa20bac225844707ee0614535897512de1dd4529497595ae1dd4566496f9402256e0af89d48faf042c387830306e61b8c193822104360ca426684cb0ca61d74296871b0b321f5c0c2841d15522402387c10b0e1e253e37a891b87024572404c4030cdd1c3e4b1810b0e1e24041bc87d707f2111c1728808920324045b68b9b0f1e2bea480d14d1202) (ReplayFast.packedGroup 6 0x12ea44bc899097521a644f84ba90cf225c25d433b90d20cea3e4c8670675004e3e480128f871f0c00947cf8f9e004a3e5c7cb00251f163e280128f831f0400950cd89b643328b4c05108e511d622c847493bb0fc44ee47d18df21f4245bc7a1116d124e22d84928917116c24550ab815242aa067c0a9019d0e661828398872f0c141cb451388ba144a05dc0a7017502d605380b481bf0c2406f432986060ca230dc6f90c35124622d8490891b116c24645e188be1782237c45908dd11de22c847688e7116423941ff860e07fa064c0a9019142ce05490b2816f029c05b45498df615228a6c4592299032e27480ca93df11644f7516789c62aa28b2c7a5129d443e053910e90cb116443248e98a2a166245fc8e9117d457603b8149009a456e256809ca2b30d640a5831901fd455644287dea29b017429a860308ed2b362df8acca29713942674c8d8b0232328a0c45b094a27ba89ec4bf0b3144de22c852908ed448631089e2a23b13a488dc2bd0cdd11c602884590a5212cc238501182924042885c43d20e5437603784550fbe1fdc447808d011e0304061847f02220fbc11b9048a1ab010c2f687c6a0f31f7c3fb808d018204a40cb81e8a0e701cc839507788560aec17a507380ea0d62808d011020129f60538a7ca09328dc046820586d60812810c72f0bc618fa808c02101353f7689b825a9f93238431c4aaf814e06245574fad892e010c7a984f49f1f00dc7c747e790ea1f9a7c7cf531e593dee05391209ea7229479fc7eb01593cb624d84f49e4316cc83d40a58b6613da051c0a3002a029264ec4590a520174238486380d228da119c33b0d4a4374431422b8466006c11540cb815201ec15f80ca991b15fc35f4aeb89b22baa5d6c17102ee3c8a5d4c28517471f3440d486b867622044354815921220525cfc02d02092e6e22c8470972f1f7c3f5c9090fd52e4e10f8274971f11742674b8b88b201742394b81883641fa1cac30507292dee5788b090eea2c025bbc7250ecd23fe88182d6907723fc41d4b73a2060b4a5b6c071009a026a5b4c765058219c2066c0a901992cce1bd8b3302b92d8e20a8b5f871230da539cc53188e1dd462740cd819203340128a7296bb1054577c2c515dd2d66296859696af04a4185810496a710541694b4f82ae07ba5a5c41707612d1e0b3800d050d2d0e28586be91e323c43524b3f804608b22d4c4d90b512cee0b88b0291bf0aa40cb8b069007237c48488a48b5316a483a47e19212200a04ac84f11ee1f84049c0950002024a59bc12903dd2cce1a78444965f116459785968b53426457585bb0b522bac399909b09a22752597c5350a4a2c4a595c1950b35201647b8804964f205c591c0d502cd23fe4838882917323fc45c4393860a0e4a471c0a70312238a58fc99d039a204e4098907103d2c6e1c48c8c962f0e0c1ac48e391c62a12412c87510492c4e2678b0f8c5e18b435f4b0781520332581c41503a121c64388389108220640b24aff8a5a167a57dc45900a212cc2394aef85463022575c4d5212516a62d4907495cf03540784adb830a1662472c5c309fd16a64728adb0b512b8e7738255208d2b6e05382c503122b6a503c129020116a647284d509a2281c2d48acb8b8625ba539c65d099d16a62d484dd14e52a961518c9c94e73eb47808aa51d19281e7a68177140d2396472817114e52afe39083929567117c35f4aaf809602da472ca730b5223941568faa91cb10544724a738b52135480e8f7b14e6237c484884d157e408c54fc417055a0b4a437c90910dd24661bd844491cb0e2443883b11076241c436487189722aba3a6d0fb11b916a683a874d01520b1457184d50e9a16a426884b910e2065c565911711ca18ec7f7899d1026241c4258919213a289e2e689d491cb16a43a684d510e2065c565911711be242442688e5123302a420b82d305522a7c85948e591ba241c40984d1133a23947f885cd0a0523963448ff090e31d342d484d115451d362d484d50e9a41dc79f9073154a297476b8035008600fc038906f1fba12c4429c14901391d363a681771e9d1d3625c8853032e1d3431d8a271ea1214e2d484d5140e13444728aa9082e170c281868915663baa3c9c2a3182116a605484d5058a12e4429887120ee4044839863b11be2424410891915c62afc83c841b0b6e1e4c2d481d090e3214c05482c510e22b8e0b58adb816e238e05d8055053d21c642984d511c621c40cb8acb082a02a426884b90e9a18ec56d81d11042242440a816301aa443c7f74adb8b6216dc281868921392b2e25c8acb21292afe2688abb8d122a6e2e0850294df116425889ee941f01c48834a07897242545078f4c91cb02a426884b914de24244268a9a91c721c40cb874d14e521c680f84150152134406682a905a62134484886f1575214e4298871202205bc79f487182ee05c479048538972214c83b8a0f1e7d214e05484d50972281c20a8abf032e214c7a68f510c76237446f88e3120e24244748813104221344388163039a0b4c16b83b501a20354154830b1e2623945738e7691cb04a412a8adb1e59214e50384150152135425c80b10fe21fa43f588c1120e2424472885310e6204c410863b05a60b5c1da81cd212a0aa41858163130603447f78ae31dd22b9e03890b295c704a412a904915b701645634ad791c6)))) (q (q (ReplayFast.packedGroup 6 0x219a95dc06f09b6030295cc54709194ade20e8576a56b08948a252b38c42225a958ca970802283a957c4e516254ab63108282a55712b4954c4e700ee123c479848ca54f003414152a586c61c0241ac83504bd4a8e0cb8162a543166c2cc86e10e3a1afa94fc51508cd4a7606a9272a537102417a5299913a16b294bc29321f94a562fb85fd0d7d4a4e01c8063218e1f7c40a9258a3d720548f55291833645aa947c529094a2e6a8d4c45500de066c3e191a8a51b09142ef81fea517129c4f75289910e119a943c24d0bc642da942c24d04114a0e0ad814706b14a0636f8606a4ff0dd4194527d857e0b041ac527b833a074293cc0d1001a041c185820e843308640195277833a260a93ac33f036149ce0ce8162a4e316f42cb51f982f247e4863526f89b21202936c4e9019149ae03c807b06b149a628e86a591661a927eec2391fba2202933c813039d4996011822ea4c70cd4418825e8283054c0a08358a487116c921526190461fea89dc04d2275497e027809ca4bb02041ac525b89ba495292cc19b1339495e06a80f2a4ab06840605253809a14b40a88100a4a301bc26d819b02de476e8ed80c08a731d5429c859ca49f18048e6524d8c0245ba925c0630119492691980aca18f04bc046480f8902203c06047cb855a07d4863438d809602da1c5c7cd0f9508ce1c5838d0465491e0fa820901ca1f12922c29900aa02d2921c6272295490614980baa47f068c4785231a462433291ec37904e548ee0119224a47313740d180c4a46f13a406589e9155145b6274916ca46b02bc919c85908d148c63fb922f8fd602ba916c62b245718a435f52298dce0cb2913c0d502e6269a912c229045a17fc194522389020aa4308866ea443008c04d521f991a1afc31584cea43b225c45e521b88b2133a90cc8610cdd485e2a28512a42b016c50b52138ad207c28f8c4dd23e1484606e8512a3eb09d45fb4b8b8c022e2a084c25523ea218a081c1090032040a907c255241b29ac5cb8a36a417002c85b520982b207c28fec5ff0bf247f2903c7430d7d11b62fb85fd08da32342ce8645099d481603480370fd21fb4446890b110e1204431846908ce174411c86130da2235444f85f2a4071944900c755171f1d0c6468b8f0d7d47fe02c822d005a04028fecc8d0b3616643a187d6a3f70fec43a51f3a3e602b28fccb9701594736313828d239947de87191f5972e29aa50cc05b143147ce3f6890b011947c60d180c0a3df43048ec513780ba180489b51ed89d22a5a8f5c8bd0b5947a60768c2aa36301448d847498e921afa8f3c74f0ca1241e3f887e90f9a430448351e58016030a0a5c28d0295478e8ec91e18fee1fac05851df852644328eec05d0c0211da8edd0c30165476615690cca3af431482451d58982194a8e9c9970f91433e8678282a3a3032403c8358a39f189c8e6c6870ca5472e40c84baa393055c04d452f914220740b145238c5618a4291852f0d7d052e027868704d60bc483b82f7056e052c0a1c1550285471e44587f30159471624a88d2a3871fa405651c18f8a205c0b051bf911a220a8dec0510a62466a8ddc6570b2a11da8dcc00b017d46de0298106a36b015414580b4a36717b40fa863d0e9a0a0a8d8c4a700ee02728d7c4a510c922662f680d508a618840fa84bb1142226440c882f110e058c10780ef08d546b608f8123006546ae86080c0a3531fdc06051a7818e42ec14151a580ae44da8d1c24d05a14686010809ca33f07d4141519d8dca181a8cdc4b31735466603b8032966f102459b51978bc608328cac2ad23261fdc0615193907a1884156889700220a0a8aac62103ea1f3c45050e9a2aa11a255fc2ad21d22afa8c8c4e91545463e24c8466a31b055c051518b802a03228c4d187050541ce839809aa30f2114450518580ae02da8c1c44303dd460645d88d4a2ff139c03e82a9019d07ee0fd8032a2fb110c34582f4a2f7016c23b51798bf6180c35f51778db2176c303515980b245628bac077094e027a8b9c04f04d6026a885c42b221545c601b80aca2df016c29b8476a2db0af4883516b80c603020a5d10b013504f609e814b06b14406272848ca1ab0af4853c4e9160d412603180c29f1f139c03e80ce9e5b15fc2c085fb0d7d2da6057800101852afe31082ad0509289e0d189fb934e279e00480c084cf099c1378358921b139c03e80c89213018c3f490c10185241e061800b050523de01b904891eb13a44fd48f380e244023e3c0430f8d23c601f898891db134c7c748cd89a63cb2066c4e90199232e22990d4918f138451348c589d22da208ac6f30229220637889e69093029c42447618de2429a309c6f10c25119e229846688d7114c235446588a61192234c45308d11c0637687008e0b1bb438245438de6150a377c6ef0ec111f622a847c89071154241448188aa1202187c2fb061d0c4e17d831288ff115423f441f87c6107a43ac305157d204644088108f9f21d43e7484590ea2112417c875105d207643a881c8fff21d43ff48979212225a3e1c9090f8520a64848828916723144594895918a2252460c8ed1199224e476889291772434478489f921a232a2ecc8c10bb121ce46088728f8b23dc3e2489191ee2242433c90710cd1f0648387c0913b241c45d46a591ea1a9244dc8f30d49176646385d88977227425d48999136) (q (ReplayFast.packedGroup 6 0x1f029fdc4d709e54fe60d1916aa7ef05fc0564c698eaa1d2c8514c6198aa31842318c68a7eb062405d53f38eb61d6430253f18322040a9f7c6c70e014fb67c58fa30bda3ed29f5c193016933b660684ef1815326e8bc8c9980ba11da64bcc9919da325c1ce8c9a99db32641cf83a319d94fa61469326a7cf018c980808ea7cb0c0c18481b2a7c7035401f93b702cd326664c8ceb074e33ca9e3c30506064f1a67bc18b07b533c69f18cff19e20e7467b53e3a7c633cc1d28ceca7c70e841d48ceaa7c3393c9efc4971c8121f61ca867084f709ec43e53dd83463eaa9edc11b022e00ca9ecc1850a6e016c08353d7893a00f404653d5808602ba9e9c4d701854f466af849d1c5d4f3e330848ea79b365c0318d4ea36f0c0c18491b6a797062c9e4c7530b3d4f1e0c5843b0ea60f629e2c8a309e94f0e45184f6944f42fc86084dd144d4f0640c88a8a77f1fac45284f4a71b1a0c9934f3fa4724e343fb80031e7d4ef6031806f1ced49260219248a777221c23453b9824200ca4c4c9891ff14ede40c87ef01654ed626484bf27671be437b8674a7633fcc24b8feca75f3cc42f68f5aa75b1d2c372859e817f018c05f425f87ca0b1c11b825ea24f0b1c11b9126a757135c06240c780de136c06353a989ae13d29d3c04708cd4e967528fe5093a3fca952c6c925494e8e28f8910a7433e8c7a3939fa47e3f929cec0431336119a9cdc4d309e94e6637c86f70cd53b3603780631d994e5e031808ea72b38646d3938f1b854e4e02c80fe8f8f114c3e353918cfa4ca2978c2d30b5227cc978538f81aa05d49c6d239271742f44d344858a9212142be538989c21a2427e53878cfa13da8d5c06323561fa29c2c63310cd4e0e025809ca533067494c87e8a70301dc246537fa5da13da9bec54f09194dee3f687eb110e229423384f30a2a4de62d8859ea6ef01bc24053758c2e123a8dcc2ad05a62134425883d218246e4956529382da4a4a9b9c16f0161437e04e809f047e437a9b8c09d013e08fc941536f80964a5a9b6c4e309fd4dae2579040a6d3064c14780baa6cf42fc0b0536586fe09da4fec9fd01654d8e037847e9997105c66553618b9610ec0f8535f8e0613da9aec23711ed4d6e3108286a6b31ee432f87bea6af1884828535580d211fa9a9c9c708cd4d4602180aca4b304bc0b680d501e6200485f925884bf0d9412f534f89d2283a9a6c4ad01421574246534b883a08a29a4c08914ad371611f827284bf097c6e284228e3b1c7438f84ce87e30fc43775347858206ac5835345892e13ca9a1c1890b314d06229849d0f8d4cfe2e18502a67b1b2438243c383ca0f0c224533b80fa139c88353398e261bba99bc6cd06ce0ea4193533580ee12342ab809c92f31b1c09a89790e014cce3b883e9084127661e889d8a6631b8c4ec532f81da04d243dc78306d21c0443d8420a65b12e445384f4a65719f4466532989ae13d48d480c2a64f189c32a53258e361d9a963c1a3258e03027eec7ed0fd6221c87b8fdd08d14c8e02080aea6431a1c274866ea63f13d425c8638a63b4be44664835906a243a970c5bd25c14c6e2cf872f10ce237431d484980aa212298cc1f5262f07e40fb88329fbb01a43ef888f011a023c240836b1fb94c568c088809067096c41985f2a6272294988c5b509e544e609a913911014c3e26486529067227c419530d89921662985c079087d4c26029818f0169431e01c90c6a45b1484295922ca60f0394279530583124902981c159028a0d62980d1ab0fb948ae32c86530e3a48aa97fc7c50fd94bf626486509c3707d43e140d381a6443c70d52f5a356228a8d4c7ff1159387643388a29c3712dc0698057092a41d482c8ed91fbe115403480391ef6404c86387df109240ec5abc1f501aa1f0a46dc0d5235120be41788e681cb1f9c45640d3896e125483d8b57002a00d402d805d1e823b6483a90591fbe40ec22a84d300d207d405787f10fd21fb441690c1111a1f04485848101a6218c046823904ae03941078e1b1c2e1d848b688db1f3a21ac159904896af12dc24a92f51c3a14c423b85e320fa3d0483a8ed90c0211540348037207607d405787f10fd21fb441687c11216083c0688b57011947e601b91f8a5c31d3c2cb4e1da5ea12dc24a907b09aa387483e8f411c3241d482c8ed91fbe115401b806925be4b843f486770a4640ec0fa80d50f81148e300828d08ee148c32952fb83ea083297cc891114d48663138687057a13a406592190ca54bde8b6807b25d54bd683d8f4120ea3b6422a84d325cd4bce97180aea423484458752f1915613d2977c0370c7242e685c80aea5db1c0c057452f81aa14ba975d0d5057a27a421e826905d94ba601f92df00d21fb448590c6a5c313d445287eb25c14b9e53592e58c424b8e43387e8a5c329ac74e92df807e02ba96ed0c110954b6e4f982d6a5b313740d080c4a5af002c95652af88b64aba41dc049107643da96ad0c101894b4e86092baa5a3008405052cf844a040a966c4db157d4b2e4428466a593189c33852c78ffe22824c9c03d09b612648b5899308d14ad637392b4a58b11a4444888b105a1f9c10692c38016023a871c499007a438a960c12902094a9e31088a1103a211495350eda1da08321f5c3eb108d46fe8df8468a1c7438c2f690e8a54f4a9c0b152bf809217b423552bd8c42) (ReplayFast.packedGroup 6 0x4fde02393f6a64300dca1d5259807249621e1c3710785176615e932088af115c2ec54c186c653029bbc4db26ed4f2e2e293caa67b0d8c99e534789d24d1a7e4cfc908d152fe1e294beaa6b015c5cd49d98dc62762a99c6d910bd54c62608654aa5f1d6c14886870ca942f685e8168990331fc6298783190154b6a9284f4aa5710dc17b55298f821f74047552780ee12ac8685525938e11a2a91c04306020bf40d1816910321fbc0575285905a4a12a90c41b05a5547e3738604a5ff0c0417f804325fe4d42404c8090cd552e602794b8aa3b137c25588e4aa37055c5285519895a44eaa25c0592895545e17f82fb0082083a474d43311d24d42a8ac45310fd544e26b845306020bfc031849d007a13d43e788acaa23015c05a550f86020bec09780f0a2d312c48b4550d8b024a52a85c06927ad5426269849b2855541e2dd936caa0b0a6c87e55038d261402429c04d10a554060a49172a1a3013c86853338d1a4ccaa7fc07722a153f694180a0a9f701c446954f980ee456aa7bc4df091953d698894f3a7824a72a78c29f221953be45190c1114a20f415692d7289153b626e82a9209153ae8619484a9d32e5c04954e780c641e2a72c585099d538e28a939ca623135498854e180c6496aa6fc5bb0a052ace22e8ab2a79f4f3c28054dd832e0322934c5af0ba61c5e283871724d14a760b6929ca9b70a6432b525782da495aa6cc4df09461402589c4af10c90836045800b0419160e22c85250b062c4aa6bc68d2191129e02884a717355356441888b110e43043f388a70186023c16484f4a1db43b423454d384aa018c01d87cb011d534641e92aca6c712649b154cf80ae14a45cd5499895e27ba9b8c4dd01811f2e3ee90c10fbe20f43e550c5855a4314a2453338b9214128fdc07122d9459e038916726e25152339c0d529310ef61de91fa8cdb19cc260866c95e7530457992a483f7116c04081fa8e1f1c4c3879332a99b1c5439b54cb8da60caa07dc6e901f649fa0f1c0f903c553261b68700a7df0dbc9f754c78ad203faa62c6c30e01530e367832a88430da436183a10e2a1084387c70f0e695306364830ea97f0dc4a5ec6e3228952ee1c48f76a97309ac11654b787f619c28d5d1ab22e127860d189e0a96b43ec85f8281001a059a85ad0b5041d21ee361887aa9671d043dc54b18ea6166a50bc017004e285a9f4c68727d152be1b986e70442450aa56c5e3249152ae1fb8448a3af1fa486087f10f9a475aa54c3770651488e1bb86dd22892b4e26d9222876705dc1c480b307662b4c3f754a78d1a4cfaa52c2a905e9200e401863aa6630fec89441e3814e078a400ca27100203c20f1c19503c64cc2a51c75b0ca952861569449018a002c0af8280a66303e4265837503160ca499886e90b2d527e31089fca93b25544a98032a93712a4282537188024dc2383c04d0e0d440e16b9103016152660d189a7217a031aa4bc37f06b152561e3844aa927031496e82d2a923013c18a826d0451523e3a59472a91b1d6435f548b82de02b2a09c0652825522603e8032a90f151c30c8358a78b512486093c4a90b13749fc5483855a5206a2492dd05a151e602a9478a8ff0ab4168547d80aa0a5487e547b898e19d2a3cc295016951de2dc8ca6a8eb039427c54738e7e1afaa2cc06909365162a38c4e700fa243424681970a7a16b2a2cd459119951be3d581f0a8db0dd4192546b85a221344f9883d11560a0c25c84f4a8d314f42495467a67612daa0ed049046e018c0608037011a043c1f7941ca8cb05ac0585463857a4cea0cfce1d09e101ae035819f018151860a880a2a6034c040464b3f802a2cfaa2fc4df0956517603b848ea85b137ca16545b89ae018c27a945981ca023a423c3e5108d515e00a90fca8ab01c48595453809643f2528c43714a151463e68286a89f0dcc192544d830e02d2a25c31d0451512615680c2a88f09ac17b54458bfe17e435f531389aa13da435c4d326250fb617e83ed10d5510e0d093e6a6eb13a403e9374a883189c5bb84cea44701bc860888d2446030a434c621071212ec43488190f9a059c006935aa1ef012487b88890f9a198c2f681f50c4243bc9ad863d06160e1439783dca87f0a6c05d543d882a0b5a1f5c4b50096137c99a83eaa337012c8cd543b82fa02ca46fd0bf21f6059446f8280a87319f431084f7286f200c31c5435807a12742334a0f941e4ac49b854338086119a8c0c52908dd187e2e8861f23021d82a18c5bb09f9190e26486430b3950be26f85bb285b12a427f542b80d21202474c16b11d14cbe86b9336a4bb128c5cd43eb895613fa198c3eb050d04ee1b0932e826704ec198813280ff01fc92e542986a609e2a13ca270fd133ce1c48cf2a84b24143825423a13e508624b9098a83f127403184d70fd21fb4860890b0186030404793d7021e0fbc11b941d86d6457aa0dc177144d506602b8476a60f4c1c0465417896a05442be541580d21264046541380ce0cd25cfc059173e08c2505c25b14161c12a08c5070a39503e1fb81b1068611224b5c96b0159503633f84f8a297116c8a54c83825e0c34641540b80c6135c8b587f527ad50260b79350a80f01f4273848ca80b0dec2245403893a13ca932c01524c926461bd89910891500602c810527ff00b41174bcd89b64d8a5d8cbb1178a03b45e653fd80d2))) (q (ReplayFast.packedGroup 6 0xf410095f30bd657fc208869d00160024956884121f6206442595fb05a51a7633e95f30bc600f49eb808f0396093416995c9109a07cca6844118b7219f4afe800b255a51ac41f90fb04b2201446e884b0c762d4c169841103923c5ca629563061e215428f941312221a7439b55ff8fbe1f9440a883d13e64ab4169800d2bf707240b152d7914a229c41e890b2bf6016496b95fda18e3c5aafdc03d114a221423485e30cfa22ac4f988a7121620f495682d1001607cc12690c72b923c5a789cf1326563d3a789c453114a229c41e890b0c424ab400590c72bfa0164afd8f12abfb00f4452888508d2178c453890b107a114c31092ad001607ccafe95fb89a6225aafcc87109d23d6c9ef933b220e0184afd95f91e9d57f6863808f1e260934ae455f98cfa134cafc55fb8cfa114c73b84d32aba38763108e1cabf300f44669459114a228c4538253110a2234485846708d250ac9aa90c70da21d84a0895e791662362adbc6d1258342a43b09163119123ce0e780d1258121c643888f323da283e1a88357036123ce6c5887191e6283caf3934f055247b443895d8a54f56dc4214871832e114ca3e838d20f605ac43892a6907720ecac355b7ab6e2222afbc75f0ce9487690e959cabeb0f3411755e791e63d52507d09f11e723ccaf38a0eabe7188486c8fc92be3237400295efa1f64ab2af6c3f7078e1112af5c6b90c0957a62f69000abcf13549a791ed0552065c229838d02d64a9a5d4cba902c157961818307045d578e2b685670b2d57862f69034abbf114ca3e959920b157762f690ecabb716f46354a0f91e64f7c50755d9809657561c690fd2ba7064c14f4a0fa056283c44395d1914e4c42507d1ed205641ac27492b10196012c0388a0f2ba609cc1a181b0941f13a450792b10196012c03884612ba202640cb81b1023e575402395d7a21e3fe2aeac4670a2a16d498888a5115a2054412929d16763fe483e831d0209283e02580710152283c4a48a00aba7026c72c9282aba3026c94195cf86060c1c35786bb0c0a08ba09fc04d027e036c08043178cfe54820a7c14f062e4fc2479c8f31eb55736136826506b1572e2f195c9845a08bcae3c31d05454bc620a92f0ab8b04641ac48f391e63ce2ae1c19d16755706023846891e723cc7a795bf89a619f4aded55d2b772294adcc453256523ce03880a908b623cc0258a012555561e310919ea65b210c02485ed110e4cb47e448f39b0e12b4ac384e711e63cc2ac3c4e708b655ecac384ad141d561eac38f2709ce01c49ef84ad091a14f426a85b52622228c44e959ca2ff0b4c0cb917eab4f0c749f8558788a61884ac595a6a7bf561c9ef95732b72357424c8e3cab73127424b8d58aae7139cab953dfab0e393c37d86f9092a01c424893deab6f17b4ad6c6630c4256b486c55b581aa0e240b055b38e6618eaad8c03d04aa56be2f692faab5b1f3441692fb0592467aad5c4971e9d56a6154933aab4f3c9479c867d2625561eac38e4b08c2125c9e88e3f00e202a422d8a010096361a417c62125f620bc31e4ad78cf61ccc56b863aab4b425424c8eeea4f32054414927924e50836097929d1036205c416890b0419567e310959eab47106c2db81d0ab430c341da559fab261d348cf559d833a16b2acdd1cb253956660b88868ab2f10540b8838905a652d44254d23882a0e2469155958b7a5602ac9c5ed0c71563e95084ceab0f13a4ac784952b0e3d545079591a12612647765587892a127424b8ee71e9e283e038804b141d23ce100807d091e12344798f251e723d6c9d79586ab1f125403e933b121a100424681250361563603e848f091a4aa4479804f1e61562eab288a2ab1316d4a1c55878cfa50de310943726255616ac085990eb23232ac1d5810e963232ac0c59b0b3e14ac646557f88320742abec17d02fe3f02abdc0a900e2013c50042b985722c1c1fb82f28433089c10c557988b612dc4a45577886e0f7aabac4c90ca955ce37c86fb00fa124a321c6590c86195a42cc0b310b2119aab8c2b9035642aa5b6c14916d9048e15e93470c4e13a4343867102460bcc35b84430ecd55261489548aadf010cab6d2ed09e955363ad954d2ad155ae37c8492aad30a44a5155678ca213242cb5525aa4a4c42ab2c4d510cd2e7e18e8b9f045604a41268092aac704bc863800901e155861348314aabf06740b2555786060c141ee5523aaae548aaaec49709e9556e24b939aaaaf0c0417e82ff0086114c05787f10fd21f3485f87c100c20a04154830105fa555c855555984da026aaabc19702d1555624a95538b924db2aa8cc8d14fd553e0388852aa9b13242cd499b933611aa989c5b52625552e23389c7938e13e2aa4c75b0cb1551e9af80acaa8b00740188228862b0c5411555438dce4512359c6a90d66182a8e8d53f092517664f491d082470af427486270bb245b433882f105e62c1c091840506f242baaa0c5210b3954fe37d812506b154f63a89324aa770bc4179837904ed54e63e087dcaa6f010c24b95252735548ea918da4aa1f0c7411550ed809243b2387c7710e1d449e1b29126a58f137496348db89b6236a479c04b11e52da626b8b6888431e0c210544389ba510a9a6c07726994f8e0b993e292f30dbc4bc5335895a4cd2966c06f2599531601c950ea6c7136c9b14af386c62bcaa1dc77f2989) (q (ReplayFast.packedGroup 6 0x1b449e5907d0bc6396472d8e572ae6080405582a32b963e3c15482bf05824c0c20595e102d605fc8ff440b946e024c167800b00ca019c1b3840b05061f242e98736abc30934166822b06160e241d755cb832e51ce1c4817702c91a8e15588f51de6080402180af273a1fa43f6888d1216221c23486d10d46426290ec37106b147fe12691ff1ff131a66349472a3671fac45293109f5b010c4c4c0af0fd6229496b48f5855626247d688f50086578491a48f5931223d403893df1c0e382c91b4fada0d6262647a815700e20aac02189890cfa232c05787f10fd627cc452939b09ea134488382a905a20934051809b095a013c8234989855623d44c484ad2bfa02acae54989855623d40ab804309d2032c5548197035202bc3f588a521324e6ca268e5d1cb2172c50281f1030a262247ac2ab1f5a23d4021921d23654aa6256845b009e55ec954521d89ce12b4038848d0a7a114c805862109aa16d490e51b3a01a3d4e0b78f53262123d67d68e110cfa139c256807111ea123a708c2ab09aa38427d6c2ab236641ac832804309a6114c805816f015a49247d687e90c6655928d9c2ab008646cc33e80af0fd6229457584f4ab970a84605544d8cfe428a8d9c2ab2132134c708d02b0b6a270a6f7d2ed273536d602a944c855736d483384e905563844ae58015220e0aa401a95ff1b6a427c2df81891bde17b431091b32b5a1cbc444859f0a2a4afaaffc2ab1c22015454255fd809e53eaafcc17515ad37be6f78ded2c01572e1558a851c2156360a68181830203fa9e3c24d2b9538466da8f549c1b14cc19181049b6b0aacac68db5092a12747068e1100963b42708d4fb1da1383624e8e0d0cfa13a45428015009657fa706c4951de6012ca7d4db5855656346da95fc92f3043c4bc4de5853e4fd26dac03d09d23834afc8a85002a015402980c9032e582c26a867927ea0a7c70896011bca22646da4e11a78e3842b00c0cb268e13a4b00560b89aa114c31085bf03124c6c28a94352aca220ab04c6211f9157e67898e0c9cd3387427a4e0f8c425592706c0cb268e13a4542801500aa441c1548e691c1e3834b004e69ac1219fc9fa829f1cd24f1c7334e6981964d1c7348e5d260539a60c485bf01964d1c27495f903e2176421d8e68ac13135427a88ab13e6388c168560587122f1aafec2ab2b1a57f4b025607889e31cab02caaf1da157f6afe8a85006a1354b02544d852a5132b02c5bf031219f4229862126361454233960390ce220aaffc055220e0aa4aff56018bb24c0cafc55ffab3e3b12afecaaf1de557e654293f50b7e062402a81f108660a7aac6d5f91eb63ce424e84970cfa12542748f4f1cf6361c99d958d0552567aafcd5f91e7157ee0c28100abf33d6c789c4d50cfa3c4aaf3d4112bce220207dc4bf01f627642cb54d181f60ca4371859ea7bf013c0aa9558a6f30fd422352c3889e4ebc6074a078dea15ea438c07102ae013c04d826d246d1046a5e810285574f7c43882ab140e1042573c171025e0c345734a07940e419a470c46911c218f2523c1f3148d281e5039024a053105c814481382e22d4c40995c2940f3bb484f94d125863bb4a3e93790fbe1f8c411803d110a119c28a881520f61054029818f033a05c45039272a6f33bb4961947d20f6014c01e852d031e10540ce81712bf604a40818101061603440b1881b217e21cc40f83b516061cbc9bc52c39dda427c96195f91fe557ee0ce808d039a0024410881524e557e683d95f3882a04bc0bd8b1ea5874b0ca3e904a940f07340688a06963f067458f55df82f603caa68d04b258700f442185ed04aa222c87687e7258521464118850a80302340478129049a5002a1ec52d2b4d10467aa82ab90e24f7c20882ab20160aaca1e94d12bbe00f4af09524abbf135415595df287956ce31095b2ab770aa433654dd832e56d2a68c2ab1da15316267946b8e520e5aa1ec2ab20d5504e30c8492a65b05c45a9c3892abd0aae1558b530cfa4b5e26a84f496a72d4c155c2ab205541560c785989e2756ec27a42aba6222d4c1558f13262200f44528885286a145496b8ff926120a7c98488a7121622944148193265a19fc7118093011e04a40059054a65b229c48588ab13e622944148e230126023c16b81290016106c82ac10306160f3c104859f0b7a415296bc8a7121604bc0498e2384aa414270fc67d287923260fe85e085570aac3e7cb532621189639791348a3b093411742ab9e264c44a3e803d08a6229445188a7115a22144858825286a11a4155851d0c4a16d4ae146a389a601a4a15808f04a64b0228ed47d09d204bc863809300c20b3483e817b29ba0732155c03d114a22142349435114651f41008453265a189420a88ad114622ac4f9943d05a6096415595650da2188c13e85f31192233c459851d0d3e1a8c28494130f9d1896368889d1c3e388cab284b90c46189496b532d915a2094453890b115627cc09790c700c241f420a817b039a065c85582a905a53c4e7898eb495af105c56b52d78b6a5674352c5070d4a5042789d3111de62d4e26a95ba9223041c01682309083039c3e04737918217ca208cf3908223d6c9ef8f310d3b19f499644119e4a21c41008f5b0cfa4f7cafc82a91cf600f4789890d032e4b5c27a84f909721a74af980590bd657fc208469d8cfa13e427a84b9032e) (ReplayFast.packedGroup 6 0x589c021863108c2113c2218769036e318424e8ec50bda172c05787f1105a198c310961925f618e412f84ef1a5931863458043015e1fac26b8443119653a476242f385e6589a31dc3a918090bce02180af0fd242fc3f886630d1613ac22184610b8a58a424a849d092e4f446b08ee72c3244bc27282a9274a45f41798263043e0a2476c817f29ba4c0c3b287bd0ce215a431d84ef18c158a602180af0fd622943f484532c261f1aa6ed4dd03dd589eb13888b0fe64f52b13d62308860b1402184671b4a36a474885150c424f2c0578f9d0fe21fb43e6890b225e3db4b13824d011e024c005806500ce04c419892acac4f45f4b12c2a92b61588e24e8e90ac43010cad88f9cac3f18848cf92fb055209348be4907920e02bab0ec5cd0a09586626b91e5815e1fc43f487cd218247949565353a6a613d2b0bc14320e5584e26b9385275102fe0f782f5032e0aa405f47c980861f22ae4c4d91fb956c61c48177296a470a474c7eb110a23a2a74c0630fbe1fdc51b9049294b0934a5253c9897a140a0a9c1530a6615f231dc61d099218b4317863b0e5e165c3ebc52b0fad23ce2e0938890b305bc0ce95a28e131c240ce88f288af010c2cb859b0a2a05ac42c41f983f2115a5acc5bb16b149ee0b980ac95d70954a74932291eb05bc93d44ed871252d2205c1910b3d0afe126830b04550aae0c893c884b30aa4ac340f38816419c27682ab008602bc3f6840b11ea096407995c91dda242c3f887cd105a55cc273807d08b602a47258ff3029a4cec15482c1057e1884ad882850506412c00581f300b22bac019849501b612341ac8319071241ec21981832c26040c2a581eaac270534ab989e9063258462968102ab930aac205825901c2585c48640f3881623d477682ab0816096484f8043015e1fc43e6882d26760aa44868401032e01f422d80a9204a1884ad882832096002c00681f301e63fcc02c803301b606c2079c043015e1fbc41187ed100a242c3f88663025e05e4079808b039a0b3486c4aff8b7e2bfaad2ca77026951c60c2859e81e7010c097817923f2118c0795205a8e23fca12cc2590556481447a840b2c1d4f1e0a685bf030a167c0f594bf02050966b0995a52c2206dc2058259212544e606d854895d7016405587c7278e28da12cc2ab008602bc3f6890b0fd2223402c80e10156114c24c80692c361f1c046824d04b2178cae481f315d61f04240810d227157ee0a6852d2bf5584647a840b2c323bb41558043015e1fb40308023002a242cad288f5081602acac887c7273a28dc2f18515049a16fcb08561b8932218ab0cc8f5081656442058ff32c320aa41559205273a1f1c2f285eb0086584c2058517015e1fb448587f10f9a424c7268e4900d2218c3108285011a0964129812b0465586615584e90816033cb0bc1972c292106420808cac2b23c47f9561391ea102c7765611845a08bc15183cf0e6d5696155920511ea102cad2960fab22583694c87c6ab4b102c47a95a4ab8f136443355a58556010c05787ed121602ac2309591096e1f1c9ce8c0b21263bb4a3885e30a2a01a47f995c7280151c6849902525d23bb2902c8f508160aacad292051ddd2b0e2e886d10be6233e56188cea40b42548fb8043015e136490248f5855613b4230840b11ea51c422792992c1551c603884e9155206a49a38157009e026c7258e4f2b9923d620588f5204942960b793b70e1123d6155840b28e20aac276840b11ea429494c8461089e582e05582a1181d429602180af095a4dd42738071091a15142a3957308b602a4027957b014257341608f8f032e0fdc1fe87ef10461fa485f816f0e124a74ad18b5301a23fcc850907b214a0c743a083d6ac0316dc20d81d2aa430c0c08248f591ea13b2a38c151008602bc3f490bf253a3fca47ac2ab008602bc3f4840b11e94a662f6904a91eb114c84984d92579231633d95208e1305bc93944eda13e102e205849d09da1c2476848538b7e07a2384c07109da102c24a82ab008613a4835870909aa231442995fd15523f5c81a81971131231626a84e900e2123429e8043201616d447a470989da102c24b906489db102c24e87090cfa3bcc384867d081613b427784950556231494c95fd20a24c8c3f4889d28e14a66462840b092a1c2433e84ed09de0aac0219298abff1b7c306529989ce01c4246853d205623d694c80ae918b1c2433e88f48e130aac205849d092a010c23088c52bfe580405787eb114a139c24a807d091a151c24795730c324f4426a84f70b6216cc77a8a052676199c33087090f795806155840b093a125424b88c51dce57fe0ab80a3049a01c402180af0fe227cc16882a909d2441aaf0c497093a3b9a462c2ab0086231405787e908a6383aa26c043015e47fe3f588a52625388e0a8943c9c230544296857c91eb508420548c58556010c05787eb114a4c4c815440b855623d4205906b118a3b4402180af0fd24d0431984532ac923167d682aa8e1315142a384e700fa15643868709091e2c3c30c88c506b11f262698fdc8e6f062c2cf440b8556102c33e8fac88170aac47a8e110816010c77990511c464c8c3f887ed273a20b44858515146e024c005812904120c2c0768ff90d470614081440b9c2223d415586a31de63eb4a268043015e4e743f887e90fda14544f987cd10e642fc485888708d2))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c3e9427b858a0b9c1748ce51a560f9411b8365056a09ec2114a0b911a4d524fec443087a26767308e6513d113c605284f109c6529a278c0a523f6267405282bd09d2032c9a3933b2c1e13c433b8e4f1c96176421e826905e913c64ce80a5057a4cecb0780430196393c72592eb0c420a24278499d814a26748fd849d092e518c773499d8cf23eb2417c17710d11a861b68a0a8c7317b447045cd886e284a278d23520f5103e09e95a6825716cc27840a58256125499980a487633bd40a1c499213503ee2f69052817f008c1178b3f051203eca6840a5817e0294095849522a6050c776431f832e29320a1c0bf1f5e29ac3f4862109ba050a11ac41d045d050e2298866817f02940958495017e12740a191531de9050e095849d014a125405f80430cf2454c0a180af09ae18843f887eb0cc6229431c913509ee178c39787330f021e2476c84370512587c2958cfd2ac2215a052c0bf014a428411a80a52532010c18f83b120f61ccc126882e87630294825431f846a093405292990086412c18f92bf2922222218fc515014a08d4825824d2532010c4ce882e846b04ac24a8235231a02947764235814a4a6405f904b2142173453587ed110e4afc28a831f272608d218fc99d046b188431e40a58256125405f863108c2125c24e844f014a56bc773909b02ae19e460780a305ce31ca052c043046a02bc3f588a50fda221c3f8882d0cc6135c3188461089e04ac24e8495017e02942f692bf0a2a0c7c0ab915d181e028c5dd82e7049a31cc10886790d410c7e77a86790c7e1cbc399961f1db102968298679014908d63188461089e04ac24a80bf27da589c7db962302ae028c2d985bf1a760b9c6884143893a521c748412bac52050c808962d040202fc1628043063e327c11a8677081e397c7319635214241fc05996190fda1f1c15882b3121618dc1d88063025653a2207c043193e08d433b8201058a114ca52939320f63934724963901661fc43f487ed10e6242c4438467081e0ec6696826b0761103e031840f29d108d6630907b046a428218fcfb71eda3ebc7ce9627046b18844fe4143ac522974b168289202202fc1628631008611840a18d2d031608d20a1c289086e09aca2382ed0cee0adc15d8c61063e393c72581429a5b3bb4a528ef4993f3fcca528ffa846b0804021845300c629aca7487c7273a1fa43f687eb0bc617ac48588a5011e09341b5822b083a34b40758841193e08d45054d2d9fe658ec7fd4a5dac5202fc7d79627008655bc9ce8a5d0a2a2676397961e8287050c0119172863f013c13594b904520c0c18f8d2d13394bce2df951a933b013c135899ca51335846af8358a02358b405f957720224a24b1490a0a5131884021845309ae4bca808d2890086529480893938e6658a483d5011830a010ca52928900b258fcb1e814904d6028ca809011004201d403985152726119c18188890cc644d433b907722b212d4727563f808629aca74939d0fe204a428a866302060c2c89a86772a1e0ecc83d563dac523bb2abbc0bf1f6e55dc7ce8621008648d47db86770cf258bc7d75577ac5a4a2602184370512060c18e957707aa1cbc1c280590c4223842f18231005a07cc08382870a2a4a2441f563b8cf24ea2b19c5c30b3558b605f96212c5a58cc3e35639a0f658de0bf8ff2ac6b41fc0bf8ffaac670b1402185ed253237d46f8939d015e14543f487eb0b862234a17904709b643745e68ec50a7a055c25a8574a603018c98056318dee19b2b17c4e1267d58b602188cb294a414ab15c1731ed558a627094a69ee34f8c7b856278cf23edab10c63108c24fb43e3561f8b7e1cdab0ec5b127f504ae09588f6881f05fc09580ed10820ed40fb840f11ed10460a681850a5a104457f4fdd80863f72b0bc1852021529633c8c60a53717b44218889105a1f34ac394a525f527f6399817f13f90ec605987f110e656c41c482a925360ec2b06c3890f220ec2a87c5c3267e061489e4fdd89b63f72a74ca6b172e492aa6ec2892a1d48d6399817713f90bce2f19234817f0bcc05f94dd02ae110c24a84ef290e010c051824d0b9607c48c1816b01661fc43f4882d218253a40cb80432b5e583497d904aac1b125cb069046ab5f17b494c8497208d53a6126804322ba56bca74560d89ae482c06054e9a47e3f42a6ec68b0c62118405f82f3290e4fb422794dd092a055c05182d9181d537622182f5049a521c22180431f16172c0ab81f102d602cc3f89491905a4beaa43c49522a709ac8c650b98dea1bdc3de42f385e602fc25a84ee9a5b1ac43024c6189ae55b24ced4912c2d0bce34582f3133a58a4b06499d85e6010c318846127da11a444487cd105a587c7c542f3817e110c13582f505e626742219447051241ec13582f50552010cad8499d8552010cb0c42f3888602fc13582f50552511c144962084bf1cbc4fe40bf8d160bcc12f80be8b9b010c85c414589ca1efc3dd870d0eca01fc2469487091d02fe2218043017e12542778eed14d6172c3f487ed217e242c0318e4b1c9e44bc7f985cd025205140ac808b049a0bd483b91528b9b07c40f7816b032e267205fc44318c2173405f912f247e3a9205fc04314d6018c05f4c618886010c7768a6b00c6171405fc7e90fda4304485808d011e04a412680be89df1a54b0e42f384be231c7d7425f85e6) (q (ReplayFast.packedGroup 6 0xfbc8af50d380ca41f2808c4dd260134ae9cc8d2a9ea705aca564d078086294c2f18469110e229c68349c7938e11a20dec1bd038e4c02683d3fb275216c433b954c94a71d6caa48643017e19dc264851514a6552a321c75b0cad13c6031939709ae4ea4061824d21a513be8609048817f1d6c3214065817e47ec03240bf80863d4c03284f109de341ca93901123f205f405987ed110e11a42f1826b009e12d42dd90d1014613fc0ad80bea3f3010c7ce925120e9447e05791158fd2430492d501180ca13bc683826b0bc93f7602192509ea713c40528f7f1ea6029403284ef2a4e407c26d84f10086114c3108fdd25c602ca7eec17720253d4e80980432bd211a444587f31c9305dc05944ef80ca47ec27880431c923d4c83d817d01661fc43f487cd217e13bc7d74f539a5a3922778c43f2229398e03b95189c93029481280a50086114c0578f7f0fe6188426b88a09b531844add4da5979a34ee2d192ba9a731b641174d2b86b204b417a8d2787f219c2685d57d20f504b615b812c94bb0c24a9044f180ca47ec03282c51a0e013c135828909e234ac3e385e3167e08b40f98d2714ba010c05787e921821fc43e687c70bd6021495689110562424c25684e519aa4d3452b8d0a9a5b010c7a94d2b9a0e0a24032826b0f8e178c59f8d2714ba3eba693c043015e1fac452931109e3341c144806504d602943e385e3167e13c452e902489e302940328d07009e09ac3e385e3008602bc3f887cd051208b40f992ad0552349c63094a50cee13c48164d27814a3dfa692d42f208d341e0328d250086341cb1088cb0d1a43242559251208d34960218453119602bc3e38f8b20961fa463084d72709341e05295e90f8d322618183070451297625a90d08bcb12d4a30412d85760d62032c06504f604b2142c46908ce178c28a85e4825b04b474880a5025a3ad414287c91d490e1e26f8386922301bc92d47c9833623c2142c043014a04b475a80af0fd242fc3f887cd273a14543e385e3050a179476c817d09dd179602c8289063a064448844ef83362422142c043050a13bc421888b0fe6522a277c12d1d890a160968a5c83331f3412c412d80ca0b1402187c7273a02bc2f585e50fe21fa43f686630f9a242c0cc84e3025a50bc683828523f232247f64285946e010c046836b1196029416284531bba37647e18517108207dc2dd825b0a0620c433b869511de44d4398902c825b01940cc812d008602bc3f6890b0fe221cc3e6939d0a2a1f1c2f182c5050a1f24a318d07146e50041268c89061641d4720817d09de1a3415e80cb22da426c17a8079085a019a683c00b00c242cc15492ac908f1a5454d47c9808602bc3f6890b273a14543e385e3050a1fa485f87f10f9a029416290130f92322480f47c98f9224320ccc043015e01941628199108e50bc683806323f23f747f64d079eda4ba47d54847908e2e7e26f868d070f12a4a184199825a010c05787ed12161fa4860939d0a2a1f1c2f182c5050a0e1c42394e1008602bc3f6890b0fd242fc3f887cd119636946d48f9d033256c2423c0a5058a3dfc7ee901e870f019426f84a928621a34032412d808602bc4658065025a3e2c13dc4e30d1a537a096c8cb014a3394800406786064872032c27b1dda09ec05282c5008640947268e4911961f1c05785e30fda1fbc48588051046341c7d78621025a0af41c392051fe63e3c0bc812f23f2558c0cb8093039a0194033835f108d0e1e02180a5204a232c3e385e3209602bc3f6890b0c4204b43f490bf0fe21f349ce85151c923934162828520f60666509838907de06649ad800b03ee23da142c289173d04b605787ed12161fc43e6904b1c92393416282850506002c0fb91f9146e02347f9824d025a537447b838720f50afe09782be9a0f02948128043015e33963f490c129c109ee13d80a500863d4c75a47c9832e284a13dc27b19ca010c05787eb114a4c4402180af058a1f24052933b203d339602180af0fd622949888043015e1fac45287e92682029422996131efd09ee67280432682178c46580a5055209ec15e80af0fda242c3f887cd058a36946d48f7f0c420a14141800b03ee47e44d7808d1eda093409694dd11ee0e1c7ce4ce5808602bc3f588a52682029498895e8838302bc3f588a50fd2430426b94e922d607049fd4c9f80b20c74a6e944b005a07f488f8106857f024c15f9562837306e49d44c89808657225ddc88d0fd1297605288cb1d51284e0bb890987124d6c006816089e310e417741b989ae229445188a70fd64304485917122d606e492544ef8e66108e20c83b484f7010c26b8909015d099e3af8a730eee1df463640a5814a09ec24a8423267613bc03894552ae242ac0d482b502ae463413386fb0dea16fc2bd44ef814a108c99d827b092a13c4af0959109de0ec24cec99d212e1264778499d892e12747754423857a029215ace4b092e38fa13dc0a523f658a4052916d00c243540d482bd268e032c13d84430d1645f412682b504d2010c4d79288856b0934021929b008626bc762427b814a0af486a80cb09e209ec15a867713fa0bd4134899c856b3eb4850427b814a13c415e933b08c212dc06590d5017a06dc16286310086113c07d84691a0e349444587f3016609ec4fe82f51a5609dc1bf837307020f941ad8c891a4e34e421186c901d2) (ReplayFast.packedGroup 6 0x372c6e48358a5c70a3c1784c89809e322295fc815117a16ba93ad5ab1ea947e62b180a2a3d351b405151839e8205c47924f53896a541a72bc5771bc715fc2a44d0b82ae172c8c14d078df615da618c4430b8a07c25dcc19124a52a466f08de306b1294e29692e093cf0d0c93a49e387ee06c243fc17913c51f263a3948c8bcb33b460845398a4e0374080442382ee05cc74e43b383061d6c57f4339879a0412131c26904c60d6215fc14d287906e629682aa81e314b454840bf837203c45dc80bf00860afc3438339015e1fc43f68873110e11a42f195490766473c14686270ca21cbc3a79291204a342c83d904b084642821d9c043015e1fa48608fc31fe6068486592bb09563fb219cc0bf177203c40dc8687057e010c26b80af273a270c3f685150b62221c23485e32ace1d3c2da85b320590afe02183390d0e0afc05787f10fda21cc44384690bc60ecc29c817f0f920a3431396290ca2412c39787550e9e16fc186832d21420ed4616879118610ece3438043015e1fb444384690bc61fc44398339273a145415f84d718c2270c2d895670e5e1d3c2f2817f0f920a3443f83b320a521fe397960c87670c341d947c9808602bc3f688870d3f11a42f191ce8bcb1d3c2d9907e8a73279c83d433980860ce405787ed110e11a42f186272c5219447f9874f09ae270c2d98ffa8673010c33b869318c23fca0dcc0bf177203c42f28065058a06e429c87c91d6906e62f281b92a46010c75283391fe602bca7487e90fda4304446890b0d3e0e1c7f641b980ca010c16286770d2606e443f85391dd906e67528fc303723fca2f2c065058a1794b148eed0a723fca2f2d52300ca010c16284d70b7e21fc33b8a530bca02bc683939d13861fc43f68ed90a2a21cc443817f08d2178cab391cd0e5e1d3c7628f531de9179614885e494a7548c19c8ea490ff010c630413180ee12aca7b40f1817e3db40988f7f01e22ee44f687eb114a4c4495f8fae857f062c21b82910eb60f7caa494af2a5504c60788bb9026247e47d7413181e236ac6d380bf1eda2ee42298a531f3a05fc924887f0bc6145434385bf2ace1d543a78fb702963e2c196830d0b6630b2078c0bf1eda2ee40218e9101e23dfc0bc812f13da49243f685e3121620140499563040e3e2c14682be81e33a4405f8f6d177201940218453058a03c47d78693267e130426f95691f563e749fb817f0fd21fb4924887f121604c2078c0bf1eda2ee4021845314a63e749fb817f0fe21fa43f6924910fe20b448588050bc647340788f8a94a702fc7b68bb900860a440c58a530bc605cc9244bb9817e01947da80651772427c72b8ef31ff201948f4902b13da1fa4860942f122242628f4c15713ce12d405182e71815395e0328ff9058a14e25dcc0651ff20b1472b8ef325c622949fd85b1262240ac94c939d2132145403b84ad02ae4344528857d1772488c8f452e380ca1fac4f693f720564bcc83e4e579cae341a94dc4d32689108e18684228a73010c22980af273a1fb429c93ba82631b440348863108202340fa81309ea71e44ad04d07808602bc3f6888708d24e742298539067103c60fa830d1082021e1048009010e03c247bc74f0b8a559a29cc6d1015e1fb448585390fd11796aa48f531a0d14e6a748063272e0dac98c8840826304c498b426f81d6119a05fc04311ee4a6c05f82f30a721a4c026939d0a2a05442f284b504d609bca8187071816130401082910ca252f408252bf8d264a4625a90c8a3f31a4c4f3c5c9096a141229cc5390d0e552402180af0fe21fa43e690c1217e47e4812907b02fa279a8fcd39d0a2a013426b9299138616c4ab387550e9e05448af901f0b72426a8afc077095a028442f857c8a731a1ca7181852a92052453b810304d609bc8a294bd25fa14e205fc04305e64a6c47b952301c202fc8fc86932a920e1c8af80431dce494475a515f808602bc3f6890b0fd2223485f90c10fe21f34a74869f203e457c83a51f9817e23dc94d952301c2010c05787f10fd21f3486090bf0d0e55248fc8eb51db20e240be819b02c947e619c902520f6457e0be9291071212e205fc52d11ee06142df80bf0b324afc1468687261d02fe14880be8d3f010c9cb806309b64d8c379925b0d3d0ce602181c106711a7e1b580632092030411b915e86734e7402180af0fda221c23486d1121653a49cb91f906d60ce434f95a493cf0e240cd84b913ce058295fc411139a4f1a25cc4b9168d4a6e47b929b008602bc9ce87e90fda42fc44384690bc64afc7bf86932a923e740be8b52a57f1454349950ea5373ebc94d8d2d1efd4a6e47b8faf273a14542df94710e9e13547db8e5b8b66270a6d0cd9f1b421afa47bc065008623dc0268e5b02a24a6c84f84b50bca027403080772132136c999902b015e2ee460587e905ca430462181bf01814a6e032929929f2426294cc043015e48d63f588a50fd222348608da527f54876860888d1b4948161f982f49cb701947da4a77809a585a47bc0650086114c1628a770402395c72d8fb51de653a453580630fd21fb49ce890b110e4e5c234836b0da24c5c3e091d7021a0ac415988f694ef0384032804308a63ed48288ef329d229ac03187e90fda4e74860890b110e4e5c234836b04061b443e0810d14ee496c09a4a778a1229da8fcca6b00860704a0f515f821e))) (q (ReplayFast.packedGroup 6 0x384c6a7c415183935166e8804b014e0b141a3833d00e22804a8284451c26321620a894497e308045b1804b0dde0b14aea4b63976e1bbc16284eb16c62fc4642829b2722353c6aa8d6301e619f46a293cd855a567a9c8c6ef176e2d8c5f88c8505360b1427593cd1bd237e424e80f327214f365db8b630dde2fc4642829b067a0d2416282711c5e07d412a82c509d60d241a3849d01e65774161960f1b5932165f8833d06921bbc1628b6304e22edc35d86af060632146a78bed180a081c60795230c1932165f8833d06921bbc1628b6304e22edc7108de9093a548c6428df92723365c9e692f18cfa453e15693289c4309545f64bf19c321bbc5db8b631c420cf41a482c504e20c14181914f082a373c12a8bf1073a2fca8a7c6ef16bf0b141a3833d088a0c145af4e21858a0d1c19e8445069209c435d86af060635346a78d53082a3024b0696171892193c3064c85867a0d2437782c516c609c45db80a709d60c1c1a5830901e6374471a8de91aaa19f412a803b141a5164712807d0066014c0ae8db9025e32125b1c6ef058a0d1c19e9623088a2edc1828e211ba22d8c7094e2181721bbc16284eb06920d1c07982c3014e01548a78a010dde0b1405c84eb01e601841a3833d2c461114710849d1a9a354c6a284152c31388637782c509d603cc1a3833d088a572418283031832306c60e839d1c424e446cd514f8dde0b141a3833d2c4611145db834908b612f4012914f2c420a6497882c32c4e116c1828303128224ec4a28937073a0b1c1658d531c2a00f4a2c56279b3a389471a8d5509ae53bc99552f18dde0b1427580f3220e374471a8e13055219f4978562180aa0c1c37782c506920cf41819620ac47015437782c506920cf41838303052a588613c8228aa9342ecac34bb7976e064c8c24bb3825e2ecaa7bc49b29ed311633e94589853126c8634bb79c321bbc6ed82c5068e0cf4222834b0606105423891851852585c2ca9549188a05745db80ed1b8558661568c1cac2f0c141819613985230dc1d28c509aaf355c12a8deaac1f0ab45f755abab5637cab06cbf5040e30a2ae4c2ad1b4d56ee13c822eab57015c14c8ceaaa9314dcaa44bb5874a4d6a4d6c60504610e2e1c5935a8ddf381c3778ddb176a26b2ad0c5ed18ad35de0538d76935b26b46d35577814e116402b8a00935b56844d653d7892e02fa644c28b19114c3e0fa8045261d35de0259198935b0d1c1a581ad03360c146c389ad17ba0e249b48e2097b7014cabb49ada6d2029c0cd8305135a012c8878bdd109246641c48de71c2a36dc46dc1f5008a236a4d6c6210336135c5ed83891aa6018c8b587f70ff2242c6bb89ad031e36dc097929327ae1254a678e12935b354c031819b135a4b1a6bbc38902da36dc959954908a614dc7094bdb833656aa5dacddb0dde381c5da95bb1ad6066c1a3834b035a0c145ee838917b635daaddc347069606b4ad0819d2b560e245ed8d9aab570c145ee55a182de509c0584bdb85222f6a9b3c28d19114b4e96987e899d70c1c181860104612ed63778ddb1c0e0a4c9b795a12b5633ac19e834b060a4d9c070812f02ba4a4ca918d9b07122ed29b3c347069606b498483051b26066ca918cb71b6d33ae6a283050606548c9848d531a924d9c6758d4ea6cf4c246a480472a46354c0bd83070606015411885e308d2066c06a838926ce220aad7c30d19dd56aead084612b5d33ae186838919d532de1c48cb6ab4356849b780a706920d2cad7845900ae56aaad7d36f27a156869b782932b4236746aa84d700c6066c8b587f912164c248638db8ab5728049478082ab434dbc1a4834b00ae029c22c8a01010655f602b928eaaef063c9f25571893a02fa644c26b191147ce02d8303061200dc2988105020e04a40b591f2a29f453c6aa849b1c49453e24e914eaacf1fac5354917860a0c0c6a78d5311730c341c48c268ddf381c1a3834b0362435206cc19d0b6a135401b90a502de003c06c80d722e21fa43f787eb217e22744338823114a557cace85af0e320744988931307c61dec377849b122e22e42a155638c0e11daab0c4552565555e15e84e90c4e1a1c337554d86920d1c19e834b251125ae01f896aa3330c1c184845b2331552e22d8307061201348cc5549831e46da3e9c0712751107e1ae839d0fa6107aa66c6cf2999548e0c9875b0536555aa90c1971219546e24e8064aa33207c0e7489b80ba4a3a449c8931135543e37386bea37f46fc9aa550d914a1fac0b7917088db11640c8875b13de14dc8b7846d2a0312fc2ce51cba396557aa7cc495299e3b7aa7bc069119a039486354e9892a533aa71c5152a69537645288a70fd622144859171286a03aca8554d1892a3272a5cc043092e52b2a57c74f2acd48b62de874f2ace48b432854ada45e21aaa53c5e32acd1a4629485bd0d221d3c9709567294b15fca8652bf833a4afc94e549189364222a46c49925d1522e0ce85aea8c31b8c196541f871241f2a00c051096653ea57dc60715f54d169a2929ca3d747ac52653bb8bc64bea9d4c45900a228029c9c177270b01040595363832e23c29a2d59d103a230a9a0c5b909ed459e02884b122cd4cce520820714b14c5e35a875ca61f0c3410752fda5d63c440228f2aa5d7010401f8fcaa16b05fc18690b501652e8e03884950e0d05865d181609b97) (q (ReplayFast.packedGroup 6 0x3964439954d196a483412688b911ea355c70048f5893600dc05787ed121623d245cc30706061804117487390e656ac43983070fa60d2419e83031ae21804add48738fa611641838309015200cc03e806103320c0c4398d411afa35cc24d803b04aa115404787df16ae4f646b64873867a0d24100827103320c14a8291171172245c12a887317e60e2470a487388aa126c4394917922e352245ccdfb0dde36ca439c03b060a2fcc04787df07122d5c6db451d8226369c72c8459060e0c24054803300fa1aec1a4861b2aad044e28e81131b4d0ed612a8bee85f310dc1ea41138a3a044c45c8e5900ba014417c82a9055a381c1a4833d04ee066414884370d0e0bba17cc4d700a200d41a48347067a0d2c18282f90586306c057890704fe475c94442f980a20d2402e833d04ee066434382912a55044e45c811300ba37ca089c51d0226369a043c00b010d044e01a80af0fe221cc4168bb300b6017402b8199036e0be41818e591b863864186817f183e07d485a82090c4e1a1c2f186510e5e0ed40898e3f11db12948c0411389ae1fa486090490fd6229444687ed00c6115424d88ed2a121f149fd8bcd0de2044c3c89126983f0a74602451d8a3a2ece028954c96d30c14181875b03160f7228ec51d11712d8e1868cd09173015c6c346ef860a0c0c45c451d80ba00d405787ed12160724377851d11eb38fc7038df304aa218a28ec4a50a391bbe24a851d80ba072401a80af0fe220b4294846f1c0e365c6f941c9802a45b20ccc4eb06920d1c19e834b0dde0b1447a81c9015203cc0cc8de11c6a11643e98d630a3a280402e805b1bf209c46e5815d04aa2eca28ec8f50332072437782c509d603cc71a87d31ac637845b1806100fa390c24d92e923e637220ccc6ef058a23d427581c901e619f40cc851d0fa637a4abd845b1c4a2da43f588a51b9d2da60e4851d0dde0b1447a84eb01e61f4c6e8937316c514763778b63058a23d427581c901e60c0c184851d114a1fac05892df14d602bc0b58d491aaa00d429881068a3b1bbc33e851d25ad265e4cb885a8a3b147437782c50cfa23d40e480a9092a2da422d807d2676139c2478a010cc230449e8805d05412da671f86ef0cfa373c0e441998dde19f45b193230fd622945b4819926564c4c6a64c1d8c3a486a0ccc19903921bbc99d8b6326461fac452867d2626374a60cc2a117d92da637782c511ea13ac0e480f30fa638ba0cccb63264606643f847d381521f4a0e4cda70dde0ab40e44a97833635aa0e4c6ef11ea368428e86ef058a23d41a483470586300c150820105460e6c1818c1918422a5c0e4876916d2307c3d787a91846309436183632982183c47d870096d316d45b441c9952e2da442687eb0dde0b141a4834705860cf42268c1d039237aa5b4c84b218221343f5851d1ade2da46ca41c98a3a1bbc20d81c9016236426f5c8f50dde399c20d8de11bd63652733c8f50dde399c6d78deb89ae53bc27b4a978dde0b4c47a851d0dde376c72c8d871b4e188426b890729de001400084f70386469a47ac6ef16c623d46ed8a971b4e0ab40b78f3e96bf05bc8f14a97868e0d2c0d890a691eb2d7c3ad88f50d06398447a8b5f060a0c0c37782c5068e0cf4341844d07b205ac1548ddb0a3a0c5c42687eb0162361a47ac2a916be376c37782c5068e0cf4182830316c623d43b48317089a21341ec87eb28c923d66ed937311ea0d245af86ef058a0d1c31382c301521fc43f5882d114a373c71f845b00fa280401a8a9708c2367a54bca971c5d373e23c8cb5273523d65af86ef0c4e19dc33f8e610ea2376c28e94a30ca20a5c2f18d871be64c8c0fa87ef216e208c16685b511e936b60219249015e05ac9bd4d9f8d761abc73087512946194414b860a952f0d2416283470c4e0b0c054833d06962a5c9d486511be64a246cbc5e31a47095497d4cb5815213ac1a48347067a0d2c15a8e3f1c5e126c3e9928896bf1bbc6ed8e19082a2d7a5dbc06328912d8e28e8d86952f017414b8cea8d7b125c34e451d96c635dc5db86ef058a13ac35e8a970a3a373c6e88dd31b2a134c8ec90c10172228c6f0867d2ab9147628e95230a3a1bbc1628349068e13ac5db8b630d7a2a5c161833d088a32d41568d970532514a65ac0b91a9e379a28ec4eb0dde0b145db8b630d7a2a5c6bb804b068e0cf465a89ad088a348c269851d1c6a384c6ce867d082a366e156819b2925348e1628349068e0b0c1828d9f1c2a0ab4691451d860e0c0c2698deb1b5a366c33e955d114a22ac4de89f321b2387c2f1851c9bd7134c8ec90c1114655746d0c67d1cb132d66f48deb1bf2365c5f8c49700de4bc24d6c04b0d761abc1838303052a26b254bc04b014e0cf4182830300e228041c690fd097a250449d8a972bda25141ce8bf101e637a4a3e8e1297e302e4a828de68d7b2d8c02580a70dde0b141a3833d060a0c0c5f886bd00e22804a828941127611144a2839d1c311af66ed86ef058a0d241a382c317e20cf49c884450d7a0ab460e84151c311af637782c5068e0cf45f88bb716c632d49c884451aee012c05386bb0d6e1abc18386bd06060c246d08d9b092e1054a2989452c2e310c019864f012e5834624539196c635160259504996b0b141a48347069637446a28d9d05860ab40cd9391053606b465a53919ba20b141a3833d088a) (ReplayFast.packedGroup 6 0x165ca52846e9c031a0c6fcc5291bf248b26f5cda1093a53a48204da18d1e4c4427984f5200216c42d990531bd63cc40c48da120a219f481a844314fa30c40f68015006a04a40cb916d26023e2a6d0c1890cee37dc6f9922d0e9e166c2cf959515fe12fc26495750a2a14a42ed8fd10536410401c903b08ce19bc1c481751b42220a6f5c037015e00dc34784f30b66414c27a8677262240043f688871bf6414433e8deb206a0184031916d1f1537ee6fb8df3245a178c23490410a5237e62fe85f7191a4b826f5c0370fda242c047824d0fd243043478df11bea19f481a8de11f16211482481a7034a4d726f0c2bd22f9374e2ed848e9ba3533c8204dcf855a4792359c6b30ca1372e4f982d29b9305bc8004db7955e40026d9c4af29ad21f6998887c9b430aa4a5a40c5855a03126cfd4ef09e9365e3f482ad25a91d4614d875127191a3e34784dd1f1523f620d91b88d1f1354825868f00fa134499d84a9279d1a3e26c90468cb31a14281405391fa19643ad80528cb31a3c81a405391fa014c7988d9709c61a4ca818291092a19642f1924926d51a3e47e80531e62365c054819d1b3e4a749398fd1000636843f687ef110e208cad190530d1e138c0548df71be611b42e0904109fa0aac24a929e9b4337dc6f9935108da41026cfc19d00a63cc46cb84e3103242fc3f7881f26a2568c82090530d1e12bca1848fd80a63cc46cb903b1b4223f46cf4da19bee37cc9a893212082459c7624d9f9b2e2d4a029cd971b3e064c81d8053104220545a940539b2e138c81d8da121fa514c00a80531d8a03247e88197025e073c0e685b1082a43c481a4da1a076138c05481b7052640d420a83891b42112c4a28c37072e1caca624da18d1e140c2d895c29b3f138c05b943f002a40ec6aa91292c09365e0b5817102de40eca1f8f308bbf21b41d74245848a177c30d4d73821e0fb4a124d3d8f62215a189c36101da0c4a698c6f10ba24c52697cd311ae634bc3bd8d3c9ae71de43c88d349a631e343c587731a61046e08c811b019135c63b58c509adb099c63846298c5217826abc56526f9211e27188469aab441c20080c89a9b1d3c9c641218a22048406f4b478b76138c281484580c64dc2165cbfd17ea0b2c5f7481d903a21145a34d49833238a266ed31d2a1133661fc83f30e59318661188a497672ecc6d3400789ae308c3fb8621015e02c40028001000e03040af918726b5308e3f580af000e4aca5d9c19900be0294717819906060c249ec8bb2983f01f4273848e96d306140a6961095d720540b1411386920cf413c8cd880bf044c02f8e2e8d470c24afd42b589ae4122138c04d21e5017e72c805f0d46386457581131cb2017c15a8271008613ac18280bf071256c461c82a928cd2bae0898e5900be0ad41388989a3f602fa15ac271092a066427593d1056a47ec4ba954b1766369a351c6a3033123d6146860a8d470a445b442719b0e4c140cc405f9cb2044c47a805f04e20d2419e827919b2361a138c8f506920d1c19e834b251239644c486771c0e19fc24e8181033239849ce851511ed060602182f280bf553402f8199029a06046c38199029a1274181939d0a2a1a8a02fd54d007a127419e834904e213ac6e18e071be62bac25b8e071be60954611805f1b0e24d44d780631b4d2bae12a830319ba0c3466a8aeb1c320a6c6c347378eb61cda0c0c3030612014c0c0498991ea396408986bb0d5e307c4c4860b1312178c1a48347067a0d2c02c93d1251209e46308cd9126a361ca9b8e3e93130d2419e898904f2336a4c4cdf3009235249e889891b0d35260cc8ceb86060c24029958c99b70c1c1818059045d3366183830300aa0a641144ccf830e50fa60fc8f51cb2307c6118d8698c3381c6d384d7184b018c9e24c238172548c6e18df30dde3862610c5192581307eaa68b57893a3eb2575d39d01da2baa49ac0a9060e0c2422d948891eb23d402689351b4e2d5c5d9d23f1b852d5e4398d86926b21cc6c384e91552065c4788dc291eb396447a893506920cf41398da7033201c48e44935860a369cabd894112660a5c1c48e1891eb21cc0cc8303061223d40a480ff0306381c6c380431c320ab4ad848f58226396443988f51b0e24d41a4833d04e62d5c0218c610cee02bc3f887cd1be6381c156919f0cfe18746cf4b57833213ac24a94ff056924d60cc8917852e2da247ac0bd1c0e0ab49ca4873955e066228ec27301350ed68fd80f285f30c14181828f05f10b3e61d8c2d074a31ba089ce590226147443982cf23be553447a803b017a11646c380af03ea475c15486270d0e4a3c35d83490696020c30d8a01098619ba167c8f50402553403184d706920cf413882cf076a29ac3f490c12892381a1dac349017a0d1c1618d73055a0ed2167c349017a0cf447a820104e20d1c161954d1c0e018c26b830506060ab412a9449199e336c66c87fd053627cc70c839d059d23d66f988b986920cf467588b9051a09e2439c51d022621cc05e8349068e37cc9b38b8b11720b0c7038097055a24d49d448738a3a044c0cc88f51b0e010443981f5015e1fa43138687122e506c70c4917886e0a4417b92870ca523d6a8291171c321bbc6e148739c0e0d2419e820104e6147408993230fd243048ec91751c7d147628e8da702261164183830901521f4c019806100fa)))) (q (q (ReplayFast.packedGroup 6 0x172c82048b980ba22e28b3c3a5299919662708658a24f24d495541538e16054a884c4552b8d383602c8e0ca1e714b49e350ddabc25642210c3e308413e2e2fc8f8a9a7b0df469e42f9830e0be2189c6d50625432e02192ea83f3188c0fc4aff830a2bfa862c36d2875375e0cc8dd69ca3017c728461f89b643722f5c5eb0c3d08ce17e82329133011c44c50b589924a8283cc723099d1c1e2568706a0a7135c03192f52805282e24d84d924f623c43f485a314154146274904981964d1c2ec5047a53a16d40b6812f24cd41062209208a077000400290c4a06b125c94c50018086125c6f74fd181720ed27d6c03b04aa023a7c5c1fd0c2e18a279fc4f501ca492a798d16d00fa48620e0c03703813b168b680cb2615311612a8c449ccf134c24d93069c870a6432949d589c22752712c809058537ee335880916ed37d625a90ca8d674c9435987669be3016c92e4dd1896213fa6e2c4af299d36de24b94329a4b00648d04aa3a11e417c33d9090845b57d4116496f87ea10040f74897880254fa34fc2df06f24de2347c043238e11aa170c9cd221109be1708dc480a71a7c82580531e6209bc25f84e309be3e2c823868f2002445c7e888972082011c55785c326863b1428a8499259637c244bc0531e621a3c7bd90008d1f014c798868f221e3f42347c0531e621a7c825826f09c63e2c26f904700de496c3fb88151bf60e3476287f91216431c24a84991ba106360c6943e84df09bc7e88053221e3cc2137c69f209609bc24a827f8b7613fa137c26f20021a7c825929d102e242c2dd827f12de3b1213fc69f2096431c0348d2484df014c798869f20961a3c88b8fd11b6e411c6fa8f8b1c4a41045428aaf11ca062455193f50b864cfc00a8ec5092a065c33b90b305520b7481a8069008e035422a826f011a1f7c40a87c302d209fc44b426f808e035409481f108120b4c4268815110a09ba712c69f209637de25788e49beb014c7988e250d3e412c0298f31222e3f440238db7208e01bc3478aaf11ca06242e18ec5092a41e440a888503460354980826f84de058a6dbc69f209612a434f88e52095014e34f904b00a6010c01f803720823f445378ec480a71a7c82580531b6e372627088e480a736dc6e48052908b2114ab387f69b931a7ca6b904a80a7014c7c5900103421a3c81a922f018b1fdc0624db7892a014c7c5869f209612d42548ec5208e37248008db71fa237ce6f88815244d37c63fb94849b93014c9288f8a9b6f014c7c580630d3e412c34785c3030a559c83c40538d3e412c0299041095e1a7c8258db72aa640026dbc05320821a7c82584e3015237dc6f984af293214a4a188fd108de19dc0bc85e32242414432085fd0bee323490d405380a63724029817313063f42526c43303e1014e5268fd126a21fa4229868f10ce014c4c1900080a71a7c825805326ad293634f904b0b764db49a88a4d0d3e412c3f688871b6e3b142dd890b0fd2223401b868f092a12a4a1990470a2a52349aa8069200214f4046812901da2f3c2bb8c2d0316488a526c69f209636dc76285bb0fd2223485f868f1be21254254904726aa168c5264df18d3e4db48254db78d3e3d4c8254ba3882a524a494c179156e27b2384c55123611a7e4948f310d3e3b14384900102ae16fc5d1816b02e605dc7e8903b009a57ec2968b69279614e406d8321083a457c6d0c5490aed2e8e38490010d3e3b14238904112523cc49a887e9217e289c7c5807113063f44526819724d9260e897818516d252fc57f470992523cc434f8ec508e24104021868f0b6a06740b790a513064d440688fd10fd21fbc3f59253009a054429690bf113a208c45281910e12567498892230a7a12542bc49299252414434f8ec500962e8ca82903a9747368480085b50d3e3b14494905126de40d40b895c31042207c4118815144e22a494e8f8b26222e8c7e84da18d3e2abc76249298d3e3b146db869f1d8a012c34781b7033a368445293130cfa40d48fd90fd035e0a3c49495992075368634f8ec50d1e205494e8fd1237a56e4820469f8d1e368445288150d3e41446f89001253a3f446fa9041228255848234df18d3e36844528df11e6237d4712cf7b208137d6828868f2b7137c66d08debaace229234fcda1114a1fac34f8f31006e45c46f5900124f605dc7e883b3207537ae34f80d91e611a7e6f59041093a00f46d088a5110a119c28a869f102a37ec6f890010b7e167c3a790530b664fd43268c6a9be336844528deb2082127401e888508ce11a4229868f1be237d42da86d11146227445288152b3a4a74433819d24d137ee0c4818f20024a747e84deb9b4222b44128df71be6015c8ef90350a525414a0c903b0bfa17dc64692e120a616cc6f581892b8640026f5d4192a22193c2ce469f9bee37cc33b869f206a19fc8298deb1bf24102420c039108137ae34f90350cfe414c33b8da1114a221424e803d1bf51a7e6d088a5110a0a4c8ef9041093a00f434f4da18d1e37dc6f98da1092a127424d9041208e37ac82985b309ee19e48288529251e11bc00b85fd0bee32349214e15a52a21926f5cda10936411c6f58f311c2a139424e90410936411c8a08fd1092a16f4294928f08de005424785db0c0e4eb40b591710fd2035451390bf02c654847c54e159b42127482084951bee37cc2de85290e9e) (q (ReplayFast.packedGroup 6 0x35246bb8e3f1cb24c740294d498d5e1adc4d68a978eba0b1419e8347088e3984a528e1894df0c1c4398e4b1ea6369a47fd19b1ba123f64b6831f8eee2592183c31f1b4e0c1c47e8d871c960ab402f84d70c42373c0028001050642ec9e948fd9c0e361c183831f11cf2ecc72543078d1a381c6a486890d0a0c7c33b8e5915960c1c12688fd11ce0ab4168884d10961fac41e90c11af1239e6d78d95083623fc01f80431b2629bc6ce43078cee0c7c34286891a922b2c72c8307060637f402795cf045e12c42f18b9b11ce23f66c88d6b1ade2a5c47e48e7a1b235f447387f325be14dc6c94dfd80a619dc18f86851a92396435786bb0c0e45a46c38da71c5e17b46be4acb89c22b2a6a4c31f1a9135f686c88dd11ce430487d87f31af340ec0574d499b4e55346c38d41a9d629aa66dd0c12909308e02e95e4863f0c7c6118cd18d1a381a611c31f184637f418f8e4b1c0e13a433b86bb0d6e0d241a3868b057a4cec3b3861b0cea18746688d5f196a531471f4cd19a8235f422a958b1199308e318868700be380a18fc31f183318c43428c0580be392a3e9c84d107a467a18fc2c509d219dc72c831f01e6301403887d31af2540c6a48aa9220e065c15484d511e2308c6dc884d23462db2602c33d06920b1413c80f3060a0c0c6af8d871c9638bc01b8a6b0c421fac50f88a50e5e4cac71f893500ba016ca7782a100a6370c47f8cd1061a10241eb8e18863f0b141a4833d25de0c7c60282792b9e3062602c31f25de1abc19e868910ae0b14054867700e251545008665126625b44b282a12b9e39846c38e2f049a1ddc9d4431f8d5e1aec9778605058a0d2419e8303063e013c13982a117da303c9178c04863f1abc35d92ef0c0a396419e8349058a09e400a84e90cee357c6c38e2f14d618843f887e90cc642fcac9805319b6370c18f80c8a5df0cf416283490fa609e4977805d18314bbe3e98e592a4218849775521867a0d241628279060e0c0c1178c19a9de3062977c7d30cee178c6af92ef1b0d47e612695ce9bfb47ec6fe519b896a514c35d86af22d2466c303821f23f1546625a827eaa070ed43e98e289bfb0ed43e98dfca9ff061c8c254efa2fa5532a71c5b31cc1533626b8dcea98b00dc6f754c1855a368aa5acc33073a30faa52c4172c2d35e61da87d31af14c76156954923b11ad620281250ece1ad42a443ef87de043c19a41c180c6135c05781c1263a483279fc49d1e7d525e6368c6f0ed631c20ddc7810375266e021899aa92751944d8869709c219d2a48c72d1565522617587d9089951ee6498bf6a8cf116432a860ca8a323e4a28546587ea0b8c226545186da1c12a1dc3f90ecd50961fc879d0899507626b849d2601504e24c8064a80717b48354f3f89ae3cfa9f3c0f320c14f3e2bf80dea78f49d47a353c582f23f929d6c4c70cad4ea602188fea72b1274ab748ff91fe02ba8a7c06f092e453a9c8c4bd28f549b603890aaa313086c1394f21a0f63b5424d906e98cf002c8c44c658b6a4b5a5f5c2ad2b2d2f866328c6717d616845f04cb19e4241fa633c5a30b4a319a123d26d0585019e1fa824700cd03de1ba80f719614e3604084e528254e0e84889891eb94df67928f55238e3d3a9bdd1fb1e0a26247d146a1846e1a82694c3891a514dc65d6907a98cb31c463285a717c5460e73d849d1ea932b68c1817702de404a655c6f50dee1ed2654cca9194a32ac65687732439324e86e8c932922420a9b5c459196719243024cb186521ab406f4caf817e3e8a649d0dd1dbd324632a8604991f323c6488caf0b4e32ca648c5a50b4632c2647cc91191e168464942418ab6123c2a4423d848208f29aec49529c54d5e505896aa663068c829532180aa02da98ec7ed12161fa4860941ca62b055c25980a2a2b701dc0ab915aa617055c03b84ad27054c1e0cd8a272a3125ae24d896aa5eb138c99f50118342404288fc043223d415629b9054a5e302fc7a05233807a48cc53552eb89c643c296bc4d729de4e1a96ac4e900e2032c04e809f1aaa046ca4b52cb89ae220c44390c1111a229c95bd2bb179a168c27952aba0f641c483a927b1e814a9610d873a847b08f401952a18c42514294fc5ed0d1d4a1e186820aa4f7125c03250f5815213a487a42118076022a105c211000a082a939c815107a24228e5c4d9239549a61c49070a4cf0e2481c512b8d5244aa3a6c62103ea18f43a68286a4bb57a48154639809218e2929d12505e948160d18f7687f744a41fd9204a45f081c029521d871241fa90cc1a327cd482688b902c9a1f1fac6879208a3534aec8d4929aa413229494d51f380b64a5423951bd830a46f28f2c16f144e1fa4a0451d7956e50228e3c06f234d04fe5b4852d030a16fc09f85390a924ada8dec14d16d22bfc2df912f03d20f141b883f7088d399ea99857c9a2b01a4733485382ae214a687d21d0fd1225e051809f00ea4a0a160c2c121551cee1b994bc81f7428c07d90908e7308fc44b46998e721a6439d4d0d86060dcc1ac4cbd8436488a65dc12f2bbd246e364891b254932e665c8d0d1976169c68a4cb99a1e32e42d08cbc9a1f168c2d28d0ea37301bc8d8d25b2182228c24a9310a34f4c448d4925aa3431154034849b2a51461e92d91a92625438601d825521c1460676c917d84aa014a8bac5ed00a5411e0ce9046a083) (ReplayFast.packedGroup 6 0x2a2a903c3f707ea2c1a1f3c10f07ce0cd28fcc3f505be11323d3c3f3088d1a663d38bda861f1a649d1830e8277044409d47d38c421f4a1fec4e527010efe1fe83bea3ab0f3c95251af87760e428d1c37905ca111a8cdc37905ca111269ec6d91a7945e6294859ea2d34efc05851038db62f6a067d26b019d43be8a48134a1d30d84a6150e381de03ac4c0495b92b605cc0b68f1ea1a323ec99e43ed821e0fb285ec3710782111a85dd3c726f940ee33582490ce13cb6122861b08be00ca6e7c3e5046e0d949314283882a05f48814005855a373c310800500020a0c85d94489a030ab482f4cfd99fa3402503c6fb140d396625f84fe9c7f189c27493991566323487a4e198fe24c8a548c23f1521380e8b79123229a3cb26fed16f0a4e45e26f6c5810e3a16726f3c4d726fd376e294961e9baf1714a584dd1895a185ca2e4c6d98de31b43c18c469b874d7c9914a4d89aa16cc381c0af0e064e1a2ecc5d9260629326d8d5812b0a14843e44daf855a4412292c525191a563a245c6fb0df2122a6cfc0a520f9348634393269a3b185c464432b81de0caa67fc34321fd33f668e8cff0ed633f268ec7770ee23472680cd211a021e0c68f4d9d94ba323429c92070b390ce619c81009b2b07d416690ec9b27131c14d8d918caa1d5e3a28757156535f633e84d71b3d35e624e8d788fa71f4c1684d79807a4b126bbc6e306510bce021875b05e6194207cc0f928d9090608e82409adf08dc163825a90f70f9443d44f1910e229c44587e7110643042784d6b94fa4bd49fa801505bb0b748834d4f808a03548aa4109893604226a4c06309ae00f424e94d499d7068c85e948495d752140d180d515d61fda293c0dd00b2064418e8527020d33462879444998335540d84619807a43a49cb4081810218642474cb5a1ea16042bf9295234930662748c1899134b04a844c758bc6479a611c077095a434260cc5910b1616545974c038c4e54ba2c1c5350b050ae62dd92ea84c7441c03c82f10572098a5edc37d10ad2c4e1fc8b7695231004ae248798d9e0ea41874313862621e409d4a79820a016c02c860a94031b74a5443778dba0ddc8a14127824e4ee243ac6d10626150e2fa88c110b504de088850701da150c53c8136877f0efc43a49fd800a02ca4d7d10d2ba6461247ac193287d1aee04182591c5d18e647a86508a0b126405f42f9893250aa12cc2f9180a0be470386390b921aec72c83070a0a125497582588d77381c17c8083060e1aec35788490c16140c72c829323a918e617c80831c0e0c1c35d86af06920d1c19e834b135e27f431c8d6f15222124149860b23a918e64fe89af09c6137c31c8d871b4e38fc88784992526370a4fec9af09c6137c31c8ddb007a369c9288e3e935f0c1ca6f42f9860e0be4473c4e129bd20fe0da81e88c7306b4aa642f99c96381c0cc80a51b0e381c0cc8ceb05f2212418286391bce36c41c4817503122f1a31cce0703320be470c8083035a4f4413bc1f50bda1884421863921de22241d292a084b302fc6c341ad84b206b47038aaf1b0e09dc0528c0484ef020c71742598332392c0d6ce07096a535a041c471010606b419e834906960d1c9448307107e376c6d3806324b61fdc40a9499253a370a0d6c3070359020e703808306920d1c19e834b11ce392c02f9289006e26bc13b805326461fc43e6825903320c1c99d82f5196a110c26a94e3135526be04180370332017c0548459060e0d2402e8935140238fc65a806109a626bcab6824d0cf20af486a89fd05e9239e70388e701051bbea759322896315942af87be835b12bc87340839626020c6c084af1626020ca6b8d808107015cabb86ef035a477c42480b717b6164418383490696141428184b109c6020a5edc6bb0d5e558a41fc5c9095e14120d6cf7b00ae375c0d691fb221a356c4249297051e37b4728907b03ea00ec1c4935b107e20145738bdb1b7906b6377957706920d2c0418c891bda4434147907b1b46375c1a3834b060a0c0c0d6819b071233045ed830d1b792e5e949935d24b11bbe183910d05160a3ca6c8ded20f62f6c3778dbc962706647bd8d8695f7509c0574a9783be0322537d1090fd121ce2548c1e8d7b00dc0578b972c3516a624e945a8947011c235427186060c24138430798323964251868d0d7a0cf435784a30d1616a418386bb0d6e0d2417c88490eba09dc30383031cc23864029873317fe30cc1038c74894716a4183867706920cf413c84a31c0e21cc72549c1a1b22704a244873833221cc4d6c05514f921ce6af86bb0d5e53bc303805317f600ec2f694591c5e46bc71f44a390e60c1c344833d069216a413c86bb0d5e381c71f89ad28fa53bc303805317f617b471784a310c926b635b86af152d21ce34485a9060e381c4398d5e91ff438c02948738d6e1abc439947d152d21ce35d86af0c0e014c8718b131c5d16a62d48cd1060e21cc72545a9860e19dc53788ff0b5218c460246bd8332392a2d4cd770096029c35e85a9135a0ab405e82c506920d1c1618c0315f647e414f4afb926e52040308a00935b1af405e82c506920d1c19e910d135a0b0c57d821f262a06646eb84452982353c83d4afbaaee219404b8c22935b0b1414f46bd8d761abc35e947d15f51af67288d77135a38fc72580530d7a38ba47fca6f060e1384342868911fe))) (q (ReplayFast.packedGroup 6 0x12543048031003a1174012802f08b652744c887df0fee223c84d80692c360234126917d02521f1c2f18da5045e3edc20e80c903523682320c62b0c8219124c8c4c511d11d168ba8fc88c131824322c01d14fa3d72304c51508b24244017801d2bf6182483f81771596116c02180b30fda221c1d894328c83172425e90f1014a428a304c4c5031658cc3208acb08be117422d86090f92391c6b4849927391826262818b2c6619045658d671b9a05cc304464188be116422e8e371c721f22315c4592121182622d81432a2916e636f86048447085411180328ae704441b786090e0113061a189a2894719f48be945888d71ab498b40dd9b16361c2f186010bfe17e406e846b0946511414b8f471e2e011c9f98d4d264e3d7433b86851eaa16cc4e3849523064f1c2a283fc89471d1431582971e2e362c6c38c8d2946130479286771b16361c94e88191152128c28a955126263d52251cf25253a205c44384a31e8d13060c58743099911ae26087431e820e2406e8f1702ea362c2fc85ff1b0e32342b986011e8e178c322804708d614542df859689833d041c480dd1e2e05d46c585f90bfe361c64685730c02178c5599445072e16e44c989910982190499f49938b86362c2fc85ff1b0e323432785210b2d264652184e1099d16e66c38d8b1e2e32342dc8645910642fc59145b99e8e011c23584690a2a12548c193c70b7e4b8426f815722bd15ce7a080dd1e2e3c940bd857313223c143228f550e9e3d742dc841903360744513881e8c8b15cc32280dd0bf217fc27087431e823c5c792817b1b16361c5c78195072e0e244dd49918ae619242fc85ff1b0e1d0c71f45739e82037430085f90bfe178c2b9899101523d546c58f471b0e264c24a93c708b6139ca038545243d264e7928f17008e54924c8cf550c023c947a380dd1e2e011c2f195251e0a3d54792817b1e8e12548c193c700ee497c4b5c1290b6a4c1a2b9c5bb1b1617e42ff8d87191a0374595421989b201bc0d080c124c22c0a06ec6011e8e178c06e8e7b007a0864792896b0ae654947aa471f8cfe3d722b9c2191e4a18047a380dd1cf6178c2b98f4f0e3e02a44c8471f8ae63d3c10c8f2501ba39ec3008f470bc61c7c4c8cf050336264a38fcd8b1b0e17e42ff84e30e3e19145c7471f9b16361c2fc85ff0e3d15ce2b9838692d715cc06e8e7b0c023d1c8c18499070e3d3a2b9c0dd1b1618047a38d870bf217fc324857323061c7e6468b588ae714b42f186011e8e037473d803d04323c9433b86831eba15cc3248d8b1b0e17e42ff95508ae73d1c7aa85b9138d08662ff85f91b160164085c14d0a5a06146ce40dd8bf217fc300852d01ba05446c58d87287a323457f859724e23d045ac8f250b623d747aa810b1e0a42ec03b84ad24bd042e8fd8f392b8619fc41188a9262503766c38d8b02a217fc02c85f90a5a36740c28c8d14a63d74300810b0e86164c559944522be037453c841d0432505c03890bb1e0904ae26a812a8a2740ec430866a89fb1364a1544df802a00642a28513097e1232113c17f1fc9044e4c881130bf2191436f86490c62137c37c822709ca007400b84cf09fa3014646422789be089c4c881130e861d3c3ad8e2900b2013c02a80350bf2180432286490bc6186c643903b09a213844b58cd10ae5137e11389910e3e044c3a1874f0eb638a42fc86010c8a193c32485e319de137c3358059009e01545d88059009e015401a8573249233ecb1a45739b0e362c73d8f4f192e14f43eb857299a34924b1a8c5518be1dd462d496b9e8e42248388edf21223f944b5908289bf33bc0898743009e015400a86010bc6123c24884df0df633442a2944499df044c3a180150c62321c247849109be1bec2a28c052889321e38f8059009e01543008bb1009e089c4c8874f1c52193c3248cfb0761089e4c881130e861d3c1138059009e007400b85f90c02191432786df0c921bd43ed8bdb067a0e0c64694450fae15d42678545190e13846494c87990e33e46778d091a06341407687911ff532a69248f4e992f13448df4bb19e8e4a2476f49918b76163c2c9871f02261d3c3ad8e29044e016402780550c02193c36f8649225a346464b85bf17b626446568ca917624e9268ccf9d1e823b646f98fde995344b46568ca88e3f044c00e80170c8a192431890e709d2133ca728c050b1217e436f871f191a344e37a857299a318c402f8cd092d716cc0bf896a822719143008017003a013c08984bf24d532be6578f968227178c32486df0c9e19143008017003a013c08980150bf2133ca7285030e3e3234ab584b699f733ec60687790f16347a67dcd191a361dd46894cf3882e33ea089c4950e9e1d6c182833d068e1aec1628113088e354c6b3841719e538a6714874f25270d1c9924e299c521bdc027801d002e17e430086450dbe323493552899f4637cc7f2526b899e452c27084b69c531d3c38d86f7009e17e430086450c9e19243b38347288a38a460550e5869a186c4044e2988060d3424a8e291926186c8724e29802e0054272848d0a1e490a089c085058a044c6c392331c5d33466ad8d81246638a238fc6fb0e3e334219cc1050672488a88ad11513d9498e22988a095232454a55437f86fe2a423cac71b0dae1e543ae525981da43a2546c37905d626c248dc36f01d2246a545ca8d0f06) (q (ReplayFast.packedGroup 6 0x28e2595c4b70ada026a57cc45f08b200c400e934b15231b643054a798ae2026a529d533045118e604884c708b212f422d86872732294c7178a790a26271c31c862b0d5250ea53cc4591c5e12f426386872732117c01592028c73131c22f845915661c6c31c865494a712f426386872732117c22c845b083a274c4ed834107021c2c30d8ab314a619ac38d863894a7117c22c845d2a8a182c91549db898e1f6c42b86d90ca1274e19e86af10ad271e263845f005612f4900499d933a2e524ddca1b0f0628d24cecb910f062be2487cb95120b2d8423d908291ff4a0c8b94569898a15a42b7859691a7131c262837d19b21122315c62b17422e743c18afc91130ec44b047858f0a2dd45bc877f16e11e2e4ed89d30efe275a3c2c78517421e2c5d347858f0a1e045ce477b954e1df455e469b8d361dec3c68baa8fcb1f943bd8787175d1f965d2877117411a6e5848773160118ae3158b050efe2c02315c78d0f0e2e9a1f6c78d16e90ec64b2877f12d10246048893286df010c172c2ad24610a5626d8004839f49cc3fb413980620074012802f293902460488f5d039e14b431593d50fda221c0e78515286612541728db7137605bc4028043027200c400e8025097a00bc49283c70b222514a4e84ff0396495c7fb41cf937605bc14a862b27aa1fbc41181390736131401284bd019224944a6819707a60f341e383bb0b2e25a449d8945128216c4366835d22ce073c487869b064d0b9622d82e506de14b47f8436f937618ac9ea87e9217e4a72172c13908be117422d8e451c8e1f244dd862b27aa1fa485f84c50b3a064494e8ff0852b0dbc7db89bb1fba18aa09cc2e502720a5433b83ed08b242443f282bd05b20ec405f47e588b24244263845f004a12f422d90b30cde02fc3e883b085bb11241a0861a827304e4225906d20fe32144dd4295852a41b416e896108b20b9c8488091076202fc7ae43b1803a009422d849507610a5609c829520590ec604f83b085bb0b744b043ed88b6426c85083ed0fca0a548368459212202449eb8f5c8fcb024409c845908b63ca4811901b138e4a647bf43ed827240b485082e5027241fc0be83ed11a641b21f6c0b10fd222342638459097a116c8fd82dd07da421c77195090c22446a1f6c0b10fda221c22d8043133a11a403283ec85bb009425e82dc87db178c09c81992972131c22f802b097a116c723920321390b960488f5c852b41fc09c82c511a5024617290a102720fb404888ff003a43f405b9297292902461f682950c5604e4228845b14a60a4c14c829b20da41fc20a90231d7224148028069007a126412a830d03ea0824413882d0f821f94444809101ce119a529c01d21f923fe00e90fd07da0a54149829920da09d450d917d1de91ace4df83ad225a2c121f6c8ff07da04e400e90fd0d6602da47fc3ed003a12f487e894505d2537a359d49512890fb61f686b328fa41fa359c84920da04e420a902c87db0a54315801d08b61acc87e828f20fe0ec41f646b388b641b477a909b11fe428a14ac01d28a61acc83f9505052a116422780fb12b11ace09c902d071a04e4a2986b3292a3214836491595320e945604905a4123f1a359d4530c56007425e8849252e1acc1738501092a0fb2359c025003a12d404f43eda1460ef613b805285cb1acc83688490d6641b45298139003a43f4147907f05ca2454548894485cb04e4359906d1376294c00e90fd051e41fc1de8937016e00c4012802f125629e44a08b2b128a0ba41728961125e08dc1f6893b074a25a42c985b529390fb691180f9297e259448f89690dda0db486283ed12092cae0df839d16b129e649586b320da26ec00e90fd051e41fc05b8b2b128a06fc53c8b59923e03e449d4b2b803a43f414782e905ca0fea53cc92b00620074012802f03860ea4a4e859312d10ef600e90fd051e02dc16d8945122a24ac0df891f01f224ec1ce83a912820ef44b44915872225041d0839d12d224ec48a94bc94a7007401284bd0192441c87e80b710920b6c8d7828f128a250483f83a1073a25a449d86e3031e0cb2359c1390d6640b2469c44b19091ace35982c509d6234c34b4a238df20d441aa86f71445290e00e90fd078e02da469c139058a234c00e95048d671acc4b049c78272116422d9023092e406a359c67d21461acc4ddc13920591ace09c82c503321acc6c988d38896321483f46b3898e12f49cc4645801a0822304c4971a1e4d421b7c45b213504e6315813920da182422c801d08b6234c1b786450156212494b89bb0d6612da4ddc459089e03ec58c464591a60dbc09c906d0c1211649c186449347131c1488d90932705cc9ab48d38c124282320c1f504aa46821b7c60908b2116c1b7899d210e126c771436f803a00948e241398c12007401286411322234c00e8025239202140db80990ad6154c2af891f12ca25444a693ef06de044409c499188b2116c47446418c12116422d86410d6623a664995788d672abc7ae464188b24244304845908b6190404281432af1191622c845b133a55e2320c609098a116c8508ef52136134c24b86410cee557447488a48c83117c22d8609003a00948e487d11cc2426c73290a10086131c25e89610cde2024335867d0552428c32092311f6d1906263845910e21aca304cacb1dea1904836862b0c8a010c2e484bd09fe) (ReplayFast.packedGroup 6 0x2443c489250492116484787311462285451582fb0b2215545108a250de6141c28d88af116a23bc28f85e710f128c612484c510be1b6c2cb85bb0d2e1e2e17389328c1b26144928249012228c422f84590b261834aff8b670f1e2e12306c45f08ba1bd43068b670f221df45c1878b171128c64ac82490c1a259450dc09114232614506c78312d126160f38944921f217c34b86db14fd241601284bd12ed0ce622c801d005e1b6c5a48905134a0ce44c2490588be116422d85710aba1f444878b288c1b117c22c860c90eb092422f845910ea23a636c860490eb0804018801d083a08bc22f845908b6217c3e886db172a21d42b8855d120a2ca243acb870ba22d2455c88751349183636c860c8f170c1c3e487948f0b36e43e443c5878a43e21e0c4c7097a0ec61fa8d26862718dc52c42dd803a02da16ac2e908950986087831283cf092404884c505ba23a40f38261086e1a5c16a8933079258ca16ac3c7079607945328a690f022952130c2dd04c20f1c499426183ce0b74521826105d20b52130c1e711d20b74048893314860f041e48459003a00bc4b28969124a1dac4ad896d01fe0dec4d841e792c20b7413083cb03ce290c1248459154610dc16ac45905a909864748091076229840f3c8e905ba290c124809108b2007401783c1078e0f243c2878b141a03fc0f382611e8d283652184c508b2256cb19875712c1276e2df895a91d30df43ed82dd12660f1c5ed86db098a1672280c4bd279215ac28042dd85ba23a4174893291d309244748907854624ca474c44b003a29f216ec4c708be12f422d82dd0fa21a7c33742dd8122092422c89610eae23a400e802508b6423c8418c9722da58a47d182dd280a136c15482db013643f476f86211e8e00dc48348e984921164551896085bb131c22f84bd08b6325c16e866e8eaf423c33c90888c7328e45c3922f15710b567a389b504c311640b79016849311647178e3305aa09241268639012209843428a1108961d5c506888884c30b54124824d0c72116400e802508b60984474844a84c309840488459211219fc16a8a1b07ea38bc7198249049a18e43ab896912c219944b6876b12ca0df44ed844c943718e422c8025097a441c67789369423276c2e4865893b7116400e802508b623a68e488e8937f009425e8a9685ab0b544a242618c72116482f425d84c20cbc12e42d58c72116416a905e8c37186c5d7877d16f1186e3c4877116f90b560488249058e186c20482d5137e29d4332862a938f276c5d3878f16f126fe16a84590122105c8388249058e186c20e8a0d137e1e244e34a0d898e117c22c86550ca20a5c54849c7883a28344e3893a941b15bc3328a80938f1074124824d08b2007401289c70aca15840508b15132a022476f49c788b2007401781051fca2534076891e85ab024420b845920e20924166861b003a00bc3f282d50be210744df87890ee22af45be85610ade04145a68985135126fe5348ab90c960a5c9178b868c3718e404884591c6638bc82f8757082e41c216ac77705aa29b22f8cbab0ee22e9a16ac7830eee2ebc3268ba484df09bc82b841b201d09be20b8419200d0926048826f049217c44df840906fa0de416a861b147126fe048862b190e28cc50d8787147117c622c8e2f1c66271a16aca3306f22bf2124c63908b2417c7178e3301220b5412487570c9a41c420b8a4884930b5412493ad0be21b26a998af88be302444b48a4907071e0c4b2424985aa09bc12486310122192c1c1838106e626744df8ba7170e2ae436485d10be126fe13782d50c960e0c1c08091137e276c580878115e1276e3c1878916e926fe04882d504de192c1c1838106e618e422c905f13b6117c22e841716022a643b583ad074a2c244df8ac10b221bac8a349db81220b54124826f0c960e0c1c0899d06e619dc31c845920be18c483882970536014c7a38daf1f46276c57a85d115322c0436785f18be2227c86849db8122009425e87830ee22eac4bbc665220d0e0e137835b049218e422c905f0c6202445188b59143628e4516841d0706105c3c485d10d9628544bb8a2b0be215844688a210a3e0c9a16ac26f06f224ba137c2490c72116482f8e2f1c660244137875720e2105c16a864d141a2ec452442d5812218e422c905f1c5e38cc3ab9071082e1f6c16a8afd0d361c6c64b876685ab18e426384bd26f219ba137c2490122131c13789db0caa1e143158a110c72116482f8e2f1c66116c841801d004a12f4017844d088e42f40f281df03ce364c07f80c91e8e3f947d1817323c509be12484591c5e38cc31c8677125e1a14844826f171e0b5411f8279246e33e216ac40908b2116c84184d320be33ec7d1806f1a02512496e82d484df1a14137866508b218e482f845b21064224269867719f63e8c0378d01290133ee01284bd220d09be22c892f0d0a422433b82490c72417c7178e3301224e44137823f04f233e443890170836251267cc2a908b2116c84184d320be3e8c037948099df34047d14a1187ea0fe49c8461b8efe28d2124c45f08b61f4430d82491422116431c8025097a34048838fa299b30d048884cd188be116c5bf87d11459325e263845f097a116c8724c878702276a642c6f70e362aca43cc35d10f12ec634f88b727212e3e26384bd151a0de4a32867494eb2a2c53a4b599376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101435a866515da1d9c53a86a90476181457a85d10ec2420c46a853f117507760f38b0104ba092404883d3190a1b8c1e841b3846a05ac00e802f03ba06ca12ec1e704ba0b7454c8b0101222c243b58b050bea08d40b5801d005e163c1d142dd8122079c12e82dd16022c243b58b0503ba150a16ec2dd0469097604881e70bea1a6c11a826f0492009412e877715c22e940af8a090b7616fc34b916d035d097604885d503ce17d434d823504de2b645ce839f060e0ce411a816b08be116400e845d005e09742c787c9156a041c5a280ef1b750ce611a816b08b20074017825d0b1e2ad40838b4501de3f6a137c23502d6079c124809108b2007401790ad0bea18342ea83390b1e041c1dc8b45156a03bc1d3826f1fb5183604881e7215a17d411a816b049200740178b0116121dac58283390b1e2a641d1c107074517d62fa8b7a8be3057c56045e78082379a2eac5f10f061ddc5d742dd82d60b722a1c1e701220c0c3718c8516121dd4578823508b2276a0eec249067208d40f38091128a0c0c3718c85005e05ac22c801d0eee17d4570858f073e04041ba854302be45140ee8a088a870c0c3718c85079e29b21e8c23502d6007401781b307a10fb637b871b060e2aca1e8c1e707722a641d1c0910492079c11a83d302d611641e88b090eea2bc42c78ae901de09bc7ed83a30d662b021e9c459060e38d457e867b0d750f4638d86f708be116422e87c915661b8457480ef1fb60e8c1ca8ac08773024422f878f0eee1e341dc858f0bea2dc437b871b060e1f5a1dcc23502d6131422c859907a20ee47ed83a7073e2af41ff8a9487730ee4858839507a6057c54a80ef15910f4e4f280ef13e10f46262816b0b32117c22e875904de0ee437b90b1228e1f2418389ff02be2b521dccb4d01de2af2137c45f08b211746dd878484bb024411a81e7160209742c78b450492117c22c845d06060ce456c839f04de0ee44d080eb1b761f247ed43b98dc60c0c0b5845f08b211741ba927f22861f24a3c8dbb02e635ea137c16b003a00bc137810086731b8c39083b90eb909be1ba86e304ba05ac22c8ad9073e0ce48a2815f140607760ee826f201e46d40b78f3c86730f3c532425d82d613142fa8b750dee1c6c350830715661b842cc4235867208d412e8201130a079c124809108be11641e886050dbe18ac1e98ab5174e17c41ae88790cca216c5458b0b1ade2d6410f8a6487a7092422c809107a2117c30286df14210f4619c823504ba261449281e70492024422c8031003a08bc11883d107a618ac4e382e70d2e417c2e1841b202d0f4e3c6878f08b2164c1e98b7105ce1dec83843d186720974018801d046208bc11a8985124a092404884c508b20f442c9859507a62dd435082e704de4d0c15143d188be116c12e801d067200c411787d1046a2e445c285d1156a1b4c1008985174e150c43c433984ba2494124809108b200c400e908f06720f4439983ed045a41c21f6c45f08b2547a1e8c235049224941e88984867309240488235124a261419c825d043629a43c18a64846b09741248031003a0fb411a851b88be116447443ed883a02441f68985049a179ca99825d0402249443a87870f12146a1f6c5d504ba261404884c508b2459420e885f07da1b6c17385970b7e09ba2eac5d5124a0974124845f08b200c400e88e90459175612e841d07da0a242ea8249098a243ca998985012224942ea825d083a21d43c487870402146e5588b7117061b4c43c85910aaa21745a08b5b1166141c28d43ed80620074529823084bb249412e83ed244606441bb43ed84ba26144928249012225943c183d192d20ce6048859307a21b8c53385f484bb261449281e70492024422c860d04ba0ce4315908f0d6e2e9c55a85f10e66299448283ed2072081c3ca8b5887db116422d818b0322064c97e83ed1376081c81e8fff1e5649447c346b78672286a1f6c2e705410ce612e8985124a02442c983390d420fb45b846a18f221e3c5ce43398122261412e89250b2617d437b860d0492117c22c845d060e1f24350878f156a1adc103833914ca1e5617382a7031209ba35bc5f508b240e41ce839515b11a8618380910bea1bdc38d8ab30d8219945538b7515021adc5158207058e1a8235bc66515020c1c37b871b15661b0422f845b0fa22dac11d86b68ef7105c82f46b788be116c3e88b6b06ba1c1447c91630ec117d62fa8b7d0eee2dd22fac78f0efa2eaa19cca2b0f1e28d212ec985124a0924048825d0b261b5c19c85d50f2a217c515877d1475179e4928593130a02444a78a330f2228aa2eac6f508be11742b4c9d30f910ce612e86d7124a164c30685e3130a0924048845906721adc6f4875d07a64cca19cc6d70dea117c22c845d0f922acc3ca87210ef6081c81c839d159e1df4570425d8c1a178c12e8ab90c721b4c4c2835d124a024422f845d0baa16445a48a310fca15545b085070a3622d428f8a69067215a48a389a515ba0e7419345d5898a26dc2cb44518aca165a12ec5e70122092422c908f0e6618344c2892512761b2c22c845108b6081c81e903910f2062c0c8819310b63ffc7e592fd1e562304585841b01aa02cc2fa825d0fd217549fe45e78c1a1b2c4c280910f121e1c49285e715622dc42aa859116b62d04283851b116a147c99b856f133d179e30686cb130a) (q (ReplayFast.packedGroup 6 0x1cbc07441e7806e187a0a2d0b90289079601c820c83bf20ac92340878002021a0dfc45325fd052e02e8522827700ec573413982da2c7a09bd3670295045622f845b0fa103a6048813701d200c400e8025005e25943c0949c81d303a42b6813b12da06fc08a813901d22a3427d8459003a009422d833681d303a408ac091026e2222074c137037e04e409d81b3098e117c22d830701d20de41758a8d0fa247e42268bab17322a3c1fb83f303ce1bb4361823b14122b8408a835d0dd22af41b18d7303bd04561758379291217fca4940e9826e06fc09c8231125e252432f83f90dee0c1c0d98031004a03a41bd855728ca26c412582c506b204644b286c30ac6079408a913328a1045652b849912a224ac08a894c81d3197c4b286c306da097411b826f1362112c1b8891f0e0a23ec307839b127624cc87483c701d22492137c2c52692247a12ec6c304ba0b14171897d150e08e49a4425d86da1b0c4d8844b06e20e6c3328a7112fa1c1447d8a3d0c1e0f1c87480e91371077e2b189a8826f06cc0ef8561026e08d61bb856b040d04de0ef8561037e0df437a8139027606cc09b88d308920d1c1fc8ab30db215ac1ae413783be15ac0ef8561037e04ec0d9845b04ba08d462f835d169a2af4a99898d0aaa15bc51d8b9916ca26a41af813684bb04e40df81df06fa509437a81b3058a09644d185610a36081e4ac894908c625320efc1df037d079611b8239150d04e60df8139098a081c2b081e50b3908c609d896c840f04e40efd103098a165a0dfc1bf128904e60df8945012225943c0813b00620074012802f293a02443c0813903be24ac4b6815f040e250209cc13903ca2492103c3f90e4d04ee09d896901221dac4b241e7898e13141a883f3292104ee3af809105ba04ec0f38561040e08d41188ab90366116c2aa856b0ade2d8459489a508c60d845c39533131a28e409b8b94846b158418182fa846302443b6813b03ce158410381b308b62ac42aa856b0ade2d6c590899f04de0d84a99898d14662e3409bc08908f604da103cb490eda2d020f3c1e70eda1dbc5b841e797421de45bc413b898a081c1bb813b03ce2ca209dc377060e0b743af80910ede04ec5b3856105f615bc1bb8aab0ad6158400e802f020a158459c899901da2c6422d855516aa08c4668847b1fd908c600e8025049a02848b0413b898a04ec103c56b08a104ee048876f05ba04ec17e820722062cd2103c30705ba1d7c2b082fb0ade1584550801d004a08c41008207149e2884174809d04e908c62b0855516620074017810506ee117c018845b04ba288417587d1167a11ec0298fed046208d44e281e5292909765508031003a093412e42fd962a1584586413b81221dbc16e81b308c604ec58a42fb8dea131c262801d005e15bc36e8ab30e5a0fcc1db83c30202280209dc1b308c61b2c2b7841d0aaa262c54e8b1101da04ec45a9410827706cc231851f1022496409d8a4b073606dc16a42dd8ebe06fc0d98091160a0b743b6856115fa2ba41bb856b15ea118c57241bf8366024420481bf0ebe1dc416e85d50fca15ac2b0837716522d242318b86837f06fc4b4425d845e48ba0f3c41d170e06cc018801d08c62d2436d885f045e18e20dfc091037e097430d866503cd09760df825d0366158417d82fd0ad619941ae42fd85f602443c381b304de0e8a17dc0910f0e117c22e845b2a661b644c6856f06ee1f945a08a33133e2e342aa91470d9a0d94378823916b62b5408882fd07c60e8419a8855064e107455841bf84ba02440d981bf05f615841cf83390fca15ac1bb835c867302443c381b3098e12f422d855507fe0ce4388856f0ad60ee44c683770cdd0ee61dc8b21143a2c3458c8b11158a197c366850705fa34c458e43b984de197c1e88463150628b45bf899916aa0ee456843d194f6288459e898f16622b241dcc2c70de2022408883d0873f06cca99856b06ba0ce4354885e86bb2cb45c4846316990bee04887890366117c22d861b15021ad41f28b510de60e7ca99841d10be1f445b38aa70db62dac17d835d166a08ec2318b150ae22654088932e873f02441dc81e6837f09740488789037e079c54089f7073e0ee61dc8b6706ef0ddc36443d185fa373a1dcc5e3145600c400e841d045e48bc553439f87ca02443c481b308be116ca99841d10be1f445b38aa70db62dac17d835d166a1bc411d8463162a15c41dc8994837f0e7c0df43b9a66e043c86b41bf84ba02443c3845f08ba1f9454489ff0ac215541f28b4116b61bcc1dc8b832a661b64519856f228e0d9411b82c7133e2b540df82fd07420f9c43b43b981221e1c0d98463074715ac590439f84ba0e0e2b589490ac206cc499894d08c625641bbc64b0a350ce6202876684df2e0c2318b4084bb0e0c0484235a1c62a84074898e836706cc12e823502d609ba16ec61b16122c143b78af084bb06cc37a845f08ba15a412e823502d6116400e80b705ba05cc0ba8f3c85bb3f6c0bb8f1084bb09740d9823502d6007401794c7020d09be262859b0ac2167212ec41d0365079e0f38ba10f222de20f3c7870f122dc20eec37728f228020d9c96503ba09740f381b307720c0c124c6e31909079e0ee8a0d0121077612e823504de079c124809108be116422d8b0115821bb417e81dd0c562c14847865f0d861cc44ce85f113d6) (ReplayFast.packedGroup 6 0x45212cc099098a116449285990dc20c4c04887530e9e0c9c49d83a7022b0454709907d060e09649e489610cfa41ea193c0990e7e1d2c3a9845f08ba0c0c35f83451aee0c9c296832b8dea341a193c4c513b20cca189c1cb12a90bf6021949e85b31b8c49d426f805625120e5c02b128a02643c8877d12c206ee1f6896c822b00c4017801d004a527404c8c85022903a60798f448057072c04c80e9129a09bc16c801d016e131c22f80310056009425e802f0b1e52740dd82fd06a20d1c9008906822b04544b642fd83960264074894d0dc20b640488447067a0df464289650eea25b20e5c1cb01310b660748099098e117c22e84bd058a0b643d586bb129a1b8439f93990d7d0b6616280990366096416c86e1190a25b408a895501d202642c7894c85ab1eac16a42d981d22532137c09901d216544a642478dae2592074c09901d20fe40dd932483970f2449940e98376024404c896d01d225843b981ca81d3026422f845901d21b7c65940e98a2a06ec1238955036603a41268459003a009422d820709f62caa11ac2350365091e04880990eea072e106896483770264018801d004a00bc3cc87ad12da527408ac1cb022903a6497809908be116c0dd83070fa21eac8b28b8f0122259412380e91909091e4b693910eea18544df8954837703e41e0809902671e6499240e981321b8c36f845f08b61f4445b866507360f2c1e48a5b148228f44da8a5906c608ec13789970ec1026604c801d004a04cc0dd896901d21a244c841cb8b420ce44a841bb92d203a404c801d004a0cdc099c09b013e1314af141158b4a24aa07cc4c7003a00ac01284bd005e116c81d8f2d0cd5026604c896901f20454499821f073d045608a80f90c620b6409982a7126504ce08a80f90c620b6400e829f21f9045608a8365047e0b6491e411581f225a404c811505fa0e7a08ac133068606ec08a83d706ca02644b480e90f6e100c07c8631047e0b6401284bd05860ee406441bb81f218c416c83ab126504ce1b2823f05b209ca08ac09901f20454263845f062608843739466822b0dcc1b2823f05b2462207cc099098e0cac3288655076e03e41b992b481f30264263832b12d203a4099865105fa1edc1db839503760c9c1db82d920b225a404c84c70656194417e80f902660eec1b280e90f6e100c32a85e3065e04543b4823f08be116400e845d004a091c1bf83390ec61afc5c990df0dca021424a83a30396014c6ca907087770c0c182805f037641ea1dbc365013225a40748133098e0cac32882fd0f6e100c3df832f022a1da411f82d9004a0e6c1238763076e0eec1ec830506fe259449d891f123624921ddc45f08ba0c0ca8743b799fe09ca0e5c98715322c0457681cb15d10cae099811506ca08fc16c802506560edc1a1833f06e6091c49983b985b20eac15083d9030e06c21dbc365047e0b6408a8272875700741dd80b705410cae08a82d9053e24ca0ddc32b122904ce1b2823f05b248f408ac115043e24ca08ac96903760454099432f8dea1bdc3db4133840225144ac895d0d9642a4468851f10f204ca0ddc20112d202644ac81150d9603a42638031003a009425e802f0cd625743ce87a321522594a4e92c1113e0cbc47d81ba86ff08fc2638025097a091c9cc837e864f25a40748099064d0e8e5ce8b5b133e2ac40e58b40873f256431b896086ef03cc8454365813212f426381150cdd026604c896884830d0ca1441cb81da15ca099c93b043624ca04cc0e90d12026207cc6cf0d862ad204cc1cb026603e43af80e9098a026422887b8813303e4099894507d2072c04c891f01d21da43d7855f12ca25349f788f912264ce20e5c0f908be116c3e883070ebe131c00e8025097a25744a48991013a072c120837f0ce9090622e8025097a24ac12083618b4e25420e5c45b0df6254423d8e40826703e438980e90ed20c1c018801d004a00bc1bc87b10f662594a4e86c30dfe23e448985a507e224ac49b87390b42254207cc0e906c20d9407480f912da1e7c0998945036e00c400e8025005e52740e18adf1255026622c845b013104ce018801d004a00bc0e54099813212da07cc96d01d2116422d879b0f3e199407c84b701320214018801d004a00bc4b28945293a24dc48f836910f606ec1cd83a9120624cc49d914904360dcc19280e1026503e633280e90f3600740128991013a25944a2893710f60e6c1d583a91266249449d821b01f10d9625e8025220e19944b641cb928a52740e5891e86c31e844b6433988ba116c092854885fb131c22f845905fa1b6410f8c90862729a41898a60866f0c9c4c842d9866e116c22f87d10f160ce416c89328673131c25e866e866f25a4074833712ca0ce44c886950a010ce600e802506c10cde4b4833901d224bc16286fd0d861a2c3df87b70b8e0cdc4c8808514ad0ce60748365067225921b2c01d004a1ec4280899106c329e404f433981d21da449782c50d86532447c891312660ba416d8961126e08dc4ee8a5712da02143d193c913210cde11b8239126e199c4ae432b87520e8454a43278b8e4f2217ec45f08b22a42118c0391975052e118814a85f7126443542eb807a5052171c18b1bad0b76363941084df1b54195425da3f63b62125c04308d1045e2728dd081ef045c07b4231a6ce22e2106c6d70d310206272808081d3))) (q (ReplayFast.packedGroup 6 0x223c4528da52535116e74184f11d5d004e0098471002646140c983ed02963ab475581691d05004e80f83cd0026116c1c681930c6211741c492cd2015117622e905880270f341c6819302d60fb47bf8013203212f4806451ba71647c2009c06f08aa443c05c851b0a3a07d428f804501aa004c40c89a68a3f05a47dd451d9ffa05a615681688a3741647de82ad0ce513c62788eb70a03115403783e489e3125c14991cf2612131c2f195c11d2d131e24b92ca898b5654ac1873f0fae1662228c4d32b7905a61c481a324721fdc40a883d08a205a225ec37f229d11ee2f190d888bf19fc816445da01e2fc483e445b87da3dfa22cc497202d115e51388a288a3003414043ed82960fb48fd8eb122da115400a8061252e3adc887936910923a5c7568ea9071203540fa804507150fb61f183ec87e3007465a43ed89d60f348f6934f032e0aa4887838d02d6064c1f480f32032403c7df8621071203545d443e989d24ac4038804b23da032c05c81b10686046c28e43e78e560e5a1f1c471079b052c75a4365803a453427480a908e62e6c2fd8c190b0614920a5d01f00d2134c24d8365029600ec1e683e31e4a4c8c90689ab0fe21fa43f6825104ae1f34860888d12164d54046811107ce34ec7bf43e79bb2377416280bd06610f8e80f83cd00d211541f18f7f07cb188496343e3a03e052c1e68ddf04020d9424d8085033213ac86a916d057a01e431083e5221a0a3c80983e3205a1a2c76282f5224a06c21f2c6310402113c25b95a1202d0f8e33c8733100623321e9cf7704ee3de21e8c6f92c610f3e14793ea879b40ac1e6814b0076407c269849b079e3c947bf8a6b13561fa41dcd0c1111a0ee495d43cf879a0d9480f8f252aae18440e543cd879a40ac8ef8364879b40ac0a5803b06ca407c14983cd1a42473c31386871a9a1d0c2f182ef202d0f361b28293261213ac04284b70296080480f849b1a42473c3ad87550c160cb42ed95571ec256bc7bb43cb8076229445188a7110a242c2348467011e080c42043c382ea2baa177c49b08d21864441824d07862b4c334943b05dd0ee62d193548297407c1dc814b09a611549738f2486d31d4c8bc414b80a60da41b283cb0cee377c0a5902a87970ee480f849b298a3c92099c3f902650f0e03490c1111a4f4c6d4950886d3405c1dc836506d23c94a8d902a86d30ee41b48365058a407c31883a700a60a3433b8369058a126c0cc91cd1a42178c2ff85f90e8611a471f84f1195e3be21e0c4d308aa387446643b987720d921dfc455259611a431992c687770a2c15e84e904c50ee64248052874f134c24d952d26a6556c66e94590ba21b444538239121620cc1b582ea86cb402c1b2837f074d0ede24d94c487574c2429b818f259e45ba1d3d01f09a62334452836508aa4acc815436586ca402a1cfc41705ad0d961cf901f06ca095401d819928b219dc33f8ddf1bf240b21cfc365203e0b6448588a70fbe221441482550076134c24d945909e619dc33f839f2036189c9dd91e6873f16c423484670bc61454a57902c86cb402c80f8365073e0e8e89b8052873f126c1b48f25202e189c6f792330cee19fc1cec5e323ce40b21c1d52d2b6e4d4a198c1f50c420cc4ac3437f8cfa40aa1b4c037007a3c7a1b3c25319110d9605c805286c718840fa89bd105220f431e8bb5041d0d8639e8748840b15f4199857a821f018c26b88a3114e430448580c301824e5c92582b30562043c10242ff85fe0c043e0435d879e52f2121c24310c10ce63a784571b5a132463a43379986331c2318cc486671b945a143278c42580c421431f8ee21ddc63e431386e60884aa1430587920a8a16ec01d16ee41e43b342d989364382067c1b1019d09be25788f284b3478448842498952501a123c3cd140100c61d48030846b45f482f420788761efa0e5d50903772eec5354107820e159c07f41b3893644c208ac6fb1a2503e62da901681df134c94d92f90901026601e8f3e8123228caad40318d9e21e49d18734805f0de48cd821f0fb100ae0219230804b009424c84971ddd0096774849d212900760158025003a0e0c017894d00560c1c04c86e1190a09bc01288fd012100be28a8025036600bc00e80310ade03bc1034031805e0074018855501f203bc28a826f004a06cc048895906ba118c3bb8b2481f3009404c845d08b61c6c48040ef84de0094048831f0056026436f81ba806300bc28a802b004a007411a8578805f09bc00e856b0aa615b4017836706d22682017c099006200bc36f8958805f09bc01580250122026422f8459005e1ddc6598b84805f00ac1838099190a00bc5c44031803a026401880f901de03b42c9897081f300c400e809901f22684075859313ad03e6137802501221ddc07c802b060e02644c08249135103e600e809901d6164c492403180560c1c04c803112ca03e416c8c8481f30094048826f0eee25b2018c9650da209bc00e80990e0a23ec307897329960e9c16e8593139100be015809908be4daa015c025012200ac04c894512c203e43c689650dae4a4c6424025803a02643cb87a901f100760158945013200c400e8025005e52740e580910e9e04520e5c09903961e3c12341158132096422f845d01221d2c39f8327127604541ce8941060a0efc8a386bf125625b437d8360822b02643a5875308b2) (q (ReplayFast.packedGroup 6 0x3f9a38dc2c5221e13ac38d87590ec703cc7f347598e36443c2758479199e2abc8c88fdf096e0e44350471ba21e3db4557910f23b21fe4485871b1d4a0b643654751961e0f8a3a4c4d30e7b11543904739807201a406a84550c821bf482c473584ba3a22398c0450df91cb637394188e4f011470d47218cfa39a238ed2b31fcd1c6e7e582d91d3d1c5ea7f94f08e233a648fd8f628e0b2cfc8e446ff8d963dba37ec17501aa07d41c487c5164d1bb606a803d0a364b2c0d1943501d65072374c7f7111e369228dc06f0a351b968878fd68dc313a446f41f7808e01bc22a91d90fee1fe444287c311224e9c23481f503ee30849bb46dd8a7244e2048c03d00d211549659485258e11a4860863301211b6e1c4838b0fed1b4e23c80e28d9b066c1c4817102c91b2e01e8d4923b250d423487f90da2242c4488367272d1b2602994d31f45104687989cd08211b1e1c488de8d6f534c82146b59d163a1413b8e888d673a1c0798eca8d3716c4a734383807a3374a2c825507051a56225855f188519ce74494f71ecd196e7ed94f71da9019e011807300ce08a231bc0f3211d183e01e9524870700f424d84d328b208e41c145738026038c307863700a6182c32d8f390ce615cc78246738c1e182c24d84d308aa13a415e85b52622228c446889d2a1218440ce88670c7316bc30e95f68c6f183c0cc80530c6e3d6c6c58f471e0a189c305849b007616d40d0891128861fec12a8f3910461a1cab48df91e823d7420c8cad03a118de7ad8d8b1e8e182c291857f0b024a548b7862ba08e3c5a307c0530b6a01246c28d89092e134c22a929b114a228c40a8885113a11a423385ef0bd2067494e95652b3a1c5c2d7460d8936182e7a384711cf510962388f46871720540b240ef8c4e479a071c0e301de004c0cd92bb0fee0d8e269956081df004c07180ef00a6443c1b186050b6a0e2c23894cf1d4a1254a7a438b9dbe47ec1c681930c350d8e8878455093601a432d803b0716015ca67852908ee0d8c9f5828f0c1a242cae843638bc6196c04284eb01a600ec24d931106c622921c5d05f26d23f94838838901aa04ee0fa838a81df125c02980490bda5492071c01301de443c31c80e31ff2236c02940e380de11540cc8053027624443fb87fd0ff6430440a882913e6208c451842501c64dbc94e8ea4884b1d44341874f0b7a32ac9168df90bc63f94987907081c7182c2da80e308e2533c77a84952819038e0d085b5084a038c025860f1dc5038e02295050abe07440e980e31c35183e76895a311ea05ec76a44259d3e3f4c7f484250096541454f8fda884b10947e9413b893600ec808812f1fca46e4a6740ef81de04ec31b862b0ac2183a315c1990c0a0fa46b083f11dbd04ee0098053221e126c034862b0ce63fe486393690fbe04ec83e46738ac219aa315c01300a603bc887862b208e3fe2315c013033218ac335d0471ed918ae30687dd111a5424308862709a613a42da862b0cee4e6433583f10ebe4afc7f240ef8026014c22a84eb092e443c07786950ce61a6c7da4673a6de19ca350c38918711a6e02483b522da43549b48ea700c2065c83e81f502f603541c491c08d2b125c27586950d3303cc7da46958ce60fa4a7a8f6c8ce753d47524669902a4a72077c5b501dd199e20a81388cb700ec6224639892e471a09dc7e1027518de7798471211d18ae24d94750c19187e2698497009254b230dd05f102641c230cc5b51025157e2af906d08324162307d36f1d211836034849b05b2431c7eb4575810a125c23085bd09a613ac94d8d15114a228c0948885111a50d49aa85150a7a12dc2ba460b9da211c482f40e581ca3eb2077c03b00d2126c2698d1501de4a6c09788a51146229c442888d12165494a1a9355011e17bcaf346059d2217d62388fa28be301a424d84d3007a4a6c0778d15114a228c0978885111a50d42348ac308fd17567c391fb205d169e161866c8b4716d4635433185fe0cc22d0c46122ea113c25b8c568b3b0af41e8447d8de21bcc23e45738936471a2b4c12f2021158e00c92d08ac30a4c798455f882a2e0210cc5b504310396072940c884b19fc7f442f1a51a00ca111c04b25a9004e009901e80a312cc028822285770aec17882f5084a0a92111c53102a211d40518d250442041200ec01d0445155600e8dec8a870074a72453f803a46b2093c01d024d08f600e823c8a4b00749ed4523803a43d228fc01d2af5147600e921e89e30074a2044cf803a1c7222ec01d0cb50f8e00e84ce80670074019401387c6004a22cc4b317150e7620282dc80270e74009845924f6405a22cc39d0026117480384590cfa134c25ecc612735117631884eb01e6400481a867d1ee9116e33e956c88a31d6c1dfc4d320024e744e18dad0cee14542d894a6873b405c00983bf2056402c3138043092e37bc33f87c70cee0e721f6c67f082e31321e9c29d0ca50f36a2791e8877f125c4c483cc8027004c792414b903a498a009c3ed0296004c1df83d308e23ac21e9c057252e2124887847109a611547418e971d523adc0378d4e877f004c1f6814b203e4da4424910f08aa134c22d936f08ba0f4c03784bd092e13c413b8fb908a2011c1df44f19f7a353c02944bd9f7e353c7ff43d39ef23dcc24b83d288bb115480c8f811f8a400c24b806f03ea011c06a87c30fee) (ReplayFast.packedGroup 6 0x42424b804308b60244ab690350f8e19dc2f18623077e1ad63ad83d38c4e0f4a311c4eb0d31128e1d9954f0821072e01f845a8213188c26984790946072c029905f1f460104084932309d21fa43f5889d114a1ad436980128dcb44ec838824d1c3d1b4e27485b526261c0c33b867f211e424431391e70a261d7ca4546b59dbe2aa40cb898311e23f92198c6792681072e251862309a6014c02084710d6a381c7058f971da2072c83585230b0215fc94a916f13263f5a0e5c0690936382402084d308aa4c8c3f887e90fda072c90687cd111a242c11c825726aa023408883308d6b11c4294804109a611e408493230c0a35846af87e9217e1ad477985230b0215fc94a916f08de3a9424a929d135655b400986b78b6619dc47b8ef48d6b4c8c3f885290082116c24a846f0bc656b234dc61d07c519ce126920c8cb7134c24d803708b5128e311809108f215cc78280531b16361c79c8f47015213a4a008e7b0076128c7ad8627243616fc29485810afe1cdc94a916f0e723c5a311c0530c464c8c3f490c10a01188e02980910c163ce416c8cdb0fb917961538cec8a0301bc8f843af8cf20cd62d98de686030a9c2f24223812239ea10cc69b0025024610c8849015611e404880ab08f206242b940918ae608641c68223221e13ac23c93690122126c76184971e42188c74f421989d611e4048821912f6088ea7480908433024424b8495015611e41808aaf002606642b9947d08e2088c19a92451f4641c40b58218844738cc111433581220c045578471092e423c24b8fa30cfa11e4009806f230d0c060488497093653e209dc9bd2269038e3fe82ad1b95035ea7d8fa2812302441d7809101ae038c09d947d20b205c419a413b836e1b4a048c0d708f2004c0488501060213ac32d8069031229f401a8015236a3dec9b480d508aa11e48b686731f363e1c1c4813a8ce706248da8aaf0b4318c42d0465b831229f400a91b51ef64da4557916d0d69188e0ba830d178a51b419283710b7e07c2280c50108f23dec0094501812213ac180847900262abc07180d70c621acc01c806901aa062435d850128fa188c6ff8f91268e13a406586378b7e1762311c63109a613ac22a80f322aa3e0a280c09101c641640ba80d7066b134c22a88688603140406b409188f2004c048818901ae18c4071910f09a613ac22a830114fa3dec8da801522da3da41938f6286033d947bd80f31fa5024623c801303122abc06b910f06024da47bd91b5066a01bc31884d308aa02448f8871d0fed0cd674e8e9f04ee3a6206bc0d7036e02ac23c857310920cd406b81b708f202ac2b980e30d6e41aa19ac0d7066a0ebe23c81b7015621242b9433581ae06dc23c80ab0ae6038c275833501720aca19ac0e301ae06dc23c80ab0ae651f482c910f12221fdc40a819b02e256d47eb40d788f2004c7bd80d68603038c37240d788f2004c06b8189155e038c8878055236a49145428ed31fb241843768f9881af11e400980e309d6035c0fb905906020cd466782b2866b2abc071806f01aa11548f887f71da21bb4393902e8603038c0fb9059221e333c7ec41f7a6d24c1483e40d788f2004c0fb80d685674f9c7cc41f782ea062455784eb08f212dc5e540d788f2004c06b910f01c63f5c53e9305002a45b47b740d7a21e038c23c801303ee01bc8f887f7107a0e2403791f119d61fe4001830101ae242c448808f24964ddc11c836b0de204d4403880d22c60cd458586130566096c311919e83ef2abc74d93051d4d038e31b867d03ee0ebc07184d309ea22ac4f988a510de20f44de847108f202ac2b9947d0cfa004ca7b8ed908f202ac2b9801302da19f402b871a875f038c26986370cfa13d445589f3114a07dc437883d137a11e488780ab0ae651f47ef8479002602ac2b980570cfa0eba071c4d30c6e19f427a88a3218222ac4f988a510de20f44de81f701c619cc042947d00aa19f423c8013058a443c488865b075f105470f8171075d19ce33981f70c6e134c33e84f5114a205423c929d002519ce0fb863709a619f427a88a5137a20f443788ab13e6228c86080e30ce6443c27586ff1fa23f9237fc63708f207dc009910f09a619f427a88a321822444adf8f688ce718c423c8013058a443c27586ff28fa19f423c8013058a443c0b689110e7a196e31884eb0cb603cc339473d80aa19f438dc4151c3e0ebe12690d90712178c9ad8a47075d1bfe74f891101e63a0231bc47903ee004c37f863701c651f435b907d082a51f483e806908f2004caeb812f185205ec3f188230b6a075237fc63701c61adc2388ef28d6f015c92286010532189c8dd40e388f207dc071463783ee1b4c16284eb0d6e02e431b46b783ee1adc37f86d31f6a3e8c0fb847900261c6ca79955a8e3719fc14c8d4d1f6d1bfe35b81f70da60b148878f6d221e13ac05c87628d6f11e40fb91c7002507de269873d03ed19060ba851a83ef3dec0c4864100aa51f49228a8520fa07dc0b48fa483ef1bfc0c48641248a015454280d503ee3ed2320c6ff01aa2abc16284eb0e361adc54280f3006a3b8432090428d6f1c6c37f80d5155e1d6477086b71f491d6602387590c821b2c7c6475983ee3a4a38dc6ff03122abc2758479199e0b1425b805304ea2f2c5fb817504aa3b6237fc189155e443c38d820100aa49145428ea70dfe)))) (q (q (ReplayFast.packedGroup 6 0x43c24d80e709a611540d98203021e039c04886212212228c466823b8cf23d72101c4790026080c16286bb011e02440898f04844700f42ba41b3a5660552089c0cb21aa1a2c22185cb2172378413489e8821f024404784790026080c0878495193a454c0d9410f821e039c1b18154821f080c048822308e24dea073c35b092e044c01e823b011e080410182c5074e19dc17784c708d250d40488d8f1b1a039c7af85b3021e4a6a073c49702aa1b440478201007a0e9c03784d308aa11e43b4857507721f74a85939706d61a0498c88eb0f86202c073825085df00f40478627051a35348e693e90bc61d0c177411381223d6c0478203239a178c1ad8497047611e40098091259611942348515008e4fa48e681130bf217fc2df839f026e055c195439f9a86042c736435b8122023c1ad84511e910d6e101808f0122493c7a3423b840611e4009808f01220d6c14681231e09080e0488f3908f2142404884eb278e080c6be80911eb6080c04782010476126c365850901223d1a11dc39f079608ec45143cb811e0244aad80dd0ae508ee8f78203840618c4284809109d60f2a101c23b04050e0e077906c847708ec27580910a1210dc0478f4701ba0e0c2b9c71f01df1a0c077423b8446017c11d45418b7e2bfc5b4852d0e9e1d5418c88570aed14262a08509093602443a48f388a8311841cf4509811e0244228d1371eb510de3698f4887973c1412bc0f31e8d08ee0488f05011e11e400980911b1621c20d9c4eb08f206ca101c0911e71069e00c93fe834b16d444e819d0c7255920aac4d30fee223c45292b6821b11c46a38df91d29042694a916e811f13ac228808508f2043425b849b02aa15cc0848091036e014c7a3808f1e0a01a46c582c50d7611542df898318aa3c5c2d983cb1eba556c221867721aa4d1c0658de113d24c0c1c090410f7e16542be410d82aa024408680bd08a2014c01d8069093611e42b9810909a614a42df91f103461fe4980889102524d5429e8577034a062c6ed8437279607ac4e687da834b02f47a0841107863c5a086c15501223c1423c81550ae604242288053007602446c58069010a0b1435d84eb08aa14a44c185bf1e2e45b49a380cb002a4c0c5cd8a510dfa034a047c03b00d2126c2698455259611a408690c1111a0bfc1dc90cd257650ac94d81a7034a1bc411d88a71216023c3b0825723a5043624d803b259611a4a1a86d100d211543ee88a32a16023c94d825704061ba43e1810d01ce1424ad2445182aa02442288e7b0212024424b847902aa15cc230937b23f6260c9798f1725e2120606a864088a305541cfc0910c1506ee24b84d30fd21fb4446890b110e50acb0d950b2866092c11c836b0ba21b44419415580a60554a5c815508f2004c1cf81bb27a90fee7fc82331fbd06ee0dd849709a601a423f84550fd21fb448588872c36542ca19824b04ae080c08885070bde2104ad2439f821205549ea8497131249ec77987ed0fd6221c452943304964a6caad85150bc61ada0aac15500a50b660c58db084a3043409a415588f20554009825105230104928425182aa0424148825105b2126c23c8013008252b216cc471033211e400984d30c0a358427482bd0d0e148c96485810afe1d7c2da9295257e45bc7524291821205541288479002611c414880d91de50a46269845525ca4c8a128c4790026134c2758fa323f6324c02085b51355055602080af0fda242c3f482d909a655b433b89ab0fe60a440aa8109073e01a4906808d04ae094444684d326aa50ac0db8540873f0b1435d84711ac237e42d98ef485b30a4424a849b02aa010405787f1105a27bc23885bf0a523a9439b846f1db2178c987429182aa0104084839f09a602bcab687e90cee430444682d9012213ac23c937b096e3b7c6058069241a0a44126907107f61a821cfc155021213ac23c8495192647ec251939f1f4505560848155073e11440348041015e1fb4485808d09a61fa4446847f0902483412882570fe606dc4d585418222134c22a88a10bae184c46c8a0b21dd114602080af0fd211542388e0f1de50e7e020809109a613ac991956d0fd21d5c860888d21220b647d1937b22da378476f80610ce50b662698da513550556084849509360554269845505b201bc4f784711de6353c75242d98c0a14a40e48b9a82ab3b7c8fd8fa313064e7a084c09102aa3ce408480528467125c228410984660554084849709a60efc3a78e5b20d908ce08484971196055423084eb206a0aca0aac05308f2188c2b98109092e024402482330cee19fc0aa85411cf63d7416c87df110a0e7a2a0c4970d3a0d6a0aac2330cfe19dc0848049092e1a7423c86230ae602441ad8f5d02aa3c14965839f88ce11a428a85e311ed05566c5869d00be48dc0aa84410b8a35340f8818b05390d6e0488f5a8467042424b869d0c4602441c182331cf5093e126839e84670424aad88a321824764084955b1146227445589f3114a20f440a84d3092e01249a985150c3e17bc2f4869d00be11e43118573012213ac3698d8b1b123c1491b807109d21bb41ad8aa9220e3d742d98197055207d42d682d10502141c2a0824f04651bb63a785c528e2167c2cb8f1702d612fc06a92a315511b4e0798f0686cf4f543f6890b0fd2223424b939d0f8e1b44269804308b60d9cb0d462389a6) (q (ReplayFast.packedGroup 6 0x19f47684111811e024402e80dd08f20444058816b037605bc009914d0a6e45bc56693e50b7e05342fd832b191906ee028842301b9044608880dd08a24b7c0dd81e708f2023c18e8b690025079e0b780dc8377014406e84d31d3619f425e411181ba0444058813502ee41f2088c11100a20374047813525be0afc7534135812244dc047411181ba11e4009816f08a1035e06e803700d2126c047820109a611543f487ed0fd6430444682ff12162294866847d146e13d416481e6812308640dd80dd0122126c26987e9111a4d5403480370fda242c0468111146e0daca15823908aa035c0708135100e458c30985d710cd035e048849b09a603743f588a509e6035c01b8a0b1fc90866048849b236606ee0488a6b01b9035e06e903501ba035c93d83b881af037406b860902d6024401b849b09a611e40dd88a505f6086494d40d78122126c06e808f0402134c06b82c504a206ec3ef888f05f6586ca85935528560dac11c811104b605cc12c41bb8446037206bc0d7012203740dd82238fd64f520ddc49b01ba023c10084d30fbe223c17d961b2a164d54a15811106d608e411190590376096c9fb8259a1de20e2111c0dd011e08041b340d781ae03749eb8091011e11e415e8223111622143f382fb2c36004c12685cc844703749eb82bd09d20244162825102d600dc0478201074e19dc144839b00be126ca1982850a2a088c94d85b1261a08ce9cc82628447024406e94dd07f5035e06e82330122023c10084eb06ce0aca048c09101ba40d406e849700a2134c12c80d700ca3bca06bc04309d6088c06b425984b2125c06e83bf0eaa1d0c318805f00a2023c34391cd0bf238fc7484259892e03741df874f04660144275847904b23a1c82c906d0a46161425b912d0b6634a212cc49701ba0efc3a780512002095e33f8ef484a30374047820103764d42111c45b0d65035e0798e9281233b7c028c47100a20374111808f04d618c404884eb08f2035c128816b044e05dc95542278512327a06bc0dd0446014493d809109d611e406b825104b2095c11392aa84b3094406e822300a249ec221425181ae014416281ad01ba088c93d808f04d6013c269847904a2004c8e480b10fd2430486682a91c66442c17a8677290e45a212bc05100de023c13582892a56173433b82a9290e4ca2128c0d704b203720a4d0c11221035e1ad80518292023c02880d68293095c0a4825120bd095e0a482230c6213ac110d05f01e63e5a0a4c0dd0446134c00280d707820524177816b01ba088c33e9001011e08841388e3304ae3e8a1e0c2ef01ba11e41e042ef81ba088c33e9001010a023c26981cb092a0bbcafe91e30c090bbe06b80dd044619f480084d30396125404784790026478c058867d0fe227cc33182ef0a6211ec23a42ef9f46388c03886e4844312cc298921505de11d4110856288a302c406e40d788e2114482f822301ba134c00280d688a3094406b444388f24f1400943b989a6125c1dc44378e662d2a0e5c67d22d1035e111808f009e037426984790396125c06b905f1fca004c01f85b50e05072e06e84d30772417c0e58fe4877318c4275804301e6116c65740d7892a125c06b422388e2037411191fb07724f5c84743b9811e11641dc808f051a09ac04886270d0e528c21b83cb195910de0478627051a1a1ca5180dd08f20e7c1e0c16f00250ee6047826b01ba11e41ad83c107720f2e2968a7687830374047828d0c4e1a1ca51835b08f20e7c1dcc25900250e7e146826b009e04dc8e4834524750d6e04891fb26f6125c7d1422388e2088a177c53102a2040a132c6510cee45a2111c223211e088c02f808f009e11e482f862704ca3e8c177801306b641c40ab839f1fca06142a086dd2bf50e7e06e817f23c50d6e719875b0316043c2ff85f9191a1332177c479011e09947d1905f16be0372132c6271c6621c429180130b0215fca2285b5021e186a12bcb6d04da09944f488528447088c128d03501b9088e2758223092e017c06e808f08f208cc1df874f04a2382c7cb905920da02a443884e90a46189c009844b0a8616342af817d28ed094624b80dd077e1d3c02f808f08f2094400982571f6e399443842578cfe4002128c1b7092e03741198091195a46cc9a842238d32423a073c73f24e1037607380910446118406e806f0c1a469a06ec091011e039c0db819901ba088c7ad805d1e0a362c1b284952622228c3109108844702442758479278e039c8e380911e8e094417782570cf2039c048847926f63d7473d85b50445095e177825101224dec12b42ef81ba039c0478201012213ac78384371e9247ec2da85f11cf9095e04883c11cf509460488f0501ba02442758256840714dc6469211243506ce29b85551bf9037607381b7011e0244313820301ba4734077810f0abe112c0d986770ca216d40d08c472352163c79c91dd0cfe3d2a101c62701ce023c04880dd239a03bc0d986770ca2080c77d867f1e11080e06e91cd036e03bc313810f0896157c05484e90a46150c2c682030b6a329a0d9c08f012203748e680e701de189c087855f09d611e40d985b5033a493410181d1104622a49e384f88407189c06e810f036e32b20d9c08f0c4e024406e810f239a039c2da81b309f24a6c30641b3833a22944568815104a4a747868b3b1e1d043e14b864281cf) (ReplayFast.packedGroup 6 0x205499641099d660f0c7e04003811e1a1c00384790c4e000c146815502123c0c05482bd09d24b246a684f100a24732084c007011e000c0aa8d83051a1a1c23c86272ad2353483d8f5902123c8c20c8149034216dc40f937103a104268e682c50d7604dc2df8109044647f20aac08f0d0e189cab48155000e023c00182c50d761a1c8e693e90bf217fc3a18e3f1f5d0556003907b011e000c9278155000e14045d687f70fd620549a8932d20290556047924f058a1aec00384790b7e47340aa8c930212178c0f392491dba37cc7f141e782d605cc6df91fc82ab04dc0ab839f0df61502001c08f0d0e189cab48002819f16dcabf4091808200fc7e74003800e41ec0aa8bad012211e404782c50d76001c83d86870c4e000c1dc82bd09d2555c8fd852305f64e64964839503ce1634328805110c20d4c1a080ce87733df47c48041276e4cb217dc687057a13a496485230152189c17d80ef0ca20b742c4840508ee005485541e7a0f612dc6498389194905560478479059a1044003907b03ce001c83d845500de0554003907b02ee000a166c68701520af4274955701964d1c964886101de13c2001c51b144e000c8e141e79e060e8c7b541559e5e1cc478a408f82aa02e4047809082ab001c8338053011e0ee4048800708f20554a82829b00ae09d406e8c93096e33520aac007059a0ee4047809102aa0efc291858108f241ec1cb83e904aa079c0c78275071232540b8902483cf0ee40f343e98a4616041cb907b1aba356c1f8838904ea03741e0cc93096e33821dfc4551d1e01a401d88f5221e0efc83d4155811e0ee4048800708f23dec0aa43bf8dfa3daa1dcc2cd011e001c0488faf076f2abc1f442cd86b6001c1db80dd04ea02f416681af03462f62166c3b7011e189c23c85bf000e042411180910772037403784db059a19dca4143b9aa2245e432791a4876f023c1db8d4501210ede003808f20f63d5402581a3016e05ac36d92ba86d32abc7aa42cd859a0da41d3c29b29450da6003836782d241ea166c0071e8a136c0038f2f1cf200ec12a84992431088e0b581891cf22bac78a420b897e2c4c338408f84460d6c105800708e242241b7808e8447088c10585230afe11e42748aa9035215240cb800702ae0b3428f854110e223c46df42cd9306001cb0a42238416088c00384712111088e1ad8007059a088c166804324a2023a166c20b06ce001c02980ab00e2147c166907b26e24d443f490bf16a64092177c5230b0203bc34185f90bfe38fa166c5230b0215fc313875b052e043c6a68655288a0bbc166436786b64c8c3f788230fd242fc1008043041602ac0039025214a4a7442c80d11fe642845dc8363853a3532111c36f1ef9082e0039067000e3bb41b18367040211e412a827517da088c03480070a52082c1b48a370fbe1fac8b8817302de3f021b4c069000e12542378e4f1c9640947f985f70bfa323488a8368841714a44f7917b092a178c3278a370fbe1fac4149171041605ac18591790ada58421b1c367000e0d8c8fb8eec86c7001c776806906ce010400384790b7e04241b185290e6e41ec1d384951f5a1f7c3f58e48874f001c294811508de17dc2fe8e4b1fe632346f983698a463eba1b3c0071dda001c23c836906ce118424c84b7204a52347f9816f24922f2c2f1819101de1a521b4c3670b7e0da424c80071fe605cca8a85150e6e41ec1d1c38927c50da62df849900d218c4070852d15fe2da40a68adb0eaa0c0c1958c8d27aa1af4919939d0b9e1fa412986d1111a4b042f988cf09050d9e1d18363800e4222084c5bf0a5a2bfc5b4814d15b60cac3a1874f060615fc20e857d021212da108c25528921f2c10887f8830f061c920435b800e419a17dc68709d20af496486272732148caab8051048621845bb83530682378406740e381c65122108c1df04210bbe2748976859b0d1437a8e55276a519467e42bf925a257c1668942850b3894337426380a22dda12cc67725b509462e389d48473460482c4219843241ea111c4b728f508662af90292011079e003845500a6419c7768ff3204a0954022806903ea04bc06a95390421055625b8c9301ba47d209ad3cf00650376776917d20cd035e8be8f388123001c7aa408f800e3eba028c34d10c22022003c479011e024406e800700a2196c04180d70222004c01b849b2959035e06e8007006e035c0f381550122037400380510cb6020c0478219026a19e47b681131ff5086606e8479002605bc06e800700a2134c22a92e522e105560aa81e781ba05cc06e8007006e134c9ab415581ba001c028865b1fad035e06b80ae822306140a6805d0a6e14e450b85bf065644f42aa8c9a80a304440288091011e11e406e8007093637ac26984f30b62017c72e8e03043104d606e83b7000d04460f3805181ba001c01b849b0122023c2698051141626aa028d1371ff1001e047809129a2014409a80dd000e48d409a4051811e0244088924f026a02f406e8bb300de014426984791aca08e427985b102aa3a9c70191a70025055609a822302a908e609a806f114643048f842238fd64b7c06e41e781224934047413580a23a44048813502220b14041808f00a211e40f388a5273619e477a811304334c4400941e786c604d20ddc5bd06d1044602881110fd622949cd81bb026b014409a8ef28377))) (q (ReplayFast.packedGroup 6 0x59c01d8373026e490c49682551c1238147cb8df303810dce6d58e0b00c6483a09bc57f0b02135401d8a6b026e26ac3f480ef0b664304a428fb685831394054863100be189cab98153058212549ba8c1f093a148c2bf8581007629ac3f8882d0672480c2f192951a46417a19cc66126750b0626a81670a4615fc2c095730076189cab68677026e09ce35a8650826f18c402f85e3252a04dc12a905e82cf13543138a6b272a270c3f487ed0cee16c42d990bf12160bcc19c906d20fe3eb40bb8009243a059a0bfd29511d9054ea3195711806054c24a8a6b0fd24304a428fa31f3a27bc1d18f6c82a71394ab886270d0e4e6426a803b0c62017c53589ab0fd216cc86094851f461a447db4137a4164832060c661220d00be01791fb076e0b040bf802f015204dcab980c123f613a4725819d2c2a490c2bf84ad022e398c0a880810a3a09cc1b981530b0e5842160c0c11ea905fe09b80c1005e3d5481284e91552065c8ae9614826f000c0609092819f000c84940c180a600bc8fd83b7019e04dc01780c100e212b4880853d26461fa444e84d50b6a567209bc0cf005e0304ab9863100be01c48fd84e9015204dc99187eb114a12b408b9101010215142a3817f09aa147429583e90582065c0d888f1067e3f0c1398e62858301c485382c124fa4a0c385857c87d316c42de845f09ed0d8666080c882ff01c425691010a8e151408b863100be13a4554915d02ae05fc88380a3032e0aa412691050cfe23c47fd4137819e00bc06091fb201613a48fd8aa922ba065c4788fd6819f033c01780c12ae618c402f807123f602a479c84d50b6a06749218581095a045c88080810fae14f4ace934511863c5c4128e63167609cc0a78f40819f03040178f252ae618c402f807123f613a40548627220e12b408b836128ba480414e8661264d0306067801305f604dc024800301824c8c3f487ef217e208c2da90a5253a570c0688fed177241d2060c0c1005d04de001802f019e004c7a793230fd622943f490bf0c62017c27480a90c4e420c720921b253a4c442c0857f1fda12548f940cf805e01c427480031552441c0cb82a9019e012417d88f12b623fb41d99074819f11c484140c1800647ec832402f805e0304025950520f64dbc7d7816920cd03060178faf019e030401791e51ea9033e0178451211103060178137204900be09b842526de012c01795051efe3e5c30c8f9c805f125c1f48425014e012c9b781372a0a06bc017805303360304067447d9042207c40a90c113f5030602484d70c62017c27280770c4e11f424a945d2202122c30b853d090622f446188bf10521ffc45493ab01824c4c00586770592465c901447da622549445285e3110a03bc233855f0896145425e40cf833618c402f905902e216d4513881f1146033c0e8931327f611f483644bd895a0cda017c13707d210940d7804b2a0a4dbc318805f00ee12f42d885b3205a12b43418d4d01de1d3c0a2802f013d12f69b7900b034612cc45184d709ee19fc81685bd17c512ce86082ad2755129e2569100892f17d4212804b26de04dca828471202e417c838819b02e216d4513881f1675120e26b81a10b6a16b2212c3e9026e109424184971efe01dca0487e90fd6227445284d50b6a4c44ace84950a7a440224bc4251e09120e2fa8425890610948f2849689470bcc24dc6772ad9125e24183e9026e068c47884591f85120e1f481370c4e06bc792819b0b6a249c5f1914b0b0e2efc0b684591e2d11f620484950cee1d3c232c5bd02891096212846509ae014c0cd8041214a05bc00491da88cb11941f48137202e068c945847591e23f0a232c13708e23c7a22cc0770e0d11461f48077095a440438484a68887068449443e98006424c1f481370006004c2218fab00a6419415684511a8a3d3a228d3230fd243040cd93aa8887000c1f481370026419430c907487d3000c849813700063eac601800326de004c65690751e9e0fa405843fb81de426a1f4c7e9077f42fc3664137955e04da0aacf9f20b605a48374137826e055425684a31eaa0d067d781a32c29055609b863100be0d840aa81370c62017c03b8471095a045c20891010a8e15140bf8f0503ce432c1a08f971f6e16cc33f84d52a8d055609b863100be05541b0c18b09ca16fc2568117091636c20aac47106c20d8c208815527424f543f487eb114a0ee426b85b309ee19fc91f8fd68773289c0bb907e82ab3d0479c8f5d1e2e19fc0ba815486c318c402f81370683139403b86270d0e4e640ab85bf095a045c051910112ea4804ac085470a8a490c901817f0b16399a0bfc4e50916020434185cb140a0d840a2415589ae16cc51393c2826f000c8498003026e11c47a79083000605543ad961f076614549ce93b127ba23c20aac0431f5641941b1909b0cfe0cd2047c30d02fe023a09bc47100063d3c02986870c4e55a400180410682260c83a89891fda02bc0fa8137061a05521a0c00321050c56430866c85f7000c7a7406784d6013c03388fe82470a34091423d82ae4d82111c38919a5079e0b981771ecd055694287f0829308f41394137892a4632084c297062903d67358e8907463a02047c64501e9000e00180b9011e000c149856126de1a1c00384550c4e4c14ab4930920f604247c48e8f1ed600ec03486fc8213001c28081090fee) (q (ReplayFast.packedGroup 6 0xf741ed837122ad00be00f80a724860f9c06b907b005e054c06e82750411054e16286bb038103b606f80328187018c26e93970fea030a06bc05301ae007c01780030c4e054c14d93eb074e190c01a80570cee178c64980ed09aa54b476d40ed8c4e0a6c32185e327d6015c601818d01d9054e06b802f00063b9c0178003003e035c0a9821120ea3eac0b490648423007c29183e7005e000c06b815304ea18c402f8e4120ea41941f8838904aa0f020a9d3050ac20a4c6908013035e4c240c08e8d0346054a06bc0d700a506ae0ba8bc682cf4c449e0932c81af007c47a801f005e035c318805f0382029c92183e71db23b441c486191d6a445c0c48bc702ea3a9206bc01f11ea035a076cccf02ce1274076817e82cf3f94823901681db09546bc40d78c4e139400f863100be070406b80a72486288c2bf858101da125424e81671c2a41c40b4905e81db007c05392430c4e00bc318805f0382035c1f384e5144600ec13a857f0b0203b411181ab0d92015c94a847701de160c1084223803e00ec06b80ed04aa00bc318805f038209d4053924307ce35e42f180ef044606ac2df821184aa534c7db85b30712338a0d5d4d31f3903b6318805f03823e5ca4281a30fee2214076957d20bd03b682984690b66178c1c140d7803e029c92183e72ae600bc318805f038209d42bf858101ae125424e8e15046a03b206bc01f2afa035c00f802f0c62017c0e082750356388410841ab81ae007c053924307ce55cc017863100be070413a84e504220954111919120a206240d580cb17e613c490e8c010b7e4c0c33f8bf903e22ff43b7877506fa193467342238896088c809902d0712105c66f42238b6a157c66f8a630cfe4872108d05920da13542d981f5071213cc452883d2b520a0206bc01f005e029c92183e70c62017c0e0827501ae41c411a820987122fca06bc0ef0bc600ec318805f0382035c6bc84692322445c8be82391106065c7eb80d502ea42fc0b141c1814e490c27286270d0e0a4c69093991a9a480430b8dfa8303411c7f6417f9fae53d480541539dae44b465b413d80c6469a09bc1691d2104ae1ca94b70725021e4168805010d04363b5921c81db2fcc5fb849d24d1039601d8fa320be3f94031821081af00ec24e8d7922fa54948054083827a040a00fc053003e000c849801f1eaa007c01780e51806037413a80d701da300c2728627144604341a38349010653041618bee821b24b4921857f0b021d6c5ff8c030082189c94a846d01de194433b810d02e658ac6d78fd4821b2fb40598bc10fd20f1c2c3810d17ea1e245fc40ed808202bc017801f0082039460180dd01ae1d6c31387f1105a04ac18380ec8257148c2bf85812ae605fa086ca271f650396072801f20f600bc7768faf02ee068c36d948481cb007c020802f01ae518c06e9463003e41ec1b194630a4615fc2c09573003e392c83390a1252a392420b80e504b21fc2076d3bb0ca1035e00f9089003e3d5401780d7003e3bb206bc01f26461fa4860810d005e007c0958e4f1c96139431380a900fa148c2c080d7092a4dd4a0392010fae151c076961f06c103b62c0827501ba41ec14e83970445035e017801f0256419c99187ed110e242c3f8882d13e603740249433146e024c06b8515001604a433b868304120b5c850830b01da105c7f993f120f504aea3193d50fd24304086d4851f5d007e00f805281cb189c13940d78c4e0bcc0c083d2803f00bc001801f1dce00bc00f8e7b0082007c01780d7021a039476f849513de02bc3f490bf1d22489c75240e580823a448f2923f01ca3ad41d98ea4821b02a427280d7092a122c318805f0c4e4dd490085230b02307c086812b06721942095c495280e01f4245863100be0cccb0f854706c1043605484e501ae1254245863100be189c9ba9201183e043414e83390ca90436020801f005e300ca3180e481af007c01780d7026e010427284d50256126c3ad84d5008218c402f86272732194405789ab0fd216c42d98edf0bfa17dc0868c8d144e05ac2cd41378c4e010426a84a302570104072c0af0fd23a44a0d8ed881af007c01795730a46518c2c0857f01ae1354020863100be3b7c768929501de095cab640d7a8c6135402086272ada1f1c33b85e305e60f4a00fc0d7003e0bea06bc4e5003e18c402f80d7092a12742458f4711da4a3c29485fd0bee005c26f851c81af135400f803b005e0394095813704ea035c5fb84a502a504de09580e5003e300c26a813682a7486477f413780763c147a38f41034652141c493010fee33ac1c5812901a203540b592151e2d04ae00f80e52ae6148c2c0857f0c62017c0bf8f4681cb007c09580e51806114c78292f100c6469c3988f2508223c5a095c01f28c6039606b8f3909aa00ec6bc85e301de3d7433f85b302564d4c07288a51156229c28a800b105227cc485820905ae024c18580ed082e04a478b93f11e81007e00f863100be00bc0018137092a324c4f78e411fda14a423785fd0bee32342918df31f5504de00f8003026e135401d863100be26ac2d990831c82380484d413789aa00ec09b9065246655b42f1867f07f504de26a9571059a26ac2da8012803f00bc0a982c109ca09d409b8495093a122c0e09243003e24b48808255227e0c4482f41c18c62017c37781678afe16040bf8fa2826f) (ReplayFast.packedGroup 6 0x1a1c1468c03239a4e641d88d4d0bfe112413480d6819f18c46028029003e3e2c2728627019e1a0c0778d4d0e9e0cbc2ff8297043e089415f40cf8052007400f8f8b09ca189c06784c701ee48040548af7225a042e4938943127a157c1c4920481ef007c06784c71f1600740148627026a536c07e8c8d0b0219443eb810b01ee01f412c40f7803e007401480cf026a131c7c5862729b603f4646914d07ce194433b8631035e03dc1918a01032a56042d8810d0ebe07140ec855f17be30dc0af8bc883b30bcc0bb81751e15071683d833309f21354451889d0b5e117c0d189c31df904360ca82fb021a41fc0bb817502e23c2a07bc01f003a00a40678135098e3e2c31394db01fa32342c087d70216453436083e70996194427286310dd608241db907b20b241fc658833324ca135418f88ab114627cc44e80f7038a1d7c32f94690b550716104907f20f6139420382a90cc20c5c166822e81ef139416e83f10ad603da07ed2430a462bdc4b38943124e157c41b920502ee0ea41d08921127224f40ca841d03c603f41ca80e1038904d600f84c71f1617fc64692430a462bdc49389671286157c90283a91272089449840cf803e3e2c3138297021e1d6c2ff83db093500a600f84e50c4e1a1c8e69399092d007600f862704e6043c07791cd003a00a419e8347088d01fe1d882348053007c31384c71f16139401487550e86480464684250d7d00a62df827311da007c8e68627021e03bc00e9113061e131c0db8f8b09ca08043288aff2b0207840ec80290d5a1aa429583972876042c2239379069e19d41088a01019e01fc07bc55917c101fe11182cf00fe0fec61583a51871033e5f48c33177a0984631407f8ede30d41d28c40805332344fa8a3f2485007600f8273239a01fc46b8347069e0c3c313810f098e03bc0db8f8b0c6223b42df80290d5a1aa43aa852b072e2bfcac0859701be132c09a8a01003a033c0eb81ef01ee121c2448be1080608741b6830b06e60b1a10ed07f196231b20f7c33307f60db41b9830a826b007c13991cd0c4e043c03f83470b7e235c014875515fe1aa41cb852b0d8203bc0db86310dd608bc1c1840503dd01fe3188c0500fd03de61c8c4318ba108462d407f803e09cc18791cd01de139431385bf00fe086c120821d04262da409a82e1036a0fcc1f881ef264a2ddcaf1407f8b7e09cc00f830f0c4e043c89484c701de18c401486c10d521d54295876715fe165c085807f099606dc117801d279e03dc08f81ee845f08246588bf9185a31c46238c6f06be1c3a085c70b06361baa014c5bf003e189c08784c71f16323492180170052042c117832924fe273c0f7430f803e189c2638f8b09ca194c32b830712624802139c01f1f16139410086270c6217fc1c78273098e12f4146821f044a193c3258c0510fa323492183e107a6257c496893912ce41ec1af86cf0cfe0c3a263c351098d12f66a68273071e007c2ff8f8b092e444c06b8447068e126a06bcf8b067a0dc46469243002e035a139c38f003e17fc7c584e50c4e18c425e828d043e0894327864b180a09cc15fc87d191a490c1e982bf20b112f61c784bd06a2007c7c585ff068e32349218029002e0cfc24b810b11ae489225ec4bd098f139431383552ae64e649d98687058512f63188c05003e17fc251cf8b093732344989242892f007c2ff8f8b09ca189c16293e90d761d0c9008c8d288a10963eb8027242d0e3e00f8f8b0eb6245c1c78427086610940c585bf07e2587c6d8856706ae20fa1c7c01f122e062c3ad82970bfe3e2c2728cf7092e0d441c78c8d2a82511224bc5bf03161d6c39b859b191a0d5cab9848b0ace06d40f7449380ee12b48a84483834606747be445f834606747bc445189ca01dc14084ad010253f2200c2970c4e100432a4393872611443c3878d18f91146627877f18a104261bc810887e31394040848b07e11096ab984e508664122133ca7304ce35b43c78c7e880354f411a40c189ca01f40608c1e8457107442f822a87f70c4485043f391ae090413c90af047e19d21f8c07f25720d621f4c01f07bf013c8ad43dd809e111448c9558826b02a403e81350a450f6e37a86f705f639921e9c93d12720e944b3425989ca03246aa82588783302431d8c14876f277c9c6855901010e4e63c8c770f0631321c1ca010aba15c4932910086e71e3c3c08c5086db30ec62383a118dd0d8e768900b025e3f5a19cc7bb0f7e1d9458b4333805e41ea18fd07b281a4162090c12100650c46848849d1de9033e4b784e503de10140678674858f41b4163921d187d0b1e361831106da1c0447c9163058e31244408c4a858f0b1c1d08c1a86232fcc2108bf4861730f463e83a1189d0bee640831f1ae2313a0e2c92712c6252c48e81c512f104365e38bd317aa04345eb42f3978e2f4c5ea842117910b362498553091d0b0662d876b18bd040e299810285031becab5427389ca55cc5114259860e139499d80cb0cc2474212bc2671901088e111907a847316cc8364235a0760b0c3384223805e41fc2d98c54842312142bb4209ac2652d40e0c3a10752309a0c6c26718f5054e20284010ce1035e0148228805f00bc76c40cf891215f2017c49d20e1007e00f80d7019d007e00f80a724861604313802f031a0a6c0c9875b0c86054c1cc8153067e0fcc8ab83de82a7))))) (q (q (q (ReplayFast.packedGroup 6 0x56c405982a90fd249b485f819702c906d6b12933a831b001c82d415fa3f6417a043c30d0dfa0e240ba8b231036021c40b415b893a270a09ac0431bcd049e697818c82470d6c832410d8dae08aa085d46b10f9042625f82dc81ef12fc6fd40ef8992082a067c49d0c1d006600c80ce81cf160407340ed8a3e21c206bc3c905a9028e296840a812f029c34484e90cca0e7458340738de61a92022c04503bd019e0548c1880bf1bc42f54031a4ba405a00fc355003d00a626a84dd1f51007e1a882c307a1007629f81b4800718c4001801d00be00c43a7801f0172007c89b86310006007402f803101ae007c3ad802909d203dc225810900ce19dc326812700e2071434f910680cf0074318800300be00c40148109003e035c07b909b0146424c832867f024d00a63188003003a017c018875b0e86035c106801f287600a48e6844b00ce193484d8c130b7e305c3ba8c0c80cf18c4001801d00be00c43ad80d7003e00a48e6844b0e8650ec10686270ca6426c033804f00fe134426180730c2a086c10991a30cda0d3c3e886b90a9203bc04b8b6901d903be2df81ee80e7013c0398495024501ce204809f212641947d580610cfe038a033d09b021a048a014c6310006007402f80310e86035ca1d875b0c9201cc0148cd901dd00a63188003003a017c018874301ae50ec324801f0eb6042c014806707960e7a051c4e90c4e0ec49cc887101450426324810881ef13a43138687051a0af41194067803e09ac027828d0d0e035c3188003003a017c01885e300e64c941e28229048a19b40338e2727c203da085c24305be19b206bc0d7003e47343188003003a017c018875b026a193484d810b20e904d6001801d01ae007c8e6863100be00c43ad909b20ea419420b8c088247424c8418f4f09aa396a014c10d0051042e84983ed20c903be43085a681af0074318800300be00c4327864901ae03bc84d906520ea057c67941098c4e13a429182630a2503be00e86310006017c3ad803081af18c4001801d00be00c400f80ef01ad03de7138e3d1baa35fc021952481df193c324944681af007c30085e3003a000c08680d721263b9c841860f203d035e001801d003e180405c80f680bf017c71d40a388960424226407580264072018c0d7006203ba039c34d07f20fd418a4031803e0074085828d052e000c83a803121260844832403181ae007c0858123043e00c40278683085e11042e58157195641ca018c003003a042c00f829720ea089406b8683040218c40398209072a1eec3db856b006101ce06b8683065e042c00f821f0246013c24a809f0146225c03a807306721d942b787b68247035c077801f003a043408582970532000c2f18601044a41d425b8c5d1856420c1d68ca88217353406b40f7821a048c01440d7803e02e4313801f02b6042c09a865101ee01c4274829701ae0074001909b220e355433281d906c221c49ef86f5088e0bea0ecc07101923554054804f06860d5c08d853f042641ca09ac5230b0217e42ff864b1c7d042e00f9137003e056c14b80d70006007484d821d089603dc313906520ea057c2df810b026a10240ab81d901621fc43f689f3110e0b5c12680a3092a078c2f1824b2105042e635810b083a0df43d382ce843b035c0ad8003003e007414b906520ea105c628821d188e1e043b78c4f18a610741ff8208843b16fc00e80032126084630c901e83df055c2bd41e383b202c40f187e9144e3ea20f1c4d504c907660bb81691e01057e33f909282b7000c00e86270cae426c0ad93271a7a07640af893108b9076600f85ff0bf2007400181d88217254c085949682b7189c001801d003e195c84d85ff0bf24c9c0ad80f683b33904646415b82b60bec37b8c8d139611720e2c04f0e09057e6098c150ed6305a0adc04f2a66215c9a5815b244103f637b87250d7e143c2868578819f144406740f78006007400f913701fa189c07b86510cee049e8498f4f1dce2d5c84140fd8172007a07bc01f0bfe17e400e9137096e043410080030c4e18c44a380fd0dee0ffc64683e308ba54c407b8297044a2f6c09340fd81fa10745ed8030826b16cc7a640fd81fa426a093c20920e900c662e8c2b18be310c38987710061043624a8b8b1925042e589845c81fb0b0462e40f798ba316c62c877f2135035e9f4801e80cf007c14682b700cd033e093854880533d3c05f9082803b007c00e804f0c6200a4067834b068e0d2402f81ad0a3e46646d194c1036a0b0c4f040cf81ae00a400e807709ca007c31380f7019e1a0c6a683b1052e0f72067c4e5003a01dc140801f1f16189c067844a81af00a406b810d015203f43a7912d01ee2bdc08540fd803a03f4341810f895a119207ec10d0996029c06b801f003a0f7c01480fc821b189c00f84e51f16007406b8077050248048a580f70b0201dc140857f288a536c027807705024cd422c81952b0103de1f4801c81af139400e80770502007c7c58627019f0a5c08785ff0935007600f8627003a033c06b80f7067a0d1c1838445052e528a07bc01f003a033c06b8f8b09ca080431380f70ed21a0c17780ef1a9a1d3c9cc83b1080217fc1128c8d22521114921837d12c60f4c579893881ef007c00e80cf01ae1394313844b052e528c07b834528ca4eca07bc62701ae112c08785ff052e128a06bc4e50c4e) (q (ReplayFast.packedGroup 6 0x18c8d3902a81870b0405a81e701e6394426a81fd2146030c00f82be81870a5c779803d093a0ab40614259807a16a20fecef31eb607f401e849d00c602bc90687e9059213ba0fecef3272a3d6a0f3c0b50d320b0405a8e5103ce07f48518e5101e6098c12c82be84c7013c15f8077095a116404e8ff920563d6c112c1290b6a110a0fed0a3057e013c249826d095a17140ab8a0700ee045c88083f10a8a10bc0fe41e7816a428c16080b5057e01142278e5103ce03cc112825984b20dfc2da81a104520b3483e42259ca2135415f822506fe014c7ad85b5009226ac24a82290b7a1792112cc7324ba4ebc09ac5b50269079e0f390a283fb31a408741e7955e0afc0298f5b26461fa4114941b20f902d616080f303ce098c05a81fd044a3eda117c19d1d050896079867d0b7a168c7bf41fd89aa03cc22981fd1d2a127439041fd831213542e2867d08a607ec01e849d26a61454310931a83f703cc7484137800e3eaa05ac2c10cfa079c1318271045e03cc022818928f20adc6be81370665007e2e2818900aa02d405384e5003e131435c86ab03fa18b430b85e1255e0a14112835303f62da49e7427181e60a320a2c75309620512131c0f304c63edc13182c103ce03cc13885b50b7a19f46354271955e3dfa131c0f3058219f40f38259955e0a320f3c2c101e6079c13182591e523194784425989aa010c12c4263858203cc0f3867d04c609c41228ef884e3135402187030b6a3dfa131c2c103ce0b1c13141e7858219f426a80f304e2079c179824305dd0bce0798fb71e0a10ec9e585c503161f54296819711e23db2177ce95272a3c220f3c271058203cc7828043015e1fc4331867d08a60bbc0f384d510d23e72177c62515fd09c6160827105de0b1c15b8e7e85df090c16082e18cfa1e4a138c22f058209c41708e231eba010c05787e9144e05cc7fd42e188761d4c9e582070962153c16383fd04e509c611782c104e23d7402180af07721fa2138c04f0cfa0b1c13882730926093416a947e85bf1f544bf8347216a054a16ac84b1e823c5c0ba8a2684e3055c2e28007030a09c457f85390a5a1d2c39f832b0d7e045c7a7422f845e0b02167c2a718210b1e02194cc8583427c02282c1058e03cc7d742cd89ba05c423e8b3a858f0b1c166947d06cd0b361198f54858f03cc2279175035e120c5f242c1858203cc7d784dd058d0b2e4e088dd001657ba09dcbb7157e038c3fb83a102750b1e776806323290b0e22782a71a2d0b060798faf09ba2abc0028f54845f011411740c5a326031215bc49d1af906ee8ba8bfa808b0adc0dd8045057f001c84c42b7aafa11c40dd8f5b03763bcc01b80af0fe220b494788ed00ba178c14b92fb00a50a5e8be8ef2837706ec022829709aa46942f18f7b2b12004a14bd57d03750a360d181af17cd09ce0038f4e837711c40dd4269a5ae3c1210dcc61270d06ee022821b03763d74131c67d0b7a31ac2da8f248377011410d800709aa06ec13180131dd609962da80370e05098e022821b037613541318eb90b6a1c0c01a928e84c7135401b82598e0616d481641bb8cfa06ec00982458b6a576a0ddc67d18220664252889b054e16f40dd8753078e051210dc0450436091412c8e7f1e66095433e824084b3011410d80072136091410d80450cfa096476493230fe2198c130c47b11d9096633e8a6b0fe2198c13a917d19ae14a447682a72042587a122c21b1eba011410d800709aa226c775803729a2116a10dc045048a086c13a867d000e14a49e582a715c6335a125c18314310916022821b094a172c29493cb0601086e44d805d193a086c24a82450d460442122c67d09aa001c27a88a50fd63d3c5358423016103f605484a500ba11cc5cd860301f9090e2e2818b0876081c90993ca827309d45f64045a13e04e423880452142392c7278243031217148d285fb0989090e7768e4f1c963d5453587e91136424c8a681110a5232641a085fb015213a48848c8d183903f6ab9893501f90116238813921421c5c0298eed01ba09d47aa8a6b0fe21fa43f6882d21820114252914111da090c7f985e3250e41ea022c90b1dda3d5401d909308aa01a4431808b092a27bc0228ff28487172c7768e4f1c9610ec0a282431f5e53b41654243a80e4dd42a28740848309d45fe42078b8a1d4c1034235846a3c5209cc24100ae4a3c09c40fd89ce01f4a038c1f1aae152c2a885db01fa081209cc47104824094776909300d2393c72590a100ae533c8d285290b7a12542f18243229a51f42fd907b191a105482a813884873bb406e8053048600ec7d6818f05561f7c83d817124f104e67768ff3025e04e2121ceed1fe607940294241848211c47aa90251dda139401b8a6b0fe21fa43e690c129c23ebc03e910705524ab400690a484833d5423890a1204a424c776845509b200dc53580690fda14a42de890b04823fcc155907b195a21a2120c12f218e022c24a8c9d01b908d67b5823389ba001200cc02d003108be33e822284572194a9a8c1f0bb64672114c4ad0ea6043c21a842907e1088e8ba9606843f135c00240fd899e152c3da872301fa0f8a0dcc5bd037108761508c1084371d4c6ed41d989d247b4a2992b103b206c2108c1930375082e3109135055a57c450f41ef8076021a0f1c03d093a54b20efc859155a50220e2c1770712) (ReplayFast.packedGroup 6 0xfc849404196e602c2000c003000100fe14a8fae800311c4557803f20d600fc02080e901fa19e43b4800102be3e42000cf3509ae08e427b88a511461fac86080af000247c2020c03f1e7203a41108043075e03f201fc03f01d203f433f810d009e01040039085095a124cafe824d09aa16cc7d284f7115607164f9947e827f5084ab7410d807e03a407e867f00823d240869042808300fc0208f5a821b13542d98dc2808303a401f80fd0d3219fc0218334807f00fc09f8f46807f055c0748007027e043407e81c50082077425695fd149a00fca1e8f6883bb389c0768f9e8083001c8418041224e00d452640419f0e010452641c5843e03a209fc13f076a03a407e85b304d1051693a80071afa3c0209fc0e901fa010c526410d81d2043409f804f22b6048a09fc0fd01d219fc167410d876a03a407e867f028a013c09f8f0504e6124c12680fd0ed2043433f8f41082e0b5416b413f81d203f433f8145009e0ed400393d50fe227cc09f8fab1f3a093c249413f858e03a68338aaf03ba03a41bb8fb081d3077407480fd0ed207140c5813f1f5e03cc7f1936310a504fe10e813e81d303a4781410d8b7e12b47318aff16d23844189873b23aa04320e2c0fd20f61ccc33d81dd041658dc17e8fa11fc600fc0e2420ba0f606140bb8aa483bb427c10a80bd041608cc6c08d831e8a114c26e821b0e5e587c290818b0b7e12b403b84e52202045c04082df0a8e077210dc0fd0cf6086a105cf5501fa41ec399820a843b060c0ab8103009a16fc296915e84374af446e9134842b085410d8f571fea00fc17290948437085407e867b043a086c11a8f4d018f13740d182ad23261fdc063423582e6062c5e8421da0f61ccc83d821d041612047a6420b8cf6082a10ec0c31e29086e05e8234842b03f43b4813f809a055c09f420786de42520fecf9f09ae0a5a0eec433084e0d620a2d1750585040e19081028247001c84140fd8006007a05ad2d30161007e019801f20d501160038057251e419200fc01f016a048c019906d008a001c83284a501fa08aa00fc0b50246007c0198145000e015c9478471299e3e4c0098ecd236105167ca900908e23b3c8878b971fa9048e019905f0066007c833900b0b6a051401980b5003e048c833900b20da07742da84d51fae4d1429e813c83bb12b42de818f0372054473193091c2232f4b0841d98096449a0a2c2210342414c768413d80ee129a00fc0b50066007c02b9067251e072a00fc145006641b405a905f0246419c35d80f3003e10ec2e5813c803f076482c801f0779076624e8ed0828b00cc05a90672616072a09ec145279502d601980b51e7103ee09e8efa816b03ec02280b5006641b40ec81cb0ea606e42de81dd0a52129494788ed24e2327400a84df097e123c24691770a8e12143df843502b9077680585b503ce0d8c0ee41d9806641b405a81d90089079e079905e83bb3f5c80584431f2d07660e586bb045103ee05a8033048641b205ac03320da02d407d905f039616f42528c9d0601072e003906482ab1be424840fba0ba3cdc2388ecf20b229ac3f8882d01f6418c0aa914111da03f47ea85e32066037494341559e6e030c7ca40fb9e6e416422a84d9105d02d60198f3901e602d2062c49d29cd02d682c80c31f2d01168338033808a02d484780b5008a00cc06281e709aa0554a3e81cb203616d407d9438839719f426a90170b6a4c4c45285bd16de4aca0aac0c5008a02d40f390170b6a186a072c5bd0989031601980c5016a01140c481e70cfa039499081551dc6411412a8007210e4cec15487d282ab090c47140ffa0de05d47f040e583ce135401980b5008a039407f85c50ea610ec10387bb05c6160421d875303121d941cc83d915fe077207fc2c91f4d03960f38045018a02d401981892642001c33e84d5053e05549848a5f09ca042c67a926701ca3b7a019c0b5008a079c33e81d900663d2c1228f1e8067011405a80c503ce07640fe867d12be1354608821b09ce01f448683610232049408f9407092a072c22d816b12b600d401b8041006603fc10a8ebe8437001c26a801304ca3b6a0ecc1e70cfa135406280b5008a086c14281d91dc63d2c01b821c83b34f2c10381d9000e3d0c273807d1aad076633e84d5000e076476d8037192655b210ec3112ad9086e0f380b5008a0a1426a82431e9600147d341d980fa4f2c10384e71aad03160f3821b155e066410e81d9043a086ca3e8aaf03ce19f426a80b5008a117c06285b526260b3496b8262859b22b441285b508ae2c0c7cd40c5818a3de215bd2d71f35086e10e81e7016a0114142821b056e3d1c26a9387114a1fac0588e2312b50b06ab98e2683fb19f40fe42b7833216d480d82290025086e14281e7000e087405a804504364aa4121908684370a1410e81e7016a011416082b709aa086a160c0070cfa13542d882c11dfe0b260d180c48583062c02782971c46124c12682c1109a212c3f5883d21824b7c05894a11ed10b060ab84ad140e01dc16b840909ca440408b854505bd0ade96b8efe852f00147cf426d816205bc136428dab9a1142142c2e103cd09c67cf80c320dd0876aec821c84db3c7c0bb900e84c73de40b88f9a843b079c33e821c83fb06bc22f8be683cf011405a90888187506c3f48a2e816b02d434c81e701860b0405a8ef3093a))) (q (ReplayFast.packedGroup 6 0x31426b803d093a11840d1916b0fee22140188468818b16fc0c4849d007a031423385150b32068ca058129186207c417482db01dd03660a2930927ea3f0c06c91b502d62baa06cc017028a4fd406c902b0326127487b805281b305149fa9309002e070406c80d5283e33aa06cc4d7007a12740d1940b22d61fdc4428467108603ac06c41c1893a3f147de82771f7106ae7c08f7704ee3dca0a2c017093a02fc78284eb028a005c0acc06308a60f920a2c0031eb504de7b182771ecd031626b803d093a221c44288a72c3a0312096c1f5219e4f5207ac1970252502a022c3ad041d005e02280171da10116022801720bd011607a8017008903d600b81cb09d6000c8358f3909d6000c53587f10cc608d413040d394d61fac45287f10cc627bc8b784950bc64c7a00bc0171dbe005c117957d002e1aeca3180d31d224504252928f002a440429e84d71d6a3a942da934481a7034c2529141251e14a44768015022a03d2069c4e509d6000c26b80d3094a4504947852911da16fc0408c9d0916005401a84df022a108c880848f0a8e185c8bb8485250205649819365025a10ac9ac82f50cee551c0618cb081a713942758003094a4504947852911da16fc64e8e6d002a00d426f81151ce244042478e7301aa151c8bb8485061a05d4094880080cf16d42f34017802e051403380d281ff072453e40d3a21e001c7f080ff1f3e45b486a884900c24da41c8903d01a641ba07fcfe100c6411c00980ff1092077207fcfe126d2062483780ff12461cc2033c4eb0006019c15f40d3849e1cc2033d10f0356212427591a50bc63dec009800700ae0f3c00180a70d7604dc7d584e922da43540309185032e0e440b580672a6a12540698fed025e431c3ef87e3137a208c0e684090382082431e858d0d35019e03386b1233906ae02b84eb079e533c0698f7b0026018c26b8180828b13ac00180172afa423c00b957d28c63e8c887814509ae018c0e7947d0356405a0e7c14500c6135c08490171fca014c0d580d502da45541478193136506ae0c09070828b029c9b4818903563f940a2907083570f9ca35914a830305c40cd81cf24a905161c481aa826f0cb429a872c821300ec01c8fca81b32bac7dc4017800e03640a2801681b31aec0fe80170212036400981370026001c0c0413789aa16d44f784952a1a13ca06cc109094a501c2a3853d057a3e3c0cb84e900fa123c275800303620cfc09b852911da450464e815d22ee15f42d880d91f8a13548f54137857a3e3c25294070a8e06c419f84e900fa123c27580030a5223b48a08c9d02ba45dc2be85b10b7a04dc26a8a6b0fd6229419890471ff504de26a8a6b0fd6229427b867920590426275800328c6042200bc1fd002e35047d1401783fa001c35d8017026e004c7d581d799ca29aa09bc017094a23b464e85e3026e03647bf4137826e13ac0018a6b0fd24304a70902a826f020401b84eb000629ac3f887e900a6198c41690c1056a0aa486c92fb0cee0934a9d82f505760a9421883f0802f005c09b84d714d61fa486093f8802f16fc29484eb0006139425288ed22824a3c0408c9d091644ac00a8017091e440408a861722ee151c9408205165e45e40ac930326ca0784264816b03ae04b4695935922e2197c3f48267080e0e141dc8f7083fb07f47a34109a2da005406585290b7e11dc4308109099218bc316930d0b2e062c94086df02261d72084d347057a13a4054921b223a19d4345810883fb09cc0fe9141048507f627586bb09ca000c94784a511da16fc00a805d0102122c247912b0c2e45dc940820522f20784981936520ee197c17d81fc84c7062c31b424f871224fa122c0071ea1055637d8154822b062c2df81151b6244f46e942438c563c9211ec5b31eb908e6086865f0e1a52ca11ac4eb0cee19e400f415382a60072117c0071dcd087e275821d80063bca10ac4eb0005082e0d1822e827f1ca409f420787aa0dd40f841fd8d163d720eec00720790716001908e828b518c841413f8e560f8a076d175089e2f92074c471000100fe95e91c2800303a4003803f00023ce498590648003000401f905e8003000401f9067000e0f7c83240018002043401f80ed20b24f2c28a80530006500c4cd40ed800219dc029939300061fc483594030cc64362074d067007f03a40a2803f027e001c16080ec828b04fc0a28007007e2abc0ee8f42828b03a41ef803f0006423c09f800703f904fe844803f841604fc01f80e9155e000c1ef8144827f0da401fc20b007e03a409f8007038904fe074803f000604fc000403f807e07761ef80e8807f3ebc001803f040d03a610a80e9155e3d1a074c21501d22abc10e890d03ba0e4414e9269180d087610a821d0006423c10f8fa2843b422410acaaf000219dc10582150006014c78293cd1eb5086e2858596842b086c0748aaf0002000c1508053008602bc3f490c109ca000c33b82150d3212b42f382ad28ba4eac32f86610b4a33a210dc0032096427c10ac0430bda56b470c40e981d2048c84440e9955e03a41398f5481d303a4105c00301e503a602180e9000e3eaca668003057d03a600180e8811f20b4402808e83bb00040c5823d021907161ef8faa827f013c33b915b09ae010ca66813e828b001c0a28f5082bf1ea4a37410d80061a5a07ed3d5038a1fc2074d09f007f) (q (ReplayFast.packedGroup 6 0x212411a900720b203d40ec8f9126260efc4514031810e417c0058aaf010e113c02591fb079e0e340b581af08be2f9401885b517c6164c5f4863501de139499a4101810e3d1a07dc087056d03d6043818c81df001c043906f01ea3e7a072c04b079d03660c8822681a7021c09140cf832206ca060c63d03ea27449ad820f06be20d48b3408788e2002a00bc8a3034212ca005c0170016030476f401789aa03040038ee70016005c067808701560b1431884eb094a1394245928f0a5223b48a08c9d002a00d426f9101091e1c0c2a3861722ee16c494086070afa45e435786e701a604540f082a726b20f0465840d382ba06541bd82390726007a067c0cf000e030477340cf8182021c00580170cfa033c26a80d91cd6034c47640d989aa021c00580170cfa0364252886501a7178c06940d981823a42069c2ad05964362067c4a52ae6030404386311abe39ec115805706c903060058007019e420c00580c101a629ac3f490c1019e52147d140c1810e002c00b80d3006e19f4162863109d61354526956d003e125406040d3819e03640058f46819f033c06c800b002e001c043867d058a18c47a7803714d61fac45280d30a523fb426a8a4d262655b484d8013092a4f2c64e846f054e41d413a917d00a648a45b140cf81b2002c00b80870c62033a06cc00b000e03648418f7b01b2002c00b800709d646942f180870cfa50dc03a40d981b2135c031957d0016005c043867d01ca51f409d907081cb0364005801722fa135c03180870cfa520a06cc0d92afa002c7d140d98016005c043867d01b2062499d9321055245f43e9805281b3002cabe8017202e036430c907081b3002cabe90171c5e55cc2728017010e19f4162947d032609d48be80f909aa4c4c45588a313e60b4416b82a9083642442de80e51452185c0d24087800e021c10a9098810f087c043957d042a021c0058017019f226c04cc2c5054245f409c4087801608548474025858a45f4120400b8016009406780990cfa021ca3e93cd00a5021e012800b010e05a476c40cf801600940438099058e39ea04cc215010e3bca012c215010e13ac067800b8132002c9b48007010e026401284eb042a0362043c08701de085426b849d00663092077c087093a3c4c077401d8b7e0614897852d029a260c02c86c5020207a401683f7003900ce16284eb0cee19fc01940ef842a021c27582c50d31033e16281fa808b45fc0e6402fa9a6014a012c0250016026404380170d7639ec01795730086085475a8d2d092a501c26a85451de64dd43e480451dea4bb4198404588721a2c232402f9d6a4794748402580160264043801708c2033c14781871b6a113c7799175181d002e0128099010e005c0178ed901de3ad40b8804509ae087c1c4862100150116275800308a6011474940f589ae0e24005c19b07161fdc92a800b0012058414340ef800e114c12e8849221e518c8b68ec101de3a82022c4d52b3100be0128099010e005c275800308c203d4017804481eb13ac001845301ea39bc9968e7d1032188426a84ba81eb05dc9a887e9217e4cb475a40d99cee3ba486e8064808b434c73940258132021c00b8025031246d4887804503ee1cd475e8e9d09aa0312022c099004a29f401a910f031246d4043801701b21354229838910d24af40ba88271d3217b40fa80450e99036604c9305010e3bca012c099010e005c275802500060362012c099010e005c73d8043014a05dc07a8025042a2bec7494025814a010c2758215036a009207ac0bf02ee010c26a95b10712052c059827d0dc21fa2067c017013203d404380ce81eb021c10f40ef80c21cc206ccd9f1ce5033e0528e7a818b068c44c40999da2021e00b8087042a1354062906d09d603cc24e8099019e08d40f184f50bda229445189bd218252147c1947d2b664162067c46109d60acc2d993308133005c043821509aa031401e849d019e08d40f184f50bda229445187eb218203bc031951304b202648b59329046e0dac12d80d9106103be26a849d046a13d445287eb09d603cc01e80af1df5033e26a906d019e3cea06cc3ef015e35d2062c087002e127406280d9221e05fa06cc08709d6005c10a80f3018a1da424e84d5003e036433b9394818b1da404384eb002e0854079803d093a1aec2e280c50312135400f867726a613d40f185151146178c9a1930d0b3e43043a580ef191a500c0e58617119245d481b40efa90a3662062c5c50ed2021c2758017042a03cc01e849d09aa007c33b935309ea145445287eb01ea1eac07780c5272a3bea07ac59f01df05ac9a88f3881d706140a6815e81b303ec78d40cf8b66056a062c1ed01ea07c2043c4eb0006005c04380cf28c6443c424849d01b2004c00380c529ea3fba06cc08701fe033e27580030d76005c04380cf093a03646968f5a81b312743e740cfa8c60afca318013093a114ca8d80c50226135411e8f5d0c4219e40cf40c589d612742d04087828a031404380cf05264c2433540cfa60a3dfa043c0c5028a005c230808701b20a2c06740d9802e0514062808726120364a3e9047093a059c7b340d9810e1184067d3ed019d021e01e849d08a60364147828b0356445c07580ef03ee021c7c640ef89aa014c24e8453064d03ae09b8f6e81b34fd47bf40c5842a018c00b849d234e051400b80d90516) (ReplayFast.packedGroup 6 0x6ae0008e4c834b00046ae419f8002394a0ccc00120f506560008d80831b00047ab4187800236f20bfc0011cf105a60008f2282cf00047f941618002427a0afc0011ddd0576000904c82b7000484a41578002409a0aac0011fe9052e0009068828f000425041458002417209dc0011db904e6000908a826f0004840413580024232096c0012111048e0009014823b00047f14115800238aa089c0011d45043e0008f1481f700047fb40f9800236fa077c0011f810396000906681a7000477640c580024092050c001214102760008fea811f000477240878002424a036c00120c501ae0008e3c80cf000484b403380023aca018c001207d005e000904e802700047aa400b80023eba003c00101d24022000c4eb00060002002c1af197d00060188005000200cc00b9312800b0004275800b058a03a40334001800e004c002800b09d60ed40008fb523ca0012003c00120d6004c003806d001500c6002800b09d60ed40008fb4800f00c4005800700d6116404340318002002c2758005076a3ed4000907d006253d424a800b009605ec047807712d60272047c00500025082043c0011ff101ae0008245221e3fba009c00b09d600141da8001002601ac05f80872056521c0054087800240ac002800b09d60ed40358013017e1254000808700a646342279423049a11647fc92f3092a010c83e83cd27ee0c3461787f10fda118c047406d81ca00c2035c03101f6019e000902a806300047ad40138002002c27580e9201900160008087211d0006000867d00ce00c4a268012800300c403380130002066400584eb076a00140358077014212b40aa925f025205447b689ed02f21fbc3f58823114a13542da93130662075433b8fb7081201b2050c00b00d601dc0188067002600040cc84eb076a001404380a1092a0554110805326461fac26a813d010222942a39313066219dc0628fb6814300c4009800500ca232c050406b800e004c00584eb076a00147d54067801600c4009800109d60ed40028f7e8003021c00584eb014a0002009c067002619f48ff806726e600c2033c0ef0027021c00584eb002647ec0f34013810e3e8c002c03109ae0014018800b09d6004c03b806b00ce03a480584ad08b2497c1128fd680cf01ac00580130062019c1358e63001601dc032849509ca029492f9101023a02040d6804309ae034c094815504d6013c05787eb114a0cc4228934d0aae16d427b86771de2110c7fd40d3801601dc92f815504d6013c0a384e522020204228934d0aae0ebc81680c18d163bc2033c00b00d609ac009803100ce398c0058077010e12b492f81291fca06dc04380f9088501ae03584eb001603a4018805320164c8c3f588a5046a4c4a035c013006201ac032849509ae0294021800b035a02148ba805326461fac45280d306624c8c3f887cd105a198c0218621025a0ac406040d3801601dc0aa813d0102151c1d7902d0d16031621f806d827a151408b948f021d01ae009800b035a00c426b808700ce01ac02993230fd622941989091262619dc114406b836e001c26b80870016021402993230fd21fbc3f590c1104622940358e2d1c6241c407c81a124b64c440be81d100da127c2068413112a0cea033c08700ce405c979800a80cf00c404380c320e1004e0e58067001600c413580d300ca02940098495000e002c0d085b5223e018489d925f1fda04a449440678062001c04384eb00ce40c482d897b1195019e0058031000e021c04280c50026019c33c908300a6010c8ba93d5223e18843f8806d0cc620b43e680c080cf04d4003808700ce40f2062c007010e029484140a1810e002c27585d5076a3e0a018c087001613ac01883b50142031411a8113022a048c1109313115a20942da947d2b863e72091c1150062028406282352626228c2da811328fa4b5c1df9058822b00c4050800b09d60ed406280e91efe402c089947d02d2404a089c0c5046a13ac00583b522ea50dc275800b01d2014c80593cd1efd0316424800b09d60ed426a800b0096114c1e7910f071a05ac06288691fbd031626a8053022603147ce411389aa114c4344101835e03b60cd80ec81f72abc00540f5892a09da050c00b09d600c41da80a1058a03a47828c651e49028600581ad1e72002c050804f04d603d433b823b04e6139403b813d08a212b49a6842d0eca497c2ab87bc81eb002c050826b01ea13541398f251cc616d427b94f31e2d03d6050800b02ae45cc2758031076a135422985bf003a362c78b8621221607c45a7816b032e14ba050c031010e028416282a12585028600581ad00624ebc043844f09d60ed40508677046a08ec2de80f504e63c9411485b5054a344207ac053010e113c00592f3003a342c7a08f17139a0c341928c2e81433ce401893af014250dc79240a180624ebc043844f001613ac1da84d5003a088c0508495231a0b9c96140a1800e002c62b952d095a011c0248fcc806300c408080f50016044c0ec804b28fa03bc05085b501f5044e33e84eb00160b140748013262622b441285b5000e021ca3e95c320dd03d600580d303b2021c26a80ef0b6a31949f69438814319f498988ad104a22ac4f985b5001612b403b8087082a387c1268e63014204a40e981d5034205ec7b440ef8016021c27582c501d2405a018c1010062021c0058aaf28fa)))) (q (q (ReplayFast.packedGroup 6 0x31643ab8134806306e40c8852d017a054494880d91772053c081801910ae15e424a80bf024604dc1488030805302f426d802880ff01642e484e1029a06145b4852d15fe57ec191930d116215543ae802d0d1201fc0a981ea822f060c2e4814d16d214b407890f3037210742bf85770afa04942548548809b0134082c005017a0072026c04d000a443c7a3404d800a443c082800303a2013405e81af04a20e1c792800309c20744313819b124e0f8c07b861109ba53843fc889105f23d3a082c105022d047613a80dd17b1045e792804d022e53843fb881509ba0474090d32d20f9047603181811e81045e002804d1e4a064405e801301e206bc0cd85bb007a137472c8bbf17c612540de404d809a04168878004809b013473d81019bea000a060c67721b10136002910f017a001408081af0b76138408b94df0cee1a240268e6f1cfe13fc0d185b703d1013605e81af0b7614b425a804d02a2505c20e93f1020a112c2b1894f2a66047479380c11e523c740d18733199504760cd855f066d045e08084530d1a4a441c38e7d277a0f92080c00501fb443c00940c791ce000a002c005009f000c017c5bb03a500160278fe5000a37cc08080c701fa00140278f4709c2239424a89ad005e417a080c0c72c5203f6027812c818f001402794850fee205494e9016809f013c7fc80fd009e00140638df31eb5031e06384e10b92140c34681f7020200f44d684dd20d645f490c40c781da045c24a88f3205641ac06390a2822f00f42b4902a8203126484c40fd809e058206ac0bd016e43f40c981a3035e52540da8bde818f04bc0d094e124c25802027c159000b013c779804f000a3b9c06a804f018e3b4206ac0d501db1a3447340d581a6013e027806d0259013e002804f01aa03f40768fed04320dbc7ec40fd81aa013c00280fd01da2b2c10240fd800a013c06a80ed01fa42644f687f113e612d4479909b20ca0ab446240fd809e01bc88a40ed817a038e05f849529ad03560b3804f000a035407480c5010e27b43f490c1219a0ab407240d5809e02f405f8005284602940628fdd010d013e036804e81832b2c78d406d89c25462027c005009e01b40ad806f01d2055c0aa925b0cd21fda036c01301d2031403680e9017a0402036c0e9018a51f40cc80d500da105406040d581aa1da400f867700de136c0cc80e5082a038a06ac0e9017a0434225855f033606bc664822501c9030603680bd044a00a46cd408181aa05b428d40778c42078a027c453000a013c0c6815502b621249b4806f040e0572027c133089e04cc8ba80bd00262abc0d781a317c9001e3348168800b50bc069812d02c200142278007009e45d4b05404f800a001c05e80bf02ce029406284e5095a5174308917508f227b40bc87f10d1e198c41687cd0a2e14640d695170c4207d40fc935b0c7a1c540d58893028d001e0028007009e3b7c0028007009e3bcc0028007009e02f40fb81af01da3ad2027c3eb1e8e0fac098853d0956013c78c8acb1e4e13744798f5f0b6e4d12027c3eb089e12ac05e951d11e616ec0d791750346333479285b71eb9001e00280d3025a113c0b084ad0102045c0ff917512ae04f403b801300960482002c0c1000a001c77982331da1001e00280c1000e423c119923f1fa5001e00380050182010c56580fd023a013c7e282ad015e430c96c404f823a04c42a38acb09ca01dc140945f009e0e1c33b83070cc2197c146817326a21fc44f980bd035e0ab41698409080e0e149f1411d9596479480640fd84662b2c04fd1e52015001e00280c101a6001c09c82330289001e00380e902ae05540a589ed09ba06846cb4007809e01dc256809f049a001c11280fc800f479400340058182047400281dd1dc23a7c7658e75095251f44798ed51dc605d411341dd818204740028e7b03ee077475b8ed3070e51f433b8beb20f9077622981dc83ef1724a1641dda8fa07ec74d821f20b1001600281dd07d63d1a002d45f095602f41f58acb1e763c9c1c385bb11e606843308f5f055a16dc00241dd87d607740fb8f0c83bb188422983eb159607740fbc2ad0c42114c0fb41dd9e361374acd411d8182034c0b3811d031a052ca3e82ad271e066208ec0e900260394062947d044a0ab426e81a117460662060cb9f0456034c2728077050209ac02782c50d7612b49a6813d09261144040925f0a8e155c09480c103ba03bc8f2811c83bb03140508179034216dc0ee422b8456549c4248e7a8457308c06941339092004a028c51300a20b7203fc13300fd089e1c4822710da10da114d46b07ce0f8a113c2ad09d9089633b867b003d088e8ba812c8443188450f421f8712137406a8175134e21a440d80112541086614a8fd6842b093497142078e620662102d02b203e0a5480541fd8c4e000c27080a707c6161c0e941fb855a18840fbc4dd18ce4b1a0f6c31d06b907a65f184fb17cd079e42888c481b309ac06c41e38e6623820f0c5270f91077655b80b0804b021401241cf8866081a07bc4c901ed042635781ce804f00f40844019804e00620ecc2b900050756875800283a7196400141d18d0a000a0e7c6a70d5a1aa429d8c9a839704b4052816083931384001415f82be2e5c0aa41c1aa6a16448c24001800258da06ec00101b902460008090836b000410c41b380024dc20d6c0012095) (q (ReplayFast.packedGroup 6 0x3c602484e11bee3b7c0ac80cb0b924d1c08785152aaa119c44587f30a2a14b4a8a92df02d6108c6a585d8818301dc0178ed303be3bda03bc02f1de602bc02480c72a0e12542578076814f04fc1cc407780ca3b7a017c02f015d01260028e7a808f311ca4a8bce808702a427183e2800f010c05995b10fd20aa485f95cb160d00160248007000a3b42003c0470439001600280a709c6443c424807701fa4bac3498293252e045c1cd8a9b000e005411480c1281e032203bc849221e0014271804700923b1c7539369108e01dc0fa80f11dee3ad4186841902b5011e0238dc5015d030605d859319e101de2718d6a808f034c0248edf1da2001402480c101e213a488788490d1a535c24a82770272011c8ba827700ee2a6c76440f184ba4162060c005009251f40608ebb22da0a3ca2b40c1800a13a42f680f1002a441c1549587107643ec24a88dd01824322078c193016d0016024802d024a002c08e81510d1a535c24a81f501e23b7c2f68277107643b400282a9042903c6024800b1b660472024c049264251f405780c71db2138c0b580f10c420e2456b8abb1de903c602480b91de5012602980f11de6012407b800b02bb138413f40f7809203c416280f71dbe541c07940f783824db4057404981ee3b7c0248495254d03de1628201135e03c605580f101ee000a0adc17507121b1c2ef4159808600dc76f415788d6086a0aac3791a1a33c20a9c03714d61fc43f689f312160b4c59b808c826f1da4047810d19ad04ae325844e822f490494b81db231503c601680f0821f02d41838b46821712bc06140e982a603a2082c9ad1bc9040e35d80570316170c27180cb268e382c2ec410188060b7207ec0fd11ea066207ec02d01ef07445a3402d91ea040408580e1000603dc0fe8117248a49042f19229005a03f408795f3020500b60db81af01c200b40bd830d19160414641820a820b06dc5998ca10abe070c2e38ca2805b41640168104822f029c31381d10ca20724313854303a503de47a81c9014e189c1f181d10202042c0708003022e0754721815507ce4cfc07b411791ea0724053862707c60744080810b01c207f42c09245245204ac08b80f781ee037c05e813703de0c34549415583a2189c14d829928c248a4328410b8216017c08bc1d103924cfc001410b83a2072431381b7221e07f41d381af022e042c0b8819d1635054e8fd800a82a3047442480fc829f2b2c00541478d5a57aa0a2c5c9293504f620d80a080d755cc03540af815e034a09dc6310449003e0078162800b001439a4139800a1c4209bc005297504c600293ec824b00147494123800a3e0208ec0051d0d045e0028f66822700146d5410f800a3e0a082c0051d11040e0028f8481fb001474240f7800a3a0a078c0051cd503be0028f6c81cf00147ce40df800a3dda06ac0051f55031e0028e90818700147d140bd800a3dca05ac0051b4d02be238800b00060ed4096409f8c061d42048c6ad034e0c8c06f408f8006058433d80e481030644236853722de0a842fd80cf03c25402005c005001501fe40d88190f9a1fbc4fe935a80eb00147db406f800a3c12031c0051f69017e0028f7e80af00147cb404d8952554a019c5e3234a088a016c25503c900aeac087430c8e48043eb913c803316fc16c4007a89e0c941b882f6800b0014003801909c237da00cc0050a52001c2df80bd0056016c0a69141224651c45b481852bf6297450b832b097e132401680191c0615dc879841d0f4a054a015c033005600cc002847100ae013429480071bb6062c3a38acd0afe326c048816702e62bea02bc1a51be603e2026d23f030d00ce00380051ef6004a018c7e9217e51ca003c005000e00a627084af04fd001e0628007005202f40d081af02de2efc0c8802b81860662014c0c5000e00a401581d7022500ae0d084dd02f246ac069402988e20012003c0fd000a001c25294cf0025001e002852908e202f40038057035e068c014811d01aa51f40738199072e0e245ee4029800a00ac02b83cf0332000c00280310052057a018c3c301dd00a60cc806300520602015c08f00660204089400788e2043c0b4817f29c2001c3fb4005820a01340028031005601bca17805e80df50bc09d405f83ae048a018c031285e00aa018c1a3000a01340188845006500c68f2804c800b00ac22c8004805700ac841804d005600c40e8908f00be0a54346905e80bf04b4015c03103a2001405e805f0d1a01fc026802b0169017e043802b8062017c0158005017a0744346807e805700c402f804d0d1a13840e885bb09fe1254015804324a240aa015c02b013d017e01881d1009a01d40e580e9192603940b0802b80de136c0218453015e4e743e3802b0fd20abc44682ff179a4ddc283805f10cd01d603a804c8063031c473803080ff01fc08b841080ff0534a1e807e81b32b2c07440b5a3ca407a018c031009a021c0b0829501c900c6018962f016902fe2708502816b072c0264075808649440624031809a02f40188075016a038c22f827101564aec3fb87eb04d902d605e8c930052066405f8123027605f40d191aa80eb02ac94881a3036601d405a813680eb068c02180b30fd2430495d91e500e900c60268005017a06440dc803101b2138407180f12862117c07b84950c22420c26d806f101d036625b8c93017e) (ReplayFast.packedGroup 6 0x404740dd8002037207dc361001503e6008820281eb00042af40f38492002a078c001098103be903800a81db004429f40e780221492072c00120b1038e000906c81bf046c00540d59aaa002a069c00b000203ca068d5730015033e7c7800a819b4db400540cba676002a064c0012929031e9ba800a8187004426740c1a68e002a05ec0cb001502d6066800a81670044597407980f2002a058c4e9001502b6000814a8153000408640a58002382a04ec01107c502660008fd68107000422540818002111a03fc00120bd01f600080e480f70004151407780020a7a03ac00120c901c6000827880df01c4005406d800209d2035c0c90015019e859800a80cb06a4005406380023ce202bc4e300150136000900a807f002c03d823f216500ce000810280630044005839d02022c1a017c00b0cc242ca00bc0170f021dd43c78d36802f005c3be87891a7d005e699876f1a69003e00082a0801b002c478819715520324583800500c20aa40a94001801a58a4005800d21aa065c8b6802103b2005c000819f014a003c47881150332092c07c4001801600349a382c50d76032c2748263001600bc00682c50d7643540cb916d00f200849a380cb03b2005c0558199054a00c40b59159000100c600591fb000a005c01b8031016500be00582c50d76003482882bd087a0bb406591fb00da54ec33b9347260645b403c90d509d2001400b8037005e18842df826303e206641c8816b04be0552017c04d0015003e0bb838900fe0592006c0ed018a03b400180ed02c200bc01980530016004400b816f23f6001401b80ad0fd242fcaaf90a5001a03440ce800f253a03b4031812d00b600fc03e84a505e2307a01fc00b23f6001400b8037007e021a019c00b002e05bc8fd8005006e02b43f490bf253a03b40b3402f801647ec002801702de00dc05687e9217e03b494e802f025a0174019862122124a3c04e403380160044076802f025a47ec0028017006e06740b780ad0fd242fc3f887cd09d20b1435d8621121244240cc806b019d00be00591fb000a005c01b816f015a1fa485f929d01da059c005801700ca1254076805700d611840b791fb000a00dc05687e9217e557c1c2819d0fe21f3415e82c50d7600bc0198f8f280e4dd40cc8547063a0a244f181e107ad018e005801700ca47ec0028037015a1fbc41187f1105a0b142f6929f041e42dc36a808923ae07342db841e807f136401f404d83b20582019ca13002d00be005801723f601340964017801609ec001802f0266004c00593690332058433b868b21aa45b4a318197002a018403180170e6600cc31f806711b901b697b800a805f002c00980ff001600bc16286bb23f60af486a916d0776032c4f3807906b2278c9294067a17e43ec484406382d602da00bc067002e1154398910f01f5017e294927080af002c8fd9413000901366498064806b4834009402f8b3a002a00ec00b1ea60012003c00700150046054800b8022007401780110016526401a80e3018500d6005802f09c2537c34485bb09fe042c02b805f03be01d2017c06f221e0042016c0ab010a0262008c0110052002a008c02d00160044061802d005e002cb148123006a038c0374035801658a4424936929ae02f407a80de805b030c017802d006a018c077800b009a001405a8a6b0fd2017c03686772192051424a80d5246618cc884406d8226002c47881730b8618841d191212212039c2f1813127ba0b643168d1c809b053c02f4035805a01bc031802f005a002c02f85c314fa26b401a84e1267e13fc0988677092a5822016c057009a0014077802d00de18c40368069093247dc53586bd273a48cc3f482530a322234960926e80db00bc02f80d5001607440a2404d829e017c017c0ef0016030c017942f000a04bc06a804985d6010e33487de805f01b400540118d260e1c016806f0d264a4400280d50a0a030a002c0c7009a3a94aa68d6100223ad404181910092034c2718005067e355401080150b76541c0b78107014607b45e14005819605040088eb501060644024804300ee00bc00295a7054205bc5e1401181a64bd418386772aa612540659347010603c402480430c42004476f81591ac2103c3a240118086034c2e194710e5e03c497a8677226a237487d86210106064405480c109c64d1c16e80a7060e4c340658077000a45ec6f888610cea0aa48cf92ad002207cc43380b1010213646ac40b1819601dc0e7905104f2512c6a8408381a6010c01780b101063ad2058c0d309c602a41148077000a00bc151804901e205bc05887f10fd21f3485f8ed901ef0e2452284b92b31020e06584e3157602a42e192f5268e0614a3883070aaa1d7435386e3010503c601780d309c602a403b800501e20a8c11489f920f903c6017804d1d4e35946b180771da6034c02484e30152010c0c880c10aaa3bdc0788eb502de077c42c8edf104237f43f593851d8d03c602180d3005e013475380c100ee46f2026c04d01e23ad2026c0d30b76043c02484e3015201dc017800525ea231c9a3804d01960b746b088f120a2098c0cb8343054603346f18cb881e349dc02440c18b820aaa021c5150092034c021826f1dbe23cc24a939c8087031c02480f11d6a043c28a85290a56148476f815908a64e746b08495161e010c646816f26ea030401f84d91dcd))) (q (ReplayFast.packedGroup 6 0xfe00a812f009e034c2dd81b7002e008c0248f4e80733c5c00bc04f01a6118400a801722fa113c03281ba806749dc7fd801526a21fb444387e9111a013c06985bb007a37040118fed004f01a424c918f00564922011c4a92711008602780088037006c069401d9e9600347f44015803a02ba005c04d202d0016002801b00ae094406684950062002c09480df010a156c01e80fb00c202343ef87e30fd6208c023801b27aa3c945f081972c023d72005c05704a200c40668495000a006c0428033001614542a6802304ce03c40778026801700cc05f800b0036008400a85770686152428780a68067033400d802100ae094401885650ab200541a1833f004f06c45f04023807a119c44587f314d63d7200ac0bf0016033424a8251017a001400d8057010a011c00a806700d600fc15481970aee1f6c2cf816b0066008c01384751e4900ce8168ffb1eba4ba484d402783ce568a011d02b03be3d6a00ac085004e02fc0058251005200540118079006615dc20e8d3910ad00ce2a4850f028e16641168156804302fc0058251017a00140148021006600e4a1e852d1c1a01ec42b8577007e01e459f81470a9100fe087805701aa54fc0354039819a00840198027010d00ce02c8319158d008602b8020803701fc2e181d3003500be01383790702099a00dc01b0052004200dc1b7008e372424a962f0cee001400d9233273a29ac36887f10fd21fb44f9888d121600bc12a825300164b0427e9098805f0b4451b82a900c2019a00dcf251b1658bc0e88251021e01c400d8f5a804f00fc0364011813a170c02b8009118e03040188011004e01ec03f8047181a301c60b921d0efa1dbc3ba8aef182a08346094027813a009c06080bd2c5e372424a83070cee170c02b804d006603fc0068dc6804f0274b17830700ae002446380bd0182006c6c580fe803701fc02680470c423d047ae8f17071257e2004c00501a604b400280091ef60312004c00502c2006c0028027000600bc069812d00fa02bc031917d001208440cc402f800a000c013947d00fa199c0cc40098072105416b884d109e1f8448580930116125400495350a2a08c2013c0af025e000a00dc00501a606dc096807d230a4434064813d0152313404780a0800b015c00d806f009601ac06a80b7000a43f200dc02f002e011c887802f003600a403b802722fa01940c980b7002a019c15485bb11ce057433b849500aa2f045fc82d1038e025202ac6210e8a405a017c0290036445c03f89ad0c42372424a80272c5e19dc3a28e33021e01c4082401b80ae006c017809100aa446404b806f00d60354002c00521fe021204bc0910036041400b4091803601de03b90fd0096011c8be806517d900be05d932100ed006e4738193016e00540178067003600a4a3e844f0b76043c32e85e11cba36c2042c087019901c602b80c1017a03fa002c343023e04640768005042603f2005c0cb0cc2002a036c08500e10196042806c800b01940024087896a001203fc0d90009012e025800480df01bc00240758162027a028c0b100a100b6016804680e7015c54d406580de026a031c10d00f9000e001816680b7000c0c3404d809a000a029c0b10165009664e8024808f001ca17807c8043008406d80fa800f011c003910f00c5011e0238007800e0262023c04700fa0136b17810701d62bfa023c0750076001c24c8069009a05bca0481bf2a2a49243f4888d0055010e0488e0c805742fc36884d92212557c23f85d30e3201ca003c0750056001c031803b291a0132003c02b000d00ce019807c800f030405e807d00ae00ec35d80a500c603fc0b9800701c900ae015804d007612640348043218d00ae03e803b08c21aec05285c32c5e4fd453e8189135a04ac00a801b005e011c314802a808f01f40198104807701fc014807c806b06440638db08007000c043914100c9000e03e80030026063c0328537236e4c244f7916f00b600d4062803b28fa0eac10b80470332039c2ad856d06a21bdc0b881b1191d00ee029806513de12548b785e3015e01a401d8255012d000e0578003017202b4535862114dd02e600180d3025a45bc2f180b90fe2198c0b0810321b102e653580ae816b02a400f4035806a02d4032c065025902d605a811080cb000c069403588f200d409680d3030a14b42df814d16d243cc1d9859900ca488c72b4035a22e03a4002806913de125406e8034816b0c2418193d8813b034c0964097a5f6436c7d64047816227bc8b785fb075604242ad80f8802f443c88c947d0172015ca6f85bb013a005c06b80570186040412880970eba03d436b8267243a30da00bc09d00ae51f408085bb29be4c840b5911904a2025c064804701ea08241b68c37048e005c90e404781ea41fc6298c510ede011a04ec05728fa0404a6f85bb22324c8404e8251012e03248168257048e0824809409d810a015c990947d0b1a537c04e8d77014f279c05a409d805202e402b93210b1a027405394df017a02d432e89e700ce01c493240a78bba16e2008c011014d00060008304821b000409d40478002011a005c8730015041600081048217000409b409f8022027a06cc00101b100ae008802a820f00048de410380020892028c01100a10406008822881ff098c0054045808a002a07ec0110002052200fc001003d025e04b800a811f) (q (ReplayFast.packedGroup 5 0x23c054800b004a326425285e300a218740098161000621fc0624001809e0024008804f0b7600a400680b1000e1da400280310032005c000800e802f028c00b4001800e16ec027800d01621da401880190022057400280290002099c2b285712b4e005a00ccc0d182e1dd43be876f182630241068c14802f405c7a392771fc9001600a8017009e16ec05880070ed200c4002802f001e45f45f64017808e0052008c04f00f6001c3b4800d010616ec0588015008e00c46068c170efa2bba006c04f003600340148011211d0036027801b001a07140278010801b00540238007009e3dec0068e51032a016c33d803704420e8c3978ddb033100367bd8529002a011c2df80070ed202a4005805d19324a3c028800d261a0d141a886f50dee062c0408126801b14a464c85fb229a16fc0038769009e323400c805308d601d2005c04f000e00548be8065001e042a003c04f001600a405a800b000e00a429493cb0332008400983a30005001e0058029000e0312005c00b009e006c003902d009e0944069400b800e002c00b8007025a008402b85bd002a011c039815d0cee125480b8f47001a3f9200bc015000e011c027901b026a01342df80572c5e372433b849500120072003c015000e06dc00b812d0a52008401d804f0046009c2de801f060e00b48a68c990bf600ac02f8c8d0df61bdc5078be08057013c3a987ab16ba0662013c0170141008e00b80210025005e014800704a24242003c04f01a606dc00a803d0952001c01180ab002e00aa011c027009e008c0198027002a013c069803d095200d40034027802a013c069803d0952001c01181b7221e00e4013816f009100e688781b7007100f6027815d01a500e60dc8cac806b008c0db816f02da00e2019c16f02da3c62013c04f02de3d7a011c04f01a650bc0118027005600540278033291a3fe2015c04f00123d6a013c023009e443c0138f5b26a200ac3f44033809e4262015d0bf009e06e40904027809e428a011c1b7007e008c024801500664d443f4888d004e008c0708e5f0286426c9ce924900d200aa013c023002a00cc01f852d009e034c2dd810f036e034425480f3070e00d42a3867701ea41fc0139351050601043f887ef049a0aa44f98823019e01144f38129011215f492488570db2010c8ba4027807e06dc02440238066443c011804b0372038400a93510fda221c3f4888d007a015470b802720e901569a887e9217e1fc43e6804f01a6015c03d810101ed012e0dc910f08a63d3c7a086210712472a011c04f01a616ec011403f809e034c2dd8015000e008c0714033802a011c0db8033007200fc024c0171eb9) (ReplayFast.packedGroup 0 0xa800d009e002400080d3025a14a403e80070ed2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41540 : (runProg 6 (evenMask 217) (s41540,get4 s41540 0) p41540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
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
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h47 h52 h72 h77 h85 h102 h108 h110 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u37 (R u13 Z2291 13) 37) 47)
  have u46 := (R u110 Z2329 110)
  have u111 := (R u47 Z2382 47)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s41540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R Z7407 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z883,Z4242,Z883,Z883⟩,⟨(R u91 Z1596 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,Z6458,Z2586,Z2586⟩⟩,⟨⟨(R u65 Z130 65),Z3620,Z7733,(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4396,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1788,(R (R Z4903 u8 8) u72 72),Z1788,Z1788⟩,⟨(R (R Z2881 u52 52) u55 55),Z6731,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨Z507,Z3862,Z507,Z507⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4544,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z5463 u22 22),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R Z3074 u52 52),Z6892,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z708,Z4072,Z708,Z708⟩,⟨(R u91 Z1429 91),Z4678,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6070,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3276,Z7079,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,Z7458,(R u65 Z25 65)⟩,⟨Z924,Z4280,Z924,Z924⟩,⟨Z1629,(R (R Z4822 u8 8) u72 72),Z1629,Z1629⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6522,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z191,Z3670,(R (R Z7814 u52 52) u116 116),Z191⟩,⟨(R Z1144 u85 85),Z4436,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5116,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2927 57),Z6755,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3978 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1352,Z4576,Z1352,Z1352⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z5508 u22 22),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z3138 121),Z6937,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u47 Z733 47),Z4112,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1504,Z4716,Z1504,Z1504⟩,⟨(R u47 Z2388 47),Z6136,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3299,Z7129,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R (R Z7527 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R Z4320 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,(R (R Z4848 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2780,(R (R Z6588 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3756,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u119 Z1194 119),Z4472,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1896 101),Z5235,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4004 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1380 91),Z4608,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 Z2188 47),Z5954,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨Z3188,(R (R Z6988 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z784,Z4150,Z784,Z784⟩,⟨Z1537,(R (R Z4752 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u110 Z2475 110),(R (R Z6217 u52 52) u116 116),(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7649,Z88⟩,⟨(R Z1015 u52 52),(R Z4356 u22 22),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1712,(R (R Z4869 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u119 Z2839 119),(R (R Z6698 u52 52) u116 116),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1234,Z4512,Z1234,Z1234⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5353,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u121 Z2978 121),Z6845,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4036 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1397 27),Z4644,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2261 108),(R (R Z6016 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3233 u55 55),Z7038,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z815,Z4198,Z815,Z815⟩,⟨Z1553,(R (R Z4776 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2537,Z6338,Z2537,Z2537⟩,⟨Z3353,Z7248,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7426,(R u1 Z9 1)⟩,⟨(R Z904 u22 22),Z4252,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1606,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1606,Z1606⟩,⟨(R Z2590 u116 116),(R (R Z6479 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z161,Z3639,(R (R Z7744 u52 52) u116 116),Z161⟩,⟨Z1132,Z4408,Z1132,Z1132⟩,⟨Z1801,Z5015,Z1801,Z1801⟩,⟨(R u119 Z2893 119),Z6737,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨Z511,Z3868,Z511,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4552,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2074 57),(R Z5469 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u108 Z3090 108),Z6900,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u110 Z712 110),Z4082,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4692,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u110 Z2361 110),(R (R Z6087 u52 52) u116 116),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3280,Z7087,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7467,(R u65 Z29 65)⟩,⟨Z930,Z4287,Z930,Z930⟩,⟨Z1636,(R (R Z4827 u8 8) u72 72),Z1636,Z1636⟩,⟨(R u101 Z2732 101),Z6538,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3692,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u108 Z1849 108),Z5153,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2931 121),Z6779,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,(R (R Z3983 u8 8) u72 72),Z565,Z565⟩,⟨Z1356,Z4584,Z1356,Z1356⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5665,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z3149 121),Z6945,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,⟨Z1513,Z4726,Z1513,Z1513⟩,⟨(R u47 Z2402 47),(R (R Z6155 u52 52) u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3304,Z7137,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,Z7536,(R u1 Z45 1)⟩,⟨(R u91 Z980 91),(R Z4328 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,(R (R Z4853 u8 8) u72 72),Z1655,Z1655⟩,⟨Z2790,(R (R Z6613 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R Z348 u72 72),Z3775,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1208,Z4480,Z1208,Z1208⟩,⟨(R u101 Z1901 101),Z5264,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2950 57),Z6805,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,(R (R Z4012 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1384 91),Z4616,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2222 u111 111),Z5962,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3195,Z6998,Z3195,Z3195⟩⟩,⟨⟨Z793,Z4160,Z793,Z793⟩,⟨Z1541,(R (R Z4757 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u108 Z2479 108),Z6222,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7664,(R u1 Z92 1)⟩,⟨Z1026,(R Z4364 u22 22),Z1026,Z1026⟩,⟨(R Z1735 u38 38),(R (R Z4883 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u119 Z2852 119),Z6708,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨Z1242,Z4520,Z1242,Z1242⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z5430 u22 22),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u121 Z2982 121),Z6853,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R Z4044 u8 8) u72 72),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u27 Z1401 27),Z4654,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),Z6028,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3264,Z7043,Z3264,Z3264⟩⟩,⟨⟨(R Z825 u72 72),Z4210,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2551,Z6362,Z2551,Z2551⟩,⟨Z3372,Z7256,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3439,Z7435,(R u1 Z17 1)⟩,⟨(R Z909 u22 22),Z4260,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1614,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1614,Z1614⟩,⟨Z2594,Z6490,Z2594,Z2594⟩⟩,⟨⟨Z165,Z3645,(R (R Z7765 u52 52) u116 116),Z165⟩,⟨Z1136,Z4422,Z1136,Z1136⟩,⟨Z1815,Z5066,Z1815,Z1815⟩,⟨Z2900,(R (R Z6744 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u27 Z522 27),Z3879,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1330,Z4560,Z1330,Z1330⟩,⟨(R u121 Z2106 121),(R Z5488 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3105,Z6907,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z716 110),Z4090,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1494 u77 77) u85 85),Z4700,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u110 Z2368 110),Z6098,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3284,Z7108,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3508,Z7503,(R u65 Z33 65)⟩,⟨Z934,Z4296,Z934,Z934⟩,⟨Z1643,(R (R Z4834 u8 8) u72 72),Z1643,Z1643⟩,⟨Z2753,(R (R Z6555 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3708,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1160 21),Z4456,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1857,Z5171,Z1857,Z1857⟩,⟨(R u121 Z2936 121),Z6784,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z579,(R (R (R Z3990 u8 8) u22 22) u72 72),Z579,Z579⟩,⟨(R u27 Z1365 27),Z4592,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2158 108),Z5737,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3160,(R (R Z6955 u52 52) u116 116),Z3160,Z3160⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4130 u22 22),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R Z1524 u22 22),(R (R Z4733 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3308,Z7149,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R (R Z7561 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z992,(R Z4338 u22 22),Z992,Z992⟩,⟨Z1659,(R (R Z4857 u8 8) u72 72),Z1659,Z1659⟩,⟨(R Z2800 u102 102),Z6618,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z406,Z3783,Z406,Z406⟩,⟨(R (R Z1224 u8 8) u22 22),Z4492,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z1958,(R Z5314 u22 22),Z1958,Z1958⟩,⟨(R u57 Z2954 57),(R (R Z6825 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4020 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1389 91),Z4624,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),Z5976,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3199,Z7006,Z3199,Z3199⟩⟩,⟨⟨(R Z801 u8 8),Z4174,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,(R (R Z4764 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z6310,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3331,(R (R Z7211 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R (R Z7693 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1036,Z4372,Z1036,Z1036⟩,⟨(R Z1760 u102 102),(R (R Z4888 u8 8) u72 72),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u119 Z2856 119),Z6717,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,⟨(R Z1250 u72 72),Z4528,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2032 u38 38),(R Z5441 u22 22),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6862,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u13 Z674 13),Z4052,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1421 91),Z4660,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2269 108),Z6046,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3268,Z7052,Z3268,Z3268⟩⟩,⟨⟨(R Z829 u72 72),Z4220,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),(R (R Z4786 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2562 u52 52),(R (R Z6385 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3378,Z7264,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,Z7450,(R u65 Z21 65)⟩,⟨Z918,Z4270,Z918,Z918⟩,⟨Z1622,(R (R Z4813 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u119 Z2639 119),(R (R Z6518 u52 52) u116 116),(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z187,Z3663,(R (R Z7791 u52 52) u116 116),Z187⟩,⟨Z1140,Z4428,Z1140,Z1140⟩,⟨Z1822,(R Z5090 u22 22),Z1822,Z1822⟩,⟨(R u57 Z2915 57),Z6750,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3888,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,Z4568,Z1347,Z1347⟩,⟨Z2137,(R Z5503 u22 22),Z2137,Z2137⟩,⟨(R u57 Z3123 57),Z6914,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u13 Z725 13),Z4100,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z4708,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z6124,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3294,Z7115,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3514,Z7512,(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R (R Z4839 u8 8) u72 72),Z1647,Z1647⟩,⟨(R (R Z2776 u22 22) u38 38),Z6568,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3719,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1182,Z4464,Z1182,Z1182⟩,⟨(R u37 Z1880 37),(R Z5214 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2942 121),Z6792,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3998 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1376 27),Z4600,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u110 Z2162 110),Z5776,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R Z3182 u46 46),(R (R Z6978 u52 52) u116 116),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,⟨Z1533,(R (R Z4741 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2455,Z6194,Z2455,Z2455⟩,⟨Z3313,Z7188,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z7639 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1006,(R Z4348 u22 22),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4864 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2805 u102 102),(R (R Z6690 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3791,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1228,Z4504,Z1228,Z1228⟩,⟨(R u47 (R u37 Z1969 37) 47),Z5327,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2974 121),(R (R Z6835 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4028 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1393 91),Z4634,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2257 108),Z5996,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u110 Z3203 110),Z7015,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z806,Z4182,Z806,Z806⟩,⟨Z1549,(R (R Z4768 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2511,(R (R Z6333 u52 52) u116 116),Z2511,Z2511⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7704,(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),Z4386,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,(R (R Z4899 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2873,Z6723,Z2873,Z2873⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨Z1254,Z4536,Z1254,Z1254⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5454 u22 22),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6886,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z682,(R Z4062 u22 22),Z682,Z682⟩,⟨(R u91 Z1425 91),Z4668,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2273 108),Z6062,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3272,Z7072,Z3272,Z3272⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4230,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1586 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z6390,Z2574,Z2574⟩,⟨Z3385,(R (R Z7287 u52 52) u116 116),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z7408,(R u1 Z5 1)⟩,⟨Z887,Z4244,Z887,Z887⟩,⟨(R u91 Z1597 91),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,Z6462,Z2587,Z2587⟩⟩,⟨⟨Z139,Z3632,(R (R Z7737 u52 52) u116 116),Z139⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4400,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1789,Z4908,Z1789,Z1789⟩,⟨(R u119 Z2887 119),Z6733,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨Z508,Z3863,Z508,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4546,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2061 u72 72) u102 102),(R Z5464 u22 22),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R Z3075 u44 44),Z6893,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z709,Z4074,Z709,Z709⟩,⟨(R u91 Z1430 91),Z4680,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2356 110),Z6072,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3277,Z7083,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,Z7460,(R u65 Z26 65)⟩,⟨Z926,Z4282,Z926,Z926⟩,⟨Z1631,(R (R Z4823 u8 8) u72 72),Z1631,Z1631⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6523,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z192 u72 72),Z3689,(R (R Z7850 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R Z1145 u85 85),Z4438,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1845,Z5120,Z1845,Z1845⟩,⟨(R u57 Z2928 57),Z6756,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3979 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,Z4578,Z1353,Z1353⟩,⟨(R u108 Z2145 108),Z5521,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3142 121),Z6938,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u47 (R u13 Z739 13) 47),Z4114,(R u47 (R u13 Z739 13) 47),(R u47 (R u13 Z739 13) 47)⟩,⟨Z1506,Z4718,Z1506,Z1506⟩,⟨(R u47 Z2389 47),Z6138,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3300,(R (R Z7133 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7528,(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R Z4322 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R (R Z4849 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2781,Z6590,Z2781,Z2781⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3757,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4474,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1897 101),Z5258,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,(R (R Z4006 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1381 91),Z4610,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z5956,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u110 Z3192 110),Z6992,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,⟨Z1538,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1538,Z1538⟩,⟨(R u110 Z2476 110),(R (R Z6218 u52 52) u116 116),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3319,(R (R Z7198 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,Z7652,(R u1 Z89 1)⟩,⟨Z1016,(R Z4358 u22 22),Z1016,Z1016⟩,⟨Z1726,(R (R Z4874 u8 8) u72 72),Z1726,Z1726⟩,⟨(R u119 Z2840 119),(R (R Z6699 u52 52) u116 116),(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z460,Z3814,Z460,Z460⟩,⟨Z1236,Z4514,Z1236,Z1236⟩,⟨(R u101 Z1988 101),Z5356,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2979 121),Z6847,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R Z4038 u8 8) u72 72),(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R u27 Z1398 27),Z4646,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2262 108),Z6018,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u119 Z3239 119),Z7039,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z816,Z4202,Z816,Z816⟩,⟨(R u27 Z1554 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z6340,Z2541,Z2541⟩,⟨Z3355,Z7249,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R (R Z7430 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R Z905 u22 22),(R Z4254 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1608,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1608,Z1608⟩,⟨(R Z2591 u116 116),(R (R Z6480 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3641,Z7745,(R Z162 u8 8)⟩,⟨Z1133,Z4412,Z1133,Z1133⟩,⟨Z1812,Z5060,Z1812,Z1812⟩,⟨(R u119 Z2894 119),Z6738,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1307,Z4554,Z1307,Z1307⟩,⟨(R u121 Z2093 121),(R Z5470 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u108 Z3094 108),Z6902,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u110 Z713 110),Z4084,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z4694,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u110 Z2362 110),(R (R Z6088 u52 52) u116 116),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3281,(R (R Z7091 u52 52) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z7483 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z931,Z4288,Z931,Z931⟩,⟨Z1640,(R (R Z4828 u8 8) u72 72),Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z6540,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,Z3694,Z247,Z247⟩,⟨(R u21 Z1150 21),Z4448,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1851,Z5154,Z1851,Z1851⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z567,(R (R Z3984 u8 8) u72 72),Z567,Z567⟩,⟨Z1357,Z4586,Z1357,Z1357⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5711,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z3150 121),Z6949,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,⟨Z1516,Z4728,Z1516,Z1516⟩,⟨(R u47 (R Z2403 u45 45) 47),(R (R Z6156 u52 52) u116 116),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,⟨Z3305,(R (R Z7141 u52 52) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R (R Z7542 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z985,(R Z4332 u22 22),Z985,Z985⟩,⟨Z1656,(R (R Z4854 u8 8) u72 72),Z1656,Z1656⟩,⟨Z2792,(R (R Z6614 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R Z349 u72 72),Z3776,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1210,Z4482,Z1210,Z1210⟩,⟨(R u101 Z1902 101),Z5266,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2951 57),Z6819,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,(R (R Z4014 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1385 91),Z4618,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2250 108),Z5964,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u110 Z3196 110),Z7000,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,⟨Z1542,(R (R Z4758 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u108 Z2480 108),Z6224,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3325,Z7205,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R (R Z7682 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1027,(R Z4366 u22 22),Z1027,Z1027⟩,⟨(R Z1737 u38 38),(R (R Z4885 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u119 Z2853 119),Z6713,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨Z1245,Z4522,Z1245,Z1245⟩,⟨Z2011,(R Z5431 u22 22),Z2011,Z2011⟩,⟨Z2998,Z6855,Z2998,Z2998⟩⟩,⟨⟨Z671,(R (R Z4046 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1402 27),Z4656,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2266 108),Z6030,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3265,Z7045,Z3265,Z3265⟩⟩,⟨⟨Z826,Z4212,Z826,Z826⟩,⟨(R u27 Z1564 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2558,Z6366,Z2558,Z2558⟩,⟨Z3373,Z7257,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R Z7440 u52 52) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨Z910,Z4262,Z910,Z910⟩,⟨Z1618,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1618,Z1618⟩,⟨(R (R Z2616 u52 52) u55 55),Z6494,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R Z166 u8 8),Z3656,(R (R Z7772 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1137,Z4423,Z1137,Z1137⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨Z2901,Z6745,Z2901,Z2901⟩⟩,⟨⟨(R u27 Z528 27),Z3880,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1331,Z4562,Z1331,Z1331⟩,⟨Z2112,(R Z5490 u22 22),Z2112,Z2112⟩,⟨(R u57 Z3106 57),Z6908,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4094,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1495 u85 85),Z4702,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2371 110),Z6102,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3288,Z7109,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3509,Z7504,(R u65 Z34 65)⟩,⟨Z935,Z4300,Z935,Z935⟩,⟨Z1644,(R (R Z4836 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2754,(R (R Z6556 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3713,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1162 21),Z4458,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z1859 108),Z5177,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2939 121),Z6785,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1369 27),Z4594,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2159 108),Z5750,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3173,Z6958,Z3173,Z3173⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z4131 u22 22),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R Z1525 u22 22),(R (R Z4735 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u47 Z2443 47),Z6186,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3310,Z7151,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R (R Z7563 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z995,(R Z4342 u22 22),Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4858 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2802 u102 102),Z6620,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3784,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4494,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u37 Z1959 37),(R Z5315 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2955 57),Z6826,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4022 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),Z4626,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2254 108),Z5986,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u110 Z3200 110),Z7008,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z802 u8 8),Z4176,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1546,(R (R Z4765 u8 8) u72 72),Z1546,Z1546⟩,⟨(R u57 Z2493 57),Z6314,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3333,Z7228,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,Z7697,(R u65 Z116 65)⟩,⟨(R Z1037 u116 116),Z4374,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1761 u102 102),(R (R Z4890 u8 8) u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u119 Z2857 119),Z6720,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,⟨(R Z1251 u72 72),Z4530,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5443 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6878 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4054,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1422 91),Z4662,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2270 108),Z6054,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3269,Z7068,Z3269,Z3269⟩⟩,⟨⟨Z830,Z4222,Z830,Z830⟩,⟨(R u91 Z1580 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2563 u52 52),(R (R Z6386 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3380,(R (R Z7268 u52 52) u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,Z7452,(R u65 Z22 65)⟩,⟨Z920,Z4272,Z920,Z920⟩,⟨Z1626,(R (R Z4814 u8 8) u72 72),Z1626,Z1626⟩,⟨(R Z2644 u116 116),(R (R Z6519 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3665,(R (R Z7793 u52 52) u116 116),(R Z188 u72 72)⟩,⟨Z1141,Z4430,Z1141,Z1141⟩,⟨Z1825,(R Z5091 u22 22),Z1825,Z1825⟩,⟨(R u57 Z2916 57),Z6752,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3915 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,Z4570,Z1348,Z1348⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z5505 u22 22),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z3132 121),Z6934,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u13 Z726 13),Z4102,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1500,Z4710,Z1500,Z1500⟩,⟨(R u110 (R Z2379 u102 102) 110),Z6126,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3295,Z7118,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R (R Z7518 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,(R (R Z4842 u8 8) u72 72),Z1648,Z1648⟩,⟨(R (R Z2777 u22 22) u38 38),Z6570,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3750,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u119 Z1183 119),Z4466,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R Z5215 u22 22),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u121 Z2943 121),Z6794,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4000 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1377 27),Z4602,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2163,Z5839,Z2163,Z2163⟩,⟨(R Z3184 u46 46),Z6979,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z780,Z4142,Z780,Z780⟩,⟨Z1534,(R (R Z4745 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6196,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3314,Z7190,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7643,(R u65 Z70 65)⟩,⟨(R Z1011 u52 52),(R Z4352 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4865 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u119 Z2834 119),(R (R Z6691 u52 52) u116 116),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,Z4506,Z1229,Z1229⟩,⟨(R u37 Z1971 37),Z5328,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2975 121),Z6839,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4030 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,Z4636,Z1394,Z1394⟩,⟨(R u108 Z2258 108),Z5998,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u110 Z3204 110),(R (R Z7031 u52 52) u116 116),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z807,Z4184,Z807,Z807⟩,⟨Z1550,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1550,Z1550⟩,⟨(R u121 Z2516 121),(R (R Z6334 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,Z7238,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7708 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R Z1041 u116 116),Z4388,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1773,(R (R Z4900 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2874,(R (R Z6727 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4538,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2054,(R Z5460 u22 22),Z2054,Z2054⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6889,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z683,Z4066,Z683,Z683⟩,⟨(R u91 Z1426 91),Z4670,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2274 108),Z6064,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3273,Z7073,Z3273,Z3273⟩⟩,⟨⟨(R u65 Z859 65),Z4234,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,Z6450,Z2577,Z2577⟩,⟨Z3386,(R (R Z7289 u52 52) u116 116),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7410,(R u1 Z6 1)⟩,⟨Z897,Z4246,Z897,Z897⟩,⟨(R u91 Z1598 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u116 116),(R (R Z6477 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z141,Z3633,Z7738,Z141⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4402,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1799,(R Z4937 u22 22),Z1799,Z1799⟩,⟨(R u119 Z2888 119),Z6734,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z509,Z3864,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4548,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z5466 u22 22),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6897 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u110 Z710 110),Z4078,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1447,Z4684,Z1447,Z1447⟩,⟨(R u110 Z2358 110),(R (R Z6085 u52 52) u116 116),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3278,Z7084,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3475,(R (R Z7464 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z927,Z4284,Z927,Z927⟩,⟨Z1634,(R (R Z4824 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6534,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z193 u72 72),Z3690,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1146 u85 85),Z4442,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z1846 108),Z5128,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2929 57),(R (R Z6760 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3980 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1354,Z4580,Z1354,Z1354⟩,⟨(R u110 Z2148 110),Z5545,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z3143 121),(R (R Z6942 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4116,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1507,Z4720,Z1507,Z1507⟩,⟨(R u47 Z2392 47),(R (R Z6153 u52 52) u116 116),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3301,Z7134,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,Z7530,(R u1 Z43 1)⟩,⟨(R u91 Z977 91),(R Z4323 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z4850 u8 8) u72 72),Z1653,Z1653⟩,⟨Z2784,Z6598,Z2784,Z2784⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3763,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1201,Z4476,Z1201,Z1201⟩,⟨(R u101 Z1898 101),Z5259,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2948 57),(R (R Z6802 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4008 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1382 91),Z4612,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2198 108),Z5958,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3193,Z6993,Z3193,Z3193⟩⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,⟨Z1539,(R (R Z4755 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u110 Z2477 110),(R (R Z6219 u52 52) u116 116),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3321,Z7199,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z7656 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z1018,(R Z4360 u22 22),Z1018,Z1018⟩,⟨(R Z1733 u38 38),(R (R Z4876 u8 8) u72 72),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u119 Z2841 119),(R (R Z6700 u52 52) u116 116),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z462,Z3816,Z462,Z462⟩,⟨Z1238,Z4516,Z1238,Z1238⟩,⟨(R u119 (R u101 Z1996 101) 119),Z5376,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2980 121),Z6848,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R Z4040 u8 8) u72 72),(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R u27 Z1399 27),Z4648,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2263 108),Z6020,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u119 Z3246 119),Z7041,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z819,Z4204,Z819,Z819⟩,⟨(R u27 Z1558 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z6356,Z2547,Z2547⟩,⟨Z3357,(R (R Z7253 u52 52) u116 116),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3436,Z7431,(R u1 Z15 1)⟩,⟨(R Z906 u22 22),(R Z4256 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1609,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1609,Z1609⟩,⟨Z2592,Z6482,Z2592,Z2592⟩⟩,⟨⟨(R Z163 u8 8),Z3642,Z7747,(R Z163 u8 8)⟩,⟨Z1134,Z4416,Z1134,Z1134⟩,⟨Z1813,Z5061,Z1813,Z1813⟩,⟨(R u119 Z2895 119),Z6739,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R u27 Z515 27),Z3875,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1324,Z4556,Z1324,Z1324⟩,⟨(R u121 Z2096 121),(R Z5481 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u108 Z3097 108),Z6905,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z714,Z4086,Z714,Z714⟩,⟨(R u21 (R u13 Z1467 13) 21),Z4696,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u110 Z2365 110),Z6089,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3282,Z7092,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7485 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z932,Z4292,Z932,Z932⟩,⟨Z1641,(R (R Z4831 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u119 (R u101 Z2738 101) 119),(R (R Z6553 u52 52) u116 116),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3696,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),Z4450,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1853 108),Z5156,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z570,(R (R Z3986 u8 8) u72 72),Z570,Z570⟩,⟨Z1358,Z4588,Z1358,Z1358⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5732,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨Z3155,Z6950,Z3155,Z3155⟩⟩,⟨⟨(R Z771 u77 77),Z4123,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1519,Z4730,Z1519,Z1519⟩,⟨(R u47 (R Z2404 u45 45) 47),Z6158,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,⟨Z3306,Z7142,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7543,(R u65 Z63 65)⟩,⟨Z989,(R Z4334 u22 22),Z989,Z989⟩,⟨Z1657,(R (R Z4855 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2794,(R (R Z6615 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R Z350 u72 72),Z3780,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1219,Z4486,Z1219,Z1219⟩,⟨(R u101 Z1903 101),Z5292,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2952 57),Z6820,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4016 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),Z4620,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2251 108),Z5970,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3197,Z7001,Z3197,Z3197⟩⟩,⟨⟨(R Z798 u8 8),Z4166,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1543,(R (R Z4759 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2481,Z6230,Z2481,Z2481⟩,⟨Z3326,Z7206,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3598,(R (R Z7684 u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1029,(R Z4368 u22 22),Z1029,Z1029⟩,⟨Z1752,(R (R Z4886 u8 8) u72 72),Z1752,Z1752⟩,⟨(R u119 Z2854 119),Z6714,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R Z1248 u72 72),Z4524,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2017,(R Z5432 u22 22),Z2017,Z2017⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6859 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z4048 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u27 Z1403 27),Z4658,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),Z6034,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3266,(R (R Z7049 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R Z827 u72 72),Z4214,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3375,(R (R Z7261 u52 52) u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,Z7445,(R u65 Z19 65)⟩,⟨Z914,Z4264,Z914,Z914⟩,⟨Z1620,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1620,Z1620⟩,⟨(R (R Z2619 u52 52) u55 55),Z6498,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R Z167 u8 8),Z3658,Z7773,(R Z167 u8 8)⟩,⟨Z1138,Z4424,Z1138,Z1138⟩,⟨Z1818,Z5076,Z1818,Z1818⟩,⟨Z2905,Z6747,Z2905,Z2905⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1344,Z4564,Z1344,Z1344⟩,⟨Z2117,(R Z5493 u22 22),Z2117,Z2117⟩,⟨(R u57 Z3112 57),Z6909,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z718 u77 77),Z4096,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R Z1496 u77 77),Z4704,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u110 Z2374 110),Z6110,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3291,Z7110,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R (R Z7508 u52 52) u116 116),Z35⟩,⟨(R u27 Z938 27),Z4304,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1645,(R (R Z4837 u8 8) u72 72),Z1645,Z1645⟩,⟨Z2758,Z6558,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),Z3715,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1173 u55 55),Z4460,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u108 Z1862 108),(R Z5208 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2940 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3994 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1372 27),Z4596,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 Z2160 110),Z5751,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3180,Z6972,Z3180,Z3180⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4132 u22 22),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1526 u22 22),(R (R Z4739 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u47 Z2444 47),Z6188,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3311,(R (R Z7167 u52 52) u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7565,(R u65 Z67 65)⟩,⟨Z1001,(R Z4344 u22 22),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4861 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2803 u102 102),Z6628,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3786,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1226 u8 8),Z4500,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z5317 u22 22),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2956 57),Z6829,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z608,(R (R Z4024 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z4628,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2255 108),Z5990,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u110 Z3201 110),(R (R Z7012 u52 52) u116 116),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z803 u8 8),Z4178,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,(R (R Z4766 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u57 Z2497 57),Z6316,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3335,Z7230,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7701 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R Z1038 u116 116),Z4380,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1762,(R (R Z4892 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u119 Z2858 119),Z6721,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,⟨(R Z1252 u72 72),Z4532,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5450 u22 22),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6880 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u13 Z677 13),Z4058,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1423 91),Z4664,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),Z6055,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3270,Z7070,Z3270,Z3270⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4226,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1584 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u52 52),(R (R Z6387 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3382,Z7269,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,Z7453,(R u65 Z23 65)⟩,⟨Z921,Z4276,Z921,Z921⟩,⟨Z1627,(R (R Z4815 u8 8) u72 72),Z1627,Z1627⟩,⟨Z2700,(R (R Z6520 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R Z189 u72 72),Z3666,Z7795,(R Z189 u72 72)⟩,⟨(R Z1142 u85 85),Z4432,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1831,(R Z5098 u22 22),Z1831,Z1831⟩,⟨(R u57 Z2919 57),Z6753,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3974 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1350,Z4572,Z1350,Z1350⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z5506 u22 22),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z3136 121),Z6935,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u47 (R u13 Z728 13) 47),Z4106,(R u47 (R u13 Z728 13) 47),(R u47 (R u13 Z728 13) 47)⟩,⟨Z1501,Z4712,Z1501,Z1501⟩,⟨(R u110 (R Z2380 u102 102) 110),Z6130,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3297,(R (R Z7124 u52 52) u116 116),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z7522,(R u1 Z39 1)⟩,⟨(R u91 Z964 91),(R Z4316 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R (R Z4846 u8 8) u72 72),Z1649,Z1649⟩,⟨(R (R Z2778 u22 22) u38 38),Z6572,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3752,Z300,Z300⟩,⟨(R u119 Z1184 119),Z4468,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1894 101),(R Z5221 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2944 121),Z6795,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z592,(R (R Z4002 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1378 91),Z4604,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z5851,Z2170,Z2170⟩,⟨Z3186,Z6982,Z3186,Z3186⟩⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,⟨Z1535,(R (R Z4749 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u110 (R u108 Z2473 108) 110),Z6202,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,⟨Z3315,Z7191,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7644,(R u65 Z71 65)⟩,⟨(R Z1012 u52 52),(R Z4354 u22 22),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4866 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u119 Z2836 119),(R (R Z6692 u52 52) u116 116),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1231,Z4508,Z1231,Z1231⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5342,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2976 121),Z6840,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z612,(R (R Z4032 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1395 27),Z4638,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),Z6000,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3206,(R (R Z7033 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z810,Z4186,Z810,Z810⟩,⟨Z1551,(R (R Z4772 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u121 Z2519 121),(R (R Z6335 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7727 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R u21 Z1055 21),Z4390,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1786,(R (R Z4901 u8 8) u72 72),Z1786,Z1786⟩,⟨Z2875,Z6728,Z2875,Z2875⟩⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4540,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2058 u102 102),(R Z5461 u22 22),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z3052,Z6890,Z3052,Z3052⟩⟩,⟨⟨Z685,Z4068,Z685,Z685⟩,⟨(R u91 Z1427 91),Z4672,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),Z6066,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3274,Z7074,Z3274,Z3274⟩⟩,⟨⟨(R u65 Z866 65),Z4238,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z6454,Z2584,Z2584⟩,⟨Z3388,Z7399,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,Z7424,(R u1 Z7 1)⟩,⟨Z898,Z4250,Z898,Z898⟩,⟨Z1603,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1603,Z1603⟩,⟨(R Z2589 u116 116),(R (R Z6478 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z149,Z3635,Z7740,Z149⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4404,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1800,(R Z4956 u22 22),Z1800,Z1800⟩,⟨(R u119 Z2889 119),Z6736,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨Z510,Z3866,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4550,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),(R Z5467 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6898,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z711,Z4080,Z711,Z711⟩,⟨(R u21 Z1449 21),Z4688,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u110 Z2359 110),(R (R Z6086 u52 52) u116 116),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3279,Z7085,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7465,(R u65 Z28 65)⟩,⟨Z929,Z4286,Z929,Z929⟩,⟨Z1635,(R (R Z4826 u8 8) u72 72),Z1635,Z1635⟩,⟨(R u119 (R u101 Z2729 101) 119),Z6536,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3691,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1147,Z4444,Z1147,Z1147⟩,⟨Z1848,Z5141,Z1848,Z1848⟩,⟨(R u121 Z2930 121),Z6761,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3982 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,Z4582,Z1355,Z1355⟩,⟨(R u110 Z2150 110),Z5611,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z3144 121),Z6943,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u47 Z744 47),Z4118,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1512,Z4724,Z1512,Z1512⟩,⟨(R u47 Z2401 47),(R (R Z6154 u52 52) u116 116),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3303,Z7136,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R (R Z7535 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),(R Z4326 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R (R Z4852 u8 8) u72 72),Z1654,Z1654⟩,⟨Z2788,Z6600,Z2788,Z2788⟩⟩,⟨⟨(R Z326 u5 5),Z3773,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1206,Z4478,Z1206,Z1206⟩,⟨(R u101 Z1899 101),Z5262,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2949 57),Z6803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4010 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1383 91),Z4614,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z5960,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u110 Z3194 110),(R (R Z6997 u52 52) u116 116),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,⟨Z1540,(R (R Z4756 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u108 Z2478 108),(R (R Z6220 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3322,Z7201,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R (R Z7663 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1021,(R Z4362 u22 22),Z1021,Z1021⟩,⟨(R Z1734 u38 38),(R (R Z4882 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u119 Z2850 119),Z6706,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,⟨Z1240,Z4518,Z1240,Z1240⟩,⟨(R u101 Z1997 101),Z5415,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2981 121),(R (R Z6852 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R Z4042 u8 8) u72 72),(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R u27 Z1400 27),Z4652,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z6026,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3260 u111 111),Z7042,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z822,Z4206,Z822,Z822⟩,⟨(R u27 Z1559 27),(R (R Z4780 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2548,Z6358,Z2548,Z2548⟩,⟨Z3359,Z7254,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3437,Z7434,(R u1 Z16 1)⟩,⟨(R Z908 u22 22),Z4258,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1610,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1610,Z1610⟩,⟨(R Z2593 u116 116),Z6484,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3644,(R (R Z7763 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z1135,Z4420,Z1135,Z1135⟩,⟨Z1814,Z5065,Z1814,Z1814⟩,⟨Z2899,Z6740,Z2899,Z2899⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1329,Z4558,Z1329,Z1329⟩,⟨(R u121 Z2102 121),(R Z5487 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3100 u116 116),Z6906,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u110 Z715 110),Z4088,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1477,Z4698,Z1477,Z1477⟩,⟨(R u110 Z2367 110),Z6091,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3283,Z7107,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7502,(R u65 Z32 65)⟩,⟨Z933,Z4294,Z933,Z933⟩,⟨Z1642,(R (R Z4832 u8 8) u72 72),Z1642,Z1642⟩,⟨(R u119 (R u101 Z2740 101) 119),(R (R Z6554 u52 52) u116 116),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3707,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1154,Z4454,Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z5165,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2934 121),Z6783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z576,(R (R Z3988 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1364 27),Z4590,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2157 108),Z5735,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3158,Z6951,Z3158,Z3158⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4126,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R Z1521 u22 22),Z4732,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u47 (R Z2406 u45 45) 47),Z6166,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,⟨Z3307,(R (R Z7148 u52 52) u116 116),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7545,(R u65 Z64 65)⟩,⟨Z990,(R Z4336 u22 22),Z990,Z990⟩,⟨Z1658,(R (R Z4856 u8 8) u72 72),Z1658,Z1658⟩,⟨Z2797,(R (R Z6616 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z352,Z3782,Z352,Z352⟩,⟨(R (R Z1222 u8 8) u22 22),Z4488,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5313 u22 22),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 Z2953 57),Z6821,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,(R (R Z4018 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1388 91),Z4622,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),Z5974,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u110 Z3198 110),(R (R Z7005 u52 52) u116 116),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z799 u8 8),Z4170,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1544,(R (R Z4761 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2488,Z6294,Z2488,Z2488⟩,⟨Z3327,Z7207,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3599,Z7688,(R u1 Z101 1)⟩,⟨Z1032,Z4370,Z1032,Z1032⟩,⟨(R Z1759 u102 102),(R (R Z4887 u8 8) u72 72),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u119 Z2855 119),Z6716,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨Z1249,Z4526,Z1249,Z1249⟩,⟨Z2028,(R Z5433 u22 22),Z2028,Z2028⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6860,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u13 Z673 13),Z4050,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u27 Z1404 27),Z4659,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2268 108),Z6042,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3267,Z7050,Z3267,Z3267⟩⟩,⟨⟨(R Z828 u72 72),Z4218,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2561,Z6372,Z2561,Z2561⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R (R Z7449 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z916,Z4266,Z916,Z916⟩,⟨Z1621,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1621,Z1621⟩,⟨(R u119 Z2632 119),(R (R Z6517 u52 52) u116 116),(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z177,Z3661,Z7775,Z177⟩,⟨Z1139,Z4426,Z1139,Z1139⟩,⟨Z1819,(R Z5089 u22 22),Z1819,Z1819⟩,⟨(R Z2911 u116 116),Z6749,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3883,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1345,Z4566,Z1345,Z1345⟩,⟨Z2126,(R Z5495 u22 22),Z2126,Z2126⟩,⟨(R u57 Z3116 57),(R (R Z6913 u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z724,Z4098,Z724,Z724⟩,⟨(R (R Z1498 u77 77) u85 85),Z4706,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z6114,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3293,(R (R Z7114 u52 52) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z7509,(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4306,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,(R (R Z4838 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3716,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u119 Z1181 119),Z4462,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1867 u116 116),(R Z5210 u22 22),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2941 121),Z6790,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3996 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1374 27),Z4598,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2161 110),Z5752,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R Z3181 u46 46),Z6974,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,⟨Z1527,(R (R Z4740 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u47 Z2445 47),Z6190,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3312,(R (R Z7169 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7633,(R u65 Z68 65)⟩,⟨Z1003,(R Z4346 u22 22),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4862 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2804 u102 102),(R (R Z6689 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3789,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4502,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u37 Z1962 37),(R Z5323 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2973 121),Z6830,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4026 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1392 91),Z4630,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2256 108),Z5994,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3202,Z7013,Z3202,Z3202⟩⟩,⟨⟨Z804,Z4180,Z804,Z804⟩,⟨Z1548,(R (R Z4767 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u57 Z2499 57),Z6318,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3337,(R (R Z7234 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7702,(R u65 Z118 65)⟩,⟨(R Z1039 u116 116),Z4382,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1763 u102 102),(R (R Z4898 u8 8) u72 72),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2859,Z6722,Z2859,Z2859⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R Z1253 u72 72),Z4534,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5452 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6882,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u13 Z679 13),Z4060,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u91 Z1424 91),Z4666,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2272 108),Z6058,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3271,Z7071,Z3271,Z3271⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4228,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1585 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R (R Z6388 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3384,Z7271,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,(R (R Z7457 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z922,Z4278,Z922,Z922⟩,⟨Z1628,(R (R Z4819 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u37 Z2708 37),Z6521,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z190 u72 72),Z3668,(R (R Z7812 u52 52) u116 116),(R Z190 u72 72)⟩,⟨(R Z1143 u85 85),Z4434,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5099 u22 22),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2921 57),Z6754,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3976 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1351,Z4574,Z1351,Z1351⟩,⟨(R Z2141 u44 44),(R Z5507 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3137 121),Z6936,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z729,Z4108,Z729,Z729⟩,⟨Z1503,Z4714,Z1503,Z1503⟩,⟨(R u110 (R Z2381 u102 102) 110),Z6134,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3298,Z7128,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z7523,(R u1 Z40 1)⟩,⟨(R u91 Z967 91),(R Z4318 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R (R Z4847 u8 8) u72 72),Z1650,Z1650⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6586 u52 52) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3754,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u119 Z1193 119),Z4470,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1895 101),Z5228,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2945 121),Z6796,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z593,(R (R Z4003 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1379 91),Z4606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2181 47),Z5872,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u110 Z3187 110),Z6983,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,⟨Z1536,(R (R Z4751 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6204,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3316,Z7192,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R (R Z7648 u52 52) u116 116),Z87⟩,⟨(R Z1014 u52 52),(R Z4355 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4867 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u119 Z2837 119),(R (R Z6697 u52 52) u116 116),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R Z455 u77 77),Z3811,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1232,Z4510,Z1232,Z1232⟩,⟨(R u101 Z1985 101),Z5352,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2977 121),(R (R Z6844 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u13 Z621 13),(R (R Z4034 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u27 Z1396 27),Z4642,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2260 108),(R (R Z6014 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3211,Z7035,Z3211,Z3211⟩⟩,⟨⟨Z813,Z4190,Z813,Z813⟩,⟨Z1552,(R (R Z4773 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u121 Z2529 121),(R (R Z6336 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,(R (R Z7244 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7729 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u21 Z1060 21),Z4394,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1787,(R (R Z4902 u8 8) u72 72),Z1787,Z1787⟩,⟨Z2879,Z6730,Z2879,Z2879⟩⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4542,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2059 u72 72) u102 102),(R Z5462 u22 22),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6891,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z688,Z4070,Z688,Z688⟩,⟨(R u91 Z1428 91),Z4676,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6068,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3275,(R (R Z7078 u52 52) u116 116),Z3275,Z3275⟩⟩,⟨⟨(R Z878 u85 85),Z4240,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6456,Z2585,Z2585⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41540 ok41540)
