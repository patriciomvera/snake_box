import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s31455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1117002668415320136) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 1112510065246175268) (lf 745539) (lf 745539)) (node (lf 13503584176538449985582) (lf 8781650068370359042084) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 167130062749736) (lf 9150539909450900865052) (lf 167130062749736) (lf 167130062749736)) (node (lf 9003002017000365523092) (lf 8707529810309797806088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 7822230220957885309060) (lf 900827139937992756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 8781343811501069385742) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841345)) (node (node (lf 2080595983) (lf 1008889889079164952) (lf 2080595983) (lf 2080595983)) (node (lf 12819325103) (lf 9371846814931498893376) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 8707754996888236507156) (lf 134705543946405) (lf 134705543946405)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 1144050654458658936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989263) (lf 1153024867290767420) (lf 6375989263) (lf 6375989263)) (node (lf 1007733) (lf 8707854098070271393852) (lf 1007733) (lf 1007733))) (node (node (lf 11544002692) (lf 1008892084880957468) (lf 11544002692) (lf 11544002692)) (node (lf 103915996881045) (lf 8412490003615593103390) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255833) (lf 8191093033839028895752) (lf 15101255833) (lf 15101255833)) (lf 17114816747)) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 8265006130714777223212) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195679) (lf 9445579720543152078862) (lf 123710025195679) (lf 123710025195679)) (lf 17249067233)) (node (node (lf 6509813789) (lf 810740301567524904) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922748) (lf 9150621013826612281444) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870067985174806694) (lf 8707601877799440515098) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 6420178592157042720796) (lf 7315234853) (lf 7315234853)) (node (lf 1843345) (lf 1112511168515915868) (lf 1843345) (lf 1843345)) (node (lf 1859763) (lf 8781641078763290329156) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 878296496611885096) (lf 1187977) (lf 1187977)) (node (lf 2023609) (lf 6641611585233067819048) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 9445615746041636225032) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 1026937276360065108) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 7379562416274619760686) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 8707863079980758712334) (lf 8657838175) (lf 8657838175)) (lf 3383707)) (node (node (lf 15235063971) (lf 954857688666898476) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 1112511162878771208) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 8707755000186771390490) (lf 893035) (lf 893035)) (lf 3309885))) (node (node (node (lf 13355835527) (lf 107213659177000) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 8486258964412544385052) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 6051171642093026263048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114389) (lf 9445795924111591833670) (lf 16712114389) (lf 16712114389))) (node (node (lf 83417800140907063963435012) (lf 1026927928967725100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 8486367057400671240232) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 5682263785514463297550) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884)) (node (node (lf 51131384569883) (lf 1035953271707844708) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 9371972905825460846638) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 8781388850795878055956) (lf 15772475619) (lf 15772475619)) (lf 3277077)) (node (node (lf 95119098552453) (lf 954865385248292922) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528773) (lf 1112518859862933518) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845590572) (lf 8781496945983028166692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)))) (node (node (node (node (lf 286727) (lf 3342687) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 1008923973939626070) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1071955128611618852) (lf 1695939) (lf 1695939)) (node (lf 16040943791) (lf 9445804912619148918820) (lf 16040943791) (lf 16040943791))) (node (node (lf 6198790635083801870468) (lf 1008913529116033048) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1532083) (lf 9371909845535072895004) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 6936669400828223897608) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249018041)) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221082) (lf 9298275998224501112872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616763703452) (lf 7305649321597894688782) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 864776900026302492) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9298276011418640646208) (lf 17114325167) (lf 17114325167)) (node (lf 1099004218327990436) (lf 8707854076080038838292) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309861))) (node (node (node (lf 873787397950718084) (lf 3260783) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166412497032) (lf 7084306412609045069848) (lf 101166412497032) (lf 101166412497032)) (node (lf 1958095) (lf 999906881429028932) (lf 1958095) (lf 1958095)) (node (lf 2056437) (lf 8781650081564498575420) (lf 2056437) (lf 2056437))) (node (node (lf 1216014783430647814) (lf 1135014318951071772) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 6936804533563976614036) (lf 8265042151815214858270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950549) (lf 7231970428395444469768) (lf 16711950549) (lf 16711950549)) (lf 16846119099)) (node (node (lf 10268876937) (lf 1144021520621748288) (lf 10268876937) (lf 10268876937)) (node (lf 35738221977629) (lf 9371846803936382615596) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 8707745986390446866446) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751809)) (node (node (lf 4362313753) (lf 954855489643642920) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 806229004821676040) (lf 581699) (lf 581699)) (node (lf 8121016393) (lf 8191201130125690634266) (lf 8121016393) (lf 8121016393)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 8264852999531353325596) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 1112519964609069148) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 9445732872617296904260) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 954870334661230632) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 8264925063722461151272) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 8781541966586139164680) (lf 6241869851) (lf 6241869851)) (lf 141304224719069)) (node (node (lf 120407194820755) (lf 1144030866671910996) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100906021021) (lf 9298023799943902789678) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 9445795893325266255886) (lf 15101321437) (lf 15101321437)) (lf 3260681)) (node (node (lf 55528357437477) (lf 900815592649981998) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 1153019920025387016) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 8707854079378573721626) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 1122313) (lf 107214867136570) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 7084333436405832597532) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916693) (lf 8117206978352254140424) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 9445732885811436437596) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626131) (lf 878300895061114926) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639513) (lf 8265042157312772997160) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 7305577264003856629774) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634747966)) (node (node (lf 51131384569877) (lf 1117019164512288870) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 7084387492795500675124) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 125906229502117) (lf 900825488254632000) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1112492471986126868) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 8191237164420267802660) (lf 15906726061) (lf 15906726061)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3178857) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 1117015862554853472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 999902483382517820) (lf 1925315) (lf 1925315)) (node (lf 17114718383) (lf 8707746011679214305340) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767399558) (lf 1135014318682636312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538930286613) (lf 9150611967044938924060) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967038151) (lf 8191047997842755108872) (lf 14967038151) (lf 14967038151)) (lf 8389615723)) (node (node (lf 10671546515) (lf 900827140340645946) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 7379481350381815316524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 8781388847497343172622) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238421270592)) (node (node (lf 122606218043535) (lf 864777999537930270) (lf 122606218043535) (lf 122606218043535)) (node (lf 532543) (lf 8486529204579442917448) (lf 532543) (lf 532543)) (node (lf 7449927751) (lf 8781650059574266019860) (lf 7449927751) (lf 7449927751)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966160048162) (lf 6641602569237720039448) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13893165199) (lf 1071964475467087940) (lf 13893165199) (lf 13893165199)) (node (lf 2056439) (lf 9445804925813288452156) (lf 2056439) (lf 2056439))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 6641602578033813061672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711852185) (lf 8707709954294892953608) (lf 16711852185) (lf 16711852185)) (lf 70926889492541)) (node (node (lf 1269787) (lf 1026930679290298440) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 9150611975841031946284) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 8191246159524894654478) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17249018049)) (node (node (lf 1297071879068287000) (lf 1035920282936459304) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 1112492471180820488) (lf 1859779) (lf 1859779)) (node (lf 8120999977) (lf 7305793443383040573466) (lf 8120999977) (lf 8120999977)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 6420223628153316507676) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 1153057309192093790) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 8191345269503022563398) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 9297942731852075089960) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 8781641045777941495816) (lf 16846135515) (lf 16846135515)) (lf 139104664527037)) (node (node (lf 981886983818403986) (lf 1117010368419266646) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557073053) (lf 9150485876150976970798) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843421) (lf 8117261028144852451348) (lf 1843421) (lf 1843421)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 1116988374764159022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 846775145766289422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 8781650062872800903194) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 9740205152082650513412) (lf 117660831580246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362461229) (lf 9297996768450533867548) (lf 4362461229) (lf 4362461229)) (node (lf 16443482325) (lf 9445372551661757775880) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 8781713150650979549278) (lf 991351) (lf 991351))) (node (node (lf 99516071190661) (lf 1008901980485607470) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 9371846801737359360040) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 8781316789903305113614) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 14832345243) (lf 1144050657881211000) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 9298185932829023305780) (lf 8523341883) (lf 8523341883)) (node (lf 6778560549) (lf 9445579723841686962196) (lf 6778560549) (lf 6778560549)) (lf 3293467)) (node (node (lf 8412526037914533249156) (lf 1026926277821235264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 1112519959777230868) (lf 13490512009) (lf 13490512009)) (node (lf 16980484269) (lf 8117459195324550135844) (lf 16980484269) (lf 16980484269)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 1135032460087623780) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 1071960077420576828) (lf 6375989319) (lf 6375989319)) (node (lf 1958125) (lf 8707755018878469062716) (lf 1958125) (lf 1958125))) (node (node (lf 11611119749) (lf 878304192388087836) (lf 11611119749) (lf 11611119749)) (node (lf 93091568007182266614972436) (lf 8264898036627138740254) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 6936714436824497684488) (lf 14430150857) (lf 14430150857)) (lf 17114833147)) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 7084360466799689891884) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 8117414147233648443406) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249067261)) (node (node (lf 999903581552459926) (lf 1026907586123563038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1056833) (lf 9150620998433449492552) (lf 1056833) (lf 1056833)) (node (lf 1108016365720846534) (lf 9445804903823055896596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178801))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 368677) (lf 7379562404179991855128) (lf 368677) (lf 368677)) (node (lf 1843407) (lf 1071965574978715718) (lf 1843407) (lf 1843407)) (node (lf 2056419) (lf 8781541999571487998020) (lf 2056419) (lf 2056419))) (node (node (lf 927837191354310790) (lf 1026927928028200990) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515699) (lf 8412490009113151242280) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 8117450172732132589576) (lf 16711753881) (lf 16711753881)) (lf 114852675792889672658288700)) (node (node (lf 10404369013426501156891) (lf 1144024264971190339) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95509714830349899516968988) (lf 7379508373079091216430) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 8191345238716696985614) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227907)) (node (node (lf 1297089473536032792) (lf 783720902826508332) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940559313576148996) (lf 1112497968739041288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621361843396739112) (lf 8781532969282489057306) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3309953) (lf 11208302727) (lf 11208302727)) (node (lf 385039) (lf 7822176177757792567324) (lf 385039) (lf 385039)) (node (lf 64327672045637) (lf 1153057310131617900) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 8707863110767084290118) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 878304193461829676) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543157) (lf 9371783751342576058408) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 9445732839631948070920) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131196)) (node (node (lf 4093878299) (lf 1035951072684589152) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971885) (lf 8486511175887282241582) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 9445426601454356086804) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 125905424130211) (lf 954862086713409588) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 891811142040076302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792429613) (lf 7231970443788607258660) (lf 68726792429613) (lf 68726792429613)) (lf 3293511))) (node (node (node (lf 84122371432583) (lf 136352529252472) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369129474180087848) (lf 8486403079600620503068) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16443416725) (lf 7231790284410349322248) (lf 16443416725) (lf 16443416725)) (lf 2040055)) (node (node (lf 7822122132367603810436) (lf 1116999921649516590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 9150593959243499175976) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 7305604285601620901902) (lf 139103053766813) (lf 139103053766813)) (lf 9408965512754617893054)) (node (node (lf 121508719730837) (lf 774702708455473176) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575611) (lf 9371846811632964010042) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 8707745989688981749780) (lf 125909316706469) (lf 125909316706469)) (lf 3244321)) (node (node (lf 3154452519) (lf 1144019868133081152) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 1112518860668239898) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 8707854084876131860516) (lf 69826438324327) (lf 69826438324327)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 11342766215) (lf 1144024266179592264) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 999897534573559844) (lf 876611) (lf 876611)) (node (lf 13503584176538181550126) (lf 9445732855025110859812) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 110511187435657) (lf 878307490654584856) (lf 110511187435657) (lf 110511187435657)) (node (lf 434227) (lf 8265105201110486532124) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 8781316786604770230280) (lf 1761367) (lf 1761367)) (lf 13872528070710259515448)) (node (node (lf 2080579607) (lf 1008913530995081268) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 9371972902526925963304) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266232520916) (lf 9445426598155821203470) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023808609)) (node (node (lf 6375596059) (lf 1134990678645768216) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 9298167925027583557696) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 8781541973183208931348) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 101166412513444) (lf 1144052853481914492) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449731087) (lf 1153057306910392380) (lf 7449731087) (lf 7449731087)) (node (lf 1007699) (lf 8781641074365243818044) (lf 1007699) (lf 1007699))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 8264925058224903012382) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868617) (lf 8707601867903835865096) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 10268893333) (lf 1035935129564659776) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 8412580083304722071596) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025162911) (lf 7305793436785970806798) (lf 123710025162911) (lf 123710025162911)) (lf 17249067201)) (node (node (lf 4362330137) (lf 837761899331797032) (lf 4362330137) (lf 4362330137)) (node (lf 140750441922744) (lf 9372081021903331885156) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121016421) (lf 8781388854094412939290) (lf 8121016421) (lf 8121016421)) (lf 3326257))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 7315365933) (lf 7084261378811794538524) (lf 7315365933) (lf 7315365933)) (node (lf 123159128375440) (lf 1062970470351863900) (lf 123159128375440) (lf 123159128375440)) (node (lf 1728691) (lf 9445723865418042146884) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 878300894658461736) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 6862972514117985091624) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 8117459179931387346952) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 1035944475614822484) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 8265006131814288850990) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 8781650056275731136526) (lf 8657838173) (lf 8657838173)) (lf 3178761)) (node (node (lf 1017911383462019235) (lf 1026915282704957484) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026930679425286276) (lf 1062947927477813256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909419) (lf 8781541976481743814682) (lf 909419) (lf 909419)) (lf 3326269))) (node (node (node (lf 13355901063) (lf 107213927612460) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 9150341751067296202780) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509764628) (lf 6936615357632695353352) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114357) (lf 9445804931310846591046) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980732527781374738436) (lf 1035935128222482476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 9150449844055423057960) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 6051198666989325418510) (lf 68725987057749) (lf 68725987057749)) (lf 2089087)) (node (node (lf 4093878293) (lf 1117018065000661092) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401697948) (lf 9150620984139798331438) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 9445471637450629873684) (lf 15504007331) (lf 15504007331)) (lf 3293461)) (node (node (lf 125905692598437) (lf 1008908580776837178) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 1071955127135223822) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399468076) (lf 9445579732637779984420) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293515)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 1144031962760986710) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 1153019921904435236) (lf 1794255) (lf 1794255)) (node (lf 17114718439) (lf 7305793462074738245692) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379382255801213173892) (lf 1026927927625547800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466531) (lf 8412724189696705167388) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 7231817306008113594376) (lf 14967038163) (lf 14967038163)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065261234) (lf 9372080988917983051816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232471708) (lf 8117306060842591354894) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590849)) (node (node (lf 105014032031887) (lf 1008892088102420508) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9371900862525073948744) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 8781641052375011262484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 3154485283) (lf 7379454317788934766616) (lf 3154485283) (lf 3154485283)) (node (lf 1695887) (lf 1112511166905303108) (lf 1695887) (lf 1695887)) (node (lf 2007267) (lf 9445732868219250393148) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430770703) (lf 1144021518205829148) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 7305757404690416893960) (lf 15101239449) (lf 15101239449)) (lf 9372081034554964132026)) (node (node (lf 12416393365) (lf 954873085252239432) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 8412670155297269645356) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 8781532962685419290638) (lf 140202699612319) (lf 140202699612319)) (lf 17249050849)) (node (node (lf 6509797401) (lf 963862688898400296) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 806234502379896840) (lf 1614019) (lf 1614019)) (node (lf 8121016361) (lf 8707709964190497603610) (lf 8121016361) (lf 8121016361)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 8412426952121298173980) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 1062971569863491678) (lf 14295916691) (lf 14295916691)) (node (lf 8121131109) (lf 8781713136357328388164) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 1008913530189774888) (lf 14161191059) (lf 14161191059)) (node (lf 1564823) (lf 8412499016312405999656) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 9445624753240890982408) (lf 6376087579) (lf 6376087579)) (lf 141304224653533)) (node (node (lf 837756402579759250) (lf 1008923977362178134) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557138605) (lf 8265042160611307880494) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 9445804900524521013262) (lf 1843423) (lf 1843423)) (lf 3293449)) (node (node (lf 55528894308389) (lf 1008901983707070510) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 806225706689396750) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943843) (lf 8781641055673546145818) (lf 16040943843) (lf 16040943843)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 107215269789760) (lf 40134926082057) (lf 40134926082057)) (node (lf 130854635823246) (lf 8264925057125391384604) (lf 130854635823246) (lf 130854635823246)) (node (lf 121510330785989) (lf 8190993954647226564616) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 8781713149551467921500) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 878307492130979886) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 8412616109902717845544) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 8117234003248553295886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634616894)) (node (node (lf 10537361557) (lf 1135033563021803622) (lf 10537361557) (lf 10537361557)) (node (lf 4362592287) (lf 9297996781644673400884) (lf 4362592287) (lf 4362592287)) (node (lf 6778806341) (lf 8191201126827155750932) (lf 6778806341) (lf 6778806341)) (lf 3195163)) (node (node (lf 6641602578041397330052) (lf 954868683783176256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 882803943187972116) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 8707745998485074772004) (lf 139104127639725) (lf 139104127639725)) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 1135030261064368224) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1112511166368432188) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 8781532987974186729532) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7379454317793767399556) (lf 1144021517937393688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538661720085) (lf 9298185919634883772444) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 8707556831907562078216) (lf 14430036119) (lf 14430036119)) (lf 8389615675)) (node (node (lf 14429642899) (lf 954870335869190202) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8486285994806401679404) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 9445471634152094990350) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238152835136)) (node (node (lf 122608365592719) (lf 900806796556959774) (lf 122608365592719) (lf 122608365592719)) (node (lf 532541) (lf 9150611991234194735176) (lf 532541) (lf 532541)) (node (lf 131407143526599) (lf 9445732846229017837588) (lf 131407143526599) (lf 131407143526599)) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965370924) (lf 8412490000317058220056) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040845519) (lf 1153029268759904324) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 8117459212916736180292) (lf 2023651) (lf 2023651))) (node (node (lf 927828394321764486) (lf 954870333990141982) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 466967) (lf 6862963506918730334248) (lf 466967) (lf 466967)) (node (lf 16711950537) (lf 8781496930589865377800) (lf 16711950537) (lf 16711950537)) (lf 70926889361469)) (node (node (lf 32437673631771) (lf 1035937878545055816) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 9298185928430976794668) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 8707754993589701623822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17248821441)) (node (node (lf 1297089471254331416) (lf 1116985076229275688) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1613893) (lf 882803942382665736) (lf 1613893) (lf 1613893)) (node (lf 6778593321) (lf 8117450182627737239578) (lf 6778593321) (lf 6778593321)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 15906349229) (lf 6862945485923151052828) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 1071986465699643500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 8707854103567829532742) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023575) (lf 9371729708147047514152) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 9445723832432693313544) (lf 14832853147) (lf 14832853147)) (lf 139104664395965)) (node (node (lf 981886983952621714) (lf 1135024766928781398) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472877) (lf 9298059828740921819182) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821469) (lf 8191048004439824875540) (lf 17248821469) (lf 17248821469)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 1144009972528431150) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 1112492471583473678) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478821) (lf 9445732849527552720922) (lf 68726792478821) (lf 68726792478821)) (lf 3162439))) (node (node (node (lf 79791760605869319544422404) (lf 123158389719136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362461225) (lf 7379562406379015110684) (lf 4362461225) (lf 4362461225)) (node (lf 14832803989) (lf 5682263782215928414216) (lf 14832803989) (lf 14832803989)) (node (lf 1040503) (lf 9445795937305731367006) (lf 1040503) (lf 1040503))) (node (node (lf 117110136316053) (lf 1008913530592428078) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 8412679160297501147176) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 9445399576558056931342) (lf 123709890978005) (lf 123709890978005)) (lf 9445881521099734106302)) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 7379562422871689527354) (lf 4228243487) (lf 4228243487)) (node (lf 59930162274341) (lf 7305793440084505690132) (lf 59930162274341) (lf 59930162274341)) (lf 3326235)) (node (node (lf 8412526040113556504708) (lf 1035933477075992640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 846775146571595802) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 8707755005684329529380) (lf 139104127590573) (lf 139104127590573)) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 335881) (lf 1117019161089736806) (lf 335881) (lf 335881)) (node (lf 7449731143) (lf 1112519962461585468) (lf 7449731143) (lf 7449731143)) (node (lf 2105583) (lf 8781541995173441486908) (lf 2105583) (lf 2105583))) (node (node (lf 10470162564) (lf 878307490923020316) (lf 10470162564) (lf 10470162564)) (node (lf 93091568025196665124454420) (lf 8412471989217083588638) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711868629) (lf 7231862342004387381256) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 9297969755648862617644) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 8191201123528620867598) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002337)) (node (node (lf 999903581552459918) (lf 1144001176435408926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 9371981927318366765128) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720846502) (lf 7231862351899992031258) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 499757) (lf 8265006119719660945432) (lf 499757) (lf 499757)) (node (lf 1695889) (lf 1153030368271532102) (lf 1695889) (lf 1695889)) (node (lf 2056403) (lf 9445624786226239815748) (lf 2056403) (lf 2056403))) (node (node (lf 9731956873) (lf 1035935127282958366) (lf 9731956873) (lf 9731956873)) (node (lf 1564857) (lf 8486276985408123666472) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 8191237149027105013768) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 114852675792889672121417788)) (node (node (lf 10404369013426366930962) (lf 1144024269602144328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187765) (lf 8412526041208705155118) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 8707854072781503954958) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 1335331) (lf 810742500590780460) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 990890333439754248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843262521384) (lf 9445615755937240875034) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3178813))) (node (node (node (lf 13355786375) (lf 107212585435160) (lf 13355786375) (lf 13355786375)) (node (lf 909359) (lf 7895963154052764991516) (lf 909359) (lf 909359)) (node (lf 51132995510293) (lf 1153052358504087662) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 8781650087062056714310) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 7379562412976084877352) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 8781713103371979554824) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345000124)) (node (node (lf 6241361947) (lf 1117015865977405536) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 8486529190285791756334) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 7231862348601457147924) (lf 7181475939) (lf 7181475939)) (lf 3178773)) (node (node (lf 99517413499043) (lf 1026919680751468596) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 990890333842407438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441399517284) (lf 7305757420083579682852) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 138551552508028) (lf 92918464454791) (lf 92918464454791)) (node (lf 167128854790184) (lf 9150485866255372320796) (lf 167128854790184) (lf 167128854790184)) (node (lf 134705007206597) (lf 7305577260705321746440) (lf 134705007206597) (lf 134705007206597)) (lf 2089207)) (node (node (lf 7822230220957885309074) (lf 1135014320159031342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8117261024846317568014) (lf 139103322218709) (lf 139103322218709)) (lf 2105473)) (node (node (lf 14832607389) (lf 783709907710230552) (lf 14832607389) (lf 14832607389)) (node (lf 12953575599) (lf 9298185936127558189114) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 8781532965983954173972) (lf 134706081079493) (lf 134706081079493)) (lf 3277089)) (node (node (lf 6912548903) (lf 1008916277358231624) (lf 6912548903) (lf 6912548903)) (node (lf 1646729) (lf 882803944261713956) (lf 1646729) (lf 1646729)) (node (lf 69826438324271) (lf 8781641061171104284708) (lf 69826438324271) (lf 69826438324271)) (lf 3293533))))) (node (node (node (node (node (lf 286725) (lf 3293535) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 1008922874427998292) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1062947929356861476) (lf 876635) (lf 876635)) (node (lf 16040943847) (lf 8781713118765142343716) (lf 16040943847) (lf 16040943847))) (node (node (lf 110512261177481) (lf 900827138058944536) (lf 110512261177481) (lf 110512261177481)) (node (lf 483379) (lf 8412679153700431380508) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 9445399573259522048008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018101)) (node (node (lf 5838675991) (lf 1026927929504596020) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 9150620980841263448104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 6936714440123032567822) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808577)) (node (node (lf 6375596047) (lf 756690508969213980) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 9371954901322555981888) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 9445624759837960749076) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 6346436649659320827928) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695943) (lf 891820490371940420) (lf 1695943) (lf 1695943)) (node (lf 111830139851395718072385586) (lf 9445723861019995635772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1215997190170861574) (lf 1026927927893983260) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460757) (lf 7379562407478526738462) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430052505) (lf 8781388844198808289288) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 10268893321) (lf 1116999922857476160) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 9150449846254446313516) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 8117450176030667472910) (lf 140202833862815) (lf 140202833862815)) (lf 141304358772929)) (node (node (lf 6509813785) (lf 864783497096069160) (lf 6509813785) (lf 6509813785)) (node (lf 140750441906360) (lf 806222407751811080) (lf 140750441906360) (lf 140750441906360)) (node (lf 6913040457) (lf 7231970438291049119770) (lf 6913040457) (lf 6913040457)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 7379409283991684235292) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 1112518865097424988) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 8707863109667572662340) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 878307491728326696) (lf 1812111379) (lf 1812111379)) (node (lf 1466535) (lf 7084333443002902364200) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 120407060603027) (lf 1117009268907638868) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399599773) (lf 8412580084404233699374) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088922204) (lf 9445732842930482954254) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3211529)) (node (node (lf 1351717) (lf 1035922481959714860) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1112518859460280328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 9445624763136495632410) (lf 16040960235) (lf 16040960235)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 107214061830190) (lf 13356032135) (lf 13356032135)) (node (lf 104465350049934) (lf 9297915703657241051164) (lf 104465350049934) (lf 104465350049934)) (node (lf 14832804051) (lf 7231763262812585050120) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 8707863122861712195676) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 1116999921515298860) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705081) (lf 9298023796645367906344) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 6936642382528994508814) (lf 53332555767837) (lf 53332555767837)) (lf 70927023726687)) (node (node (lf 6241361941) (lf 1135032463510175844) (lf 6241361941) (lf 6241361941)) (node (lf 9298010295745849426076) (lf 9298194936729743179822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772442787) (lf 7231970434992514236436) (lf 15772442787) (lf 15772442787)) (lf 3375385)) (node (node (lf 125906229469349) (lf 1116994971833925690) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528713) (lf 1112519959374577678) (lf 4899528713) (lf 4899528713)) (node (lf 15906726117) (lf 7305793448880598712356) (lf 15906726117) (lf 15906726117)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1026943870007279712) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 882808893070671932) (lf 1925327) (lf 1925327)) (node (lf 16040911023) (lf 8117450201319434911804) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454313395251101828) (lf 1035935126880305176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 7305604282303086018568) (lf 14430134471) (lf 14430134471)) (lf 2056315)) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 6862972516317008347180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8191093037137563779086) (lf 1826911) (lf 1826911)) (lf 70926889394241)) (node (node (lf 122606218076303) (lf 756691608480841758) (lf 122606218076303) (lf 122606218076303)) (node (lf 9371810785588751483038) (lf 9371909869724328706120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820014244) (lf 9445723839029763080212) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 3959808045) (lf 8264898033328603856920) (lf 3959808045) (lf 3959808045)) (node (lf 14966972615) (lf 1062957276212330564) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8781713131959281877052) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105864873598982) (lf 878300893987373086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 8412724190796216795166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852233) (lf 8117414143935113560072) (lf 16711852233) (lf 16711852233)) (lf 2072701)) (node (node (lf 12416393353) (lf 963880284506996808) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311917) (lf 8412724198492798189612) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 9445615749340171108366) (lf 140202699579551) (lf 140202699579551)) (lf 17249050817)) (node (node (lf 6510092317) (lf 1008898685172187176) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 1112479277041090568) (lf 1630403) (lf 1630403)) (node (lf 6912811049) (lf 8781496940485470027802) (lf 6912811049) (lf 6912811049)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 9150296715071022415900) (lf 12684992677) (lf 12684992677)) (node (lf 14698602707) (lf 1112518865231642718) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 9445795923012080205892) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 1026927928699289640) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 8486285992607378423848) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 8191345235418162102280) (lf 14967087323) (lf 14967087323)) (lf 141304224522429)) (node (node (lf 981871590655615122) (lf 1026938375871692886) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138589) (lf 8412616113201252728878) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821471) (lf 6936669407425293664276) (lf 17248821471) (lf 17248821471)) (lf 3326217)) (node (node (lf 55528894341157) (lf 1026916382216585262) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1112470481350590478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846282987) (lf 9445723842328297963546) (lf 16846282987) (lf 16846282987)) (lf 3260741))) (node (node (node (lf 9740061028098481635332) (lf 109964250185800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 8707502788712033533960) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547829) (lf 9445795936206219739228) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 8486403086197690269736) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 8191020979543525720078) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138711701987074490430)) (node (node (lf 121506572230805) (lf 1144040762276560998) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523358271) (lf 9298023803242437673012) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 8707709960891962720276) (lf 7315693637) (lf 7315693637)) (lf 3244315)) (node (node (lf 8412526040113757855906) (lf 963875883037933632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 1112496870032703508) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484325) (lf 8781532974780047196196) (lf 16980484325) (lf 16980484325)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 1144037460319125600) (lf 2751766537) (lf 2751766537)) (node (lf 128657491869890) (lf 1062952878165819452) (lf 128657491869890) (lf 128657491869890)) (node (lf 9372022478413690945710) (lf 9445615774628938547260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10537279621) (lf 878288799225069596) (lf 10537279621) (lf 10537279621)) (node (lf 93091568025198314593337380) (lf 9150620974244193681436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8781343808202534502408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523833451)) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 9150368781461153497132) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451359) (lf 7231970431693979353102) (lf 69825364451359) (lf 69825364451359)) (lf 14167680481138641207360)) (node (node (lf 855771350710796430) (lf 963857191340261406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575997) (lf 9298185943824139583560) (lf 8657575997) (lf 8657575997)) (node (lf 127008828350631) (lf 8781713109969049321492) (lf 127008828350631) (lf 127008828350631)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965354530) (lf 7379481339386699038744) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972559) (lf 1153057307447263300) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8191246189211708604484) (lf 2023635) (lf 2023635))) (node (node (lf 927837190414786694) (lf 963877533244899358) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 516119) (lf 7379472340983537303592) (lf 516119) (lf 516119)) (node (lf 15101141145) (lf 9445579717244617195528) (lf 15101141145) (lf 15101141145)) (lf 68726792364093)) (node (node (lf 10404224882845128286226) (lf 1117002671837872200) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 95507501207548606221221916) (lf 9372062976718496792620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 8781541969884674048014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171569856)) (node (node (lf 1297089473536049180) (lf 1134999474738790440) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 55531042054213) (lf 1112496869227397128) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120770601) (lf 8191237158922709663770) (lf 8120770601) (lf 8120770601)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 129754989961380) (lf 7084306414808068325404) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 1112519965682810988) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8781641079862801956934) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 7084360464600666636328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 8707863076682223829000) (lf 14967070931) (lf 14967070931)) (lf 139104127525053)) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 9371846805035894243374) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 8707556838504631844884) (lf 17248821469) (lf 17248821469)) (lf 3260687)) (node (node (lf 88255274414894044227608580) (lf 837768496401563700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093634) (lf 882803942785318926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 59930565189677) (lf 8781713113267584204826) (lf 59930565189677) (lf 59930565189677)) (lf 3211591))) (node (node (node (lf 9740205152083657170950) (lf 125357412974692) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362444841) (lf 9298023790048298139676) (lf 4362444841) (lf 4362444841)) (node (lf 16443416773) (lf 6051198663690790535176) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 9445804944504986124382) (lf 974951) (lf 974951))) (node (node (lf 117110136348821) (lf 1026927929101942830) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 8412724196293774934056) (lf 12953526425) (lf 12953526425)) (node (lf 123709890977949) (lf 6051225688587089690638) (lf 123709890977949) (lf 123709890977949)) (lf 9445881521099733975230)) (node (node (lf 12684861589) (lf 702645114417414168) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 8265006138411358617658) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 8117450179329202356244) (lf 130307497681093) (lf 130307497681093)) (lf 3178785)) (node (node (lf 8412526040113757855876) (lf 1116998270368809024) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646789) (lf 882803943590625306) (lf 1646789) (lf 1646789)) (node (lf 1135037413930598572) (lf 8781541981979301953572) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 1144040758854008934) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 1153024867290284083) (lf 5302181903) (lf 5302181903)) (node (lf 2105581) (lf 9445624781828193304636) (lf 2105581) (lf 2105581))) (node (node (lf 11543904388) (lf 900827138327379996) (lf 11543904388) (lf 11543904388)) (node (lf 103916265447589) (lf 6420241643651337650206) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150809) (lf 7305649318299359805448) (lf 14430150809) (lf 14430150809)) (lf 16980599003)) (node (node (lf 1677910025) (lf 954870336271843392) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 8707709957593427836942) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002305)) (node (node (lf 999903581552427150) (lf 774711504548495400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620231151800) (lf 9372081006510169096264) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108012517094375590) (lf 8117306067439661121562) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 892973) (lf 9371846792941266337816) (lf 892973) (lf 892973)) (node (lf 1843401) (lf 1153057307581481030) (lf 1843401) (lf 1843401)) (node (lf 2056371) (lf 8191345268403510935620) (lf 2056371) (lf 2056371))) (node (node (lf 1187983) (lf 1116999920575774750) (lf 1187983) (lf 1187983)) (node (lf 1515687) (lf 9150359772062875484200) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 8707745983091911983112) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 114852565098911132447113276)) (node (node (lf 10404369013426501148690) (lf 963886881576763476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187757) (lf 8486313017503677579310) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 8781641049076476379150) (lf 70925010329693) (lf 70925010329693)) (lf 3326211)) (node (node (lf 303139) (lf 837764098355052588) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1112510063367127048) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 8117459189826991996954) (lf 1925227) (lf 1925227)) (lf 3195197))) (node (node (node (lf 10134610055) (lf 107212853870620) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 8264898035527627112476) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879364) (lf 5460875831733246869512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980582645) (lf 9445732873716808532038) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 8265006128515753967656) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 9445795890026731372552) (lf 16846119067) (lf 16846119067)) (lf 9445872513899808129212)) (node (node (lf 33537051025429) (lf 1135030264486920288) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905906333) (lf 9150611976940543574062) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 8117306064141126238228) (lf 15504023779) (lf 15504023779)) (lf 3195157)) (node (node (lf 125905692565667) (lf 1135006071808557108) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1112510063769780238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639370194860933164) (lf 8117414159328276348964) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 139651064135806) (lf 110511187370119) (lf 110511187370119)) (node (lf 167130062766124) (lf 9371846795140289593372) (lf 167130062766124) (lf 167130062766124)) (node (lf 121510330671253) (lf 8117233999950018412552) (lf 121510330671253) (lf 121510330671253)) (lf 2023655)) (node (node (lf 7822230218758660702340) (lf 878304193998700596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 9371954888128416448552) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 8191048001141289992206) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841401)) (node (node (lf 990895282651873428) (lf 864774701003046936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 8265042170506912530496) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 9445615752638705991700) (lf 134706081079461) (lf 134706081079461)) (lf 3293473)) (node (node (lf 6912598055) (lf 1026930675867746376) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 1112496871106445348) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 9445723847825856102436) (lf 69826438291503) (lf 69826438291503)) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 1135023663994601556) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972610) (lf 1112518861339328548) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17114718443) (lf 9445795905419894161444) (lf 17114718443) (lf 17114718443))) (node (node (lf 110512261243017) (lf 954870333587488792) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482931) (lf 9150548916650155622428) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 6051225685288554807304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114361)) (node (node (lf 5838725143) (lf 1035935128759353396) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 9371981909726180720680) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 7231862345302922264590) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 783712106733486108) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9298185939426093072448) (lf 12819226783) (lf 12819226783)) (node (lf 1062975421309026468) (lf 8191345242015231868948) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 101166412513416) (lf 6420223625954293252120) (lf 101166412513416) (lf 101166412513416)) (node (lf 1827023) (lf 990899682174271556) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 8707863105269526151228) (lf 2023669) (lf 2023669))) (node (node (lf 1216014782356905990) (lf 1116999920441557020) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868569) (lf 9445471630853560107016) (lf 16711868569) (lf 16711868569)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977645) (lf 9298023798844391161900) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 8191237152325639897102) (lf 140202699612375) (lf 140202699612375)) (lf 17249050873)) (node (node (lf 6510092319) (lf 900812294115098664) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 1112467182413004808) (lf 565315) (lf 565315)) (node (lf 6913040425) (lf 8117414153830718210074) (lf 6913040425) (lf 6913040425)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 7895918118056491204636) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 1071977669606621276) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8781650085962545086532) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 900827139132686376) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 7379481348182792060968) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 8707754990291166740488) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 120409073885339) (lf 1135023667417153620) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100906021037) (lf 8486367060699206123566) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 8781713106670514438158) (lf 15101321437) (lf 15101321437)) (lf 3227913)) (node (node (lf 29140078370853) (lf 864786795630952494) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1071955126732570632) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8191345245313766752282) (lf 15906726115) (lf 15906726115)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 107214464483380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130854635823270) (lf 6420241642551826022428) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916741) (lf 7305550239107557474312) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 8781650099156684619868) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 1135014320024813612) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 9371810772940340330536) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 7231790287708884205582) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747998)) (node (node (lf 6241624093) (lf 1144039662764933220) (lf 6241624093) (lf 6241624093)) (node (lf 4362592315) (lf 9371981913024715604014) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 7305757411287486660628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153)) (node (node (lf 125905424130181) (lf 1135009370343440442) (lf 125905424130181) (lf 125905424130181)) (node (lf 4899512329) (lf 1153019920428040206) (lf 4899512329) (lf 4899512329)) (node (lf 16980484331) (lf 8117450188125295378468) (lf 16980484331) (lf 16980484331)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 1035951069262037088) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 1112496872717058108) (lf 1794243) (lf 1794243)) (node (lf 17114718415) (lf 8191237177614407335996) (lf 17114718415) (lf 17114718415))) (node (node (lf 7379454317793297612932) (lf 1116999920173121560) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 8117261021547782684680) (lf 14430134423) (lf 14430134423)) (lf 8523849851)) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 7084333445201925619756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701911) (lf 8707601871202370748430) (lf 69825498701911) (lf 69825498701911)) (lf 70926620958785)) (node (node (lf 122608365592731) (lf 783713206245113886) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8707863083279293595668) (lf 1892455) (lf 1892455)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 1342104577880981538) (lf 6420241640352802766872) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040714439) (lf 1112518863486812228) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 9445795918614033694780) (lf 2007219) (lf 2007219))) (node (node (lf 96217938927759) (lf 878307491057238046) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 6420241649148895789096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 8191201120230085984264) (lf 14295834777) (lf 14295834777)) (lf 70926889492573)) (node (node (lf 828746454143238280) (lf 1008916280780783688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311901) (lf 8486529189186280128556) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 8117459183229922230286) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17249018081)) (node (node (lf 6510092313) (lf 1026913083681701928) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 846775145363636232) (lf 1728707) (lf 1728707)) (node (lf 8121000009) (lf 9445579727140221845530) (lf 8121000009) (lf 8121000009)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 9371657643955939688476) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 1153043562411065438) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 9445804930211334963268) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1035935127954047016) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 9150368779262130241576) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 8707854069482969071624) (lf 14832853203) (lf 14832853203)) (lf 139104664527069)) (node (node (lf 981886983952629915) (lf 1035945575126450262) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472885) (lf 8486403089496225153070) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 7231817312605183361044) (lf 17248821471) (lf 17248821471)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 1035923581471342638) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 806234502782550030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764565946594) (lf 8707863086577828479002) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293509))) (node (node (node (lf 9740205143286557491204) (lf 116561319952468) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485289) (lf 7084387479601361141788) (lf 3154485289) (lf 3154485289)) (node (lf 14832804037) (lf 8781289765007005958152) (lf 14832804037) (lf 14832804037)) (node (lf 16443416757) (lf 9445804943405474496604) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 954870335063883822) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 9150485872852442087464) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 8707529813608332689422) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457101795695841518534718)) (node (node (lf 12684861595) (lf 1135043458626453624) (lf 12684861595) (lf 12684861595)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 8781496937186935144468) (lf 7315693605) (lf 7315693605)) (lf 3277083)) (node (node (lf 8412490009117514285188) (lf 1008911879311720512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646791) (lf 1071955127537877012) (lf 1646791) (lf 1646791)) (node (lf 15906676909) (lf 9445615761434799013924) (lf 15906676909) (lf 15906676909)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 335909) (lf 1035953268285292644) (lf 335909) (lf 335909)) (node (lf 1695823) (lf 1112518862949941308) (lf 1695823) (lf 1695823)) (node (lf 17248936173) (lf 8191246184813662093372) (lf 17248936173) (lf 17248936173))) (node (node (lf 11611119761) (lf 878300893853155356) (lf 11611119761) (lf 11611119761)) (node (lf 93091568025198314593337364) (lf 9298275991627431346204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 9445426594857286320136) (lf 15101255893) (lf 15101255893)) (lf 8523833403)) (node (node (lf 14429708439) (lf 1026927929907249210) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 7305757407988951777294) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361)) (node (node (lf 999886538786652302) (lf 1008893187614048286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575997) (lf 9371972920119112007752) (lf 8657575997) (lf 8657575997)) (node (lf 131407143297191) (lf 9445795896623801139220) (lf 131407143297191) (lf 131407143297191)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 1062958375723958342) (lf 16040714383) (lf 16040714383)) (node (lf 2023603) (lf 8707755023276515573828) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354318991) (lf 1008913529518686238) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123072213014) (lf 8264916056523206393896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 7305793433487435923464) (lf 16711950489) (lf 16711950489)) (lf 114852675792889672658419772)) (node (node (lf 10404368998033204142098) (lf 1135017070347386952) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899919622172) (lf 7084360467899201519662) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918370892693662) (lf 9445624756539425865742) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162371)) (node (node (lf 1297089473536049176) (lf 1144006673993547816) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953868501719538221060) (lf 891811141637423112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621351947657871400) (lf 8707745992987516633114) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 7379454319987958022172) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1153051258992459884) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 9445723866517553774662) (lf 7852564565) (lf 7852564565))) (node (node (lf 29138736029715) (lf 878300894926897196) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 8781650052977196253192) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345131228)) (node (node (lf 1946378261) (lf 1026943873429831776) (lf 1946378261) (lf 1946378261)) (node (lf 103915996946589) (lf 8412724199592309817390) (lf 103915996946589) (lf 103915996946589)) (node (lf 2105569) (lf 8781343814799604269076) (lf 2105569) (lf 2105569)) (lf 3293455)) (node (node (lf 95119098552483) (lf 864790094165835828) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 1112496869630050318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792478765) (lf 9445804907121590779930) (lf 68726792478765) (lf 68726792478765)) (lf 3227975))) (node (node (node (lf 9740205152083657170948) (lf 126456924602470) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369129474180087848) (lf 8412616103305648078876) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14295802005) (lf 6936642379230459625480) (lf 14295802005) (lf 14295802005)) (node (lf 974935) (lf 9445804952201567518828) (lf 974935) (lf 974935))) (node (node (lf 6641530511650192507012) (lf 1035935128356700206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 8486511172588747358248) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 7231817309306648477710) (lf 121510733455517) (lf 121510733455517)) (lf 9445881518900173848766)) (node (node (lf 14832345237) (lf 756688309945958424) (lf 14832345237) (lf 14832345237)) (node (lf 8523341855) (lf 9298023806540972556346) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 8191237155624174780436) (lf 130307497681061) (lf 130307497681061)) (lf 3211553)) (node (node (lf 1368103) (lf 1135012668878323776) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1062947928685772826) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8191345250811324891172) (lf 1957999) (lf 1957999)) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 1135043455203901560) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 1153024870713393212) (lf 7449862223) (lf 7449862223)) (node (lf 17181819116) (lf 8191345264005464424508) (lf 17181819116) (lf 17181819116))) (node (node (lf 11544002704) (lf 954870333855924252) (lf 11544002704) (lf 11544002704)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 8117306057544056471560) (lf 16711950551) (lf 16711950551)) (lf 16980598971)) (node (node (lf 1677893641) (lf 1008913531800387648) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504349) (lf 9297996777246626889772) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 8781496933888400261134) (lf 140202833862875) (lf 140202833862875)) (lf 17249067257)) (node (node (lf 2080612377) (lf 783718703803252776) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231151800) (lf 9372063005305799114848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 8191093043734633545754) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 6198817663272125448220) (lf 4094009381) (lf 4094009381)) (node (lf 1646737) (lf 999920075568562268) (lf 1646737) (lf 1646737)) (node (lf 1859795) (lf 8707854102468317904964) (lf 1859795) (lf 1859795))) (node (node (lf 9731956873) (lf 1144021518340046878) (lf 9731956873) (lf 9731956873)) (node (lf 1515671) (lf 9297933724652820332584) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 8781532959386884407304) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792886373586534460)) (node (node (lf 87421711769747) (lf 1008922877850550356) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187741) (lf 7084387489496965791790) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 9445723835731228196878) (lf 6510338141) (lf 6510338141)) (lf 3547567)) (node (node (lf 11208532131) (lf 864785696119324716) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 999897532694511624) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 8191246166121964421146) (lf 7449976939) (lf 7449976939)) (lf 3277117))) (node (node (node (lf 11208351879) (lf 107212988088350) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 8412471988117571960860) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879316) (lf 5682236760618164142088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 8781713137456840015942) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 8412580081105698816040) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 9445804897225986129928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9335178535360133824700)) (node (node (lf 51129237069845) (lf 1144037463741677664) (lf 51129237069845) (lf 51129237069845)) (node (lf 7084401006900703232156) (lf 9298185929530488422446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 8707601874500905631764) (lf 15772459235) (lf 15772459235)) (lf 3227925)) (node (node (lf 99517413531813) (lf 864793392700719162) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1062947927880466446) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517228) (lf 8191201135623248773156) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 878287699444989976) (lf 110512261111943) (lf 110512261111943)) (node (lf 167130062766120) (lf 8412670146501176623132) (lf 167130062766120) (lf 167130062766120)) (node (lf 134705007206549) (lf 8191020976244990836744) (lf 134705007206549) (lf 134705007206549)) (lf 2023639)) (node (node (lf 7822230220957683957892) (lf 878307492533633076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 8486529186987256873000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 8707556835206096961550) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841377)) (node (node (lf 1302559) (lf 954846693550620696) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 9298059838636526469184) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 8117459186528457113620) (lf 130307497435301) (lf 130307497435301)) (lf 3326241)) (node (node (lf 11342766243) (lf 1035937875122503752) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 891811143516471332) (lf 876623) (lf 876623)) (node (lf 13503516619794991923246) (lf 8707863092075386617892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p31455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd27f6c9f913de1c0c4fa4feb8a8613b27d2c0b3016e00847d24fe985120c327f3c2bf07353f9635886b51a7d3f8e3228fb1076210527f0c4430a9e187a7efcf8b03613f763b480e310861d6a760c39304f9206640c88451d811e8e3e287a29e73151c79c4fdb843601b27ecc21b1d493f5e3598fd59ee629d27e9c13b001a08d27e8c04102d6032407f4fcf812e2c9a7c7c1591f1d3f3641587489f97110421e89e89f93008420a475d81c61d143a3c8450eb901de3ce88390e8e01d603b800100e93f1e165839a9f8b0a043a388390f393cee75e856d1e753f0e0278f8288f70eac281847b08d63eca3afc8390ebd3f063b488430f8d1fbe42087ee9f7f08041334fbd893214c2185c28906153eee08f8f971f7306c47dbc76910861dd27dac055017602d23bfc7c50efd3ece20a8fb18b9a172c3224f81872606d23c9cf8106061e4c3b781388fcf0eac01f83f907851d9e3b387e69f5f09640524fad847a177a7d5c02508293ea608d80f89f4f18ac31c86de9f4b182420a4fa38d3e0c2a7d0c3b10c893e7e12c827c8f7b21143de4f9d85ea0e6a3c6c3370f1a210c3dd4f9b8a7a13b27c0c3ff1f010a7e14f80fc9f333b0c40b4f9787fa3cfa7cac72d07413e4e05e8ed49d831e6c7604f91903a0cdc3dfc82b0f7d3e3e18183369f1b046c07b4f8b90561dea7c4c78d10861e627c3c8450fe93e1618189e69f07086c0384f81860608ca7bfc6670db13df602a80bb01653dee0b384ec9ef3086c1404f7781921b827bac39904f93dce5938f71812e27da7b7c67f0cf614e27b6c67f0cf614ba7b5c56d0ae238127b4c2c50c82166a77ac67b0d123bd240ac81507711dbe415876e9ecf099430a4f658d1213027b1c5df1ec314dc3fd4f5f851a0a2c014481f900e207c2ef4f5d8c1a02d23d0c8070f413d6e00b80a088fb012423e83c08a6f201c40f45338a6e102c2994f59881a104c298451f8d4619ec390851f0de1183e307860708293bc633d83851de11bd633d86f486130d1c34f86d885570a241a082ad05560c2402381db019200a27abc2fb044d3d5614380ed05de0ab27a9c2891ea51d3e3a788430e851f963f284069ea70e0c1844f5180e23c4641c8746909f3c444274f4f8ea23d3642288189e97130425e871f0cc21a2a7a4c37f0e460e8a7a3c2bd07450c16142813306093d1615f82bb03292146428884e9e87132c0c381369e830b2c1d14f3f818a04da3e4c8450f913cf63e988169e771f2c1dc4f3988e6141279bc7d710721d4a79ac75701551ea642087a89e67037414b47b790a21eda798c20104ca0aec1114f2f840a1672796c107088a121a775c6791dd53cae16483a29e5312442984f2788ca1912792c6650bda1b5a791c37d07453c8610082648db718ec36d4f1f8cf20bec7754f1d85920aec1134f1b85e60dfc1ce468b8cf20bec3454f198cf21a2a3f5c0f30a091eb678887ea8e7f1cfc3d6429785060a5a78bc67b0d321bc278ac84b0fcd3c4e1a683a09de719f47794f1190a220ea787c5f10db920fe420883e85630a1c1584f0d8c2209a2785c7a710793c261c58194833711cc07f4197832e0b2c0cd4f07908a1dda782c6650bda160c781c6390dad3c0633486da9dff15442824efd8aa2140a77dc55d0b053be633c865f1de60af434548318cf2198c178868a8ecf212c3b347418e8220c43124ef79dca1d9277ac2bd05761bcc31c859a9de715742ce47a790961e9a778c6a50de91ebe3a087af056d3bbe0358c7907c231ea776c20d0c1a167a775c65d0d1539fe1448e7e9dd30a2433d86a50c893b9e14382aa855f0a1c1574e7f8d4a39fa772c8510fd509ae34c86f284d309a4164826a9dc7038c56bc7cd0ec320ac3b046e189a60532154c28705511b7637086290db9295652a8ad5063e2b5a2c6c2890d3e0c3a2c3c6390b09158e33386de841319f410485630b350e962c3862b0b190e861d282bb07413b865738add0e062b8a76fc66b0b051c96392837f0de93b7617c82269db7010404d4ed989220f5a40ac7cf0b6e1cee39d88149daf094476ac04301391f2e40d88390f953b4e17982271da30b241ce44898cee1222767c04102ee026a766c04507850f661d683d89d97011404e4229840a167a112c225057a08a2764c20d0aba166a740c0b3016a02340458117070e0be47404ea587ca3a92763c425075a018405e83d70052110c04d8e850166044409f83871d8b148c0cc4ec390861e32760c21b04f53afe1d3856d00620ee275ec56d0bb93aee41587f89d730e9c2b9803707713ade017821900e11e5639d87949d6b171420a4eb38f9e1e2640387888f1f21143c74eb180a63abe12e80a89d5b3a3c3c04eab81523a1e743878e9d53136420a4ea7806e08541f18ea580a201c2751c5c304b608c2750c037042e15c40e84e9f85f2088a74ec2f5074520ce42588328fa7210c3e94e9b8f0621143a24e998b82177274bc2b70f4a21443d74e95823e06ca749c053015103ae1c5869901d53a4605483ff04613a3e421874e9d1b1d0c745c8430ed13a263b58e87908a1d423c2c8390f093a1621580b49d07138c32986b88e37111424240eb8cf6149438d86f481cb039407580289d0319f410282d49cff0e1418841e7870a1a9418641d983b2079c0144e7d841a168273dc2050b3539e624a810f098507860eb81e10051) (ReplayFast.packedGroup 6 0x11dc80750fd8992060483f8136a1f7007c0f850f99f623aa287bc12b02460b5287ace87015543ce87481b321e33e2c3aa50ef80ca0b52874c42121d143b60c08f97014d43ae06280e2a1d3061405350e78916114a872c6cf08fe1422871c50902a243861c1880ea1bf086475250dd809e01ba86dc11f00dd436629e84e8a1af09640de8e9081af06f411c81cf01ae1ce286ac25100860282869c421030e02aa868c0f70cde03e2867c5c90b8e1912158c66d0561414e2e181bd20a5433680c86450b921052865c5af14c543263ed8800a18f0eac20a509188364242862cffd21871d3c03650bb884242ea2bfc57f200940a681482ac9cf339e43a150c1883a164412f83cf02033cdc74940fb8202005c07d50bf89b61912803c6cf0d8640648038644a17b0e0440750bb830e029a85cc4371ef942de1d583c3201e10542ba857b0892135c32250b588b6038a859c3e12159422601f9088a16317fc41288270f1e1f5c75190af80120f3a856c571077142ae22d83b6a1530e1435286f8a14f15742cd503f883640fa7fec4231ff942963b78406a147086c1f38071214340c41db509f89961f943b98136a13b17242e3909b88ce11d43225099899204ea84bc4c709d542462b883e1212142563e987c6a12715c41f383b8a1230ee42c887c70fa60f3a847c03f08ee41aa846c7d30e8541ee83d9084a11700240525059806a4162844c3ed210f016c0455085818a057c09b50838222045401450819d1e029a83fc76f0eaa029a83ec6af0bc5175e335858a8bab116c01a85d70baa13bc3fc9048a0f73f048245079803a022a83bc1bd046141d63e384c90f6541ce2b785b6a0e31a8c3224ea988663aa2837d00f20db19ac2c2506b87f2403a834c05b0051419e35785dea0c708f4831506589220f52831c25920c21d4405450618f1e170412c87db002208c2009c5c1037a004c3f2505fa0620ee27ddc2591d563eea82ec7b3102d415e82b8230a0b71fcc27550598bba1f2c824498784d2261a82bc7970fc94156022809aa0a7097c11850518f6a20b42c885fea09f132409c504d8bbe1014276504b8af21604322504988b60eea823c82d0bfd411601f805b07da0232820ce8b0992410409b50439d16132409d9041801e1eca81fc591079d40f62ff882d0fb140ee064814ca07317043d95037809e029a7fec04f1d5d3ef602780a89f77170412c82329f4b09747494fa3830e3d0c7aec007014d3cb62df825d0c013b6600480ac9d0310c403080b29cf33a3c42cc2591d25212e12c80a8909310d47de4815874e2052422c4371eb9210e02a8e809083055c7dd48398cfe39e241bc4371f4920d633b8f2c904710b476c43b7874e0eda1ddc3a707750ee61d383b8890b19dc242471b8cee1c6a341c6710d05121e33b84868dd719cc37546ed8ce61bb2373c6730dcd1bbe33986ee8dd319cc37443d187520f421e7c3a9079d0a6e141829a852b0a0c14a429985060a621e6c3a90799203e1448fa28f8b10d47fe473d90821cf2009c7c500251f0e3e287c28f2f1f143cb478b8f8a1e2a3b9c7c50ee51d663e287588fb721143ed4783908a1e0a3f8c80f0fe11fa640787e8900f212c42447ff900e21623e0c8070f811ce641c87388faf20e43eb47b390861eca39bc8430e6d1f8e42188228fc3210c3ff4625906e18923efc8350c49101e3f084068fbb1f7c20347db8fba101a3dac7e3080d1ece3ed8406856f1ed415b473d8f660ada009c73d00251ce639c80128e6f1cdc0095025874e0f9c2b6803120493a4e20e8e92a06b00fc1e14f2f8cfa3cba135c67b04d53bb633e8eec9e371c8c78d47258cf61c92764c67d1d9108a633e82289d7f0f9c75f43dd875a0f721eac3ad07a91bc633d86f086230a24188430f85120c3a37cc67b0df11bce33d86f288a70ebc22946f78cf61bda069c28d01a50ab614382ac8b3b19f42ce4e7d8cfa39f22d0c67d0b41166633e85989cf719f473d459b8cfa166a2cfc67d0b3d0f6e1d683da87af0eb41eb45678762159a1dfc3ab077d0f161d583c487870eac1e141c38516070a24ac67f0929408621b90209ed318dc7b4447d875611f2819c42b1ef93b363938f1e90570eac76648299052200e4158802a0631f243a2502f885e105280cc4d120313ca62168f28a05b102c282482d900e20b2815c6e50c010f0601f83ab08de0fe41e05029808e07ba02bc05700b20b52813c6ad098a140a812c3b90e9b1f2c2ee40938f8a1d32048c091002a024a811c6650db120ce1d5846f00960f023d8c6b509d91e4e15b862510661ec20fac3fd0f2507b60fa801903d9408602f82610169407e33286dea03b112426f501b83120b5280cc4cf0c891da63b488430eea06d280bcf610bc140561198fcd8f2a1dc23b5c8450ed51dee7e6877aa0270bcc1cd501189da3c1e0dc87f59e0e1fd2807c3ab07813ff626c818d1ff9403610d8074a017078c112500987321abc4fb5007875e1052802c3ab00960f0a801ce0d0d5e38520f3c28903cd400648f89290e0624923fcc7f910561f327ffc60f0a5d3ff60a68ffb803a02ca7fcc6a30de92c2e35a85de96132c2457d870316153fde02a803b01113f9e1be8fe703393f1e17a8fc7025d3fd610d89a4861b0a241c1830c9f070f7c7c14f719ee229d27f9c6b313ed3fc635a89f69fdf0c0c4ef4b758606)) (q (ReplayFast.packedGroup 6 0x118e271865308c51b9e34786e6a4f70b7c34150ef80c643ba93cc17123c549de1678226a4eb020417c812ea4e710942138494a4e31334216852e878b01141e2526d87de49b2937c839097549b624884ba94e70e845395269888a117a817c37d24d11e4e1d6902e8ab315643c9526b80c210c41eb4485820e1212934c2f5073d499e0f88254a4cb1e847cf4fab9f560542931c039013543ee00a90faa4c3109c2214f0b9e160a6292fc0372125497601181f0a4b7047c0d852598526276e2b889daa4af0c5c4eb525584ba09ea929c25904ed49460628f42940b061c81b49fb93f628141da8a0ca49f10ac059524d82f203ea925c64d0d05492627d86670dad491e292838b0ded49169228d070ada343a922c5710ade34a2921c17b01412c6e825804b07892c66027908100e1066e143828d03352c5e58b8b2716360c5458f4b17962e2c741908b18962f0c6c1958b16a4831444242523f979e013c5d5523d8d9a142a7d1ce8b1d1e10847d141d5842e0a4c0ea523b843600b475f9239a0623a9291bc113005128062d58a00a46b013c05252338e7e1892918c50f0e3502b6029841d015948be10d8217194548b639f884ca457013c038522980c60f62913c03121452fee2b6856f17f548960629220a44709f48e28e92a443434c90fce891e8514c60bf85309ebb3d7409b521d80b60f5a90dc4550a76142a90cc38704cd485e05e809aa11708f412c827d0f361e643c78e8f211608c289cc1572271450612e9140a42b0454085808aa427022c04682011d3d44a6045808d040244a2908cebb09e1483e3f984eca41b10ac221520b8dca14721e6c053079948261fa9207808a403a842c4c92109481612b8e84a4071f0c3fe52018ee61ff28ffc3b723fb1fe427551fb8b8208d289dc11f02ae0314071875b1d1e3a2c89d480f802a0074269817102a21b84050850707060d1c40751f9886e3ed28fbc83103d547d6306820d0b35053e26c814e8d3b00a47af820705a91a6e34d869d082947ce057819c8dd30dd437451f1802a007c0f951ef84b608ca8f6c34d073d47ae030843101693cce34786e89733194c171832b1e652e4e02d83d70942022a135c719071218441354b918c1e1bca577c35b1ea90c360a0830c95db2e445778aed0b462baa5c8cb930b6216ac5c84b939732169c5c94f9b898e3e6a8f4c4cd086610528cac3a92329479e1c586f8a3cb141428584c50d5a45663d988170bbd3d662068f590a5e0e2c379503ba2b240ea8f1c4d30a0947862098504a3bf01040bb80a0a3bb00b486d51db89b247660b5903aa10342043a151d79d7613a28eac63f0b9d474e12b80b6a3a314dc2ee51cf818a132400951cd8302029a3c5c78b1041465681f85bf2329472e7a685dca39313243ed509f818a427a8e3c27b015647167478798a38710840c280aaa38309647478ec31d5e00241185183875a460a8dfc1bd237b00dc2b88ea11d660ee279dc3a71e7546ee26c819ca37308f420e8fbaa36f108426590e90eb21f928c7c66d231d46d60de81d0a3670ee43e787d10f12024c8d8c1d1001201c28d7c5c12049417e1f1803120bd46b60c18a40a3570c2c3538414a33b096c8ce4fe98d3e3fa28d4c569105545ae0de803722d546762e087e50ee61e5c8ce51a79d660742890c23d224146963c18ea0a347024c0384191832202ca82fcea70ae6417a8d0c00700d9467e3b5878f233b45e409b457589ae13542ba519b8b8208f482e85dca33300dc2b983baa30b461484b519780a6107405351958fae1f728c9c7c91d7d464601883b700de11547d448479e9a1dda3a0c741108d3ce626681771e71463e0f48ee688ef11dc899518d9efa0e1c7da518b886a064c7be51898a36120c1eb5187898e461681c87f2a30710bc7d9518184ba02aa118c5c1047a08c28bfc25922fb170411850e182a243840a65173a2e60eda421c43100b60f6442183d6a2f7016c1d683f3104545e600682309d5f108c757517782e2026a8bac45b215645ce3fc9096a2e31d4c3eb903ea2df1abc2a184f0a2db0b3c133516ba1663acc75051698ac20f72886d10d0dc1459e3e687d10ec2024c8b1d16301c5456e01a805107c6456a8b2c5070a0a199c34d8644a2c7001c0374613899a12442a383dd0c2614ba8b0c0c5220d457e35283850de54576027803522b7436c81890aaa2b30e0c0a850ab806a42aa8abd12b1ec2425a8aac9fb14120f245075153886a06347be477b8ef606ca8a8c0650b360f528a7c1850a7e43ca8a6c4dd09b615d62ba857b0c89452e028802d07ca436c8a4c743228f1f4c81f51459e9a44aa8a1d09721d21d643fe51418302108c055913f8bfe44f64168756a277013c8765139805a013c86d87450e861dac74790eca26f107489ac181206d44ce1f5900ea263107c2ff512f8ae644aa896c5470a0544ae2df85dca25304b409282d4a24f17042f050b7a13a42da892c4c9220e14fc745905aa247107c3d951218b823af288fc2ef055944761c0830aa2370ed4490511984c2098c16a511788da433a88ac4cd0a8e1412889c19103260b5284bc53f212d44460b6910f81920542886c18b221710540a886a70615211e42386b6a2130aec0cc51078306132c09b51058aa6140a14fc12b053d440e2e18230a037062c80d5101a19e1052242c445090a117c78a87eca1ff) (ReplayFast.packedGroup 6 0x1b7435983950742150c7f98441170528162108a04a5b329cc71f88091c22148c69487551f161d5c3d0818107264a5c2a18e4d0c36392c12e92b7843609fa539c041101238442918d2902ee3b3c050823703020e4c0ac843f25ae1d5c3aa87a11f164adc14081b100d629ca96bc18125914b5612c92a79096486e8e2827aa3df010c8f74809a43639344048e3f0a4634a40c08399254e35e408f8157108321040d890f1206d4a9e0bd85231a520104050823704b23de48e29234a437202471f817b0a4634a495386cd030240dc3ab87550f423e2c9638181005a047c0ab913b243606ca964c04f1f5d20262918d291012056c9648e4d0a860e6412c929aa593056c2918d290302013c953903721fa1d5c06287a1258f35e402092b78a4634a430d80a11c96097496352a78846186c7254809809e05540ba8d7903024a9c016811f018a1db43b790fd1e221d54420806d04e60292291c523256e36da291d2c902aa202429d817102d605bc2918d791c22010c08f839303721df43d080bd013a08dc7bc52b7817a4b2495b8e1102f6148c969c043049a027295bd2c902aa202429d839325a638fc7678d79023e06e43bb876b22c24ada969c3932592055427085230086027411b842b1ef21e6c3cc876b231b1324181929f001a4632968c4110c294b26964855110114b2629192058086485a404c0bd101147be12680a0a313059474a4403872a100a813c5c323dd202690683df1012010c04e824d1c22026c0aa8237072646249648e3f1d9e05c46bc8db7005a047c18190270e8a1e6c86d92c7009a4812964c3df0a8639341f7861b1c6e392c81ec59104b6170c81e518980d227bc1d0861b1c96086c12d89ad13960bcc1008226a04f03143a3876b0f7a038c09d833708aa409a404d2c9017a4832291c0bd1c7e4b246f5802f042a10ac221853b0a4638dc0288809002a01040598d7902fe047c0b2877b00d9202629d842b242e0274404874b0e921e847c592c723124b12404c051005e0854036811f0aae35e40ba83a11fe5148e29d806123d63a041ec83d704ae05fc30684830a46392c722841f098e146c40288090f421dfc96392c5013d4b3e1678220a5934b240348225074a37ac21f83df042a26bc96780750e8a1d2c3b587a125a226941c981a7035a38444c2817b02ea05bc71f8d79210a36da968c38f050208dc12281cd013e38441a689a0a59f10fc0178215035606bc08f8985134a35e40ba83ef074238dc30d91491c954b3612c827aa59301a411292c91bd54b2e17782a8a59310fc10a843d13594b1e11b92c304f608546f552c582aa06cc7c0811f1c2205d46bc52c3846e09347608e1087e702fc030843123d60fcc1ec860d0c3e4b062ab8442a0cb10b483252bf892249c295ec05b0119410e18185c320853fce2708e111c9a1b741cb8ff2a57704a404852b98cc63d52840d08100dd4ade2a38e44a56b007c10483d8a07b106c81e83cea56717fc417c797105d4ac62c785911c6e4abe21292ad87e2016c1ec52ab8aba1662954c8090eb2029a846c42517e101ce8468072a54f05bc0ba8db71af2060484252a59a524a8e02a8e84a54300e404e514980a20f948a48ea488071acc19b44018802003c201929f06061dc43ca8234a53f0c0c0b0813aa53b05c4931529b830206d43bb87750ed63a3c05580a507fa001c09b529985da0aa294bc1671f014a5615081eaa52715f42bb86449f57061458c47b589ba0c1c7d543cd883a0f32203c5c104860c0c20387b50ede1e5409d800d23f54a16129809ea4c3152c9304b9387f600e4060842517264a2a8e9c4c902b604da835c03920d51ec60b3853f098e1ec28c6ce8b1d8604e4117918982fe474a859c05501763ed48c691288a63131c3f08e8f0a7e43a40c2804d23110f363e98e8f00a60f3405384830a613b26212855117e30fbc22143cf80a20f3a5f7c5490885208e41185511d920fd476480451046105c5f78bf1088620ac80780bd0cd611ac67884211b22133486390cf0abe36548b2817b02e235bc6ab8393214706048454ec99af6208c20b85512166360c1f784431d92320c8bd80bf1b2210846784ec9a146105c411855107de110c9428d9108423b22851c417104615441f7844300621154851804f1d9142ce41185511af6105c949844307f6320c0188051082e110c1ef821b00e21d143e490b31d7e358476b8d94a5271074764c0bd19e1208e4118d83083a33c405e8ec8a5231f3c29b85da9d93105c4118d83083236442a5844307f6320c1fa8d7b0062362c1ff8ec91b2a3afc81287d1046e024c76a90df1ac13b26641861d1dae08946cc8d61042a210e2a189ac90472fbc4118d91084233c476483f1017e00e44214ec9904636442108cf100c2105c76480bd07de0f5c24b8442a51f18ac2404ec99906208c6c8842119e202f4764528d9d2e2e62764c8231b2210846788061082e0fbc1ec80b5251a35ec76483bea51b2fbc4118d91084233c4740841700c202d41c383ef07ae124c5f883d9041a0b5420b84430aae36641cc821b07ce27a417989a6a5170fc4944c0c10885208e1d6841709220fbc41183d5002a0194942859b250f18fc315855d07861202942c3ef075a208c03184910a9645ec93684bd05fa04ba941c3ad07d6208a849c7c921254a06030927f875a208a93ec1070e35))) (q (q (ReplayFast.packedGroup 6 0x3f6c1de8e15006215442a58e251c56116c0b291729fb745847ed83bd1c2a417c8b18d21227245746d781711c49458e1de8e15241a0fbc70e80512296477471887450c321f2475f8e2ea0bf45847ed83bd1c2a026c0218de322c6348490683ef1c3a417c8a591e39c5e18647185163877a385489c915d1b5e478c7124fdb877a385405e8fdb1a42025c89c915d1b5e38942698efea2c3047c1de8e15006211548b08daf018a44ec0ab8d2101c602f43ad87611d161d243a08e2b24c20f7c1f7931b23b945868b08455077a385401883b7077a4c228b0c455023e0ef470a80310f9a1f443b0809322c238940b283e722c545863e88093077a38548868d21009e0f9c8ee510d82e2134c215921721ff005c00d910ca1c705dc06484d321c647623a0c15722c1174e27687b30ba6156c3488740a1d709442fa50df823e11de0ab90ea877b0ef4235c3f510550ef602293130ad211dc69080bd1d9608dc022921702aa4c74214821b21fe38bc6118c1f08aa0ef4335920d0a7611ac71292cd0e8a1e6c13d8257016a47ac0268e1d07ca437c4d381e31bc54b367c38f4d09d610142ee4477809e086c96687990f3a3a3c788847710b2387223bc045263e01b40168476a63f011498f50df808a00bc86f806d1c3a4c7e08f847788ee35c2966c21b21fe38bc11e92cca63b43fc30f531b80a238727d9c25b236a09ec3c2879c88d70eac23584f31f654c6624b83d4a62f16444ff53158752131c20c87b2a6270fd480751318a4a1bd287fd1311c3a014498a80bd1a42107487f87431d1e212a87fd3132262387402891dd21fd4c5676b8069044a086c98983f5134d43fe6b8804980920fd487f5313a2620f9470e50b7a16e403a898c3e90afe378c11c93130c3238c41f4842504b615fc6f1821500d208945578e3104d206f42e18ea300c21e3c1ec9283104a163c8988e2aa6270fa49875311884214c2987c5ef1055436e01f83ed201d424e0bf818123b636ba7edcfdb017a34827edc04f00623f6c3e8809307ce436a7edc04f023e00c48498de3008602847ed8155009e1d143a1876b1d1e43b46d7817107ce42ac7125093809e00c410a806d21261d128d3d1a707714c36022846f201d3d0e0c284210a7e131c7a1447d87ea11f2985c3df24c14c261f38e14a60f108405353058082028286bc7431d1e1d143c790d69d23096474851a3a3461f42981c4c722454a861f2903ea1e7307c611803901824c04690818508424a8411b90f326060232879c0c1088614ec60f8c230072498c9808d2102aa4a8402693050122046c0c290f2a60b061421082372607084c12c91c6a6030154819851b25454bfe1f092fd9726387285ec34721794bee064814aa5f31a4c35c52f78cb20a5a97ac51124f9139606f84e524d119be33780f3223d4bce19881cd05294bc6174924aa5df11cc15652ed896203da975c655052d4ba63348ee6a4f7193c93d52e787121bda972c70125c71a3c37552dd87020c42958cd21030e38aa8e7c033239d4a6e0ad929aa55b1a3c1b687a50e7e214442686eb0a7e1ae209dcec31d1608cc1178405001a04ea87ac42321ea414a954c6cd0a0d4a9634b86eaa43b0bb433681e5055d45c617882ac9d630bc43318ee6985b06f40e748299e2201b2291c8730051146e1c3912887a3148c65e83d11a5202fc2158c2c87a30f4472683990a4632f405182590072030404d809d25c208dc4e3827d04d218343cc84291d1e21649568e3687e7030495043d18a4632f4060861b1c96148c65e83d104ae097495243d18a4632f41fd83d11c8a109c2a7844287a3186c7258523197a4ac441483f30a7614fc71f8ec907f6483471b8d291d62014c3ab8753105a1f5c301850f07a10fce30d8e4b0a4632f4958851b1a520fcc9518eed0aae283a28dc8290c36392c2918cbd256245c40c280ab0eae1d5441688030bfe101428d8483255238dc212921ca553186c7258523197a4ac41e3855713963bb450751718846148c65e83df07e238dc758805322e14a7e32f868a9053148c65e842108324b7228cc603105214627a1d2a90a3502b60c38f431d1202b2617c4c906064a7c7e69026985b30b4617803925c610f485952e38a4632f41fd920ca5c30d441d052df8156471413e52dd9a520fcc71b52db872a1acc38852d982f647ba963c17101414b160de8ea2a5871b4c3224a73899a109c539521b8c360e647264ff380c200a2539c5490a6920260b58eda8a4720246db85231a52013c5398deb00863fcc7258ffd04ba1d5c3a987a11e224b0c050816b1af23ffe016811f1fb53fce4048db70a4634a430d8e4d0732086c7f98e4504b209fc3cc8e8f1d263ffc71b4ff38436186c726839914e637ac02185231a52013c87481850a821d5c3aa87a11f160a049628237014129ce4048db70a4634a40278215005e29cc725861b1c9a0e647f9921b1ef21e643ce8f111d4a38dc7ff8e8f21d239127ffc3ad08521364248854b1ffd486e11b8245014205bc7084ff3805e08542918d29009e01046bc811f00da1d2c3d08239050129ce01782150a4634a40278ffd04ba1d5c3a987550f423c447c5827f00da0e640d7811f0346393496292c690833ff412e921a9013148c69488091c2229cc6bc815d82ba06041c9811f108129ce4048e110a4634a45398e3f25b23ff4725861b1c9a) (ReplayFast.packedGroup 6 0x4df639983a0a66b1ad499a479f9f161e7a234c37f0ded032e23480caa6f71ac42f1518d82c24632908d0ab08b6059490887cca6f31a9c18753778306132c28e537586064a2a9b9c0c90331032e065908ea6e31d143e4925ea6df07042b34613875a184a7d6c5c11f594db62c783d8a6d7096c98f4f91872a3e42388c3990dca1c429b4c0351e75177e2df85dea09b092435a816720994d9e1c9825b047609f2309c61323d1443e0b5910ea6b716fc9ad50478836411a9b2d33d0f9d4cfe75c933f0f9d411e2c89046a6770d5c0f850478ada16fc1dc874d102a1f3c1379046a37f15b401a933b077145b611c91be85970b2c8b653639d8608c29b0c37d06a20e6a9afc63f0b054d762b9874ca02b405409a535b806e15cc123874ca6b30a1c14581f0880f132c20353578ada178a9aac17b04a942b601b90aca6a70a1c145862f0c82160c0f852ff8b224bfa9a8c2c903314d3e10f821d05a94d3608582d49d830924760534383064d0a9a5c5c1048241da7ccc56d0b8208f47cc80050e994d2641692fea68f16fc3a64f99a2423e64118531f84764c7a97fc5c325fd4d162968734a68705647c0534187120dec39a533f8ae64cf629b8e98a16b056c018811f018a42d2585c24916153fee21a818d1ff6054a74cc23d1d313cfe0ab8f3ea6771f3c29b91208a730e64991907c894314e42508534a67306e43fa84f0a66f1fec29b907ca66b16fc8ac4f9184921ac47c885de8f871f0c4105333a646178a871c47325b2438a98dd31b0aa61b043648f2724f14c9e12385c1264d4cc61cc854103694cbe98a87f30f61416e263853f02ca116c82d532d8a8e13340bd85049eef09347bb5327a64e4c02995c4d30a114ca60b78254a613096c11e9308a64f3e6483b4fdd823e1d040ab80c51fb94c9611d81590606409c7e6928aa14b132c8528740a6474c841404f638f621ad47b153219e9a1e6a203c159080d4c7e1c98159060609f409d8798a63b059422d9096a63705c42a992a4a613440c7cc8e1ca60315cc12385dca4333a0490c91eaa5ff096c2ff52fd86fa0e6a979c241037a170475e878b1d414b960b78198a56305ac97d52ad87320a02369d2a50a0a1b4c80c52a58a0e142c2389018a223134c88852a38a860e5c0da419180ba06428fec45b23fa42aa94ac4c9098e32427e0d0ab1f8242128bac571037a45d2881c1bd2205448e26385c322454a2e2658183027149b6146828902a147ce2a58534a3db1b540b984d30aa2141a85fc4dd217d478e20985f4a373006c01381ea853b0a740f64ee78cda3b9a8d7c6290c7216228d3c67f022e0b52815c41f205545d601b91a6a2e71bfc956504382c2410a0eac03303a943b60ab90eca1fb056c87e507b806a41ea7ddc23d1f75418611e9060a1af08e486b44e58cb61392617c23b185d3eae2108faaa2c7014c8dc5091806e4242892c15b2249184e21686128bab10142ea51618ca24bca200c011080144ee2a5926ca25f08f48d7512d805a44ea87ac2eb23d943ce1c391f2a09300d482450e786da4b92860c3712549424e212928aa11f1354873474d8e9a0ee282fc0bf25452bbe3348aee944728844fc870b144540a681481ec9fb70f8481f4fc384be061487a4fa1821606727cbc53d24153e0e33685829cf7157473d4f77808e4a52718c045014138be0b68f769c570fb481a4e258aa2483270ec247225d3856266912c9bc705948ba4daf84a602726b8c0bf260132d602990c0984702fc819921925450fe62c88814823b0fe408e83fb196930860ab8f96983f10941eb43f998420fe46d7811d196a00e46118c1f1ae2498498092b1032e264a6b8c11d018232d2690c2551d9530861fc811d196a146c97f8e15261a423c0be43f9823a32d41fd83f91a42047465a8c2117263874029841d07e608dc06081711c4a35c471792611c56131c87984291c6216fc8ca931525fe205c70a85dd0ad240d26b8c11d196a4bf41fc8d2100a61074610811d196a05ac6b883f3046e09446f18217109606f401987510f063a840e88e150ad21f9a610c11d0a3632d260ec42d0829146e060926287f3047465a80bb24c6047465a842b1efa00e405d8055183e308c7da851b07be454c715815502e205ac7128d7122ea0fe470a47918f0a1e423efc0e700511a5602790e88ba7131c2764457882a0f3e1d78fa0877b0f9c8b0411d9fb635c4020811d0e863a3c1de8e1d1d8e115a1dec11d0e861f4c3a287c9077a38541f180511d7e40fc8f1411d9fb635c4020811d079e34841de8e1508b300c41f38fc288af348402790e91c56424c7d743cf885602f476384431f06387208ec53b077a385460e8c210aa2152c7128e2b098e174c690804f084206148748755100614741f384c708420e9c02790e90ea21f6c34a87530fae3c443e48f4300623eac1db83b900de116422b855b023a1f7c3f884870b4e0f3a2e9ce2b098e0ef470a8fdb1ae201040188c1d184202f490b815502d636bc0c18ec71c3a0f8c20c917308b2115c2e98f8320be264a7c1c051077a38540188f828ba70e9c3a287431f0e1f242e983b8a0bf0ef470a83e300a200c482f86191c5e458610d91a31d7d417e71880bd0082485c0b5905f0162096c4e4505f9d0a0e1c8b681989d8f02f421583ef00c247ac7638e8107b2081c1c3860d04cd3f6e1de8e1507ce)) (q (ReplayFast.packedGroup 6 0x146c65783e3023e428486e430988e215442698c131822158420a802500360ec40b8931b0142141c0a893f5061115862398d6b006a119423880cd1c2e304c6088fb1219e38a471383e1212a4d1c65780d1846e0fca066c171182630441f784d301a203340a840d1884a0eb42698415003a03441ec85610aa24592066c425019a0eb4269841527b21b841ec85610aa2141422391648dc3007403086e0a7b3033493583d7003a1b869ec86e0819b018c06683d7022e1b8283cc01720f1519e2c885bf083617fa99dd33b03dd3c0e30883890de5162e3328f030b1551969838266a8c70e1c13651a7870e469a9c3c2f3270d29be12c8a6f109551860b2914ea8bf0fd4950545d875a05c4269855108a6105440791650ac20f62a2dc06509195166239855128af134c0b68504a8ab00fc81a900f0cd6514e2af8584a8a3157484d544f84ba09f260ec4d9075a3072921c2532485513602d83d91cf60232a25c01500ca429c1e147c582de1f12a24c1751db5511e2df8b0a97df109c5f75445831a14d2a21c0391b5d510636e83a113ed50fe11e825920ce4c847ba508b8732422aa1eca65012e26d2a1dc16f23dd04ee181813b0f760cd2a1cc181232d4e2611c9388a86f1cc478c429985ba037414c410d8216043405954358dfa27daa19ca1114294ec61f08cb4a60f02d41c380b2889f150c9d84113889e044c06952a98aa64aa27e9c04f260d1e5e3b987971fa550c6030843107b150be3b58136a8570854a15542d858a0ae41139428a857013c86b922aa8530a2c143804304a207aa7f9c28b051a0eb47f954278b8a47a2a12c21717553a8e751825b1f133e2413d5423823e25daa10c655283f45cc14a541d84b650728e2c21717fd29be8e2827694db0a241438a6f14d9507612c8be2a81f00e4320862f05160a1c126940ea8370e4c435532784b24c9aa0cc215047226725fac15717e9505e5208097131d4d2e743934aa82b0a2414389d793ae277c19089f6a82747147605411880a13baa07c58303e550361d580451ebd41a601c9068a3770b0c1638289051a052c8dd926ca0d30a2c14683ad20d1410e0b890429ff713647fd540380aa500a537ca75064229ba0b9c17320854be632a92f8a817094c0505409818a43f29e8c4d902de49b2821c4d324d91dee07c82ef01fd0ff63bd807484873a2c12183fd208513c60b384f0891b15842cd4453891a114a8a3d347053e00048a38816845308a4955820903dd1f563ea8800a5431154903445381a2114a847c0d1211d200602892a08f87060c3a084cb1001092e0b1829304961ac43e1517d9c2a423c36350ff8992056c7f550af805e08648a4509580a23f6c84a8ebea07f45dc269817121fd01ce1f28051043201cc81f47c3a7a21f0c2f14f3d848201442df83e50ade40fc79e85dc89e31ad427848278b7e106c2ff8825104e1e3c3eb90af22f9501e39d85b8a80b16448815403875600fc7af52b380720fec6b851038b864acc8815401807e0fdc6b853ff801240fa9fec8d703962382070c03302c60a4c07051fb848246d27e6c24323f504d67e68134a7f705f42a48198832310d40c848018ed6200428e43f98ae20fe29fcc4ab01212cc69658090965f2cbc55c85ab16614ed61fd93b4a7ef0fec71253f58d861b3c2f5845698ab314c62a82d48db718b436d53f38cfe12fa9dcc6d527714b0e36693b88d8f1b1c9614139826a04e4006840504694fc602791dca7df46ec0a853ed86ae03f2229c46508a54fae2668f28a7d30fbc93f523d88e648f277fc4731dfd4f9e2b88df8a7cb1f8c8154c1f80b60fc460f420b8d3a082c16a448f891e114a1fec30307f94f06213854927810ff61fe83ff1fa54f8e3598f9aa7c3104c28453df8a963ca29eec6b309e14f6e2109080a3a706048e9520b8846132c0c3920aa7b30e0c0ce53d7850e0a2c0f552bb87f64aea95ec3f125794f561fd9260a7430a1c9d053d390a21baa8fdc30323f6003409a53d18d620e5c19c53cf821604ba508c6e31fda1c143838a10a79b0f9c1f08ccaa797140436f53c989be10529e3c3ef07b14f1612f902aa78720c40f8401f803e006404543db80b60f6a83ad0752155420602790808047008c00c80fea78313341e653478ada4d1a9dfd0ef24fd4ef62df9024a777140c793c4711e4d3fae3578feaa773134c0b98506a76f320c22d8cd0a76b00ec6b8532b82da4caa2e9c53f0ba54dce181813a82f305e4285523d82f248f214fc5bf1d79031e0639372808f011c14f53b3843645229d8c39903714ebe1d881c100514eb62a08399036d4eae106859ea753125425d53a7888e12529d2c12908e6130a9d1c31b04f94e8617582d4a0f7132483d539f80c210c41ec939da3d6083490c539b8a1611548cc53998d5a3eb2813c303204d4e4e0069056a47300c475f821b247148069c9920121094e5e7b085e2a72b17043a653938992116c0af84eaa723170411e8f3aa71f092499ac4c926694e3633f867b0a654e2e12486b50bc54e2612d85c3037a415a3edc7db10494e1e1bd839ca70b19e4260538386f6099a9c0c219236917863e585e0a60716fc981537582b24dd2783c53f0f62059c7835375a6861ddc3b593749f73060c7dc8740a6ff058c07147bd8f7a1d128b3c5bf08361eca85ac031023e42ac22d816522cd2b5e8558ad72169) (ReplayFast.packedGroup 6 0x2612056c06f182e30540568cb100aa0fec82f80bf04c600e489440ad80de02b441983df07ca0f9c70c8e1124d6125c90340ad8436291403780ad1c3230441f794310132165c51d8e1107ce186c08e83a1073215045be4d1b87de2116a188061108928ee03480490c3635b408e83a1023e0e642a08add1dba28ea522c031005a38440248d6c9067155c08e83a107323f2a056c21b015a3a92298c3f5106502b63a587a1043601a403780bd0c3604741d083991ef2269411b8ed5044901be68e806f07be0fd41fd83ef1c2232c470c8031083a086c65a8fab1d4a2c6471680990e860604214854b0a6101be68e806f1c32291404c8d6b1962030493181551a36388418485511d9e36ac2218d6d018a10a4056825f1c59346e68e806f1c3235ac65880c124c60554522809900a6346c6b681850a7e3d0c2419197229e1d443aa811b1f0e3e2c048931d2662384408e882b0aae186c73d91549a3734740378e191ad632c4060926302aa291404c88091b56065c29f81851f46265c3ba85571a3535ae52280991ad6384401883e31c4f086c7d54d6b948a02640248d6d0ac23884029811f28c110e642c8ead0871291660b8c1524c203046588a451c220eac024882b240e35b4335845508ce00b48968dab21f24ecc7164a45a4c20304658854b084e107401883e304363a9458c8743030214c61e684d91b5501be68e8b931962013c6b58e1100de02642988455244d14c6832858f0922152c89d84bd0d02046c1f3821b078216e439d874a80df2e4c6588d1d1ad63844027853121d21d4c7888e2700de38847a18483097a046c1e0406f9a3a2e4c658804f084a14c487487531e221d443b581850a1a35ac7088031182e3054a2e8dab032e1d046b6817707ce01bc52281ab1551389e5c98cb11ad6384422a8e1f809e489a298c421172632c4212853b0aa2155c710811d030a14c43ba9189266235b4707c15508823b6a6efc3e71f5535ae60b8c151056481c6b580991bbe38b4707858f08422e4c6588ffd1c2f4d243ab4ddf982a305c41592071ad6026423384752306383c2ae8dde9c1f305460b882b240e35ac04c85611c422e4c658804f084a0f542418f429bbf01246b685611c42305c60a909b09ba36ac062815f04b248826b5c46708ea4a0c83280650aba429c84d84d72305346e998811c80e700bc0394caf817a3b3a606c0c10a360fec5c992611c1602646068443241a10a468a8053195e383418481771b4a35948748e890e8132be709809908320ea42638caf0c3a38442df825d20a132be7098099023a14f43728a150dee0e2c0c28996981b2e4c70580c107f6498404c84190a36055401c8c0d181e14ec2a885571c1a04746b884c71a2a014c0c290e90ea21d547c38f8b100613b40da87010a39304e1d4916698230fbc9404bd39a0a2f4c5e8904a93ef00040028e9093131dac84246e18302292221cd42b042a08e41ef91a9236903362df905d2255026604c80bd0182346c657821b019a383c01883e724561d143a187c91d1e3afc7fe900d1c4d033606680491ad5033604c80bd1a3609641fa920708aa0304657804f0436033470f802d023e0594036874521ae1d1c3c78ddf01c615fc00682311c4d074612381d08133026408e86e1013204744c482371826304421c8e0f008a27dc3f394010ad2346c8498e17215a10a4714912b1e9e3e92856c099023a10e4707804513ee424c70b83f7240e11546098c112802346c3f3856920aa05544c48237019a387c221861b0a7638a496687511f49424e1fb87e7084a186ca2649f78132047465789f707be0f9470b8425258127de657821b0872383c4c483f50af320ac80589a6887310e48978cae887310e41f08b931c2d10e601c89f70ada026408e8989046e15e44fe861b0872513471491471c2d27de89783fb195d15e68978caf013204744c482372126385c8a385788133033470f86fb013227dc71386dd0d5e150c50949f7931227dc70783f5261d27de76b8ddf042e262411b80370ae23ecc806498987e63b5465782252832377a04cc0cd1c3e27dc3578e271dae377c10b80991d960fcc7078caf044a0f9c21e89a68133033470f89f70d5e389c76b8ddf0df602641d083990092383c2f7857113e102660668e1f13ee1abc71382371dae377c10b86fb182630446b583a1073205944d28fcb0502262411283df0c3210e43cd8099216638a43c790531a3527de8568ed71bbe085c37d83a1073227dc4d285f107e60892856c6fb019a0e64a204da987320472370c61d1c4d15e630d8e2888fb15e484d40cd8dc205dc8ef82371d9e030465780bd1a3603346d4818108fa383c01883e704362c6491583ff0e8a40943e48e27215a43546ef447d88fa1b82850c4232301403630c8e289fb70fdc94446e18dc2346c6b580cd1b521584707900d085210947148e172872014c3a987d71fb540362b08e0f019a36a480685510886030465783e722713f7e7ef8754a01b0f7c1fd9139195d1b866b580bd0ac2383c7648e2527ee385c1ef8caf00a247748a587451c521f2430c8ebf1c4d15861fa930c87830f9c806430981824a72066c0cd1c2e0c2470783f5078220cc6578ddf08e210a48578e2888e31544269846f0a060fd41df86651066431c2f694528613154493c845508e635ac184842b1a3600d40668e1702e2)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc15c93610c6e0b1c161828d0072015482f869d04ae3c6416290690b3a18f436b8a9718662a446134a978ada3e644b08a938b52258a548c6af0732249a546c3a9083a40ea543c63d0c5e0b0c15c8289050e0c4c358839d0db22e1c5b8831516f52a1630c8bc29503086ca124a7f80864d624f3c3e9269127764ee831513cd29961ca941494c709649a5885894c314b41c581170dea18ec24a437386e6040c3d745758af615d252ecabb156a16a455e4a5b887e12ea02cc059011929661fd808c949f0ebc1d58507090129365238f490c3e10a430a4a498bca514a523c37b0745266e1bf86f486df10d41b7421d807a08723adce8f0eb51b860ad86e08cdf1704a1f40f182b605946a7405b80b619bc078834b069a0282452ce3f0ade379a337c05b05de04bc1a583f28caf1c2437f8b348c972b641168ad2890b08841d1421d843a400a225c11301a6112c25d43d3882217d21b7c05f0165016e177805b05920e6a182c36f0609076e289837725c5053e452802880fb2274014407988124b4202dca4f151219bc03c814f15de3d540768ba1074218b433192cb0aa63854882840f00b649f40ed83f280b7016c03e93a8829f01e433783a10e5a4df4285407980f22bbc17792e921aa1cb436e407987422a345278a4925f601e41be8ba327b23b7439880d50cde053c2b490cb14ba12d425283d3148e192c5408a4d152e2a1c32b84848c97192c2d88a59147e29942428a5a829f03c406a82ef0cde053c4cd82a721aa29fc5308efb21962972530ca6114c529fe177866f096a12945238a7f231e028253fca91149629fc54983d3150a1924242c4e30909266e33782ef1dce432c53f8a9314be29748b384b513354f660948a8ca1974f642d990caa7b32a442da8a5e951b0bbc5278a8d25f703b40be4a4f949e3d540768ba10c56198c33692cb007a4bec9e4cb9307f62a3a50cca19143e16c4a1e52fb83be49d404e4a8f8b3a2a0a527ca4f14920df417792fb151b146c0974a77909e430252eca8f14ed266e27183d3951a2a2c2d88a5c80f34df403c42038406059c037420380de05646e4414f878a463c71840838106059c0ac8db2810738340ad8da480f3055403c80f107420bbc28d8edb0142463c041861b07421cc421f82270b3e2a0a041c3a10cde0bbc1d683ef084a1cc430d84bb044e4ad454183d3040501e61d08a4906fa2e8c52782ef055a198c965812f007a18ac316866f1336020c03c84bb029e20e430d859b255d4e8600490569417096498f4a0982c6361a0a7c1552596053c54480a103b600a4204840f0a69266e96582ef025e00f40aa809a932b2824505899b0a1e2652505c5110a26282a93ec2ef040600a4965803d025d2a2617780e715112e861778ba0a00706fc0f74a158a2e49f2504ca151412145c4cb4a7994f2400c0374a798d661ac471f4a6194f216a42da8a6094f3295c2d58a78a7030eac927c5ed0b052e8e33d837f27412a563818709174529ee0a5819494c729ec53185ad15292e86076812e960b1bf457e4aed8dfe0472547ca570b6229ea541ca8315d92a26156862d01a52a0e54185a50b6616bc5824a83950616a42d68b0095072bfc2da8ba082974fbc0a54a4f86f22926177839a948f291c5248a830a2e2a3a524c5130a222a22523ca49148e143c5274a4580be493a3efca45196d080e07887de83ff080c0ff537f840202bca3152cf85f249d404092ce8d2f1a5c428825b0dd14a861ef92a0a6e30f343a14de387c2378a9a4c845273d4d1e3088266a637173420a530589b20f841e652f982ca450a7cdc6af1f354bbe1ea83d70aba083c32290a709ba17343c952e78a960f32966c3e327814b162df85fe9e87013c7a1517584320f9c8ba52c1830a4f6a944c61d00dd175611b85d502aa027a938c03901760272931c185214107fe0ff8028a3571a8437851a9874e448a75ac4371d69469e365850aa32b151c266849124fe3ca49388f0980c63c228c0c02f00d9459e10b821b193d45962ab908ca2ab37641818d9a8b0f18a42c3514f8c7e18e426f4565805e4e020e1c027038618fc31c856527913f262158fc91d0940360ba900c84430b2415d8220a28f1e04750512984aa0272880c4c70842013c83150f3809e0ef601883bc887300bc21c50dd8f2e20823c5d1fb0f163a622bac3ab0aea4402863c81b225542ce26c91d9221e063ca1d91aa8d8703049ea44578d86179c367845697e3152c2138bf0a15f010476350ad89b23ca2849c3f524c1414e1209052a0bb1254260505187ce42d281dc053239d403612993049fbb4dc49154f798086026a796c66b090218fc76f46bf8402469a35dc6bb0c421afa756c2f125dd3a4614382ed05a92da60ef8eb086630cc41918b689d13047c9bf4b6b862e0cb41938b6a87b7016c1f6803f2112023424e8e7b07b538b608f90dc9c5302ec93147d9a80e1f62710c03f07da016c0474e198436085c64c4e1186424be26d5c3e1228d35b60168fdc9ad7108c7964d1d84724b12658c2f7286d196e064903a8533196c14c445389b6114a60bd4032801305608590f28a33107c28c4a458836465251dc41322c901be03780ad1c5a0fd41fd83ef1c2232c470c8031276520ce350841480df02b4716806f085602f422192610aae026408e83a10dca0e644fc924725ce02da131c2f90436) (ReplayFast.packedGroup 6 0xb141338e85002a485c21580b7057202749b086412432168416382270436267c4d289b1135a26dc1c981af0bfa25dc60c9449025d23de1d4841b23391f5603f80bd058602b416282671d0a005490b842b016e18f432085cf1f92050c0aa84c502fe486432c8bc318a62fdc61b825b0b86467c3ea4659858a0b0c31bc26720bd15e61f7943087ff13340cc41d98b4e48aa0a5c5ef27ad01fe16282c3015a09b431e862f05720b1c31b941d03b201fc62a861d0de63c642bc8c5a80ff02b431b83ff283a0b14161826d018223dc0ec863707fe4abc03f82c3015a18f461b861d28521bcc61d8bff238a052a0ecc0ad00fe18dc1ff92af0cb2507416282c304da17440ec84230072030447b89d3150e47142d6935307ee27224e9c0c1139d23de2c889ce83b3174416282c304da23dc16182b900720fcc126935318320fdc807839b0726076247bc5d10c8218bc2c28c09042e15bc56546598c6e0ffc957807f058a0b0c056826d17b250740568be30b222b345898217179e29b42b485ef17be519c8a2882487ff18dc03f82c5058602b4136863d0c5e0ae41ff865917be2e9430e821b0de63c645f3941d15a60a34567843d0e062b2232cc3ff0c6e01fc16282c3015a09b431782b9058e196410d804f15a2315430e8f19283a0a3421f899e8cb30ffc31b82c5058602b4136863d0c5e0ae45e38bc304ba18743798f19179215e6146843d087e272c4e8870313a50ffe31b80ad0ba2187c03f82c5058609b4320863d0c5e190c1638289050e19640e28a7f008615a42c1941d27ae5034126804d00ce0fa41ff8ba517a6086c5668ac715822b0c2d48321062a15e456743ff87fe2f1c5d7842323823eec40b87992746178a1ffc21b07fd19660568a810cb223dc2b78c09247e2b4247bc0ad0ba218bc32085851502507456546598ba218bc320858517c62e945e785bf1e7a40945ec8a9717a918de0568f6883b318f43178289050e2cdc59f8321063e2d249e58a6880ff0ae4162822707f601fc16280ad058609b4a0e82b9058a088c0568f690c5e076430f86370cb22c445a88b4f03c623da32cc65913fa16a458a81e316b927f658981e316b519662d285af16c518de18981c505120a1c39887270e3e1cbc1b081e313fa18dc2d28b3d168e2d9c5b28b5905b21964a0f4637968a2d7c5ab8b610c6e2cea4fecb3916822d545a98b4b0c6f0b64a1041d98c3a1a2c146407f815a3da416282c304da18bc0ec861d0d1601fca0e828d851a18dc5888b510bde23de2d18b4c8c6f16942d48b150bde2d72146cb4f16262d8c2f785af16b501fe15c81d90c3a18bc34580ad058a088c7b48227255e00f4109843d087e01fc15c82c3073a18f437982c504da5074146863718b630641ca8fec8c6f16445ec8423150d0a3647b8f5e83b30ae4162822707f602b415c82c5044e088c161826d0c8218bc31b85830756078c056828d283a076403d89b88c6f02b410982b9058a089c7b492af0fce27f431b8a85053e36ac4108bd90f4649524fec7e7058a0b0c15c82c718aa30c461c856d07c203044fe4ad184ba108c953463797aa18dc6124a8597be18dc61b4a6d807a4d6252ac8171d86347231bc053083a097495345798e621c9c572414b815a0b14161825b1a3a099c5578ad31d8617c43cc8ad10e0209e2056c6190c6e18bc16282b902962a1430d82271e3215e410d8c37015a301431786410b0a295405e8d1a94ab00bc10d82c5058609945ef825928562b2c2d78ace815b315c16282c305720a2c143804303d63fcc126826517be09641ce80ad072a2b124dace991e9e212a0a5c2b9058a18dc11386410c5e186c78c89b5088202f421f814b15021614541882b0c162fec5818af516021c0c5e4912f1865052e15c82c307460b14113863d0c5e0a2c1448287038a010c53f81eb26a6025c12686d902962f2408e821b072629520a5c2c7051a0a24161814b050e0e645d186b114da2ddc18f8b6c974718f43218bd321462fca532c56f135d26d615c862f1e320b14113863d05860a1c5d192d3073a1b64532821b136626844d289b506561c2c08e4ba38c8218bc1628a810b0a26cc4d78abb0b5e2fec2ce83e9134d2a5e1f4882a8af3190416283c70b3a0ae43178f19044e2a5c2bc8a7f15022aea2bcc2b9058a089c3178f19078e2a5c320863d0586160c2c292d3073a1b6453283f50af129965e48a65175d15e6765821b07ca15e254bc641058a167431782c7017a10fc0338a83281a160a543c865254e01347af46378c6e18bc15c84290c32186c78c8a87152e0ae416282230c5e19042c18641058a4f2254bc62f0c82160c06080a3007218f416282c30572503c9a98265073a1b641098a9714ca315c619856d04b2273254bcc0d00de15b459a4a8781822a5a31bc4290c32186c28d83f3018218dc5438a97952e3f6a543cbe717be1904317858317aa2a1c2b68351073227c231bc2b90c5e186c78c80c107e6146c30c8039217247e431b805526c2184462b8f5f10d62dee43e8b718e0a21e21ffd2a704f60ffc8e5879a966b096474c932104f52b663cd878f20ed2af643a85a310f12aee4d989b10b4626ba3a6c3e10e992a1e5f38a8717a92a5e1fd83f30c8218bc3f3906b0b0a078c9fc4a8797a215b45434a9187f61a762a884428c6f186c85c93f70c5e1904a0185830a36)) (q (ReplayFast.packedGroup 6 0x8b45bc485785d60d2c1cd47f18cbe32c23c9c4cd0a0d1d3e87783dc891319844e942b78cee0adc3f884888a4f20cc5c8446986fe1c8c4e1835306a21d3c129824d06fe1c8c1d182f7057e3a7421f844108d2149c37986290d461a8455b452786fe1c8c74e83a3057e0bcc17b843f088211a43c9852709811e4e305860f07560e944fd44698e46215c4cd84690c761a843c9905c956f110421f8acf004a006c26180f7149d28ce33a81fd06e5283641f927a93f710fc54149c38e460e823a7c2eb06960e722c2c67d041a0b5229ccf4525f911fe2a193dc88db0fd4906444b88da11fc7f1438d9ffa0974211913e825b1d3c91541258c321612068c0372369007e06880a31e62007c30d83fb07e6030428d86c325c2049412c8b5c81a30fec068838d248903461e8801f0c3610a4068821307f604b41c6c05520be02fc01c9212825b34b429c8d2500af0304548401f81a2084c5af801f07a2015c6838d2b0b82096c56c4057803e0f445af861f074a084c02b86c30aae0fec06080d1024a270c12a851b06a227c44cc81a71419015e06880570ade37b46f4842304b206148e34057a2f615bc6f2805315a237b200fcb5f074a03441098057025a1b0c00f412da48a343c6a380371f65007e00f8f6b172615c49d88df2803f2d7c134861f0aae01fc1fd83f31726030428d803904aa110c092801e80af03041d2805716be0fec9308125968e088c55b82c90339015e2b68b5f04d2187c2ab80d100fe0fec4e182551726030428d803924c2110c00fd449068a0d741a8816f0812007c1c687350cf21a2402b808b096227c44cc81a713f5007e38f801f024a04b422581ff0445007e00f8f4b098604649d349c3965a2a844e18081034a28ca5afd05f0402308a312c0370c492d764e3898f073206147244ab7859e2adc90a4623820a188a5adc56d20b12d5e24a92730a692d4e33f9384956f00f4111440b8816110a3d9d28123290e1e10083868da72adc9f044d189a21a6c284459f9d1e16fc3d9800b1d5d0fe610b83f8841f167c776820f1d09119695286d308ca1b1a5a8c67f0cfa0f525a7c6d5169b1b3430f4b49a0620f025a3c2bf057606725a2c0df052d2cfe9f680f8967b05d48f74b3ba6ca3ae22c6d0e10b192ce6368824f07a52cde1f09390965f16c449246d18d8a1b441e74b15898e1abc86c4ad995b209ea589c03123652c461109012960319a41564a6d847229b2569c69b1efd1a462a0920a8c4b15c48da455b8ca21a442ad86248bff1abc9cb8f9a82973ff43ab882d0b86097c211814b0bfd2106123821510812b3e2138414959b02bc7864acb86a20e7a502d21f140909b6100826d044d2b0ea1787509583109c26a8414957f0fd42bf4ab78826439488b4a9587ea11f6415847d240d2a3e10d88408c07108412e86e50c052a1e9838198950b09647cc4a81883a4b52136c2bb04d9165e032859707b129fe2c88a6d84b6440a413c59104b6209a52ecf891a392856027922b0e9e3aba4fec4c720fa1abc29e91d7103913de2e08b0a88f713f427b850108f51eb6141836b1d2e1882326c64d142a1eb434149d385ee3c6242bc37f1ff1188e28790e710ae12221c3c3872699188632a832b05290bc6178866320523ac222fc6210c46117a4cfc35b1e01215e3f888568fcb198c8b847d582823d4a157c66305e20aba08cc119246d1ae608281208cb3041422280dd090e3bdc090434986923fa232bc653052e1eac39f87e9109a117c31186b88c973b2c9aa90548c8305ec94246378b86106c3f243ff9d1e1a52161c5bf08461f92146d139254244b2145c2c50572089c9a9407f851a0b0c145823d00fd0a2e03f8237058a0ae4602828b07e6089a161c28d057218bc30e8f19058618f430c86f300fe08dc162826705120fcc113942d1812302c540825b0c962b3c37287031806152c564428d847201fa145c6410c5e0a2c14381eb03da012c2c141d98e062bd20a5c03107ce3ff43a887530f923c440ec83b8815b097ca02407f815a18f431782c505860ae403f83ff0c3a1bcc78c8657051a316c0a58441017e2f1c11383a30436274a0a5c0ad058601fc16286370cae02b41468c3907fe187415c862f1e323da41628bc7044e086c1f28659087a0fd40a54659950617bc55a414b8cae0a340568c3107fe2f1c10d82b9058a089c30e8c5b0c5e3c64161863d0de63da403f86410cb23a1400a814b181216242b88b2f15ea2c042f88a948caf02b47b4807f286210fc32c91ea851b0ae416283ff0cae10fc161861d0c5e3c640568f6904ce096c1464657858602b403f842b058a1f5416180ad00fe0b1431b82b907fe18743178f19015a3da4162822702962a044cf86571575274e1cc8ee0933f0ffc15c82c5044e052c540861d0c5e3c640568f69133e17bc52e499f8c820b1454748f784ce02da3eac01504ce02d232bc2b9058a0ffc113843d07be18bc30e8f19058618f405686f30bde17b455b8abf0cae1f520a5c14b26b11f5661d903d1791196616282c3015a099a321cee116121c04385870d173d0ffe03f842b015a190431e82c505860b1c05e865904ce173c74280b71f92005490b81430faa0ffc03f80bd08560b0c05682c504ce02dc7428015242e050c0aa84c502fe486431e864309be1484295899f178e2ea447b8bb6933f01fc05e82c3015a) (ReplayFast.packedGroup 6 0x230c17b81cd118a2d9e1938dd884eb169c2d589631dd60bdc13a892096cb23842d388c084db17bc1368b61090a17bc1368b610bda007c59fc43f088223ac46988d10e12232a475c5ab0b5a24d2473c22d123109b630c826c890f2cfc46e434d926a24dc37e893a84db4a7c2f685ef0b1e007c473823b16c6007c1d5801b1b5e0fcc05e8225069a09b424386bb84b61aea243c48711d5239e59f88e711ca2374384843d11bd2ca659488d2890b12144304b6387560eb470585911c252d861d883ab004e006c8fb865f0b112d562d189348c5f08b447c42b9857218bc78c4af195e225aa59fc8e50b52238a594c8c50e162342578c9690e16248a565c96f0b56234a555c9350b5624ca501c91b126a1c2c49b499b8606322a2c6c6190b3112863a8876b0f1e3f32242c5ab10f10c962078409094104b679788c4803f007c1d68aab064a04b42c68271017a10fc30c93cd069a12141d688c70436266a138c01b013a4b8404d412d864a04b41298a0284cb08041108264825b006c0508a0302de0c94921900d013a02f4555801f075a4f3421f861911ba266c138827500622cfc679812d1b09280e1c9811c825b04b4749458d9556007c00d83ad279a246c2c68325155609441128acb1189163621f809c864b2aac5aa8af114060d345b08b29017a2aac501834d15e22d542078025075a047412488db012e0c940a890e10602249c35a84410a0e3f948b18e56864b2aac501834d16aa2ca4578811d0492236c04b889b081e0c9436e815902c63bfc6ac43259556280c1a68b5516522bc408e824911b6025c44d83251ea622bc22081a1123d0cce207802511360ccc2c6892696c3093411e88da869b0e848f7824d069a46e41798f1d07451216179848496532d5400d809d1652026a578caf114052ca6970886a95e32aac1d6801f15e22d5459483a116bb21ac21f891a9653007c1d68b2896ab2aac00f83ad14062d541c9811d1653093459e92d91f262ca25aaca031556007c1d68393023a0934a1d8b3d25b23e4c5aa8ccb192e334c6388c85018a107402990fc96ab0eb491c8d851a6e395c6e2845b22592cfe85a8dcd227234fa594ccdd15e239b46a4915d1b2d2bc673083e319b9280e555801f07560e941128acb14062332565c21b042e329a555c01f0756006c06083f3155604746d7824d074a21d4501c56d14052aae1f9851b01824b84a0d4a15a236247200fc3ab142a0fcc28d80c100360084970886b07260fec08e808d1b5e093400f4a158756285469680bd004210240598e85198230d46198aab1afa047c42d838704362182555d4490742506c08e4a15875a0eac71d8cc107ca0eac66083ad1c7601445558d7d159636eca1c87531e223adc6f78b3d023a0e841c98159142a21aa565c3ab075a38ec20e8051081e006c0b591d9221e02840bf8301206e1d4c7888eb71bde09447dd8e4c95570eac66083ad1c7610742078409005a38b408f8743210206149738e4894fb169c4994317862e236c18e88fe862f0c5c18a88d6947b19f416682d10cf63d9a50ac89b012e08ec46d4a038ae2381a4cdcccb18e232d466f493984362852426c43f10f120d67888fd88fdb19942c143259136243c19289268fd310d426b931a8f5708641f38fdc8ecf0afc7a040a78832014c0c280a70e7f43c47c047298d663f2c5c1471b88b6387a35ec4d725251aee12c8d2a8d7303f459f8eb08d0f1084263906289df481c41584550ad24e5c2774657805a116c1f391fe8b0b17c439386dc870f0be41c3455b8d32197438b86d8856b143c4288ee525c60ad4918451d85e63d22272c65f0b05121e47d870b11f1118e26c84352889118619f830c88bf0df41bd80b688bb040c1b587ae873f111435c876708c10e0e32487090d050a5e39489d2852332c40fbc66316de19845c5865d173a1a143438291052e2e040fb831306422de41bc839e852f198c5b78291147a0b743308b8b01ba0a0c32f8b970cba2e740d1832b17321e943d5873f1dca1fa4243849f171e138c3868656852312dc5c7838315560a440d38b80852319845c5866316de0e0c555865d173a1a1425b8b8f09c6129c5c6864716c6490406f8a7d25ea1fb43d385110a66197c5cb8b6116aa0a448b092e116510a46148809925c20a5a1c1c6850d0e0e0c7918b80870719845c58383021619745ce866316de197c5cb82d90656188497b81cb01aa2bc493a8a028707042c2538b8d088a19745ce84b7171e138c343865f172e198c5b786470c5e19e43d5873f0fd22134272845d14fa0e0c22f8b550b0a0e1c5cd85a715e1117e22f83838d0a198c5b7865d173a0df41c18b8116f22d74708445f8d0e1a1432f8b970cc62dbc32e8b9d08be2e041958b5d0ada1aea22fd02f15960a5e19f899b165107de5b08b550cc62dbc141865f172e2e743298a3d01ba0b7414b87a50f561cfc77287e9109a07dc243849f171e138c231845f0ada1af2243ca3d0ca6115449c8b8d097a19dc22281050e36121c934853b0ab6106426390c90a3907de772866316de0b74141862b146606945cd8b8f093e2e3433b883506e60f1c0fb859c96c7040c0838a3d094e2e325b0c37b05ee0e8a5aec2fd096e3bac5c7870d17392b662e08ad8956f13fc3958f0e93f717cc80f43498a02158a0a0c14107060d223eac3450fa9270e0ef92989337))) (q (q (ReplayFast.packedGroup 6 0xf441ad81f306ba162c492868b0cc23bf21adc35b06ae249c2ec88da89fb0a8c25a892100f20eac40f892707a2176446d84fd124a162c0ef85b11189162e49083b1004e006c1d681f11e5e162a27ec81f096a0d7c2078027003613f428186611d5a1a2c0f844fd8756007c151881f124e01e41e886b106be09ac00d802509fa247441884b711fe220c07e884c903f12d41af826b054613fc48f82a31242009c00d881f124a3c7c9e1481f8546007c38189290696162e2d18922896b0d7c03c83b107561fb403c83ab081e0ec476f8efc86bf09ac15180790756009c00d826d103e249c36e835b06ba12d4151881f124e01e436e835d11b60d6c47f83ab0b1624840e6835e903f0a8c03c801f0756207c1d28921114a1abc1e8481f903e007c15189250e12247c37e89290696248c2d4843d1235207e1d580790762139400f8079075629e44188027003609340f944b59e0a07ca1afc3ab047a37aa135c2a300f2007c44d826b096a229c1af870d0e0e22a4455865d0d321b5a1afc4b5114e0d7c418889686bf228c25a88a704d60a8c03c84110756006c1d78409004a0a3c44a887f01ee227445486dd0cba120436b889f0f6a1a7c06e835f1af235d46a78237099213b43fd85c1103d227614784b5114e09ac151889b00f2007c1d883ab075e1ab43808a7911560d8c1e88ee90d5e19846ba80dd113d225625a84b7114d12d613582a31136007c013801b00420094385870f0e0a22a445188ab01d61a647928895029e068c43f84b50b5e2272135c2a31136007c20783b107560ebc0108409004a2e2c5c788a70e1e1c1445188ab0cf609ac075869900fe02e40a688950d8e0f3c0f386691132225c18a8da5030234525c7c2a311362e2c03c801f07620ebc33c855111461c1c455807f0d8e156a5c5c01f081e141c45485090e1612a445348df97d61b1a33ec5251de10d9600d802501ee12ac07f42a3854609c21a5c3b1075a19f2151c3a100f210441d883ad06960d441aa82a31e5e0bcc52642a380f20a8c1b2843f11a6237c46085d91199237e11e88dd0b662382469c8d3126e16cc4b2436587560f42151c3b10756009c00d83a50b060a8c0f5434b86960d9403c801f07560f4430f843f088208f45c588de86cb20c417b8eeb06ca0de41d14b8b91ba0ec41d688e5090e1c0c2da8f2f0c1623521a5c01f06a60d2c2208b8a86971104012840f067a05441a9834b00f2007c00d8507171a03dc07f84b11d3a0dfc5b34b8d87560eb405e80f123de379c6928e3314c638fa5c5c8a3115211a437f88aa96f308f41e84b6796ce2de44af86fd12b92de6381870912e52d9e4b789710dfe256a5b2c3b1075a183473e4b39826636920e4d3fd038e07244824abd957a25cc383895c957b1c34380895e83ef07dc4b7870f12b9213606e8d64873b25c4380896e8593096469242758e12247a0fbc70b0e1a256a042c6ab25262ce203cc3b1075a01e40fb82750be20e7416480850b6216bc3f8c9331e5e231a1cec3b1075a25a447285991e5e1834468826f11f1021613a85ed0be201fc03c84110762009c00d8409075a0b242d8839d0cf61a6480386d11e0207cc042867d8c161662042c01b119e0894042809c873b01fc00f839d0e0a1c0c09687f107620eb433e859d0da20af4768439d87620eb44b68f2f11a904b61d883ad025a248a164c5ed00fe007c1d883ad12c219f42cc859d0c161b4415e82c912ce0e7438289208b1b16cc2da896284eb0eb41d8807903ee09d42c6884c91f70b247a3484d803e25a44b585b50e1224cc3f8c43d12b109d60fb8079003e09d44b48af112d6233c37e82f31e9225b213ac3b1075a09d42cc439f87620eb44b08f2f119909d61d883ad1e5e182c46888d30dfa23520fbc01f07620eb413a85991e5e16748fa860b1df20af41648eeb1e3207dc1d18927118a248449485b30dfe246c259891e83ef007c1cf81f704e623ea0fbc01f0e1a1c044af8967096616cc0fb439f91a61c0446a4275906219e403f80790756009c00d890704ea17c42f68f1f0cba1b440f788e3119e0a5c0e38b67124509d64188079120e007c1d5801b004a0eb44b5865504ea25b437f8959096e12a4259849f111a03f44a18933129e0b7406e8d7307ca0e7a13ac079082209b449187f10bea11a443b426d8732007a03cc01f004e006c03f826d04ea2af45b283d303e63c7c3348079069e21342d1870512ce2dbe33d8699079d2136136827516ca0f4c78f884d15250d3e49285a3124101e61368b6504ea0f4c78f8b6f157a009c00d81f30b1e0d3c03c823b16c5188616c862080f34e1c78d807896cb2af4127827504da007c30c8b63072a2de41d08b64970325942d2893696f30f7c1fd8ed316b92dbe47285a311c12af613a822504da2dbc549808515792d5620884090a3a0bcc523861495272d54549893096ab16945aa4b6f84ea0894136801f05f6088c1fd8f2b07322d9649085a512351ae649585a5128109d61368027003609d42f886b90b4e16ac2d68963126220c425681f10b4e25042d6893112ca103c1d5843d12ae140c10b84e31bcd1ae6013801b119a16942d188c711a212b441881f111862324469840f0756006c01284b30972140c46586b91102138c06e8d7484eb09b403f83ab004e006c1e981ef16ca09d446685a311a219e44188eeb0da2) (ReplayFast.packedGroup 6 0x1a2c46940eb803e1c3407880eb02062af478186290d160d1a081c0eb01e201e425482a309662d9418f849f0712184478192470dee18a434686a50a1a12dc345810304da0dac15b88c91286221c49e81fd12250ade1da88cd12c2222c4a6891703fb0b840fd810507920a1415b4103918e24ac4988885125a244449982e103f6194c0828677088a0a141b3855881d703c403c810303fa12a4075834f09660a8c18f434f80f2491c25982a3069e231c498860b14f90d3e305834f076a0da646683658b5a25821a7c6b9128503ae03c929f09660c7c07586290d150c7e49d8967076a25220fec01f0e1a01e41d883ad157a23cc5308369129619dc18f929f10621a2c7978957120619844ac828305b224fc0fe83b5125e12e4444810525190c7e00f83471579040e078801f0e1a040c55e88f3116e0c7c1a3c34f12ae0a8e1518346869f232c1a585a712b10c7e1b4801f0e1a01e41d883ad253e20c43458f2f12ae240c330895905060b6449f867503fa0ed449784b906ca2222081c0f1071e01e41d883ad09660c7c11b832d068e0f4c254834f10623cbc25b83970bb201bc1b08103076a25242a58ef0820723b445889331202221433a81fd05b2073408187ac872f250447a88b912c2241444583690cea07f414182d906cb2e640818e96869f0c7c11b80f1068e0f4c19684b3071e01e425b883109520d3c2ec806f06c20d941da89490882498477843659276231c1a58a7c869f22e40d1888a868f4a7c5b0431f81e212cc18f844110d90c7e25480790882218c43783b510ea0a8e2f784b484eb23d41da88ee84db22e41da88b283cf0b8c1d883ad08ba28cc0fc88771e5e21820e5c3b1075a1fc2078c01f0e1603c400f40eb871644c206fc3b512ad01e600f83ab00f20a8c0e5815501d609b413a834f03ce0d1c1af83d101be25cc3578d750952225206fc01f03ce037c0e58701063e03ac00f826d03ce0a8c25b835e81bf072c0aa80eb03ce0d3c1a38275054601e400f83ab124e23fc1e886af1aea036c06f8883096224721afcabd1252249c37f891e83cf0d3c13a80eb0cf2072c0aa80790762009c00d83af06be079c36380a11d9a12d493343638356220a1afc0eb0cba0d3c0e5815500f2104400d84090dba1b5c3da8b8d01350d3e13a80eb0396055400d8025069d09b6075883101d6072c0aa801b004a09b41a7d2ed01fd09b6151834f04da23fc49380eb0396055403c801f07620eac1d7834714f20d8c7748661123a139c27e434f81d6197415cc2b916dd0d1e20785070952142218fc1a9112109d641880ea81e307dc220887881d72134075827501e20c7c1cb82870cd22dba078c0eb003e03c40fb40eb84ea00940e58155081e03ac0a882a300f2007c1d883ab124a0d1c49383d106961abc3848af1123e19ec457838b0a4a1bd43148583069d0d1e151892504ea072c18f81e716de199449085b10b4604b218fc1cb02aa006c0128365063d09d6151801f06be03c60e581550036110404d40eb839605541518079003e0eac00d802504ea0d7c075839d0d3e0d0c92480ff072e251448480df065203c443f8d6481d7007c151827506be072c0aa80790756006c012892512521bf4493869f0686492447f80ff123a03ac06f86dd1e4a0d1c2c5892109fe236a1afc35f200109d6151801f07620ebc77484fb0cfa07dc4928275124d19f60e5815500f2103c00d86670a0a227436e44fb8396055427d8e7e8cf7243c0aa840f075604cc6d98509033e12ac44144fb881e00940a8867d02990e761ce870b0e0a25ca1b2c1cb0546007c143866916de0e6449487031c1e247a18fc0ff08e60c7a199c67b0d3201fc1e7431f8396055400d802501fe199c1518079003e1b5c1b2869906be207c48f40eb803e0a8c0e581e702aa0eac07589290e06247c27d891d01be21fc6b2831f0666243a0f3c155081e0eac9368bf517d503ae34c867b02aa103c1d883ab075e009436383cf0cce247428280df01d635940a6831f03ce243a1cbc01f07620eac1d78705072e199c24084fb06be19ec34c807f1e4d0e5e0e5815500f2103c00d8025072e1b74050809b068e05445c6489d868e02821cbc1cb02aa007c20783ab0a0a227444f83971ac9227e0aa840f0756009444a80eb029a079c44f88a311fa037c48948a386322ce244fc8ad01be22ca44ec3b1075e21fc44a867b00fe1b1a44ac94901be243243fc3b107560ebc5f688de909b007c151839912490d0e334869f06861b62078c94500f21b740e581550756009c00d80250dae3c943348963121203fc06f80f1068e07cc47284ff839a356a078c3ab1aea0554207802502a203c227ec0df1ae913961d883ab1f0512d61d883ab09c9072e00f839903950d7e1af895f0e0a256a1afc70f0e0e25c21adc4ad0a0509ae4ab870f12c5072e03c83ab096a0e9415183b1075a248427e8927039623147978ecd069e248a0e5c2a3124213f4493807907560f4403f84b506be09ac1d883af03960d741ad86c703922ff20e5c2a3165e0eac25a82a309fa249c135835f09fe247c42688ff0396376403c865d0db21a7c48783170756006c8aa809722ed21361518079003e19a475886d9124a1a6440fc703125113f603c83ab07a20a8c2ec88db04d60a8c04b886a896b09ac01384b5003613f499d82a312420d7c03c840f0756)) (q (ReplayFast.packedGroup 6 0x3bc1d143c9810e0d547ca43a38cce0e5a1cec66716dd0e5e1d583af0a0212021bcc65d10f10d1e332924e81fb01e415184b301f90ba61a382e886e70df40858a7a86cf1434287837b129d021e1d883ad10f6037430e861b0b3221dc04388610b4e121425a8874868f1434287837b10e10b7e32782de85d3144c42f408790f603742ab808683cb0afc93b40878812110c1fd81e5010e037430e80dd0df60ec41d68f2f10ee21ac42d82f30e621c8c113837310f221f410082e90d061a3c1bc886483cb021c204844301ba103c013801b004200941fd8f1d03ca1c7c2518f570a5e0b3c10080b5033a216c29181a510bd079606e861d06e60ec41d68f2f044a07141a3887710ce21e40f285a310e90d1e06e86fb05b218843d3883d06cd021e204844301ba187417c84b9010e0dcc1128edd038a0b3c09780d5072e12bc06e86fb004e006c01080250a4621bc1a3887905ca492a1a3c83b107a3b9478a8346872f037437d887905be219c02d886a85bf0b7c785927a86f70ebc1d6811709290de6427834e86e70ec41d586470c9219442c1896286d70ba434143678d0621e21afca93073e24cc2d78968869f17f4374434d81d60ebc1d68117092a15349a240eb81d60374493408581ba02144b94347895e1294437887109c64bd4934885f01aa4f3a19fc51112a90cee0168e8883ab05840ea433188263d6215ac6ff05690c1611d902685c30ebc56042dd875218da16dc3e520790ade196833083b71bfc0ed429986ba2ada14bc425278d04260848a88852b151c9f542918cba0a5a138c42f0b2d037635680dc84870fbca2e40d78f0a035a0fece8b231907567618242839b4c3c76541c982ae3ee2083c1672545040e12281d481bb0734081801f01ba041c5b3851d0392182c0fe8b3f12d1072600f80dd020e2d9c081837f1e920af49a381c90a3a0ec41d6915f0b4204cc0fec709119616ac4ac41cd803e037408380270036008401288790e12148a0e4c103003e03740838b6708d209c2099c9190c5e2392083c43d01ba040c042801f07620eb4083851d1e5e25c41a685a912d9041e06e8107069604cc46888c7038f16a4467413386962aac1a585b50b5a25a2083c0dd010a007c4b8834d0b6a2352078c0fd00f1037606e84b301e103e60e488cd1186073446040f181ba12a4081808500f20eb408380f905220c7c4a4890d253e3be424f84b711aa25b44aa889305b603c2083c10301ba274c314854b0e4903f643a886d076a21ba06fc0df127d03760818085003e103c00d8409004a041c099828f033e257c14884b9095a224c2518503129203f406e852f09c615046c3419f85ee3d22099c10305ee04cc0428831121904ce7a48102820f040c04289d307be0a8c17b80790cc23d2418f4103810a03ac494810305460d2c49089230b4a03ac5ae410381d6249400f808512521c2448f843d14060d2c15b40db8b66231205cc3ab075e1984240408f8bde078c1d2408581d6007c371808f16ce021437e8925020602e400d83a1067a0cfc05040b9803e1bf4484868f0ce6103c1d88021081200941d6891906e20e840e38351114e054406d88d105e63cbc5aa8a47074625a447c837d0bfa22f405c813304b2340206dc7670642195414182db052a23e40fc80db07460df445e83050f721ea439e819f168a041c4478945093a254206dc28305760bd444780db25d61e941b981fd0f5d0a5616d832105060dec5b28a4712d20bd40fd888f01b64bac3d287b70f5e0c140fec105117a3b144a841c7803e1bf448c876712120c841b8865505061a3c33983af075a23940fe88f906f62d945238969057a0b5c17982f5038e099c468888f0f4a17dc0fd88510dde1ebc2868105092a25420fec01f0dfa239c47241c785ae0bcc14a81c711a1040e04780eb003e021437e89251e260bac00f86fd114e0e8c3b3837d00b622f40cf888e810b040c075892703fa23ec04241fd820625ac0478aca810b03ac49386e300fe104420783af05e6088c52683a307420b341bc8084820703ac49383b1075a23ec2ce40f989520a1c07c40f180d60f2432c408f8dc6007c207801b0812009404780f1097212cc25688910946257441889470a06254c297890b01fa143c06e85431b0d03c6151808f01e224da047c2a300fe040c371801f0dfe07f44ab84a901f212dc1518905096612a400d802501fa12a44a0888b01ba0b744988079093e2534047839f07920f9c32c408f8756006c01083ad0426023c77741fd8d1e007c37f867300f2194414c84b9096612b444484a3106224fc4a581fd12050a6600f86ff02060a64170833b091224fa19dc4a907620eb42d988c91e5e16944a142e1925e12a449542998d1e007c37f867300f20ed414c892e81f319e4208840f0036009425b8663079e1aac1bc833b21ea03e43f2429980f20ed432884b71062127c4428901125a07f622282830ae215ac919829882071b8c0758079003e0d7c254891d054612cc49083b5123503ae03c801f071e03ac371870106be0e7425984a9054624dc4a383b512c903ae075810312de007c1c781fd14060b842da8b2885c325bc00f8a0307620eb479782b78b522bc20fec103003e10f40fb4103854603ac4b28079020625742598937076a12a44a3410381d603c449b84b9035e2242078c96500f20f7c1da89470cc2) (q (ReplayFast.packedGroup 6 0x41409087650f5e07e40fd88f316ca2562099c4b70e0e036a077c0ef00b503e639380f90dba156c1398087081e15441438ecd054609ac0a080bd02661414258849b081e00940a884090a5e065c07e809904220d8c44d41338a0204ca0a0c0f90dba0a1c20780270fca0bc40a08efe84d70a1c02d82a31d9a232c2d9895683970d9c4ac40f98c3a021c07c843f039503e6013801b075a19e4139828700b601fc2f885ed1d9a0a4441886d123ee03e413583e11bb50a1e21f808684e70a2434f82728507014c34342738cf219741e7426d86a60e82135c317121e0a1c47e42118422225c18c88fc84230ca418a889883ef197438b82b881df037c0778a14828303740fb82a3028107de1ae85010b09050606e865d00fe2dbc14c8133810a007c02d831f01be1c1c1e98a14821f1954310922d0d6d03be383831e81bb0ec41d58141068e01fc0e5814101ba021c20783b10756009c00d83af004200941d681330882186c30e87350b060e9476f859909ca189c8dc84c309760bd40878b5706fa4d847ce82d501fe0cf410880af01dd079e0b7940a81df0ebc01283ad0e660dcc077832524dd04ce0e5861d0756050404783b1075a072c37d80dd010e103c00d83af004a13941d285831dbe071431484410e6a130c25d82f50102043c76e812f16ae080406a80ff08c204cc16f88d711d208b447e41cb82820374042866505b1050602d83b1075a1634549835f073e3cbc2d788d081fb03f44af833f117d03f607e88b70a1e22d207ec5130a2e252a078c36d110d03be20781e681bb016c03f80ef0e4603740a0834b039625ac2d4896e81df01fc02d80ef0e4203ac1ce81cb01fa03c20f3c66b149d076e8cc87cb260103be02d80ef124a0d2c2d4892281df016c0f3805b00fe07dc00f8719034e09ac45e834d01de0ec41d5861d1dbe12ea077c26b00b6069c45e81af111e042c0d688a7010e076c4b180ef24ea16cc468426b80b601fc0fb801f04d60ec41d5826d0c3a3b7a136c05b01fb16d407e426b80b601fc0fb81a7003e1c641a584bb069a16a445d41db80b601fc0fb801f0e32069c0ed826c83ef07dc5b7839d0cca09ac1da893f0e1e25120f3c95b069616a44ac41cb8cca2dba0a0c05b0b1a03f61a5835e80fb01fc0a0405b80fe016c07e80f300fa050638f844501d501f607e805b01e6246c49789350e1e007c38c81cb03ce021c013801b004200940d681a700fa22c4077810b24ea231c139814083cf246c49781a71162076e1a684ba839724bc0e5891a82832b3447640f3923624bc49d8707003e03cc49a87350282072e0d78884828324bc49d802700360084012814112560e8c0d6807c82830b943838087004e006c0108025249606b441d807d10a2069c458814112221a5c86088ed0a1a3052079c707003e009c00d8021004a1c9c49b80f306260cb4197832b0636237403e890112224ae444281a50faa22c2079c707003e1c9c49b80f310a6201c3478e83125606bc258888481e7439c0ed850d0a1e22c41bd892c80b703f402d80f306fe1c7474e807f16de199c32e84c281e7016c07e892f12761cb400f8703052224d202dc93701ba1c8c49b80dd01fa016c46381cb01e624ca0e5c1cb126e0374398893b125e24b428789370d1e037437d893505ce2d941c188ed10760dd49e941cb926e24ec34780dd0df624bc0e589330e6224d41738b65070623b441d837510a21bac0ed850d06f622c20e5c93701ba03ce39888ea80b724dc49d868f01ba1bec07e892f04260bcc03f8731039624d432480f300b620ec428834f03b623b435f88b080b749ec1b58901110a043c02d40f3926a192406e86fb125a143c0f38855107e1fbc1c1927b06d60acc5498901110a48c490e80f31255079e34780dd0df6021c1a781e70dce23b445885f726fd079e1bb851725c503f6220808681e30de44a240878506079c07e80f110de01fc043866716de12141418b7b003d03f625480fc81e31214141801f01e20a8c19940f183ce10f422a828301e10de649a83b512c50cce5b880870cca0cca1b6c885076a222a16cc3b127010a0e0f3872b010d079e1e4886b004e006c01080250a46079c04384690e1e0de20f3c1e7010e0e5c280886f07620ebc00f86c90d820a0c43382d906da0c54434828902823ba4322885f10fa19fc33c88710c9a21e21b6c08703ce1b0436486cd06d90e5e0f38087081e217428286670912007c36686c10506219c194836d80fe1172143c32711b10a0e04381e70d821b2436683b1075e0a1c32282c116020a0c23982e98cf24fca141c40f15de1faa0f3c0870036027404d835d0792103c01383af0042102401283ad10d6148c2f88585093e21e437d87190ce20db443382e9050649ec34f8141217a20ec1a4885f0a6a2194772886f25ea079c438885b094a20e21b6c0870036026c04e849f0e3221f41e4886b06ba161443c86fb0be2009c01280210a4619a457783970dbe216c437868d06da4bc225bc9210e0e259a174c02700360084012852310f221f443482e910ce29dc93d439781ea0e5a1b6c36d1076214417486ea893f0d74787448988d221ca242c3c910d511a61e4886b010e1c1c199c33310f911760138025003600842918087081e0ec41d7840916de191443e8f6d05d202621e4c3c90036026a222c65d16dd0f4e1aa83a08747) (ReplayFast.packedGroup 6 0x842244c53f26e9121e1cc89a4890b3a6c8c0447f88a2034a234c03123460ee2230ce9103e5117676f8022888b119c8074415a8ca02d2208c5ab0e25103e1e684098e863f6200bc01724b90de62e483788803171c9b743f98d0216e21e9c553234d0f3e56191968793133c28141699e9a3e1c35a8b0b02d250421dac17109a64ee428385eb1eb643821d8cf4d1f5901e610d8078875f49943ab43ad848e092464c43ab8b963c9a1cbc21b072d0e8e189839307422b6a1cfc39304763e3a09cc23b02710e7664d856f19790e5e10b8c74871b00e405d8daf02fa026a0c3c053030d0dfe1b3875082730604181815902710df6123824500dd0dee0b590d486e310cc1b8437989ae08421bbc6b502390dd653c8e4281fb058407e437387420bc44f4437189ae1734108436d99e205ac680436b992a50ec659436985a60b340ca8f6e83631e7c0d843678ed61e3c09c4365886613347b682850b9a05dc22591e086c731e43a08c8a86bf1dac3a0434f84be4c7a09dc25b02750d36266843504210d2e2f586d2868f0b4c166819527190cfe36a817b0f250bae17582a8867b1ad40229207078611542b4901709e10cce35a8f7a865f05ac196c0c90cb609d2194c11f25810c967d2825d28250c7e12d823086331d547c59296862f059c23f42e585ca399a178c3931b51041e878810685cf059c0ad8c8885cb05fc0c091db1b95006e00d87e885c7006c26842dd8036149a16cc01b15a50ae600d8ace8567006c841420b8036082a08cc01b02310aae00d90b283ff006c0ff42a380363ad214cc01b284d0a4600d90cc8513006c7af428780361a6a142c01b23d109d600d910a84e7006c87c426b80363aa2117c01b0c1d084600d841481cb006c07241e180360782014c01b005107ee1238ad883f30e2c295807c83ef4a4c8f141cb8476096c2e190b0838f4a645984187a43e42ea09ec25902670c0c265818721a61d443b5878f026604f20cfd3990a0d053e12d80050461053622d84ea8283170c12d823b185e1324200939282670034117412da0fe413a090c6a9061d045610b9072821f00dc1fc41058f1e347207ec5c309920c0c3cb82dc81f300bc3d540f784b6085411c8a5c81e7163c37284830a3103c62e1825b0fb640aa077c2051de503ae837903481bf13748c140dd983e4abc3f3906b1cf6127471040db82ee477c26980b980360324020910f029a196c0ce8b470216045486882ab01ed021e3808705143d02162df838c81030d64926407d80363fe441986f480f3085c6524027884a0fa41eb944b07a900961f7926a80430d5c3f2401f8656043a00dc287003e01e41d883ab075a187430d83d10b32006c040821306be023c11e848680370ec41d6801f00f2186c2cc808708821874398807d096a03cc00d85b306c9006e0438441003e01e4398807d01e6187425a83ab07a2006c01280270b4a0084466831304922da44704027803e01e43938411081e1cc403e807f0cf2006c0128663079e1aac013861d096a0ec41d6861b0b320eac1e888cf12c21764471834116d1008600f80790e4e1044207873100fa01fc33c8663079e1aac043844101e6187425a861b075616945b1834116f2238200dc01f00f21cc430e84b5010e110403e80f30042009c33c807f0656006c34283ce804f007c03c861d096a1c9c1d883ad0c3616645c0896a804b021c220801f00f21cc403e80f30c3a12d41d883ad0c36166448285a5120d008609685a51241006e00f80790e6201f430d8087088203cc30e84b50e4e104420786ab07560f44013801b0042009404285a516c6255c49081ad029e08f41a288e0810b195400f80790e6201f41d883ad0c361664043844101e6187425a80f107560f444ac812d12c245cc2b786208103020404285b511d625a2042c1c711a1020600f80790df60eb4463893511d616c4499893116ca0d2c95588ed127617dc30b83750172139449b89011e66283442a405b82f64aa200fc01f010a03ac1d883ad01de1cbc07c80df095a016c30d85990102232c2d68958810303e406e83b1075a007c04280eb01de037c256861b0b32016c1b480db035e020206fc01f010a03ac077872f0102037406f40f98102007c04280eb01de1cbc06e80f901bf0a1c02d8a15035e037a07cc3b1075a3cbc040801f010a03ac077872f00fa0374256849b00b60f8407880f912d6248c4ac8623129d03e602d83e10102007c04280eb01de1cbc06e8b810b4a255c4908623129903c64b385a512d9020600f808501d603bc06e808707620eb421f861b00b6166404084b1111616944464081820a03e41d883ad003e0214075861b0b32021c21f805b01de1cbc03e80dd081e102418f80f101023d5c25382010a5e09d41f08cc9198a17f40e580fc820b021c21f83e700b503e61d883ad003e0214075861b0b32021c21f805b01de03e425888810b5a223207cc3b1075a007c04280eb0c361664043843f00b603741b483b50b66232206ec087087e007c04280eb07620eac06e86850c3a160a042c085033e03ba042c01f010a0a1c39880dc803f007c077c087087e037205cc3b107561fb200fc29103ee1c9c00f80f904e619e404383b1075e01fc21f84411d9a0a8c363805b01de12c424d80b901aa04144b385b311a904163398133122a247c4a5888911960a141b8806b05c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5643ae85390da51f568cf87508f7316fc12490248f6f10fc51a47b584923b04990829e886f106c21b47af887e26ba1ecc42507b24c6400a913284bf097c75590528b370b3c2cd92288f5b1554961473d84ba3e9489e9466826b056409a4001842e091c39e800115a11cf610b825d048e1cf23d5c5490f250416082875085b3152488a82d90f251ea679b8ffc8f4f0f7c10985b50b5a02442588a1a8f4b1f9c1fb92ab13fd1cf6568827b00121cf43cd442d885a1e7e26682108f2f4d9c68c478b99d61d0467d476586062dca3aed41715391d3e5a393608dc701bc73086b30dc5141e26985068e7f3e6c08e473d8f060742284c45b0a111cce35792108a0f05c4283472f8ffe1c52396c7211be11cae6858721842e1c82347c39d042e2bd21f6ce8f07d9117612c868f1d3101d6016875d00e90a861268f7702ea0a840e0845d03d91c9626c82108e4306f411c8ea28b4727344e885a3139d1c768f185028e2f05d46404713877a15b410d804d26da2052387c1a912f50d9e70b8eae865b3c441e0423589a605b41964135860606041b38751239a0024003813504691c368d4905a85cf0b9c6568159191d1c2e21a8379031a1f147fd911d016d1c26165851c869705dc1a591de8e0f15c46d0470581f237fa309c547099a3ca43098f090ded128689c8dc0891b05fc8564195852a0652229c5c327890fae14283710a8e172c793927881bf011421783eb06ee20ac5a880de86d305640c084a123990a560b884d308a610b42488547183a203c7b69169147506562168491099a0da414a86f704223d141c5874f032a0b3c2464703851a372a380c02f005a356a37ec02f005a358237bc547257d1bbe16793508d4f0e0418543dda73a0f7234dcf1d1f7d16063fd853709ed037e825858101bd162e0b3816518ed15ee0c2869a894b15ec252430b86161a9c2c5444587d61bbc941437787d6111218ec6af06ed074e0e9831d2131129686784a48a9b12442a684ba8deb0fac941882b0ddf419403290a68dd70fac903882b20ca0dc4a28432f89b20cba249d26b086310c4030849309221472374ce1d1e9e4282284c0c5006a13240ad8509209241ec0d28ee28dcf15b41d286e71496025c4cc46e7874a15b455046e387421b747ea46d3961e29a404b89c68d93511c12e88210f463b021c6c1670a7e1b2205dc43500aa02ec8a9918b1f6a38a41c682671f7e3fdc10380e48da3085c2b793328d93061439f92628d833b2c11b84ee83ef00f49a780888213133c0fb40178212005a35fcfe51a3118d63e5938a8c031b9430044818c4e18d424082e8821f0f8408746bd8ade41f2327c56f0c9d1ae694890488d6f05fc900411387ae4ad408946ab874e4e22354cfb723111a9611b91268d3f106481c469b8306317a163c5bf03b5019e16382c500ce0a2234cc4210d2f15b489082590d1f26d440b800926c51a368d287508b4b05942d24659874e19647fe468b87c22a12341c157244119f61d3865924c519ee3a880aa8cef3e9c3f6459f86663d849c543ed87da167a28ac56d135d0fb66b585152141074610b856f03a10f6e08f81c883f709640fd40efa1b638ac765904507b6078c1f640599de603bc02c467587263c1a339c421098e1a1c004800b0b8208f412c90568ce315bc2b68de88aa7154c91e4667a88e20843d193668cc7295489546598eb20b0a32ac393049213dc41087a31f3d194629b8fac8c9f085c3c544b3895212cc903464d884644d2324d1ab0de21a8c108413b852608e409d460184b61802078c4c7074e107c078464787be45b231bc21514dd18062e186011a3918be9f287988c0320bc30046238cba16e22c5c58b042104b60ad812c8a2f132428b4611847a209a21bc23914fd0d4e1a98f94880315dc200417988e605e20fcc22f0c3610dc05e861103f202da310c23d1669115e03f8456848710941214617874e41d2307c6fb14f117f616082d1044d17ae3848b248233046424a44d589aa349c0c08db489ab06140c18cf685e7135435e429d85e60a722eccfed142250cc3878a208b7320c434581ec864f021c195811c8637278c4f7831b14250c5619383148227044c01445b193ca287c18d89f4810f288c043943513e916ae5848b0515f1169e1c5807c864f0c9c18e9256864f275419389de8657275c4ee831b0656275215bc5a7162e0adc5b6831d16ed169e1c78b6b162d034611c80d089d715c427545a58ae214222d0c3e7215516664d1809714a5165e1f3916c827b08ec09e458d82ca14222c5c6a90615161608f804f28c115ae1d0855b85e22692291c52315b91566020816b0141149e1f3922a8a4b0f7c03a4315937626f418a89be8a472bec3808afc8a3b2a1c059451983021b8404b8a9e8a2f056c0c084210a7e144c9a144eb89d64122289c7770eea1dac7478f5c8a2309640c292de8a1341243fc814c87db0fb4844904504e23a7a27fc25902c30c0c11d816108064dcc3dd422383fe088a14ec24f053904b620e8053025901ee0218ed7285250b403d828889fb4f8c901840289f70e640e444eb9d66040a09cc76b0f1e04e206bc02f042a212c86b875301ae01b2273c3990a8606d2096c18102590ebe1d7884a88c3079478e846089cb18ec314848089a3096411c92a6896f27d44f885a313e512d68a78210894f4b844ef44a5a29a) (ReplayFast.packedGroup 6 0x9bc09a84290506312c62683e7227245746e78e650983154411a43b79cca02a473643ab87de49fc03190650b2610cc5a884910a960dc403f860b0c0a14cc60e82e11e8a191409784bd0cc213021a1c6af10ea17542f143298a860d0a137d0f3026902a608f81850d2a43c49d6409387c61074018804f24f2141c22a86ad076e1f3c3e387d10a6e3a3c04980a9245609bc9ab4283806209d61f38328845f0f8c0188328826b08bc13a83ab197a31e465b8283197604d465c8053083a5024645865514c632a4a1d8c9a826b32f421485c10a9632dc20e8bb3176a08d4645823d026a2152141c22f04ea0eac65b8cbd0d320a0c65c469984ea0eac2a88c79045e32dc2148bb3176a08d40c38c8a875709d41178699198e0eac2a58c8108520f8430d8cdd110e333c85587cd1d761f1c0b28543079a13140a6488786e22f145e1828507d6172c6498f27265a096498f806e87571a6413a8cd5045e331c0298c810756221c66743ab88522f145e18551046a061c6494235846a49e42e683aa8d3309d4117869906e21a2c63d856d1146330c9b2904891472edc5dc828507d6172c6468f27265a096498f8caa8e67325c2a187328d3309d4117868b0d3233121e7c0c502ae06041e7427584ea0f441178275114522663d0889891472254060851b07e61b0c30d92e1093e228c71d90091c65228e1f982370a364b84060841d114619cc8048e48914738f41838e42913f0e8436e8a749137107432d489984b23dd244bd3051b9109d611788950182146c1f98275113236041fd861b07c2225c6cb48998182146c1f988990d86186c24f83f30a364b8406090090ce6364a44ccd7f07c20fec30d8d8d112f4b8444c4275845e0fcc28d80c1112a225c44e851b02aa0fcc06083fb0d86186c970845b11363964730818504ea4c7244dc0532286226c739489d9ca60fec30d83e125c222647364897845e225401a889707e608dc060842907f6110c29d856d20b210142c648978d86225c34c8e5091370f8444cc39913d1225e1f982370ada0f849ca45db8ada170481c88170bb522562148056866f0e4c35a8336912715a435c488f85e23f52443c45b25f11b9e0cb86e6909b0bc44c84187818a055c0c347f98a7e484235ecc9b197a1af444646b78c363922217c18526610e5e1788b22845f1adc5c9822f197a31e464d8033110d08be35b8b93072e328c1d282250c3648bc2b88cdd135e110457a85430a82333c1178cd4872f1adc5c9842f18ea15cc01b83970f2110be2b686b7172610bc30d93270def327c653816508b61fe2217c42f01460fbc30d8551045e2d4412183a50ada065c37b82250ada0e944268c91048e06040ab86e6909b061443046f79942329c0c2854115591ade5c986f70d6e32f430d866f19811ade21783ef0c3621346408cdd0a86223c66a84910a964194302860b04d614cc35b8c92909b186c270884d047a17045ad48918ce619bc66c46f7972610bc1f78b510dee333c96c824300de282c64946f787de186c37b84910a964194302860b050a14cc669817f21151bde30d86f719a633340c2908a8def0fbc2178b5125b2090c12c86f701324c7c64846f7847a209a117c4cd045e1bda3fcd0490ff245ba447d31120b5223630d8cc0852b0a54309488b8476220c3a14889837a45fa442cdbb110a0472443c39d042e1e42090d37902420842442c6b506062c7c7c2809714e1220e12c937290c7170412c886290ef08f443b4881843621ea43fceb71bf121f622a89fc8ca319443fd46bd848e1af243dc23d25a921de12c88768f23091c0de91fb0f2245fa43cc44920e121de13d879b0f321e743c78e8f1e2227dc91548758d5e176a11ac4d3042105b60b6823490e705cc554487190be37da23bc75f08ed21be668885f1bf521b61f890868e071c0c668486b830206146e84869941636d211ac4290469219e0c293110eea4a5a413c2590b82061421080ab0ea23d34890882719511e562e0825914c641dc6628795030a108479a485f809e217a432cc9f264e32e2431c42109964e848db4861842e2a6a427c1810feb056c87f82758fea139a0b9c43f087a265a0b6c42909a605cc0b68275109d217e10a90d723011dee07f877b25d1217611e8a80909b213463e485b92f6025c5174855996e32a453192d9193521363378c848cb708f41d7444b84b21b4a1a1c3990d5e4ce2183c3990a2109d62a48f6c82db10a4269816d019238bc888865b04ea06741838fa105a6112c42680fb265615541a1484f8a9210a4427473398e61ccc64b4853903a3aec87f432f88660cba427c371109b134c2259456909705fc0c08185191e476c666483da01a0cba41cc72119390fb63f183ec906705dc28d4725884e1c92418ce3f1d823832417c4271fc1209e09a8c8a903f20046e047a59002394a02cc7e707ee00fc02c906b0f4e269c50087a48f4f1e9c04889b1096216a44d94815a09640121ddc7f9077515d621382e10ae9203e8e487512399201e1248a8e85b3109c16c43ed88460fb2368c2470da102e60b580b88fe30f8482343eba0860faa388c5410e21090e821824287b30fa41ec4295a0860a523f7c41b25fd1c0601887008fd72d4497741cb8836072a056c42301591b5e14386d684bf108c12f47d98b221f623f4c26913951f6e017804f042a431229cc3130302)) (q (ReplayFast.packedGroup 6 0x3e2c217426588420c1c6694203885211c20fdc08120d618643f383f508523f6c06083f303ea12ac04881e304a907d60b7851a820f041c8cb419b82ce3f5209acf1108b104ae30c83d081ff3fc408e40ab9fd6101443a40a787ce331a041c21504ed020630c80a707a2020405381351e72028c0a880ab010610a411e861b02421b741d082f11faa0dd4307888481570dc405186c3026a3ce40a8804102ea2cf405080ff046e02aa065c41d07ca2c62055c5c104b202ac065869902b613240c081238faa48d2065cc9b14c632da055d16703f6379a040c0a707a2028c055819709aa0204091823d0195048e060851b07e6186c970884c8197032c4348098819710842ea88268157028c09a88090182036c04080ab1c8a32f471f806f030a14fc18c869481570204055867310c502ae09a80a301b638f43e88e0c8103028c0fa819709aa04d40208175014208dc28d9449167a02040558cbd1bd638fc6db821504b2056c51f8265148102ae28d80cb0155020621484730aa2154c0cd8eff23c2142c1d284cf147a02041ac86c7024604ac01185671dd6164c24a8a5a83eb04d40208175014208dc28d8b3d03ea391465e8deb0842013c10a921b14dd07d609a804102ea028405180db0a362cf405581f5019205d4020817f030a4ac46f48cbb06823e3442f41f5826a01040ba80a1046e146c59e80cb8ce637a465d825911123a1c91a40ab814638f41648de72696470a053c619014e04d405580cb21e6086c05181510062013c1f3922b0e863a3c23492d70e0d05e63128df881970dc4051813502a202ac03480411e722cf4145861b21e605e42a580cb08660fbc24883d720ca2d44138860b0b2614cc3228f4508f20a9c113913b0cbe43ea0bcc2f1040601bc0bc803107ce07d40c0821b1632107411d86e283eb013c6e0841d0476086c53741799b92222c22c40ab826a3ce405186c301560e94112815102f2324c6678ca302b615c410b8a5f135e05d404b837d157105e6051813502a21b0c05583a506e2152c79c80cb086615b40fa82e7075a09ac1f7906516a2186c03f85930dba191423c825502f22cac59684e3166509ae09a8f390d86028c0a880ab074a07d4173839702f107d6051813502a21b0c11283710a96010479c817510ca07d407fc0cb08660fbc24883d720ca2d4403f801d0b26191423c82a501fd07d62b681f502b62a2c52f8543042e186c65341f588122a120a8c54b0082032c219816b01921364135832f014246ec0a88f6d1f620d0423c8fd081571b0c79c843305562cf4173860d192601bc0c0825904760c0c0fa837f0155183636182e702f21b0c1cb83ef20ca186c11e82590c1a0bc41d086d2872f19543458caa82f3323c8908cad047a220c40b416d87420e5a053c619014d04e67b9889e814f029c018804f02f205b4330809921e6373c10d83e700e204e43a24517806201a41f3922f1f5505b60bc80a7026a0104018816b0192028411b816d01320e4c1f3821b24561d2c3d0925282db04d4020816c82f3029c09a804102ea2cf4050867102f243cc38241798062013c1d386950ea21d4c3b58f11232605e428b816d0186474c39c81bd1b4105e601884730aa205e4040811b07ce4b02338c1350082029c0ba8b3d019205b4382821b009e19c41f384688a2f0f9c43f416d809e1a543a887530f923c441f39190814f18640b68877026a028c05381970d1a333c6498cd5252a06040ad8517084214fc037851302ea4cc4370855719b91a3605388770d1a19cc64881810fea186c66c468d826a0e9c6668c8f0996212a053c877026a0104214816b014208dc4408ccf19aa14fc346806f02ce029c663888787de219a346cb3d194609640de868d2385220609a80a310ee05ac02080a10172131409a83a71096186c448484b999a212c210871a90ef04d421483fb0182146c1f98b930c36110c95d944902aa127c9708237011e21dc44e806f05e23f543598e6107c23f2a43bc13528920bc42b689f090c7195404c47d18726092421085108e37170411e825920c2415c3a88ed882db154409a847302ee142c8ef83531d9e186c06080a302da065c38d81810fa2335435b8cdc8fa3060409a91df046e1f448458cd88fa30e9c431471b8146065c6488c97030a1ade2a08399154d10261f08c8c87d7113c137c21b10521de209ac61904de0f4409a83eb04de102410d804f00d2028c1d5885d1ae5103e1f2840e87d704d4204826f00d2028c2a583ab07d600b4027811f0d6e1c6c6d88e33043606048428e8d00d91c6e08f83e527e244e430d87491b6636ec7c58165089d1ade08f86b71c66217c32a8de52876382a35bc4d908660f94260d37127e10fae2a58433099a3db41f584c10d3336c410d83e510ed1306896913908aa4cb41f2815d1c15102613784c1081235da2eac04f04364b52260c13504de00b40278409185230ac08f821b00da1d143a187490ed63a3c7c590ed1b6a128471e8165089e1ada250c4290981102609a8421009e2202137c13504de175420483e7043600c402780710e863a3c2a5842900d2028c1d58d81226e0f3426c8d54881317541378135085200c403480a30a960eac1f3840907ce12848ae8e5289431c6c9f89139112e1d0a204c54b085213347b683eb09424f0420445d584de04d42ea8d8f0cc300c41f38e268bab) (ReplayFast.packedGroup 6 0x155c05180eb04d203045c986c307f6110c30e841704b227244e5853f1ce2396c029845d0b6621ea312c0a301d609a4312851b07e64b845c980c101d609644e382f1073207d4a2192d3289236647048e631bae2a3473b46258896028c07582690666337c2a183990cde096418c929b04a6403464a836b190605bc65281650472299a225c0a301d609a4189816707260e8411d844a8c2f109444340ff8ba2138436e83a105e2402407f460f87423f3a26bc4d70d420842306c63f0b9e0b82305c23d151d17561fa81cc8b170ea465b4105820a3ff22b2c6e50a7a26dc2208afc84ef011485b418f82ca09da032c4d90a96109c1f78491215a0e5c297818f00c9122e2a1839916850a763b383a1084e0de42a5872509b20cc42f2848b053a3c8c7a48b56899f09645a5410182022002005c5650016108c2678565899216fc211880f0586001c3b991d28aa708ec547453382de261a252c4a50016133e00790fc84671e3411944a58302472433d448584b208ec1c9922287770eec18b43bf8b86185a032c63900ca0efa238c3ef20c901961f7927f00ca109c5a884910a964f7c297838b0de64efc87b8f6488df35ec15c8d8a86eb0fbc1ba4453a27a114a22ccfa50eae20b43f74433a5760fec2a88473274a102c7668502885f131c7cb442d8c3a33021dfc3ef24fe00548328491084a2d447b48397277e4a1c77a913a876f498c6fb4397a2a20f5a14bc58f009a0a5a15cc3f505710dfe2f6850286fb10bc87890e8860f0c1c3a94375a0ca49fca2d842c86b31cfc04c4347877a39aa15cc4cd08de14c41df8e150cca292415c4341a1e636e2199c0eb19650cbe6688721193d0c660758cda85cf511c7b08332854f164457b42a584a649c2145c7470f1e45e4071400584360a2c0028ea28517096c10d827b1d461e740048f5084d708540178f110f0a46c2132d44707264c8a120c59f0239080e120856f043212142b241238b824562075c0eb08660204051826b07ea012430d854b0c3201fc10183ab240e20ac1b8846708ea09941a38fb120960844262920708aa0a2c0918cc71b8244b46c04123854a06040ad87f51996096411e85c102450a963378dc4851720ac2b4841d05160a940c0815b079e144c2738d96854b324c21c8da0851710741d4919a84ef091c1374273a136423c58d426b81020fd4075807f0a960124051820307561584903846708ea09941358d7f1b7a0a34661426b810203ac05183f5240e11d4233807f0a9609941a38fb1057213142b08619009209ac6e483cf1b1109ae075808100fe0dc42b08a9522ce014c42e4265886613647b6827284071b0c07541fb80a606de1cc865a828f15a405540eb8102186c02483f5028e06dc0aa8561008a481c41580eb1c6211542b4823703f605940ad81671aa635646a689fd281635520fdc20303f6055471880450d2a1d443c78265051a02a46e64265846e05546a881591ad2502c8f7826511123572101cc7d02ae323a0dbc1470102186c02483f5036e138490380eb08aa080c13582710c3209dc6c7828d1b9d09de194811f109e354a138cdd3051a364a137d33722dd09ae63f8cd91922150c1cc81810ed24212101c08107ea012427080eb0c3610a41fa8276836f051c040861b00920fd42b080eb036e33340fdcdc7051a361a0dbc1b704d636341468dcc836f334c0db8c8e81d70114214851b0c3203040be92d328aa12d407541b7885e3e8c3ba41478102186c0248203028e06dc0fd816502ce364c04c804503ce19bc6c741fb82aa361c504851b01323334a1d811f10e106de051814702aa46ec040861b00920fd42148421036e05940b380450a36481c4158e3108ce08dc33981fb04de01bc5f484a484df013c0f3943b1b2e357c1cc863683f7162c0f38c80836f028c0a3815523760204101861b00920fd4214851b240e20ac23381b703f61864132c3b71b1107ee5de82a4836f02040aa8e31046e0fd441585690a36061430d804903f61a543a887551e9a3e2c13282f1036e36340b1811c836f15040db811f26f635a2132c0811c6208dc30d8049287609c434a88990ead07ee11b8264828f020430d83f503f6051c145808107ea481c23a84671056080c30d804908520a9c173804f04de39cc6278c51094909be02485430c32363c1cc802d04dd0c1e10d882885cf2efc5e084a519a90a9e040882b0ad2481c22a8429054e313c66c8d9318a200b47d8821109ba205410d87911c050a9e2e880810d5e45bc3fd8537054e02641d082f10dba09247ea42a78d5e05bc3528e3084df047c13781b8851702042148277a40e11540c2909722861fcc3fe804f00a64c443bf84e71995051e04082030c3601241fa84290fce41ac30c82771fb6030428d83f303ea12ac04892e1093e078c04c921d28aa08440a3832a84ef0614040861b0fce41ac01f83f50852028c7ed80c10a360fcc0fa84ab25c20bc483c80911322078c5a3822283f70204101804907ea10a40fd82771b0e310461f8ccd005a481c415846708ea15a47d884a50422399426e881522ce1e446fb42778102186c02483f50852481c415846704ee0bc41458bbd177604e4152c4a5199d0a2e0c2869504d61d546c68f8b24b504e62e886dd0742334c65686b1049204e213bc16f287638c411b826504d609c66c68dfd023e217a135c6950eaa))) (q (q (ReplayFast.packedGroup 6 0x360205cc6c30006108c07584e1178602e4083806f025a331c1f7927f00ca00540268c930142502438b412d88b2000a083c3930476000c3618bc304ba108c07584e1020d02e600186c31786097421180eb09c208dc05c806f0726041e96f92230302331c0328c92817309343908ca280c7038c0058003014a018c66a8b9308b23962031c0e30016000c12e80a51ffa1d5c3d080631b9e052c547821b1c8a08dc13f804501420e4c0b7806e815b01040b580b90141018e02780e30016029400184232812363c024814b1c89002e001860b0006002c364855701d6138405684270d86041c644873d0002323464383ef092249fc83292b5008609348f78b3d072e018c2ae81f3250e2e8425e41078d86000c36480eb09c2041c5d7806502371cf465541078d86000c07584e127a250ec032873d107102b6001800b0d9202942118099015a07d4a1d8ca1047a29b412f82970f2902b60018c9101820fcc5c992d3046e36fc0568d9e81c703ac30f40c9823e038a052c0eb014609a4052844100060e342118185014a42843aa8803085e032408e875904ba030429f84c70a1a028c55188f1032e2d1c79182c302de50ec5a18a6b035228dc9e78fa1201a088466e8e07042a2b22064c4c70a7e000c0c280a521421d641c6825d0182143407580a30aae09a455188f1032e0b0c30e9289287608949178ac8814b061429f850d0006108c07580a304ba42841c68755100610bc05280c90aae1fa2064c11d289209a44c78197168e3c8c29993cf0e1e271a052c003030a42843aa8f8b0a7e0fcc1fd851b007208dc0aa81b30236022c048804d04262b42041c59116b1000e052821b0006020c06480a501d60f94083803121e603e40658fab1ce238041bd886a820f000c0418049014a03ac723853f030a1a547d58755005e3e2c6f69297167a384a001c0830092032405280eb084e152c10d8003020e36e426c82ab081e00bc6f64107814a032410d80311cf23a92041c0a5043603240528083023e00b40278e7900d9020e04180c9014a03ac6c884270a96086c1f280031aae1c9426c85bd081e0f3437e83d7102e50ec6ca8b0b1add000e20e804f030243f400180ca8107020c06480a501d6028c286853f030a16141fc8557020e065c6ab8997025a146411682691545041e052858501d614fc0c286950eaa3e2c94b8d6f0ea63c4428680c92876358421c8ea70949020e06480a5009e03ac1cc829d030a161434a837d020e1d5c0aa8d6f0f4247bc6b082590472020a14ec0c9014a03ac14e8d91084e152c3378d9504360f5c20780cb09b206046ab43d780621bf455f8d7a853b032405281a382ca047c016844f106a1de2064c0a5009e03ac0d1829d01920fe41eb8d9102ca047c01683ea87af02940d1829d01920fe422e804f01d616147a1837d1b2a360c241815502ce10941f78d6f07ae0054a0543f981d639d42c28d988193117414e81a301d6032473a8e63097614fc30b40c9808211740d180eb0732032480681751ce202842108237099d032626b845d053a068c07583a10192139c73840c98082029402780eb0d2a0df43aa816702b63e2c6d680c907f1139e1cc804101d602640b386b309fe37440b580c921aa1dec53a44d78092068c052804f01d6115426b92271c8d135e22a80410092117414e80a5009e03ac210853f030a1a543aa8f8b252e12ec1cc837d02aa028411b84cf244e384a267c0a5009e03ac8068b3d0c6e381225dce77201a047222ec0a5009e1a1c14e81a301d619bc73a43f9830a0df49d681551f510a760d180a5009e0a741fc845d04360ef42528a970ad21882252c0eb1af61614723448b877a391a22ec049014a03ac22e912f1c8d117688080a487f3068c052804f01d61a1c72d429d83460294075829d1cb6397c29f81850b0a1a546c18755201a3e2c94b8e1a853b0294075842507de1874738853f0b0a219c6ca928900922cf428b8e4a8347029402780eb03460a7422e83ef0c3a1bd48328e4b0b1e086c018922707ce48ac22a874b0a9a1cec1fc445d853a068c075861d1cbd0a760d1854b084e029407580a308ba0dac2488e631cbe20f46c1826904b2047c42f848b053a37d222ec1a301d611742488e631cbe370c27f84c902b6060470d84e7201a1ddc2898d830ed6308222ec54b014a03ac051845d0a8612946e183ef0dea36e41f38269099d129622e83990a86096494d445d8346152c21380a5009e03ac7318e7707de1bd483283971c9e18ac2ae80f9244e382422a82510b7212ea1b5c4270e4a13641a0c33109ae14ba118c3a10dba2e0a0d1c5d1014a013c07584e103463d3411883411b861c941de85bd1c722c2c02283f50786481c1b5855f287641b21a0c0a501d613841a0423183461e3c3b580a5009e03ac264815b030204dc79f800d094a117411844a59b060ef40248e3888bb029402780eb01461bd41de86ba83471d4405281a325910d0637a807f00ca0d020d1c0a5009e086c1de825903450dae6d68c1900ca386a0d1c79b0ea21d14052804f01d63ef413f8ec104f6068c11b806d005600b40508823009205d470940a581d61384312845d178e09641b58cc907de187466d8673047a170466b806524fe325402684c902b606048cf875101490dae075845d04b2189420e84850c3a336c2e08a63094a0dac652445d8c4a) (ReplayFast.packedGroup 6 0x30e03181c5014615840618b9307de04cc1e887b3032e032c66a8185044a0e942b888608197030c1f781330f6603ac03180cb01ee39c2065c063042a15841e880371bbd030e06180cb01d6116418c80c10d864a747678e711baa061c6ca40cb818603ac72f8cc704ba030428d86c3253a3b3c0aa8e591b8248946c040c381d6018c06181051cbd030e2b080ca817305dc77f408185a60b040978b5280c7018c02180b91dae094486a807b0182186404092d90aa2477c963861d0742042406181350302033c0d4413583ce2ec2067c0811dae04d486a40c39dae094403d808102124b6430c80430aa22afc86a80c1019e06cc0c080c283533c9c1e481a88367306c0a58c0e83533c9c949871c821318c431d86290c7206a2067c08125b2094403d861d0742154402191df0c324b1c76b80c121aa079c0c081b30086094476b80c10c3202042a890d525b2477c963807b0c3a0e840f381811e4e033c0848502819f01ec040804304a23b5c06086190aa2435496c91df258e18741d081e703023c9c36780cf0fca447c0f740cf80f6020402182511dae030430c855121aa4b648ef92c70c3a0e840f381811e4e13e4367864503da033c24741ed84a218740f685ed0c4507b6040825121aa3b5c06092d90aa2477c02192c70c3201ec30e83a103ce060479381ed03df10fc26141eda4ea17b40f641e78cfe0b4c16082cd0c4e18c433c82ad025e0c4425f8501056d06ce31d8629035310ec1484181880207042bb82290b2a11840f740c39e4e030c38e813589f210ec22b40c38aa215f480c837e81032afc76b80c1000604d465c80c304ba18649d88cc30c3a05746698081199905762a5842706f2435412883ef092249fc1cb83310aee43ac4cf91f0826b030c12e8abf00063ff43ab87a10436052c13f83990c3a390a071d00d1b19030e76b80c10c32000c6688abf1c8200c4027821b07ce3eac9158e670e86152c74780c305ca3eba061c0031b16096489c8859246a372c2468e548173030c05c806e818703ac071800325b22cf4a1d8ccf1cd636246e4864d051a1d4c09a8e3e817303ac07180030172333c2a98e6a8173282c07580e3072602e46498dd5009e108c11d83ae817302e42a8831301d6038c0b890e309a6141c93c90e108aa030c0998cc71b02397c19d875b1ff904ce121842507de2d42071c0b90182146c969815500de038c1848ecf172637046c080c50d8609649108e58817302e406092d300de0fcc11b839300a610741d740e38a3605541f982370182000c05180eb0d8609641348e65030a0e4c4c7874f0da502e61e3800301d602e47358ccf0f521e9205cc531019632f41f080b8819703ac1f280cb196a392a065c031043624e47ec80cb0e8606149668e70817332d418c408187321b948e185410eae1e8441687ff04fe1044301406788a6498a031c067084e000c0518063180a37e4075854b0d863ce426682b91946357c6f581951be60f8c26040638006028c07586c3010230046fd8c9f0296379c37a80628103152c36180eb084e028c79c84cd05720cfc1088269076a02046528d611bc205746d140818146020464c8c8704ba0e4c11d85388103052c6ad8dd902ba366a033c06701d638146ff80031bf2498c3a8876b0102328c0608309086636843a08d5e8103019c6ff80031bf2158428b8dea80cf019c2b08067000603ac0248dfb1aba17540608c9f22ce0edc08f804f005a430a033c003014602040338de71bee37ec12e80b901c6327c1f9851b288608dc0aa8ddd04d206141c9875d025b3f9c36940e38006052c6fd40b98006019c0408dfb1bce03040a58c9e80cf02040338e011bda02e40608ca50d2a00c43a98f1100f2149a05ccec90c8237d42428de081530f84052c5910395019e051806701820c24a2181970c3a0bc41d080a5030a2642052cd9f069e0262033c0671942052c6f440678102154403380a50152141ca2c91ed0d963c5c6b182f107421b942a08b84815302a40a58c8681530974931875510061a44054814b18e902a60bb900d08e6477c1e9823702660472052c0a31ab6036c8068d9b027a3762033c55100ce326c93180a90ea237bc3b586cb0e82141c6cd40678aa200d40338275175a327493182430ea20d7c6434067830a08bc8cb87510eae1dac3ff8741190e141c35686cb0e22329a005c56d0ded000e00184590015018e3618427008a0fd403382768017002c30e80b90006002c12e80a500c63ff40a5821b0eae1e8413f839905e23924806804503ce09c2031c0b90016000c12e80a501d6028c0718b9319b2150c1cc929b04d232443908ca121aa50ec0aa83a100c60262071ccc51cba0fcc28d8399046e4b840aa82690da502e6001825d0d8602e4071812d0302332c655854307324a6c646943b10710606001842307de11c493f858f009a0d9a096c0e30a96000c005825d084603ac0278ffd0296086c3ab87a104fe0e64178900d020e124437a836b1afa50246dd4107884e30f461d8e3b07ea09da071c61d001502e6005861d0895018e11d86d28017000c12e80e30016018c05c8ffd0eae1e84083806f07264ada083c00301723ff43a987d71002000c05c8ffd0ea61f5c07584e102962a3c03f8237020e04b40b780651c6238da096c81f0dea36da083c0b90006052c027842301d650241e880490dea)) (q (ReplayFast.packedGroup 6 0x38042b0802f042a391c2b9879080b74b640bd800100c63ff442087511e9a15842a88de90cb213140cf405986820842006c5730bc24662000c00d0842018c0758003009201640008e41074e061438d800100b2003428680eb0006028c26284cb015a372a000c001009e018c1de80011ffa1d5c3d080631082097402c800d009217440018de7167a20c202cc00d0002477c11b8a8f001a000434a87510f1e477c11b804900c603ac02d8059111237b2033d0f300c5016e006945900920004027806325b20ef40758db9027a384a02cc18500023f4c3a887c91d7e018a000c00d009200340c280630006016402d800119722e4c39e8e328003003402d825d00c610842e8817723be146c11b91c7019600041098ca90542326a02dc0eb000639044198cbe80b3003402c8185014614340cb806301d6000c02d806719a215b41f980c12576023c4cc406780c60e9c0068185084202e4262871a80b7018c1d3800d084216fc02d817723be1544239823723c9016e0318185000619f406786e90996323c6ce8da701824b4a02cc00d0a1a018c07580030146516440480ad01821314668867d197100360318059025a016c18487ad00ce00342b08135195204cc049c325196d0036033812d00b2016c3d68309001a03ac2b08cbf030e384a033c05900b604cc09685550a0e1ab43d6830900c6052c0d9809300ce08dc07c83ac83670164096855500b649e422a8063058e141c35687ad00ce08dc12492c70086376a0a5c05900b604cc0a541878726058c0f3414b801a00d402c812d0aaa016c93c84550612052c59b8062829703ac70f8cc880b7016400684210a1a018c051856100b6146c1fd8197030a05540a58187074e170484f418780b6146c0aa800d00b215841fd80a30a1a065c0c2814b172649443b78755099603ac93183cf1c71052e5c9806301d6052c6dc873d1b61052e0608b9301d6052c6e183e11325052e06080eb014609a412e898e80b7016c02c856100c603ac0c281351916325437480cf190e4b646444135826a003202dc05b001904b603180eb0ba2187a071c0630ae60e9c07191e4820b36ac64e40e388aa17743e5919880b304b4006806324c609743ab87530f423c4476080e300b204140278ffe80b304b402c8185001a10840018e0d0506061a071c12d24c61d447a680630b7e016400183f301c608dc75e8e0c825b00340758003025a052c0d9412d80c6000c0758185001a14347118163072609240f38cd1018203ac051826904b204b44c741e7830a047c7ef869480b30034210806301d6000c02c81e70296388c1c982490a21052ea1d814a83cf003407580030367372c02dc25900b5052e075800303ea334408f886e80b3018c2e8814b03660fcc12a81b307e603045c983f5240e11ac0f18091096203ac02c41b3829606140068421026a061e0018063195a0924065414b801a041409ac04f005a047c1838694820b038c00680630006498c12e875100b61e3c647943b20a6327a071c00d00c6000c1f981f5049a498c3a8876b0f1e1d048298d9c81970e4c06540cf80c60e4c0c3406780c6177c1f6881680b70314341400d80b60034067869507260e643a887c900ce0e4c2b080e325b2052c6b240e380c621040a581ec80cf018c0758d6f1b3215842a892d902f61b346bd939b1ac1016e00680cf01d6016c641851b02f60e4c6b7405b819e003403380e300c6498c3ab882d04ba108496281850a1a028c2b0805b07f60fcc0608309046e065c8e385ad1325016e0678393001a018c63c8c7700b619f2071c2f103ce3212006c06301d6000c6c5800d18fa2e4c39e8d7e801b000c03180eb1b163ff43a8878f1082357406783931ad247bca1d81551aa22814006831e819f000c06780eb1b1610840d98c7d07e608dc07140f980864b1a067c42100c6033c96c85310d2e03e2067c5610842018c0678135020a31d209ac0eb1ac20fcc11b8134819f07bc286806301d617440518221048e06140678c830a360c240aa86e68443018c123813483df108403180eb03da35ec12380e281f3108403180eb1af603e46b241ed8ac2356a0e3c3fb038d016e262805a83cf05ec28d41b3820a018a0c3c249026b018ca2783ed0f310416027865a81f30924071c1850195033e10a86950eae1e8414040cb84ba4b7a061c4130b8e17242f393ba80c703ac07180cf0182032c0618063038a028c07c8105178e1874112807919be04d46648133032a21ac0cb8cd70a822a6209ac063083a014c26841058e42018a07cc063042a03ac07180cf0182071405182590472217c134822515922abc0d5809714a1038e2a880ca819f030c065861d0c820e8406580c30c8218741788063038a033c11282171349033e03180c301961584067864101460fcc134861d0bde0bc41d089f1138e028c2b886ba819f186406140cb81d6030c03180030146187406580c107e6146ca21823725c217bc0aa826905e211ac4f886d30ae20b22065c0eb0196018c0e28003065d032e07580cb0186018c001821504ba1f6c7fe811f0eae1e8430e827f0732038c17840cb80c600bc02780c30006311c62482150196390402483f508d6481c6c5909d023e15d40368e6707fe1d0a065c0f900c5030e031800301d6030c73580cb020a333a065c003018603ac735806307e61b0c11b8fc31cc9) (ReplayFast.packedGroup 6 0xb0c0b781e687c70f4c2e885f70c221c840758b93044a08bc10d89a708822ba41f1837b07d70e9457543e3972608944d39207004e0f8c52b8097047a2ad21f1c1ab093a28aa1ebc5d10bee146c0608b9302aa20bc09e81b3240e11548ab8561000509ae0348225134e09ac2208ab5012e1e745748a57035a0a021e9c61107a60fa41fb827501d6091c2b7826b218d0f4e30883d307de03aa1e9c5d1074a0dec308935b042e04f45c982250f5d0f3e0ba851a84cb092413243cd8c7e4a3a1e4c62d26bd0d5628283550a05003e0079302852b131c29f85a4851715b431a8ebe847f08fc616414f84b616fc3c7814f0515065614a8194877f106c1f083be876f0f9c56b40e1823e1e1c3c487610e9603840039180876b14fc3a081830d510ebe2e084f7099243721c6c02f0c9d0006000879686ff00043c5437d80021afa1b6c00106d90dee000924486d700045ef436980022f821b3c00117ad0d7e0008d02869f00046364341800231ba19dc0011a750cde0008cfa866700046994331800234a2197c00117a90c960008cf286330004677431180022f2a183c00119d50bce0008cec85cb000467042cd80023392164c00117990b1e0008d34858b000468f42c3800233da156c0011a010a860008c5e853f000467c429d800233d214bc00119f90a360008d188507000467442758002319a138c0011a5d097e0008c6884bb0004631425980022e9a127c0011a0d090e0008d04845f0004630422d8002338a114c00119fd08860008d3e843b000467341fb800233c20fbc0011a8507be0008d4a83db000469e41eb8002345a0f3c0011a29072e0008d2c836f000469541b5800231920d9c0011a61067e0008c6a830f00046934185800234e20a5c0011a8105260008d44827b00046914135800234da096c0011a8d046e0008c5c8203000468840f98002343a077c0011a2503ae0008d0881cf000468540e38002352206bc00118e1033e0008d248197000468640c980022e92063c00117b902b60008be4814700045ed409380022f8a042c41f0c01019e1248167066e1f043df87fb103a4132031c6dd07422b92029c6e5083e15043e14017803a011a006c02d0191000e00680170006018c029803d0bee015405f8b5f14b1018e0008053007a17dc134825b018226e40318f4d053e349483583f70fce03bc4e481e325561e9a031c00104b61e6c412827b0fde084c95e8d2e80a7000439580550ba217dc21580bf20be4c1c13382d1041a305c95783a50e5a36ac2c888a5142d005e0068003002e014c3908df880a7014c00b905f017e311462185f7007a35c41ef83f11ca64eac2c889c50b22072c126806e802f014c02a85f7085602fc82f8b5f260e0b2c133820d255e005c03189c50b221cb2031c5ef0bee417c02a80bf08564c1c133820d255e2d7c39685911362285c2d983fb13fd005e82f820d040e0b141688055017e10ac9839033007a07dc200802900c6093c00b85e90421005e0fb814908a2005c06982f3018d018e01e82c505a207ac10e85e50cda039c10890bf08fd014e0008d3b00021c84685825107e50036031800118d232e4001800d199e36ac05e8cc300c2014c8464063801a17dc30f8557000231a402dc0bd08d9014e0008c69017a003466780031d0a095c02987770efa3d34416829f28ce32e44f38cc280a70004634842b017a02cc0068ccf00a63de482a8c9f22ce08941d28a6480a705fc29d8155036a0e642ab8cd2801b00046348003001a096c13e879b0f1e347464f804f817a3b5a006c3990c3a334a001c23707e608dc2fb800118d23e4c197400180c6014c879805300c6000c075800d009e00046688ccd177616fc9d88cc308e201942c79141191d014e027800d0002018c075800300a6334465c8ccd0dea1cf46614053809e003400080eb0006014c7338e410a96109c37a80491caa362c016840f09b21c0a029ca8f047a018a027c00d0002018c07580030d862e4c733873d1ca1003602d8063001a024c042858f08e21584033805304ba013c0808e0a809f016c2668063001a024c420804f0ac2014c211817b25b24aa40db8dee8127016c03180eb0d861584033805301462ecc0ca885480cf019c029800d00b6018c07580a30ac21b0c5d981950125019e2a9800c80a70034056805b00c61b0c00685bf0846151c0338053048e21049ad8e1d01c60f7c40b817102f63a3c3d98fa51955019e03190f325b2016c03180eb0d8600340518baf032a046a029c05b099a018c07586c3001a108c0518067175632640ca817b255232740fd8ca6801b032c033805b099a109c10885bd0d86032c029806301d60ccc0bd92d9265a1eac65284550d5a091c00640cb80a6016c79c80eb0006028c2b086c308de30c47098cbf032a4b640278e391bda0ea420e80d680a7016c26685471e7203ac00180a300a6158421386c308de30c465f8195005a103c71c405380c643cc1c9806301d6016c36180a3178e065466480531135016e000806301d6016c0658cd701822e4c28d8a910612396c0bd84171ba2014c1b480988197016c0008063084616fc2b08551019602640bd92d90a36328465d824701c5032e2b0805b0002018c0568cbb17260c9471a40ad84ba1ed4031405b8002018c02d8099100e018c000804f01d61584245405b8002018c07592d900b6)))) (q (q (q (ReplayFast.packedGroup 6 0xab40808341072605640c1821514862c4451f407b805e18640fd900d00f60d045c983f3058e08dc128916b020101ee30c802f058a08ec244836d21aa45d4080402f8bee03ac017826900f60204084825b022608b4065905101cd032e11686d502f61eac8f680cb032e0a740ab91ac822700bc03d85f704d2044c1f9821504720502084c08100f6044c1f98109005d05061128aae821317dc134810904860b3410a8239023e096c4dc8aaf259e28ba084c5f704d2096c11d8393161e2c447e38aaf145e085408f822c8103044c01780eb00824034040809c80f7044c01780eb1daa01ec806808184b6187404040c39e3a404a040c5f704d20e84178843f07ce2d0203dc07b008643540898ed50bee0fcc0a0814f02fa04242a8843f087602040c080c30351053e96c825b0282044c76a80430bee09a41f9802f01d600c40ce830704364524141861d02ba053c068419d806217dc08f83e7216a031c0c0821b22921edc138842507de166c93a8ac6828303ac089802f07e63b5486a80432876086c30e83a1087610fc22085f705e205042fe8f1d03ca0c2c93a819d09b21c9416e85e50bce14d409f81ff1d2207cc15b92b5059a452c0f5419d833a0f9c51c8b7d034a2a920a0c3e715b50346192835f076a0522017c11307e600bc806855923be000c150825d0bee09a412d823b02820c0c20b8121161900be08983f301a209741c985f704d2096c11d802f161d06a680381a881a3044c1f9811b04b203ac2fb80d10086060496c943b00060a84386819f084e0efc13a83ef09220e5a068c11307e603ac112822f042e15c4068800302f647b42a8833f0542067c0cb81570af628fa068c11307e608bc07590490f9e1e2406840eb82260fcc07581b5157e1c8411740eb822617dc075900d0ab209a402486bb03ce0b0c11d93250606061c586842706f20c3a075c11307e606ec112821b0bee09a40e9804504b61c8411680eb023e009c899849d144d074e13486bb049e08e455741bb8226010c2fb83f304360b6c55f86bb06ce04f42e18181084a0fbc30e8397039612441cc81870c5e09fa075c22f05b603aa0a7c0f105e5044e08980c104a618741d085f704d20bc412d89c682271c842fb826904a2094c121822f0726096c112821b158a00be30e83a080130f9c0024007805e15c41f3821924be2c4c23487cf0f8e002400387891d16074a070c293019b038411f400f801e071412682470ba2198c2b4882b06f500360198215023e4684006400f801e044c066814f225e079a0a7c265000103360a78113001e000406685bf04ba08bc0da81670d6a0e4c124944700863d8c40b881d1042067c76187bf0f46096c213831f067209e415581bb051e084c08d889303e1053e0898001019a075412e82a1029e511a0ead12f0226003c17382c28227003c14f81d5167a00040668113036a0a841eb811a82272cf48f780430002138406685f70226087416183b5030e109c14b813d092211c41f78397041216541e6855d26763d5c89d4113967a0004089905105c9044e000811307af15b42844113967a010c2fb9095077a0a0c026842507de044a0eac00f019a075214fc00f019a50ec0eac24f225e08ba007c0cd03aa003c126822f105615a411e825b10323a62007c001019a50ec8f78b3d02aa0a7ca2f90970fe61fdc745800f0ebe441c150800d05c90a7e0aa8045019a0a7c2fb819f05e60a5c08f81b32266009c24e8269047a096c42d429f8002033414f82a1099203342fb846b0dea15a413a83a90836466a14fc5f7052e0fd423586f5240e15a414f828308aa0314006933d0ec50a5e1f2861083ab000406681d50cce09720eac1d50001099610d826483ab17dc11e825b0cce086c75182db04f600440f5879922461bd404c414f83aa205a000c2970e42039c00185f707ae033c1fa804908d6481c1838455005a047c9d98271088a06146b6833728760a34000824902c6053c3cd43d7852e000c39080e707ae50ec3dc828c87af0a5c1ed83d7060d0f6e14b83370e42039c59e936b05190f5e14b800307a7047c5a48ebe85cf4dac0f3429785ce05dc0bd8171052e15842fb83d30586079c10e839322960f6c09e8375030d0f4e897829685cf0a5c2b0872105ce093c96c81e726d60b6c161813302790b9e3908561052e0b9c11b93bc85cf0284021824f07ce0f8a14bc5610e42033411781b525b2097412d87b4849b0f7c1e940cd819a0fdc415856907660fcc11b80692256205c3f187ef07ad03361f980c107da0fc4066824d28924c2411640cd87da033436183f3046e146c2df829702d60bcc7b182cc852f0fc41d380cd0d860fcc11b8b9305ce06cc04c829708364cd2173c0cd098e14fc17383f107e608dc5c98dab03d50fc61f680cd0a362e4c10e817502d60fc21f6c0cd0d86146c1f98237172616fc1fc841f098e0ffc09e83a9214a14fc17383ec87ff03345c983f3046e1b0c38683f9830e36ac0d940cd8d860fcc11b851b172601a4001817102f603341ff83f90ada061a1fcc56d264a079a066c0c100d2000c54884170a3605c40bb86c307e608dc5c983f905060bcc17283a9099603321fcc51b00d2000c0b886c307e608dc5c985bf07fe0fe40c381b3006a1d321ffc2c31b560a7a1fcc3f3046e16fc3a091d10ee10fc609e81e705860ea420d938e87db) (ReplayFast.packedGroup 6 0x10ac14c834d0a9213345f7861d0bce08942818059023a0e8470c849b109214b4321402b8056171403980bb01b6001c02780ad000e013c70c8225000e02f402780cb01023264985916c8103001c05e83e7134e187421e8080819737643908e12817701cc00380bd00561714206809900f202ec003804f0b8a036c06584c7000e013c066841f19321aac65440db8bd20fca066c007183630649598cb28197032c70983e722da3782065c069044a086c2b2861d023902ee003804f0b8a02b66ee87211c4501e68f386f9071202da039c007017a00ac2e2840d250a36bc0b780151d0a1c240038c110056103400380bd1b5e0054059928502de3a1496e9307054a4034129804f0b8a104c03984151f7e0af49e7861d0bce0b745238361055e4c2c03c80bb073202b432140bb9b32508c66f4073800e02f46d780151d0a00ac942816f25ba001c05e8daf002a3a142e385c51cfa103498382a5201a094c0278413082a3efc15e85e50c3a179c16e8a4706c20abc0438072815b10f456d407380e601ee10d8aba80e7332c21b8ca68057001c215821100560b8426d807b00e6026422684db0c7e18b4003804f017a10ac30e86190db6047404986f1044a38642c4853d015a10f41cb820f15063c6415e82bb012d02b62d589d30a45025e20a805d033223da03dc007017a10ac6d780150a3a0b3c2158619082901ce003802b05c2013c04c8ddd0c3a186408e80851c4500ae003842b04221864015809300e6388c656804f01ee3772039c0070856084430c809300f6001c027802b0126386411280731822382c65585971bb501ce0158093000e013c05e809909be202403980971d02382c3868d66812f001c05e8809085606240a1809b002a3a1420a82bd041a04bc2bc8cab2846359a049c007017a10ac7be851b00aa3ed405d81430e1101ee003842b04221864015804f044a386403d861d010304741d082f10a862b7203dc007009e10ac108861900560f1c05e861d041e04741128e190a3e152c04c84df101201cc3728591160d01ce6b78cb31c2604246f0402b898a001c05e842b201a510c9428daf02aa05bc00a802b09be3a1405982570a4214a4295807b1dda001c02780bd241a089430e83df02fe02048b3809300e602560018cd080e701444d680710e961e8413f8399035e39bc0398dfc812738cc6bf8cc31b7a047c1e08e8d1e7d020600380bd241a013c112861d07be02040498d731bca32dc083811f042a150c1fe4093812631ec7e08c8c8127086c85a89ad0a863612040c3a90102024c10d8051216a26c44db89ab135a01c41e585431e221f742fc8d988127024c2a18c851f82325a049d1ff23fa4edc0878c748103020465f8cc11936150c10b82a68103086c02889ad00e2150c3a28d7d131236ea03dc007017a10ac1ee40078c32001a017c185044213ec19b400780f6001c01783410126025c0db808102f6040a040c02f00f60d0410d802f012a04041628251000e0354049823b00f60d0408f8081015a00bc04a8101058a0e4c128800701aa024c11d80810fca3b5c30e844103de0e8430785eb164102b65808aef05da289204bc02f012a2afc0804095812600bc03d8341000e0254129817b03da085406d90511d9606da04ac02f00f60d04003811f038a020406a82c505d64b2c94c8215072628a2049c02f21aa0404003807b0682024c162825301d5024e017807b06824354080821501020a3c003802d01990206003802f00f60d040168113058a020486a8101042a0382040c02f02260b1403d8341000e020408f80d5012e086c04981010526091451892cf1561024e017807b0682020404b821b012a044c1628393047605040fb842701264b1c15681210195024e017814103ee020404a807b012e02b40c083410226001c06a81ed02fa024c82881b6812700bc2138379012602b41394141805e01ec1a0821b000e044c16281630726047c0e482ad02e207b4263853f0372195c3bc81b71e2214942bf4113805e020403d83410226040486a821b01b5044e129802f010201ec1a08007042a036c075ce31036e03ac0fb810903da1b542a891ed0a160ab422a8d6c8213059422d931d0fee3c443af800c81d7094c0178e31036e01ec1a0800701d6040e82881ec81d7154419f40db805e01ec1a08007023e055404a816f02f60ab40f680c5076a07dc82881b701b601d422a931281b700bc2138093015a0f7c13b4081805e01ec1a0800701020b141298641250a3b2c0f6816f036e0edc1564081805e3b5c080807b068208540038293044a268203dc007005e0fcc28d80c1046e094412981550c3204041628033052606f404080db00f60c0410b81cf0f0e1efc19a83950c3a07ba06dc619005e030406d81b707ee073206dc38f005e0fcc1298619058a001c12881010526146c0aa8237018200e406d856902061e1c3c487bf0f9e0cd4824830303da45dc15640db805e001c1f9825104a6186404082c50202030492c4081818203540e3407b80f61f9c4ed81b680f717cc19540078c3201ec01780ad03ee07ec0498427201a20f416282ad0726056402481b7010207b43618341000e086c0808251024208ec065c303163a030c559408186961e7a03dc02f00f618640db804903f501ee03d86190a1a00bc0f681fb23be3b3c80680db02ee094406082c5032e)) (q (ReplayFast.packedGroup 6 0x29e0878e02813742bc0a44067810a003c1a0405380a60044930819f0996060c00783410852110c29d856d0aa2097c900859f0236512412e405380ce067c2138bef0886097c2a784c902b6014c06b406784b201fc7659055240e20ac007823702aa15a41a084290c3611ec06b85ff04bd01860308011069e48342158049212638942ab861f20aa481c415817d08ea03dc0928a490969018603380850856026c30e8619241a01849308e25012a0f846648ccb01e2331204dc3e10926029a033c085241a155c0334085800e0d3a033c3b3003610ac0338cdd07320214969806f074204843b24085876608941d2922f194615c4575406780560c4c1b9401b854210ac00d801100ce02f49068061010a324c30e804f005610246438225042e0e8a042c5d10036004403382a1085602f4906806108120214647809b0c36325c39986af0732512436e83a116fd026e2048c8d05423254107931680c30184740926b260e045c7624067854202f421e83ef191a006c00882a100ce324c30c804f192a043c643406787de32341ef80670c36184464a40678ba2019c64783df0036004464b87330732150c35794490461019e1ef80671926021600d8011054202f476791bf18e5019e00d8011054202f40278ecf005618743208c8718e60e4c1d08293044a15c410b8ad505622b7a00dc2a1017a006a02dc33d080a13ba00dc0931926006c64b82a107ea01248498e2518e632446478165098e014e35786c08037155c02d82a08023004465f812b003632e402980851951014e033801b802232fc0da8053087e10f430d8cc1003632ec21585410732026c9698ca907424434645812116e9026e029843d002232fc30c8c9b044a0e94347405380a6026c0798771003632ec0da80bd1d9e44341b140f3802232fc30d8cc1003632ec04d854100a60e8465483950256092435885370ffe178c38a85af0aa22df204dc011197e014c654812b197202162c0801b1976004465f87b10255014e02980679972004465f861b198204ac30c801b197606d405e80f72892326c1ce8c79048e05942ff4053802232fc095823d036a014c2a880bd0815014e0088cbf0c3633041cc801b197615040da842b176a2ecc10885cd0b96154479384650a060d541ae8b20803706d405e8011197e22345d98bb5036a004465f801b1952019c65c8053197a03dc0848c8b21fe3d8435e406788560a142a484cd17de172c303852f0c1202d424c801d22f900ce11e85c110a6419a00dc011197e186c029801b197200cc6608cbd036a150c03381091335006e0198011197e186c66083950626014c0da842b050a152426682d90036181c1d08535061a118c7f78c8a80a7004430c8cbe802306d40428003002202f404d81091916014c65e825b02c210b2029c085000600440da80bd0136042464584c9288e014c40b409b802202140018cbb013632f42df82491ec5026e0da804f193632ec00883130bee10ac1c9861d044a33041d08649042e1b9457340539826304465b4011802200ce05e81b480230044019861d07de33040da85f7087a02140018cb7041e16442a18a0e806718740199261197500ce66081b50856110c29d8085000617dc28684c70dca192401991eb286249ac12b80f2806717dc0da8113196d00460428003195200440198cbb098e107c2fb81b501ee326c9cf858b271100ce0da842b0212014c2214011887a02140018cbd1952026c65d841f098e004429f8c8b1952021400181b5101203dc0b78c791936059445093888023021400184c707be06d4215801102fe05040594011883e021400185bf036a03dca248c9b18f200cc0af909f208200443c081d081370f7c65e8085000617dc0da842b0136322c26480f72892326c63c815f018a04c40bf81370ee2304439d8cb70b220452098d44918f206d407b8c9b010a000c2158e81016632dc02683a90836473a04dcffb031a118c1c280b706de099a042c5f7013632ec0428ca9005605ec5a687aa810b02140da80bd1d9e31e404d8cbb02ae0d342de8bef099a152406283930262326c0278cbd047a096c1819015046605fc35688491c2904c60da8393010a02f47678c7902ae04ea04dc09b264a021204dc50d010a04c40da80bd0bee32a40bd809b002a0202042c1b5017a322c0849177221a32ec02187ad19360214660414f859e017420a4141836a013403087de80a7152c65d8c8b029e000c29d81410306107c0da80bd0dca014c2178c79100a51243ff92db1951053e0da80bd0a9215547678cbb1982014c63c41418aae3302089c20f0b222872084c42b031a3fec3e286a7016d041e019864e82075124020912881ef02f496940eb8c363372070c4290856109c29f80db83ee0336003800f0295032e18183ae81770af420a4029859602c428e8415027e081c01440ad8056024e00380bd0ba901ce1c4807c80b302f4849402b800e00ac02c8073009e172421582110c32024c70c82250ba24a2405e856a80e7172400382530d8a17d402791ae80b300ac31c86290c7a18ec318800708560a42015c007005602f42158a910c32001c027802b017a190470c8225085618741d0805901320474886807900e608440408015242e13e427a85410a45020621587091d0901ce70c8225023a0e842a88413241a179c1ad864280b3001c05e8641009e) (ReplayFast.packedGroup 6 0x16dc40988110f061f4c9ff8ea0806727bc970898a805710ac108401b8aa24eea008c30b03160e0405b400b8016019c30d801b0016097c003834f01ae00440cf802b054215ec3fa402b8056002c06b8399000e0d3c00d825f0d5e50ec368822e8057002c06b8399000e0d3c00d825f0d5e09741d086dd0492066a008c00b01ae0e64003834f0036097c3578067019209641b886d1045e2a54008856d00560a840a88725023616f435c402b8036002c12f80d7000e00cc1a7401b8016019c0648259000e0d3c00d85610aa21284008803701ae00ac14283650b7a046c11e93688057067c0cb85410af600ac55440378016186c033402b833e065c2bd8172801702f4005401b87be019c30d80d701920964003834f261a1544250801107c215b413a8613033e065c2bd85410d6e2ab41d092d90749002e005802b1ef205c400d803707be38940298062806f002c015856100223b5c7678037069e46fc08d403780163b3c0158ed71ef205c400d856100220554969805b27223e6401a825b006e186c641405b8056002c021809d1ef205c4969842b02423b2400d8ed7198e01bc1c980cb0606129a015c00b1d9e00ac1178c750ac2389400883df006a016c9c88ca280b700ac005822f1c4a0f7c7648c9d015a18640528ca4801700ac0058ed700b61874653405b80163b5c0158c9f012600440568393024a1acc2a1805b18ea116c01a9211062e0eec3fd85af0e5d016e2a180ad0d66001c21588090082006c04e84c9046e07f4907400b8056021402d8ca3193e002c0088ecb07ea424c2358137046e481c650856910fa329a005c02b00b6328c030944918ea0254652861b0015025601a856d0fe21bdc8b28c9c80c3327c6518c99075a1ad41c98131194a16fc7b18ca117e2041202dcf7925a6055402d8ccf012a32b430d83930271016e04280431d8e3b54969805b198e01bc1c9809b19aa14fc0658cdd0dba0e843598b8300c232f41fa84b308d62dfc5c481e30b6a2b92030d2d300b601bc04280431d8e331c0658cdd0d66026c66a8ed5046e3de40aa84fd0606324c404806107c21fe2065c1370c3600440548cda81374b4c02d806f010a010c7638cc71daa08dc7bc81550856042400d830303fa1eec07e840301d6336a02dc08500863b1c76a82371ef20554969842b0b82032c083813b00b6026c9978cca80b74b4c042842b1daa08dc0218ec701963de40aa810702760e8436e83930d6a17042a1803320ce2e0c00d881d087a20240308ebb00b613c422d8010827717042ab861b08860f7c7b18cc50c22335a083c5c1013232ac98a88170fe60d6409b91210021032e0218ec71daa08dc7bc815525a60424930801b07be00cc0658cab023a184430d8cb2810b00ac1a7825f045e019c9698ed50c36097417882370dba0e8418e80d70b82150c7b18b830a96067a030c11b190231f463b8c7b021217049978c7e806f320463b8c850b820c0c7c8402b838a00ac01b864b020e00ac0308cdb002200dc04281c51d9208941d28cc7041e164410b857115fd041e008803700c200ac7678c81178a2f0c0e28239094208941d28c9302ae085c2b88a5f02f60502031ce250109018601b806100c6019c214869c80c70184712803680c3018400883df267d01860e280370056192a01bc037012a097c0158ccf038a186c669839900c2085c2b78845012a089412f842b0886186c8108cc300c6004482a8ecb08d612cc9708ef315c62b842d48ada80c70ecc1f083ea80c300dc0158ccf07ea4bcc0084037805600dc0318011020e191c0304107805600dc0318011010a20240848c81052a3352031c03720aa3b2c01581c504aa05bc1fa8060806f00dca24813b20aa05bc00d80630066041c6424063827604dc031413b802215cc09d83df167504ee0088573006e5124031842b00560714221853b0aae04ec4228225074a056c22d821718f60f84575415b8ae6091c8cc81db0f9e101429b858d20fa321209dc5732612320c9db818f19bd00de03182470056071409d80110ae600dc0a085570c3d050630d8255074a05b201bc037048e48341ef85c126b904ee01581c51a41016e35a816700b504de2ab846c8263186c12a86dd07422c9a031c13104ba1ad412e839300ce00ac0e28225042e186c0314131a892041c08d402b800e024c0154125815a05540b381631db631f2015c02b002204c430c8125012a006c40481bd048a46f41f084eb07be4e7c63d4131802200ac0928619085606f4122809503fa451a092c1bd048a38941ef91bc822f0e8410d855a822b01349f44113a25e087207fc4cd084e3db488a8447147503ce003806f02ce0cea078c4e30a1e0ad44058544814f15bc2b88e4c813703c470180a719b2086404d8d93029210ac11280bd2846043409782fd05ea0bbc15d89b3134a268403e927b07260e444db883b015a214437685f70c3d03c60788149009e187a078c6191ce6026c6c980a719b200b40a4842b18a2313c8978e49152a012c1fa85cd0786403c108856908aa047c26e8e991ba611dc40d40a787f62e4c72e814901e239cc6288c171c92313c6b88619007a029c73a40f181e22e4c72e40f18292314460b8e4920be095c1f08f988137026c7398149017a3b3ca2480ff1cd1026e04d8e5d0292314462780491c924ed466c8051009e186470190911ce9))) (q (q (ReplayFast.packedGroup 6 0x186c02b4013801a014c0c3806d027a10641d4802f098e087400080070662186c0e5853d0d5e01c4005802d00a201d427484ed02aa03647bc8013049d01d6006802f00a6061c036813d075210640039187066101c600383310d5e131c1f982370245014e036802f0002014c17981b307c242ac3e7853700e203048ad800a80e3001c0a5856d0c360d0c0a44053898e014c1418419000e0c6430d83250d5e001c18c83a70bb5014e6f180070666116c30d8053026901b6000861907de00bc00084291726186c005805707ce42d41f380310e260c6202bc02f001a061c10e83310396131c29e839902ca047c3579010806b1abc0e5402f80021864017800d0036033c19d801b060e2e4c1e9800a805f003400d80cf030a0c1c0008271005e002c003923b067500be30c801b07f60f841838035067615b41dc87c71d160dfc28d83f303ea186c9708f0f06fa0bc45bf40018036000406d800d000e00bc0fd800f063100be01781b7001e0cc2017c00507f6131c5c980c10a36019c0aa814d0fe646a41d384c7025a1a7c163400d801a036c00683f505e6006c0c2861b02920594003920708d6052c22a8569047a09ba006c07f0036015c006830704e210941f480010c3608842a08045152e2e4c90383770cd6002c08f821b005e037c3f58225092e1274516400d80ae003400280dd058e001c0078332801b006c006800b00ea41aa006c07f00da186c1f48007240e115403880e30632059408f8d6d089e08a43bb877901be1d1c788800d01f101c630d801b0852001c1f49207152e19ac36b806900e20894836859307b20f5424e821b0a7e2bec51686af023e0c92038c3e9240e115430d80df00a60342036c05705060fd430d8165023e04d4003920706661154194405780fe006c904805700e20c1c2338475018e3ec430d842900da002c3f385690c3608841fa8429000e03041f98fdb04220cec255809103c641b4073914f049607d4146406d818e0fd4028802d023e00bc10884dd08fa039c10a806d0e8a1e0c003846b067615a48fd407180ae4824263861b08aa10641d4801b000e11ac2b48075001601c48cd831880eb10a423585690c3611d400386d7008a131c1fa80c10a360fcc7ed806725c212ac254809120f2078ca2a85870446084480e82bb03ea01f4043824101c501c600380510346038c08f8d6d0cea0d7c08e943b040603ba02bc0572411019e29d80e10885015e22a83c700360fd4003846b0ad2000400284c701820fcc02b81e325a609a404892ab09563f6c070806504b6020a032c12d0b3e0b1202bc01b0002001428d8155098e001c20c83a900ae46140964057800e003c21b80f88003001c0f680010675006e2b0805700ca01c4033800b0aa2006c17983110592003c0fd861b09420c940cb82e507ce15040c1887280cf019c038c0070631019e44a84e1000207ea032c00700ae006c27080650016047c033813300e2018400080cd04521d04196876c80cf002c00d806700e3047c03f83c10e8a1dac3e48ebf02960da43a084a10451019e0058061006a138400093b30665019600380570036138444a83090a3603040bd8a91082e019400080cd04524c940374065874e04b40fb82ad080e0b1202bc057000e0cc202bc00f036e10a403280570015019600d8187043a0cbc2a88367085208d416187411d161dd40ab84d500ca150430d81ca80cb3a5410e401b80361b0c004401b800e133421382110036152436185cb00160ae41978331043a08f408f861b0c0e072c539852f0732086c0bf80ff050205540d8401b8d86133421382110012172c1b8800b00ca133421385490062001c7b6807f046a006c79386ad265a48e4114806f1fb21ef41cf406580ca0c440ca828280cb001c032836b032a0cca032c0350d86002c1f3939080c70ec43cd4027800607b2004c00500c6002c003800106760dd479c833322960c62002c4e100c6002c003800f004e002471882370436019407c825b000a47bc13483df01e620ac8058a5080cb1c840314009804e018c007800700160cc40328041014208dc0044065800e018c007833100160c642d087cd1d76001c00783b70452116c1b584e102ca425c066915b00ca0cca013c00700c6003c013831900ce0124198406780c6001c00780270632002c033806f02aa05ac1148075019a02143a28031001e001c10d93b307ce0ccc08a8070810b018c003800f0016019c0378027063205ac114878f060901d61d383930a7e107c9a187770efa1dd47c3876b23921e843f085d325164ddc19185fb04f9009e031800f000e002c01390510661009e031800b07ea481c08f802d000e003c9d983330dea009c0668497093a09a429f825b146d019e007800702ea05bc18c822900ce115422d92090661019e007802d21be35b43b080cd0e9200b400383b71fb20cc437a833280c70184005806302aa07b403382c502ea05bc0fd82ad023e03141db81b707ea481c22a9125043607dc03a86f507ca0b1a033c007025a1ad4124828b036e01241fa920709de07ec22a84c7005a05a40fb87450dea3f64163406380c207b4003812d0016086c03182c50d6a092414581b708d60e4c2b4933280c7002c003812d23de0e3408040618016001c0968561225e06da02dc42b01663a1480d82610051014e58a86af0ca100de2b8859107c2) (ReplayFast.packedGroup 6 0x4b4c06480db20164b84255806a8003016c0004097812e0002014c02900010206040800080f301e400040118022000206dc1370001036620a8000805700ac00040d7869a0002068c0f70001013e0278000819f07e400040cd8a3a0002065cf93000103262368000818f117c00040c585460002061ca45000103060868000817f4c1c00040bd8322000205dd03f000102e68898000816f446400040b5a73e0002059d01b000102c68868000815f389400040ab9d8e0002054d20d0001029e90b8000814b408400040a3906e0002050c8490001026e05a800080bf017c000409581620002049c0bf0001015602a8000812302dc000408f81660002043ce85000102160578000810702f4000407d88560002035c2f112fa27a403589a480eb0004906846b0cd6292401584f30892024c2c3807509be040c0014075a0aa3b2c0499328807f0fdc01f4073841e0002038c7d9100101b65798b030a1e2bd2033c00108be4d0439a838b016d019600081f121f606fc20a4063829e0002030c00100564dbc43c405d8002017c1008e8480b300042d38073016d012600085cb0091015e000843f1dda3a1201fc001007e015405f906b241a12ac0454025800210c40124053800200ac2158503097e0a1c8ea849480a3000427283cd203a173c0154049a29e00aa01dc2bf221100d617c82fb097d00c6000807921521a8c0a9402f80020d14008402d8d661abc037400f800201740c480b2801b22942b693e68007000405e801b001a000c007861b0a96424c361800b044a0e9410d89af1086009e01380a71c0d009e2b6856f1bdd008e1e890b51abe36040878d94801f0034001800f02fa1b0c005861f000202f4849806900360e9410d8001003602f42a7920d044a01fc0aa8191135a00b40138e85002a017c011809d05aa0d741ab83510d1250f417f84e3095e26a2016c001086a064c22f898d034e2692013c267057a08340978977035e26943988aba801f000405e8191086a485c28d8015001602d498384151f7e0af4097800f0a9e086c4bb8985035626b2007c61f001b000400d80bd086a1874056800d062605f41d08121242e0cac00a800e800700046088001017a4c2c00080bd00064f54005401b800202f400d8f788007000c0138d7f07a6394a013c00300a200c41d383bd1b12372410d8fd9276603143a58743068e1cdc3d0861b1cda0e64956822b04fd000e00086c3001602f40168001017a000c013861b00a2424c71f8d751c8647741cc821b047a3f12001c003005e452c6ba402f80b20002016d0931c65009e8498e4080470b0409784808037000408480f702f9004e9028000801f186405d82a8801b000438580ad062605f42f8809e8013000405e8108800f18ec3064005995e00060008005000e187a000c00f0c3200140008049001a038c0178009167a4bcc077400981c6000400484e100920c7436e83a1023a0bc45c3828b0492002c593812907f603040478090801b002427080130732008c005801b07e6003436e83a100de08dc7eb402380020e642a183e700462cf48b680f88047138436e83a10e5201ba009c00100820024357856d0026002c75f87cf0f9a14dc75d85e3046e02840aa80aa802715b400486af09c20004024812907f6006c06080910d862e4c28d83f30dba055411b808f172a17fc1f081b2801f1864002800909c200040248331039600d41cc800f0016006c1f9800d0dba0e847b8400f8002012410d86d1004e093c59e81e6800b0004024800f000a187419840058012008c009800f0c3600240008005007604a4436861d251204b405483328027004c005801b879e0002009c00900d2004a007c0010092003c00d861b036d009e00482490d6a0e4c03182808037002400d80238182004a00dc00f0002174400488092892186c156800509920fec2b6806700c9004e30d80048013002400094590aa201240038ecf02ee3ce406081970036052c1148183000e08a40058013043601bc0ac83931486030c51f401b80023b3c060800f00c2516479c819708e615440bb902d05c602e402480130c3600040bb91e1205a142c76780c10082477c003826d20461b6433480fb0046006c0f88edd1e3a3c841028ff90c29006e005837b044a086c52f8af5035a2b7a009c00b0002001c59e83a506f6089410d8a9b14be068457a40098012002c0138001000e030428d83f30676186ca248155046e4b8424f837d111d00260008049019e001c897833a80030004016801b00a6033c009800900160c1c003833b075648ec1384053803600b4003833b0002004c00483710016031c05183f50dd611ac54a82710ad2039c8b3806c805b000403f80130012186c30c8053005a0b2418c83250d5e0e643688371152a08b2016c1650026002c08f802d00ad01b612383e504d5015e009800b0002002430c861b00ae038c22787791e223f641d5833280af004c00580530002002430d80570c9e03bc036881b1e223f641d5813480db08f42e0861b0bba3eb42b4831d200a10fc96940578652113c22a8777078a3e1c7a6814680a7000400980090c32186c0058053023e05948288331039600d422788471f59014e0008013001218640058113063100d601a8330805f038c2b681ca80271b0c000400d82aa146a000c00d0002014c09585d100a6004c00080c10016)) (q (ReplayFast.packedGroup 6 0x394017401984ae186c00c80b6803b0134025802e8033311462c816117f1003603e80830076023c01c809d0056029c006816b019900360418039013a001c053825500fa00ec047817d027e07840238030800f020c03e80d12892001c01d8039011e029c0bd816f00061bbc06681c30565001e041944901a200fc03e803d003e001c0018df91c7e085400c861b1cda016401983a5001a05e458183e70f062bac409843d03b216ea00cc03f1c7e00f400d8e6b006a394a003c08301a201f42a8817b0066086c0538015011e006400380d90c3e00743774019810602bc764817b014e005402b8087003200fc1e880d1074a154403f80cf0c120a142b384650cfe31340298c06803f020ca2480d100fa007c012811f02ca25d4060826300a1009601f803d0049007e01f80832892138400180d1007a05bc00f811f004b357c8ba8d78803f00fc270807d007a009400f8037079a186c2eb80590066086c4d7899d12ee009c1a884ab09621762012c03f007a00944bc835106ba25f44c1839909c626042ab8e4d08b6365a012c03f004a138403e80c1019a014402f82bb05fa0be404b8049074a167403d401f938225fc1a8835d06ae0d1406089eb140e27644f0805107321a4c17c801f042a26a201ec23d010608dc01080390082027c065803f047608e40378deb1abe05ec0b78df9004a456c6f9400b80fa00ec0228055008e00f4005808e80bb01f401d804500aa011c01e80d9040200c202dc045008e02a2015c2bf0222042c159802f03ae088a002c02b000a182430f405580fa00ec022809a801700c41c3800a80a715c4036405180d204ba019c0690449002e019800a806300c4005402f805e002a026c1270015012e10f800a808f0fec00540398072002a022c093001500f601e800a807701540054037807e0142014c085005100060418000806b085c01b401180220482019c055011500c602a808c805f015404440218106027200ec17b0d9a1e4a00dc3ef0169005e0008102800f02c45a7850680070024001400580fa031406c4001802e033c06580130c364b840528069009e010c9698001000a001c03e88090242045c03481df1eae0c9a00bc04f0c3e01a4065804f00864b4c0008005000e01f4404812101aa004c0aa81c50aae005c80581e900361bec10d89ad287a16644d489a109c6194c7088321245a0a6a00dc5570152035425686fb0436268416f89b2802f155c0548043015601cc03480cb009e4b4c0008005000e01f44048121046e004c03f803f0036005c07a84ad08f2019403385fd20261a6c39a80610b7a0cac019401b80fa018c04380d9017e3efc16882bd00ca03a410540178aae02a41ef807d00c601a4065804f00864b4c0008005000e202409080ab046e004c03f803f003a013402f8047044e006c03280ed05d20b5403386810e3e128c37d801725120ef410d8e0b00e2384a00bc39306363dcc4fc89eb01e227b2003c07d050e158c36e89fb0dbe186c334806500ba089c00b80d88003010c05580cb046e004c969804f00d200fc03e80010162008414384f906a600d410880bd0b7a00c4017861f000e173c393871901a64ebc8f9809500e600fc25b839300674a248128044805f00fc03e821100620a1c30d86050db20bc432e84b6804301f49698001016204842a8801302aa032c010861b019e4b8401782f10656270c7fa402f85e208dc08e89f91faa1bfc0194021800202bc03e92d30162048401f80430156154427080cb00260554027807f00e6187c03186fb004200ec28680d7099a38547b6800701421264069852f0d421c8c2e7855f275e013402f809501720b5c0179289077a01162d1825b1c2500be19589c3063616c42a2880d107e0e0c50c4021809e00fc02180ab00d201f4000861f00e64b4c05881210aa202bc065801300fe19e4010802f097212b43428e150a064064040841326de0134805832b2512086c1de94231ac900ee03e861f0102019c02f8096806b01f41438013009e4b4c1a484f90aa202c402180ab019600d40108aef16020afc01d80a300a500d601f804f00fa004c27c821100620a1c96983490aa202c401a85cf014a028c304803b010e089c87d4035808602ac31f81c1023207c402e8035044d00c62af87ec805f031c17b839a80374b4c02180cb00fa031c1d088570c360192000c0cb002601f4969817d005e003c00d80690002016c03580310042270c02280c710ad01160258116806301a403e800f00b6032c009802f25a6011478e901300ba3d5c01840458026032c969804300fa019430d804480d701f40be800f00d204bc5d08fc705fa00c202dc04301564b4c027807d050e158c36e86df0aae186c342862d0cd2125403284bf00ba3b72000c0cb002601f4969817d005e003c00d80430156013c034803f03ba07a479683c9023200040978fc705fa19dc018c07d0062012e2ab861b00961cd2018c059064d0006034900b00fa00bc01f80010b061fb432f80450aae12fa000c07d005e18cc2af8fa7005601140a181450aae186c0618091006202a49c1832b00020262025c07d00f21a8426e802a8003155c03f87350d12128c000899500be02ca022c23702aa01f402c92e105e201ac21e803313f20cac5768f72807f00fc1fa8045010601d4807403f807e002c235804b07ea403c0418ecb20aa) (q (ReplayFast.packedGroup 4 0x6041807d00063b3c000803b0072023c05f80a7013a45dc015817b002d00060008083000600f4007821b006605ec0538015010e095c2a880af07be26144d6827b035601da001c08300fa01fc001800d001e000401d805500ba011c005808f017e029430d926105a606640a180048007001c041803f00fa0344a2480030022186c009803304360e9428a80088027020c03e803b0072023c05f80a7013a00ac9724009874a1c0410d80330012508c4d780c100a20bd42438026802303440419449000e006c01f803d0c3e155c02d80a90e020f7c2e08f3b0c9e37943088dec8013193c6ad4007810601f4003800d00123b3c05d80110086032c009803b011e02fc0158017a7f6016a009c0010023001c007c083007a09540108039043600cc4ce400d8106027c0098254801300340418009000e01bc01e8393001e004400b89be802301f4063839b07420af430d8096801f01bc0418393007e00f4404800f1af236246c781670a7e00441d0861b22ca00041f380228023362404189ef0aae1b746cb802d1fa9003e041880900fa003c008811f0032014417a82ef002e0c5200cc083007a25e400bc00104a900360418009002e000a004c00700de020c03e803b00aa00e404780bf014e02741448255005600340048003003a006406c8fbf040e) (ReplayFast.packedGroup 1 0x418005000e011c00092610005001e01d80058002020c056804f0626086c019861d0ad5000e03e8087011e00e40538021005200ac06281430199)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31455 : (runProg 6 (evenMask 217) (s31455,get4 s31455 0) p31455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h70 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s31455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z4865 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),Z6380,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2830 u56 56),Z7559,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5162,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2168,Z6761,Z2168,Z2168⟩,Z3052⟩,⟨⟨Z511,Z4432,Z511,Z511⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2374,Z7066,Z2374,Z2374⟩,Z3268⟩,⟨⟨(R u16 Z726 16),(R Z4744 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1590 91),Z5716,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,Z7262,Z2587,Z2587⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z4902 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1973 37),Z6531,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2915 57),Z7720,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4163,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1350,Z5216,Z1350,Z1350⟩,⟨(R u108 Z2256 108),Z6801,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z589 u44 44),Z4532,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z5457,Z1507,Z1507⟩,⟨Z2412,Z7127,Z2412,Z2412⟩,(R u120 Z3298 120)⟩,⟨⟨(R u16 Z781 16),(R Z4786 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5854,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2646,Z7317,Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3861,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u21 Z1102 21),Z5059,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6656,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z2943 121),Z7757,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z4256,(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨(R u91 Z1382 91),Z5327,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),Z6847,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3187⟩,⟨⟨Z647,Z4600,Z647,Z647⟩,⟨Z1531,Z5532,Z1531,Z1531⟩,⟨(R u16 Z2445 16),Z7164,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3341⟩,⟨⟨(R u65 Z866 65),(R Z4804 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1760 u102 102),Z6012,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7367,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5083,Z1193,Z1193⟩,⟨(R Z2141 u44 44),Z6734,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2975 121),Z7795,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z480,Z4348,Z480,Z480⟩,⟨(R u27 Z1399 27),Z5368,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z7037,Z2329,Z2329⟩,Z3210⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨Z1548,Z5576,Z1548,Z1548⟩,⟨(R u121 Z2525 121),Z7213,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩,⟨⟨Z921,(R Z4840 u8 8),Z921,Z921⟩,⟨(R u52 Z1821 52),Z6160,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2778 u38 38),Z7520,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R Z4876 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z6394,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2836 120),Z7566,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z188,Z4096,Z188,Z188⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5171,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),Z6768,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u91 Z541 91),Z4460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1494 u85 85),Z5415,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2380 u102 102),Z7086,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3276⟩,⟨⟨Z761,(R Z4757 u8 8),Z761,Z761⟩,⟨(R u91 Z1597 91),Z5750,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u116 116),Z7280,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3822,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4941,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6550,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2931 121),Z7725,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4184,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1354,Z5270,Z1354,Z1354⟩,⟨(R u108 Z2261 108),Z6829,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z606 108),Z4552,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1512,Z5472,Z1512,Z1512⟩,⟨Z2421,Z7134,Z2421,Z2421⟩,Z3303⟩,⟨⟨(R u16 Z789 16),(R Z4790 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5966,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2655 52),Z7348,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1110 24),Z5066,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2096 121),Z6668,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),Z7762,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4280,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),Z5333,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z6854,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3196⟩,⟨⟨Z657,Z4620,Z657,Z657⟩,⟨Z1536,Z5540,Z1536,Z1536⟩,⟨(R u104 Z2463 104),Z7171,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3355⟩,⟨⟨Z896,(R Z4816 u8 8),Z896,Z896⟩,⟨Z1773,Z6026,Z1773,Z1773⟩,⟨(R u101 Z2734 101),Z7385,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R Z4004 u8 8),Z141,Z141⟩,⟨(R (R Z1197 u85 85) u88 88),Z5104,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2147 108),Z6742,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2979 121),Z7836,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z491,Z4372,Z491,Z491⟩,⟨(R u27 Z1404 27),Z5375,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z7044,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3233⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨(R u27 Z1558 27),Z5587,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z7242,Z2541,Z2541⟩,Z3441⟩,⟨⟨Z927,(R Z4849 u8 8),Z927,Z927⟩,⟨(R u104 Z1845 104),Z6192,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2783 120),Z7526,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,(R Z4886 u8 8),Z985,Z985⟩,⟨(R u101 Z1899 101),Z6514,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2841 120),Z7694,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z192,Z4116,Z192,Z192⟩,⟨Z1319,Z5180,Z1319,Z1319⟩,⟨(R u108 Z2201 108),Z6774,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z550 91),Z4476,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z5421,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,Z7093,Z2389,Z2389⟩,(R Z3288 u56 56)⟩,⟨⟨Z768,(R Z4773 u8 8),Z768,Z768⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5774,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u52 Z2600 52),Z7285,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4953,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1997 101),Z6562,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2935 121),Z7732,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z343,Z4216,Z343,Z343⟩,⟨Z1358,Z5314,Z1358,Z1358⟩,⟨(R u108 Z2265 108),Z6836,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3173⟩,⟨⟨Z618,Z4568,Z618,Z618⟩,⟨Z1518,Z5496,Z1518,Z1518⟩,⟨Z2430,Z7140,Z2430,Z2430⟩,(R u120 Z3308 120)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4794 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5988,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2662 52),Z7353,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1140 70),Z5074,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u121 Z2109 121),Z6688,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2951 57),Z7782,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z5338,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z6872,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3202⟩,⟨⟨(R Z669 u69 69),Z4640,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1540,Z5548,Z1540,Z1540⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7182,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3384⟩,⟨⟨Z906,(R Z4823 u8 8),Z906,Z906⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨Z2753,Z7390,Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4020 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1203 24),Z5136,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2155 108),Z6747,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7846,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z499,Z4395,Z499,Z499⟩,⟨(R u91 Z1424 91),Z5381,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),Z7051,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨(R u70 Z706 70),Z4728,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1566 27),Z5641,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2557 52),Z7247,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3447⟩,⟨⟨Z933,(R Z4853 u8 8),Z933,Z933⟩,⟨(R u104 Z1851 104),Z6228,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2794 120),Z7533,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z1005 52),(R Z4892 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1969 37),Z6526,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7702,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u70 Z290 70),Z4144,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1331,Z5201,Z1331,Z1331⟩,⟨(R u108 Z2251 108),Z6795,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z558 91),Z4504,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨Z2403,Z7122,Z2403,Z2403⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z773 u80 80),(R Z4778 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5780,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R Z2641 u116 116),Z7292,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5002,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6594,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2939 121),Z7739,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4232,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),Z5321,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),Z6842,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3181⟩,⟨⟨(R Z642 u5 5),Z4587,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1526,Z5511,Z1526,Z1526⟩,⟨Z2434,Z7158,Z2434,Z2434⟩,Z3321⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4799 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1735 u38 38),Z5996,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7360,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3891,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5079,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2134,Z6708,Z2134,Z2134⟩,⟨(R u57 Z2955 57),Z7788,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z466,Z4324,Z466,Z466⟩,⟨(R u27 Z1395 27),Z5362,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z6877,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3206⟩,⟨⟨(R u16 Z674 16),Z4656,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1544,Z5567,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z7187,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨Z913,(R Z4829 u8 8),Z913,Z913⟩,⟨Z1814,Z6134,Z1814,Z1814⟩,⟨Z2771,Z7512,Z2771,Z2771⟩,Z3649⟩⟩,⟨⟨⟨Z172,(R Z4040 u8 8),Z172,Z172⟩,⟨(R (R u24 Z1223 24) u56 56),Z5152,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u108 Z2159 108),Z6754,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z507,Z4412,Z507,Z507⟩,⟨(R u91 Z1428 91),Z5400,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,Z7059,Z2365,Z2365⟩,Z3263⟩,⟨⟨Z716,(R Z4736 u8 8),Z716,Z716⟩,⟨(R u91 Z1580 91),Z5671,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,Z7254,Z2577,Z2577⟩,Z3471⟩,⟨⟨(R u27 Z941 27),(R Z4858 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z6284,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2817,Z7554,Z2817,Z2817⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),(R Z4867 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),Z6382,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2831 u56 56),Z7560,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z185,Z4080,Z185,Z185⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5165,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6762,Z2170,Z2170⟩,(R Z3075 u44 44)⟩,⟨⟨(R u27 Z518 27),Z4444,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),Z5407,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2376 u102 102),Z7067,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3270⟩,⟨⟨(R u16 Z728 16),(R Z4749 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1591 91),Z5736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u116 116),Z7263,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4903 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1974 37),Z6532,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2924 57),Z7721,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,⟨Z1351,Z5228,Z1351,Z1351⟩,⟨(R u108 Z2257 108),Z6803,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z595 108),Z4536,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1509,Z5458,Z1509,Z1509⟩,⟨Z2415,Z7128,Z2415,Z2415⟩,(R u120 Z3299 120)⟩,⟨⟨(R u16 Z783 16),(R Z4787 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5862,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u52 Z2649 52),Z7318,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3551⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u21 Z1104 21),Z5062,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R Z2059 u102 102) 104),Z6662,(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u121 Z2944 121),Z7758,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z406,Z4264,Z406,Z406⟩,⟨(R u91 Z1383 91),Z5328,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),Z6850,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3192⟩,⟨⟨Z648,Z4604,Z648,Z648⟩,⟨Z1533,Z5535,Z1533,Z1533⟩,⟨(R u16 Z2451 16),Z7165,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3351⟩,⟨⟨(R Z878 u85 85),(R Z4807 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1761 u102 102),Z6018,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7368,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3992 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5085,Z1194,Z1194⟩,⟨(R Z2143 u44 44),Z6737,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2976 121),Z7796,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z481,Z4352,Z481,Z481⟩,⟨(R u27 Z1400 27),Z5370,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,Z7039,Z2341,Z2341⟩,Z3211⟩,⟨⟨(R u16 Z683 16),Z4684,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1549,Z5578,Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z7214,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3418⟩,⟨⟨Z922,(R Z4842 u8 8),Z922,Z922⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R (R Z2779 u38 38) u56 56),Z7521,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R Z4882 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z6398,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2837 120),Z7688,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z189,Z4100,Z189,Z189⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5172,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z6769,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1495 u85 85),Z5417,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2381 u102 102),Z7089,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3277⟩,⟨⟨Z764,(R Z4761 u8 8),Z764,Z764⟩,⟨(R u91 Z1598 91),Z5760,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,Z7281,Z2592,Z2592⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u21 Z1043 21),Z4942,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6552,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2932 121),Z7726,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4188,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6830,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3155⟩,⟨⟨(R u108 Z607 108),Z4556,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1513,Z5475,Z1513,Z1513⟩,⟨Z2424,Z7135,Z2424,Z2424⟩,(R u120 Z3304 120)⟩,⟨⟨(R u16 Z790 16),(R Z4791 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5974,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2656 52),Z7350,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5067,Z1113,Z1113⟩,⟨(R u121 Z2100 121),Z6678,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2948 57),Z7766,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4288,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6855,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3198⟩,⟨⟨(R Z665 u69 69),Z4624,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1537,Z5544,Z1537,Z1537⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7172,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3357⟩,⟨⟨Z898,(R Z4819 u8 8),Z898,Z898⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨(R u101 Z2738 101),Z7386,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩⟩,⟨⟨⟨Z161,(R Z4008 u8 8),Z161,Z161⟩,⟨(R (R Z1198 u85 85) u88 88),Z5108,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2148,Z6743,Z2148,Z2148⟩,⟨(R u121 Z2980 121),Z7840,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z496,Z4380,Z496,Z496⟩,⟨(R u91 Z1421 91),Z5376,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z7047,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3234⟩,⟨⟨(R u70 Z702 70),Z4704,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1559 27),Z5596,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2544 52),Z7243,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3443⟩,⟨⟨Z930,(R Z4850 u8 8),Z930,Z930⟩,⟨(R u108 Z1846 108),Z6194,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2788,Z7528,Z2788,Z2788⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,(R Z4887 u8 8),Z989,Z989⟩,⟨(R u101 Z1901 101),Z6516,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z7695,Z2843,Z2843⟩⟩,⟨⟨Z193,Z4120,Z193,Z193⟩,⟨Z1324,Z5181,Z1324,Z1324⟩,⟨(R u108 Z2205 108),Z6776,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),Z4480,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨Z2392,Z7094,Z2392,Z2392⟩,(R Z3289 u56 56)⟩,⟨⟨Z770,(R Z4774 u8 8),Z770,Z770⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5776,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2632,Z7286,Z2632,Z2632⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4960,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6566,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),Z7735,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4220,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1365 27),Z5315,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2266 108),Z6837,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3174⟩,⟨⟨Z621,Z4572,Z621,Z621⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨Z2431,Z7142,Z2431,Z2431⟩,(R u120 Z3310 120)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4796 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R u52 Z2663 52),Z7356,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u70 Z1141 70),Z5076,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2112,Z6702,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7784,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨(R u91 Z1392 91),Z5339,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),Z6873,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3203⟩,⟨⟨(R Z670 u69 69),Z4644,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1541,Z5549,Z1541,Z1541⟩,⟨(R u108 Z2473 108),Z7183,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3385⟩,⟨⟨Z907,(R Z4825 u8 8),Z907,Z907⟩,⟨Z1811,Z6128,Z1811,Z1811⟩,⟨Z2758,Z7391,Z2758,Z2758⟩,Z3642⟩⟩,⟨⟨⟨Z165,(R Z4024 u8 8),Z165,Z165⟩,⟨(R u24 Z1206 24),Z5138,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2156 108),Z6748,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7847,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z501,Z4396,Z501,Z501⟩,⟨(R u91 Z1425 91),Z5391,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,Z7052,Z2356,Z2356⟩,Z3259⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨(R u27 Z1570 27),Z5653,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2560,Z7248,Z2560,Z2560⟩,Z3449⟩,⟨⟨Z934,(R Z4854 u8 8),Z934,Z934⟩,⟨(R u108 Z1853 108),Z6250,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,Z7536,Z2797,Z2797⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z4895 u8 8),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u37 Z1970 37),Z6528,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7703,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4148,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨Z1332,Z5202,Z1332,Z1332⟩,⟨(R u108 Z2252 108),Z6796,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4516,Z565,Z565⟩,⟨Z1504,Z5441,Z1504,Z1504⟩,⟨Z2404,Z7123,Z2404,Z2404⟩,Z3293⟩,⟨⟨(R Z774 u80 80),(R Z4783 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5782,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2642 u116 116),Z7310,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5005,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z6598,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u121 Z2940 121),Z7740,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u70 Z380 70),Z4236,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u91 Z1379 91),Z5322,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),Z6843,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3182⟩,⟨⟨(R Z643 u5 5),Z4588,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1527,Z5515,Z1527,Z1527⟩,⟨Z2435,Z7160,Z2435,Z2435⟩,Z3326⟩,⟨⟨Z830,(R Z4800 u8 8),Z830,Z830⟩,⟨(R Z1737 u38 38),Z6006,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7361,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5080,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2135,Z6710,Z2135,Z2135⟩,⟨(R u57 Z2956 57),Z7789,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨(R u27 Z1396 27),Z5363,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6881,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3207⟩,⟨⟨(R u16 Z675 16),Z4664,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1545,Z5572,Z1545,Z1545⟩,⟨(R u57 Z2493 57),Z7205,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3412⟩,⟨⟨Z914,(R Z4832 u8 8),Z914,Z914⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨(R (R Z2774 u38 38) u56 56),Z7513,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨Z173,(R Z4044 u8 8),Z173,Z173⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5154,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2160,Z6755,Z2160,Z2160⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z508,Z4416,Z508,Z508⟩,⟨(R u91 Z1429 91),Z5401,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z7062,Z2367,Z2367⟩,Z3264⟩,⟨⟨(R u70 Z717 70),(R Z4737 u8 8),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1584 91),Z5696,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,Z7255,Z2584,Z2584⟩,Z3472⟩,⟨⟨(R u27 Z945 27),(R Z4861 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6362,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2821,Z7555,Z2821,Z2821⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),(R Z4869 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z6390,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2833 120),Z7564,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z186,Z4084,Z186,Z186⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5166,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6763,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u27 Z522 27),Z4448,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1470,Z5409,Z1470,Z1470⟩,⟨(R Z2377 u102 102),Z7084,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3271⟩,⟨⟨(R u16 Z733 16),(R Z4752 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1592 91),Z5737,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2589 u116 116),Z7264,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4937,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6534,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z2929 57),Z7722,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4168,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1352,Z5258,Z1352,Z1352⟩,⟨(R u108 Z2258 108),Z6804,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),Z4544,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1510,Z5461,Z1510,Z1510⟩,⟨Z2418,Z7131,Z2418,Z2418⟩,Z3300⟩,⟨⟨(R u16 Z784 16),(R Z4788 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5958,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2650 52),Z7343,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3868,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1106 24),Z5063,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u57 Z2067 57),Z6664,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z7760,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4272,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),Z5329,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z6851,Z2276,Z2276⟩,Z3193⟩,⟨⟨Z651,Z4612,Z651,Z651⟩,⟨Z1534,Z5536,Z1534,Z1534⟩,⟨(R (R Z2456 u40 40) u44 44),Z7166,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3352⟩,⟨⟨Z883,(R Z4808 u8 8),Z883,Z883⟩,⟨(R Z1763 u102 102),Z6020,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2729 101),Z7369,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3996 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5086,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2144 108),Z6738,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),Z7834,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z486,Z4360,Z486,Z486⟩,⟨(R u27 Z1401 27),Z5371,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z7042,Z2342,Z2342⟩,Z3219⟩,⟨⟨(R u16 Z684 16),Z4688,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1551,Z5579,Z1551,Z1551⟩,⟨(R u121 Z2532 121),Z7238,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3432⟩,⟨⟨Z924,(R Z4846 u8 8),Z924,Z924⟩,⟨(R u52 Z1828 52),Z6164,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2780 120),Z7522,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R Z4883 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6494,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2839 120),Z7691,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z190,Z4104,Z190,Z190⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5175,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z6770,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3105⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1496,Z5419,Z1496,Z1496⟩,⟨Z2382,Z7090,Z2382,Z2382⟩,Z3280⟩,⟨⟨Z765,(R Z4768 u8 8),Z765,Z765⟩,⟨Z1603,Z5767,Z1603,Z1603⟩,⟨(R Z2593 u116 116),Z7282,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1044 21),Z4945,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1995 101),Z6558,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7730,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4204,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨(R u108 Z2263 108),Z6833,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3158⟩,⟨⟨(R u108 Z611 108),Z4560,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1515,Z5488,Z1515,Z1515⟩,⟨Z2427,Z7136,Z2427,Z2427⟩,(R u120 Z3305 120)⟩,⟨⟨(R u16 Z793 16),(R Z4792 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5976,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2657 52),Z7351,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u70 Z1138 70),Z5070,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u121 Z2102 121),Z6680,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7767,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4292,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z5335,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6869,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3200⟩,⟨⟨(R Z666 u69 69),Z4628,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1538,Z5545,Z1538,Z1538⟩,⟨(R u108 Z2467 108),Z7177,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3359⟩,⟨⟨Z901,(R Z4820 u8 8),Z901,Z901⟩,⟨Z1787,Z6104,Z1787,Z1787⟩,⟨(R u101 Z2740 101),Z7387,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4012 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1199 u88 88),Z5116,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,Z6745,Z2150,Z2150⟩,⟨(R u121 Z2981 121),Z7841,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z497,Z4384,Z497,Z497⟩,⟨(R u91 Z1422 91),Z5377,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),Z7048,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3236⟩,⟨⟨Z704,Z4708,Z704,Z704⟩,⟨(R u27 Z1560 27),Z5606,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2553 52),Z7245,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3445⟩,⟨⟨Z931,(R Z4851 u8 8),Z931,Z931⟩,⟨Z1848,Z6196,Z1848,Z1848⟩,⟨(R u120 Z2790 120),Z7529,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),(R Z4888 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6522,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2858,Z7696,Z2858,Z2858⟩⟩,⟨⟨(R u70 Z284 70),Z4124,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1329,Z5184,Z1329,Z1329⟩,⟨Z2222,Z6777,Z2222,Z2222⟩,(R u57 Z3116 57)⟩,⟨⟨(R u91 Z555 91),Z4488,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z5428,Z1501,Z1501⟩,⟨Z2398,Z7118,Z2398,Z2398⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z771 u80 80),(R Z4776 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 Z1621 24),Z5777,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2636,Z7290,Z2636,Z2636⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4969,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z6568,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z7736,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4224,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1372 27),Z5317,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2267 108),Z6838,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3178⟩,⟨⟨(R Z639 u5 5),Z4580,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1521,Z5507,Z1521,Z1521⟩,⟨Z2432,Z7143,Z2432,Z2432⟩,Z3313⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4797 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1726,Z5992,Z1726,Z1726⟩,⟨(R u52 Z2667 52),Z7357,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5077,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2117,Z6704,Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7785,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R u91 Z1393 91),Z5341,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z6875,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3204⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨Z1542,Z5550,Z1542,Z1542⟩,⟨(R u104 Z2475 104),Z7185,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3386⟩,⟨⟨Z909,(R Z4826 u8 8),Z909,Z909⟩,⟨Z1812,Z6130,Z1812,Z1812⟩,⟨Z2760,Z7395,Z2760,Z2760⟩,Z3644⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4028 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 Z1212 24),Z5146,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2157 108),Z6750,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7848,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z504,Z4400,Z504,Z504⟩,⟨(R u91 Z1426 91),Z5397,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2359,Z7054,Z2359,Z2359⟩,Z3260⟩,⟨⟨(R u70 Z714 70),(R Z4733 u8 8),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u27 Z1571 27),Z5656,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z7251,Z2573,Z2573⟩,Z3469⟩,⟨⟨Z935,(R Z4856 u8 8),Z935,Z935⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6254,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2804 u102 102),Z7537,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z4897 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1971 37),Z6529,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7704,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z4152,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨Z1344,Z5208,Z1344,Z1344⟩,⟨(R u108 Z2253 108),Z6797,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z570 16),Z4520,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1505,Z5443,Z1505,Z1505⟩,⟨Z2406,Z7125,Z2406,Z2406⟩,Z3294⟩,⟨⟨(R Z775 u80 80),(R Z4784 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1654 u88 88),Z5788,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2644 u116 116),Z7314,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5020,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6600,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2941 121),Z7754,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z4244,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R u91 Z1380 91),Z5324,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),Z6845,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3183⟩,⟨⟨(R Z644 u5 5),Z4592,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1528,Z5516,Z1528,Z1528⟩,⟨Z2438,Z7161,Z2438,Z2438⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4801 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1752,Z6008,Z1752,Z1752⟩,⟨Z2700,Z7364,Z2700,Z2700⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z5081,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2138 u44 44),Z6731,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2973 121),Z7790,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨(R u27 Z1397 27),Z5366,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6882,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3208⟩,⟨⟨Z677,Z4668,Z677,Z677⟩,⟨Z1546,Z5574,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z7209,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩,⟨⟨Z916,(R Z4836 u8 8),Z916,Z916⟩,⟨Z1817,Z6148,Z1817,Z1817⟩,⟨(R (R Z2776 u38 38) u56 56),Z7516,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨Z176,(R Z4048 u8 8),Z176,Z176⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5156,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2161,Z6758,Z2161,Z2161⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R u91 Z1430 91),Z5402,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z7063,Z2368,Z2368⟩,Z3265⟩,⟨⟨(R Z720 u80 80),(R Z4740 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1585 91),Z5710,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z7256,Z2585,Z2585⟩,Z3473⟩,⟨⟨(R u27 Z954 27),(R Z4862 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z6364,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z7556,Z2824,Z2824⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z4874 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6392,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2834 120),Z7565,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z187,Z4088,Z187,Z187⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5169,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6765,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u27 Z531 27),Z4452,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z5411,Z1483,Z1483⟩,⟨(R Z2379 u102 102),Z7085,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3274⟩,⟨⟨Z739,(R Z4754 u8 8),Z739,Z739⟩,⟨(R u91 Z1596 91),Z5741,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u116 116),Z7278,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4938,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6546,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2930 121),Z7724,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4180,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨(R u108 Z2259 108),Z6805,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨Z1511,Z5462,Z1511,Z1511⟩,⟨Z2420,Z7132,Z2420,Z2420⟩,(R u120 Z3301 120)⟩,⟨⟨(R u16 Z787 16),(R Z4789 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5960,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2651 52),Z7347,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),Z5065,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2093 121),Z6666,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,Z7761,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4276,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),Z5330,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z6853,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1535,Z5537,Z1535,Z1535⟩,⟨(R u108 Z2462 108),Z7170,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3353⟩,⟨⟨Z894,(R Z4815 u8 8),Z894,Z894⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z7383,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩,⟨⟨⟨Z139,(R Z4000 u8 8),Z139,Z139⟩,⟨(R (R Z1196 u85 85) u88 88),Z5088,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),Z6739,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2978 121),Z7835,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z488,Z4364,Z488,Z488⟩,⟨(R u27 Z1403 27),Z5372,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z7043,Z2348,Z2348⟩,Z3232⟩,⟨⟨(R u16 Z687 16),Z4692,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1554 27),Z5580,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,Z7239,Z2537,Z2537⟩,Z3433⟩,⟨⟨Z925,(R Z4847 u8 8),Z925,Z925⟩,⟨(R u52 Z1834 52),Z6166,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u120 Z2781 120),Z7525,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R Z4884 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z6496,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2840 120),Z7692,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z191,Z4112,Z191,Z191⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R u108 Z2200 108),Z6773,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1498 u85 85),Z5420,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2388,Z7092,Z2388,Z2388⟩,Z3283⟩,⟨⟨Z766,(R Z4770 u8 8),Z766,Z766⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨Z2594,Z7284,Z2594,Z2594⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4952,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6560,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),Z7731,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨Z1357,Z5313,Z1357,Z1357⟩,⟨(R u108 Z2264 108),Z6834,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3172⟩,⟨⟨(R Z612 u80 80),Z4564,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1516,Z5494,Z1516,Z1516⟩,⟨Z2429,Z7139,Z2429,Z2429⟩,(R u120 Z3307 120)⟩,⟨⟨(R u16 Z796 16),(R Z4793 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5986,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2661 52),Z7352,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5072,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z6686,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7768,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4296,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z5337,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6871,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3201⟩,⟨⟨(R Z668 u69 69),Z4632,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1539,Z5546,Z1539,Z1539⟩,⟨(R u104 Z2469 104),Z7178,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3382⟩,⟨⟨Z904,(R Z4821 u8 8),Z904,Z904⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨(R Z2748 u85 85),Z7389,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3639⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4016 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1202 24),Z5127,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2154 108),Z6746,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2982 121),Z7842,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z498,Z4388,Z498,Z498⟩,⟨(R u91 Z1423 91),Z5379,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),Z7050,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3237⟩,⟨⟨(R u70 Z705 70),Z4724,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1565 27),Z5616,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2554 52),Z7246,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3446⟩,⟨⟨Z932,(R Z4852 u8 8),Z932,Z932⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6226,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u120 Z2792 120),Z7530,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4889 u8 8),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z1958,Z6524,Z1958,Z1958⟩,⟨(R u120 Z2887 120),Z7700,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u70 Z287 70),Z4140,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1330,Z5190,Z1330,Z1330⟩,⟨(R u108 Z2250 108),Z6778,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),Z4492,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z5431,Z1502,Z1502⟩,⟨Z2401,Z7119,Z2401,Z2401⟩,Z3291⟩,⟨⟨(R Z772 u80 80),(R Z4777 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1622 16),Z5778,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2639,Z7291,Z2639,Z2639⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z4972,Z1095,Z1095⟩,⟨(R u101 Z2000 101),Z6590,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2938 121),Z7738,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4228,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1377 27),Z5320,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),Z6839,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3180⟩,⟨⟨(R Z640 u5 5),Z4584,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1524,Z5510,Z1524,Z1524⟩,⟨Z2433,Z7144,Z2433,Z2433⟩,Z3317⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4798 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1734 u38 38),Z5994,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7359,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5078,Z1148,Z1148⟩,⟨Z2122,Z6706,Z2122,Z2122⟩,⟨(R u57 Z2954 57),Z7786,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z462,Z4320,Z462,Z462⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z6876,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3205⟩,⟨⟨(R u16 Z672 16),Z4652,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1543,Z5566,Z1543,Z1543⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7186,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3388⟩,⟨⟨Z910,(R Z4827 u8 8),Z910,Z910⟩,⟨Z1813,Z6132,Z1813,Z1813⟩,⟨Z2762,Z7397,Z2762,Z2762⟩,Z3645⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4032 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5151,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2158 108),Z6753,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7852,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z506,Z4404,Z506,Z506⟩,⟨(R u91 Z1427 91),Z5398,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,Z7058,Z2362,Z2362⟩,Z3262⟩,⟨⟨(R u70 Z715 70),(R Z4735 u8 8),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1572 27),Z5661,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,Z7252,Z2574,Z2574⟩,Z3470⟩,⟨⟨Z936,(R Z4857 u8 8),Z936,Z936⟩,⟨(R u104 Z1857 104),Z6282,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z7552,Z2806,Z2806⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z4901 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1972 37),Z6530,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z7718,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z4156,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨(R u108 Z2255 108),Z6800,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z576 16),Z4528,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1506,Z5452,Z1506,Z1506⟩,⟨Z2411,Z7126,Z2411,Z2411⟩,(R u120 Z3295 120)⟩,⟨⟨(R u16 Z778 16),(R Z4785 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1655 u80 80),Z5851,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2645 u116 116),Z7315,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1100 21),Z5057,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z6654,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u121 Z2942 121),Z7756,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 Z386 104),Z4252,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1381 91),Z5325,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),Z6846,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3184⟩,⟨⟨Z645,Z4596,Z645,Z645⟩,⟨Z1529,Z5521,Z1529,Z1529⟩,⟨(R u16 Z2439 16),Z7162,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3339⟩,⟨⟨(R u65 Z859 65),(R Z4802 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1759 u102 102),Z6010,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2703 37),Z7365,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1164 21),Z5082,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2140 u44 44),Z6732,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),Z7794,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z478,Z4344,Z478,Z478⟩,⟨(R u27 Z1398 27),Z5367,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6883,Z2325,Z2325⟩,Z3209⟩,⟨⟨Z678,Z4672,Z678,Z678⟩,⟨Z1547,Z5575,Z1547,Z1547⟩,⟨(R u121 Z2519 121),Z7212,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3415⟩,⟨⟨Z920,(R Z4838 u8 8),Z920,Z920⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R (R Z2777 u38 38) u56 56),Z7517,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3665⟩⟩,⟨⟨⟨Z177,Z4052,Z177,Z177⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5159,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2162,Z6759,Z2162,Z2162⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨Z1446,Z5403,Z1446,Z1446⟩,⟨Z2371,Z7065,Z2371,Z2371⟩,Z3267⟩,⟨⟨Z724,(R Z4742 u8 8),Z724,Z724⟩,⟨(R u91 Z1586 91),Z5715,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,Z7259,Z2586,Z2586⟩,Z3475⟩,⟨⟨(R u91 Z964 91),(R Z4863 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),Z6366,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u56 56),Z7558,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31455 ok31455)
