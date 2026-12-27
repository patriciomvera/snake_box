import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 14898937892) (lf 57349)) (node (lf 12349415560) (lf 116561655914580) (lf 12349415560) (lf 12349415560)) (node (lf 14966972615) (lf 6862999535715749363752) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 1112519963803762768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13490266249) (lf 756690508633669660) (lf 140753461313646) (lf 13490266249)) (node (lf 2023591) (lf 1117018061242564708) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 138550008840288) (lf 14430150809) (lf 14430150809)) (node (lf 114852565098911132447113276) (lf 8117450172732132589576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 9298113859841822457880) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329681) (lf 139654084493438) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956250817) (lf 8191201123528620867598) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630279) (lf 1080980469271134236) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 2023460) (lf 16040943843) (lf 16040943843)) (node (lf 3522871) (lf 8117459186528457113620) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1062958370958917668) (lf 1335431)) (node (lf 130853629116558) (lf 139651400097918) (lf 130853629116558) (lf 130853629116558)) (node (lf 1080978823360118984) (lf 131954818482216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980549861) (lf 5460875831733246869512) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842271574514024582) (lf 963877533110681628) (lf 9445624786226239815748) (lf 7600842271574514024582)) (node (lf 12416622745) (lf 139654083993726) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 1035937877135769646) (lf 6241869851) (lf 6241869851)) (node (lf 139104127525053) (lf 8781641045777941495816) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268876937) (lf 1144021519011135528) (lf 10268876937) (lf 10268876937)) (node (lf 4228341807) (lf 1080950782456741916) (lf 4228341807) (lf 4228341807)) (node (lf 6778806309) (lf 114361222750288) (lf 6778806309) (lf 6778806309)) (node (lf 3211529) (lf 8191291195521168441358) (lf 3211529) (lf 3211529))) (node (node (lf 12953313437) (lf 1116991672963498036) (lf 12953313437) (lf 12953313437)) (node (lf 13490512009) (lf 9298275991627431346204) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 13960110160) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 9445732846229017837588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 878294296514854936) (lf 108864268189756) (lf 2483200005)) (node (lf 1466515) (lf 1144030866671910996) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879316) (lf 9298275998224501112872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018101) (lf 7674512142180183867400) (lf 17249018101) (lf 17249018101))) (node (node (lf 29139004497941) (lf 878294296917508126) (lf 8191291226307494019142) (lf 29139004497941)) (node (lf 138001528610971) (lf 8486204919017992585240) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555767837) (lf 9298122882434240004148) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887647) (lf 8781316789903305113614) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6862900449933387776138) (lf 126455381057638) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 837764099160358940) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449927779) (lf 882783600276701198) (lf 7449927779) (lf 7449927779)) (node (lf 3375385) (lf 7231817312605183361044) (lf 3375385) (lf 3375385))) (node (node (lf 10773132748219717271556) (lf 1035930178205564986) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695939) (lf 9297969747952281223198) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 891820490371940420) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342675) (lf 8117414153830718210074) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134560903) (lf 107212585041944) (lf 129755660517446) (lf 10134560903)) (node (lf 516153) (lf 125357412614240) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 109964049088576) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816699) (lf 990866690986508296) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136283269) (lf 1134993976845107230) (lf 8781641085360360095824) (lf 117110136283269)) (node (lf 68723570810909) (lf 1080959578281459736) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 1026926274868412480) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808577) (lf 999877188910350350) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12684861595) (lf 109962840858670) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 8486313007608072929308) (lf 1614019) (lf 1614019)) (node (lf 8121016361) (lf 999897533499818004) (lf 8121016361) (lf 8121016361)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861))) (node (node (lf 15503515811) (lf 105562445185088) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472298815684) (lf 131951999320094) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1007733) (lf 1112503470458011718) (lf 1007733) (lf 1007733)) (node (lf 3490145) (lf 8117504225823265783834) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3424627) (lf 891816085010481188) (lf 155655)) (node (lf 15839232173) (lf 13423370336) (lf 15839232173) (lf 15839232173)) (node (lf 14966972559) (lf 8412553059507934543912) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 1153057308252569680) (lf 8121131093) (lf 8121131093))) (node (node (lf 17985404932) (lf 783712106397941788) (lf 8117459208518689669180) (lf 17985404932)) (node (lf 4362543157) (lf 1144039659006836836) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 138554572636284) (lf 16711852233) (lf 16711852233)) (node (lf 139105067180253) (lf 8117459179931387346952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 107213658783784) (lf 1253401) (lf 1253401)) (node (lf 139100905906333) (lf 131951596666904) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088922192) (lf 9298185950421209350228) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1157564759124345024) (lf 8117450176030667472910) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10671579279) (lf 109963243511860) (lf 10671579279) (lf 10671579279)) (node (lf 98531217821735768159698950) (lf 1026906483659112476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478821) (lf 114361222430756) (lf 68726792478821) (lf 68726792478821)) (node (lf 3506491) (lf 9445624759837960749076) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3359103) (lf 999913472794427428) (lf 1597579)) (node (lf 4362461225) (lf 116561319559252) (lf 4362461225) (lf 4362461225)) (node (lf 14698586323) (lf 954855486422417448) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 7305550239107557474312) (lf 16443547829) (lf 16443547829))) (node (node (lf 1712265) (lf 1026927927893983260) (lf 8781587035567761784900) (lf 1712265)) (node (lf 16711688377) (lf 1144050654123114616) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 8486529190285791756334) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513899808129212) (lf 9445732839631948070920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393365) (lf 102266125246522) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 7084306414808068325404) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 135798813130760) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 8191345238716696985614) (lf 3195149) (lf 3195149))) (node (node (lf 1286297) (lf 1144013270727770164) (lf 1286297) (lf 1286297)) (node (lf 14027399305) (lf 963864888861179934) (lf 14027399305) (lf 14027399305)) (node (lf 9298226494919463764140) (lf 14899634270) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211591) (lf 891797393312612378) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 878297595049787416) (lf 129754989428796) (lf 13221568645)) (node (lf 64324987297813) (lf 1026938375871692886) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 95669055127598) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 6936669400828223897608) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 810734803673841694) (lf 8191345269503022563398) (lf 46732801155093)) (node (lf 1126003273486450842) (lf 6420178589958019465240) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 9298276004821570879540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824383) (lf 7231817309306648477710) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1286173) (lf 16107724972) (lf 1286173) (lf 1286173)) (node (lf 8657575997) (lf 94568469757980) (lf 8657575997) (lf 8657575997)) (node (lf 6912794663) (lf 936826795805245454) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 8781343814799604269076) (lf 3522841) (lf 3522841))) (node (node (lf 10773348927599102173188) (lf 1116994971498381370) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794243) (lf 8412553054010376405022) (lf 1794243) (lf 1794243)) (node (lf 8855513644349823500462) (lf 1112503470323793988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359063) (lf 7674728324857902694426) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 1035935126880305176) (lf 122059750096976) (lf 11208351879)) (node (lf 1515699) (lf 16107724896) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 1135012670757371968) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 103363220307976) (lf 2072701) (lf 2072701))) (node (node (lf 7822230218758660702340) (lf 94569275416616) (lf 9445732879214366670928) (lf 7822230218758660702340)) (node (lf 139101174472891) (lf 9297969744653746339864) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 1144046259633373248) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 103363622961166) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 121508719730843) (lf 963865987097739310) (lf 121508719730843) (lf 121508719730843)) (node (lf 1613893) (lf 837755299040804892) (lf 1613893) (lf 1613893)) (node (lf 197920146898984) (lf 1112492472388780058) (lf 197920146898984) (lf 197920146898984)) (node (lf 3309873) (lf 122055723565076) (lf 3309873) (lf 3309873))) (node (node (lf 1384489) (lf 1035933476740448320) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 94569275064360) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 1071965570952183878) (lf 2023669) (lf 2023669)) (node (lf 3539303) (lf 9445669799132769419290) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 990899676335603748) (lf 9518817198302440767492)) (node (lf 7449468967) (lf 126457260564582) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580942) (lf 900825489865179176) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566517) (lf 1062971565098647603) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 878300893853155356) (lf 8191345264005464424508) (lf 1171471)) (node (lf 4362543145) (lf 1117019164512288870) (lf 4362543145) (lf 4362543145)) (node (lf 136353804878024) (lf 1144052855360962684) (lf 136353804878024) (lf 136353804878024)) (node (lf 141304224719069) (lf 9445624753240890982408) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1261021641035644936) (lf 1035935127954047016) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9298023808194401632412) (lf 9298275989428408090648) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 139654083887200) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 9445615749340171108366) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 98965375418420) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1080989265364287516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517284) (lf 122057803939876) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408193) (lf 8781587009179482718228) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 999920069864292388) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1035944475614822484) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1134999473396383784) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 8707502788712033533960) (lf 974951) (lf 974951))) (node (node (lf 5570207763) (lf 131954482839580) (lf 8781641078763290329156) (lf 5570207763)) (node (lf 9150449853405299277976) (lf 5829873772398985314328) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 7822257255745224917044) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 81373390077966) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 32437673631771) (lf 13423181963) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 756690505747988508) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1071955126732570632) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326221) (lf 8781650056275731136526) (lf 3326221) (lf 3326221))) (node (node (lf 105563720745112) (lf 109963646165050) (lf 105563720745112) (lf 105563720745112)) (node (lf 876623) (lf 6641611579735509680158) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 15973376110) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260747) (lf 103364428267546) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1543577607) (lf 864774700667502616) (lf 120959433146436) (lf 1543577607)) (node (lf 93091568007182266614972436) (lf 131955758227542) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804037) (lf 864790096044884020) (lf 14832804037) (lf 14832804037)) (node (lf 8523833403) (lf 8191047997842755108872) (lf 8523833403) (lf 8523833403))) (node (node (lf 83418980840616371454885892) (lf 954870333990141982) (lf 8707863110767084290118) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 7822131139562495524888) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703500) (lf 1144024268998164538) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445881521099733975230) (lf 8707556835206096961550) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4093878299) (lf 138551552737404) (lf 4093878299) (lf 4093878299)) (node (lf 12953559225) (lf 6862972507520915324956) (lf 12953559225) (lf 12953559225)) (node (lf 131407143297191) (lf 1062947927880466446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440925) (lf 882786895388770324) (lf 3440925) (lf 3440925))) (node (node (lf 6912532515) (lf 1144016569262653498) (lf 6912532515) (lf 6912532515)) (node (lf 1925259) (lf 109961766764574) (lf 1925259) (lf 1925259)) (node (lf 132507192107217) (lf 999906877402497092) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178845) (lf 8781532969282489057306) (lf 3178845) (lf 3178845)))) (node (node (node (lf 7305658333200028598407) (lf 1116976279800709144) (lf 122060555403356) (lf 7305658333200028598407)) (node (lf 2023609) (lf 138546787385411) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 139651399909502) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492573) (lf 120955406614536) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080579607) (lf 878300894658461736) (lf 8707863122861712195676) (lf 2080579607)) (node (lf 103916399599773) (lf 837753100017549336) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144036915530088654) (lf 1035953272043389028) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002353) (lf 120955809267726) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 121508719730837) (lf 1026927929101942830) (lf 121508719730837) (lf 121508719730837)) (node (lf 125908377215173) (lf 9297996768450533867548) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742819) (lf 1112496870435356698) (lf 7315742819) (lf 7315742819)) (node (lf 3424565) (lf 7305757411287486660628) (lf 3424565) (lf 3424565))) (node (node (lf 335909) (lf 131954483134528) (lf 335909) (lf 335909)) (node (lf 5302181903) (lf 1135001675372658728) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 1112510068198965328) (lf 2007219) (lf 2007219)) (node (lf 3195245) (lf 8707863086577828479002) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1153029265336860708) (lf 1335429)) (node (lf 11142328850567594819598) (lf 136352865214584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 22549364817) (lf 954873083440300072) (lf 22549364817) (lf 22549364817)) (node (lf 16980582645) (lf 1071978765091717214) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961593105864873598982) (lf 109961632899100) (lf 8117459212916736180292) (lf 9961593105864873598982)) (node (lf 8120639529) (lf 136355549110392) (lf 8120639529) (lf 8120639529)) (node (lf 136353670561944) (lf 8486340039101441851438) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224522429) (lf 8781587002582412951560) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1261038683667202056) (lf 1116999921246863400) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362592315) (lf 6862900449926877265948) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 1117024664419237990) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 8707754993589701623822) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076303) (lf 1035926879670681652) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512069) (lf 9298194926834138529820) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 130849870561316) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 8781641052375011262484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 878287699444989976) (lf 1153043558988234788) (lf 4630585349)) (node (lf 417811) (lf 1117009268907638868) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 1080990365681238056) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 666607514057605128) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 9445732872617296904260) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 6641530511643681980440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 9150422829054728552500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711701987074490430) (lf 7674512145478718750734) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404369013426366930962) (lf 11543863392) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 9150341751067296202780) (lf 17114325179) (lf 17114325179)) (node (lf 134155788370116) (lf 98415820439566) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293455) (lf 9445804900524521013262) (lf 3293455) (lf 3293455))) (node (node (lf 124256760676515) (lf 963877535123947578) (lf 124256760676515) (lf 124256760676515)) (node (lf 1679555) (lf 1080959578684112926) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 882808893070671932) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244369) (lf 129752707727386) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 140750642741316) (lf 2617368583)) (node (lf 1098981675520925874) (lf 1135024766928781398) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14295802005) (lf 864793394579767354) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 846751500763168776) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525703317) (lf 1026907585788018718) (lf 9445795924111591833670) (lf 117108525703317)) (node (lf 68723570860061) (lf 6862945483724127797272) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 9150620990736868098106) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841401) (lf 882783596853886990) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6241361941) (lf 878300895061114926) (lf 6241361941) (lf 6241361941)) (node (lf 565315) (lf 1080959578549895196) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 693635714461679636) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440927) (lf 999880487445233684) (lf 3440927) (lf 3440927))) (node (node (lf 11745435815) (lf 954868683447631936) (lf 11745435815) (lf 11745435815)) (node (lf 15906513101) (lf 9150548917749667250206) (lf 15906513101) (lf 15906513101)) (node (lf 132507124990160) (lf 1071964475467087940) (lf 132507124990160) (lf 132507124990160)) (node (lf 3162463) (lf 8191246166121964421146) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1188972292462395396) (lf 1143997877564981272) (lf 129757271130206) (lf 1188972292462395396)) (node (lf 1564839) (lf 1035953267949748324) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 117659287683158) (lf 14430036119) (lf 14430036119)) (node (lf 68726792364093) (lf 140746616209416) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838725143) (lf 878307491728326696) (lf 9445804944504986124382) (lf 5838725143)) (node (lf 106115557138589) (lf 963880281621315608) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144036915261587614) (lf 131956832010342) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358904001) (lf 140747018862606) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 34636696870927) (lf 131954482987054) (lf 34636696870927) (lf 34636696870927)) (node (lf 7822338331541218279556) (lf 131954818383900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355992209000642732130) (lf 990876586591281178) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3408183) (lf 8117450179329202356244) (lf 3408183) (lf 3408183))) (node (node (lf 101166412513416) (lf 1135014321366990912) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027448519) (lf 8486285992607378423848) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 1062963873282097232) (lf 2056403) (lf 2056403)) (node (lf 3342701) (lf 13153894436) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 15972810788) (lf 155653)) (node (lf 1540269) (lf 117661167083606) (lf 1540269) (lf 1540269)) (node (lf 16040714439) (lf 900818892795314216) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 1153035862406725683) (lf 2007157) (lf 2007157))) (node (node (lf 7379454317793297612932) (lf 878294296783290396) (lf 7305793462074738245692) (lf 7379454317793297612932)) (node (lf 2023575) (lf 1117018065000661092) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 139649520484448) (lf 16711868617) (lf 16711868617)) (node (lf 141304224768237) (lf 8191237149027105013768) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14429708439) (lf 963862688562855976) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 963853889584152600) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010313297) (lf 1144050658216755320) (lf 70925010313297) (lf 70925010313297)) (node (lf 1157564759124410608) (lf 9445579720543152078862) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 10551960982613777399830) (lf 1144021519413788718) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504854511682) (lf 8486466129995403804700) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846282987) (lf 107764152565796) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1071965570347876388) (lf 1597575)) (node (lf 130854635823246) (lf 963886877818667092) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 1117002670025932840) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 78074452492296) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171593) (lf 85771235885084) (lf 8117504248913009967172) (lf 1171593)) (node (lf 16711622837) (lf 139654084452478) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 1117002670428586030) (lf 8255168603) (lf 8255168603)) (node (lf 9445872513900345131228) (lf 9445723832432693313544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 95669055479854) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 774711505353768988) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 806222407751811080) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8707800029585975410702) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 1116999922052169780) (lf 1302681) (lf 1302681)) (node (lf 14027399365) (lf 6862945487022662680606) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167116) (lf 13959618640) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293509) (lf 10335059994) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 94568201674776) (lf 114361826410556) (lf 4630683653)) (node (lf 1482805) (lf 117657073090646) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 9372062974519473537064) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114361) (lf 8191020976244990836744) (lf 16712114361) (lf 16712114361))) (node (node (lf 46731190542357) (lf 94568604327966) (lf 8707800060372300988486) (lf 46731190542357)) (node (lf 855787295844221082) (lf 1080949682676662296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057693) (lf 1135006070466150452) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887615) (lf 9445399576558056931342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8043492070650799079562) (lf 126456924831846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 864785696924631068) (lf 1581121) (lf 1581121)) (node (lf 6913024071) (lf 891811142040076302) (lf 6913024071) (lf 6913024071)) (node (lf 3408153) (lf 7305604288900155785236) (lf 3408153) (lf 3408153))) (node (node (lf 10773348927599102173218) (lf 1035935129162006586) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1794255) (lf 900822190659158046) (lf 1794255) (lf 1794255)) (node (lf 131407411994799) (lf 891820486345408580) (lf 131407411994799) (lf 131407411994799)) (node (lf 3375445) (lf 8191201130125690634266) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 1026904287253135384) (lf 130855172161606) (lf 11208302727)) (node (lf 466967) (lf 126453166162016) (lf 466967) (lf 466967)) (node (lf 9003002017000365523092) (lf 105564659777600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 999873890375467016) (lf 16846250171) (lf 16846250171))) (node (node (lf 6641530511650192507012) (lf 1135014319085289502) (lf 9445723872015111913552) (lf 6641530511650192507012)) (node (lf 11658900736126696767540) (lf 6862999526919656341528) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 53332690001951) (lf 131954281021504) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 1062927584633061390) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14832345243) (lf 109964250431534) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 9150395794262824747036) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 1153019920830693396) (lf 8120999977) (lf 8120999977)) (node (lf 3440943) (lf 108861583835156) (lf 3440943) (lf 3440943))) (node (node (lf 15503581351) (lf 107215269396544) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1134993975838244894) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 999907980940656710) (lf 958547) (lf 958547)) (node (lf 3514795) (lf 8191291202118238208026) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3539315) (lf 990895278289027108) (lf 286727)) (node (lf 15839232173) (lf 125357748478052) (lf 15839232173) (lf 15839232173)) (node (lf 16040714383) (lf 8486340035802906968104) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 999920069864292403) (lf 8121131061) (lf 8121131061))) (node (node (lf 2195460) (lf 783712101566103580) (lf 8707755018878469062716) (lf 2195460)) (node (lf 3825639465) (lf 1144039662764933220) (lf 3825639465) (lf 3825639465)) (node (lf 14295834777) (lf 139654084264062) (lf 14295834777) (lf 14295834777)) (node (lf 139105067180221) (lf 8191246156226359771144) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13745439023113) (lf 1026913083346157608) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084401006900703232156) (lf 1116976278525444120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585337444088905808) (lf 1135032458745249888) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 1157564758855909568) (lf 8191237152325639897102) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 12819095707) (lf 109964250480692) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 1035913683048071196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 114357195898916) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309885) (lf 8117504222524730900500) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1062963868517138468) (lf 1335443)) (node (lf 20401471528) (lf 1026937272601968724) (lf 20401471528) (lf 20401471528)) (node (lf 14430134419) (lf 9298113868637915480104) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 7674485120582419595272) (lf 16443416757) (lf 16443416757))) (node (node (lf 13959807112) (lf 1035913685531148316) (lf 9445669822222513602628) (lf 13959807112)) (node (lf 12416524441) (lf 1144050657881211000) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 9150620984139798331438) (lf 16846135515) (lf 16846135515)) (node (lf 9335178535360133824700) (lf 9445795890026731372552) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253513) (lf 107214867365946) (lf 1253513) (lf 1253513)) (node (lf 8523341855) (lf 900812294920142876) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 12013600776) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 8781641049076476379150) (lf 3244301) (lf 3244301))) (node (node (lf 12953297049) (lf 1144021519816441908) (lf 12953297049) (lf 12953297049)) (node (lf 936859236700815496) (lf 94568603975710) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007367613317292) (lf 16577708126) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227975) (lf 936833390257405978) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 878300893584719896) (lf 140750105870396) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 1035945571368353878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 1035923583350390830) (lf 14295916693) (lf 14295916693)) (node (lf 8523849851) (lf 7231817306008113594376) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801187861) (lf 837756401438113822) (lf 8707854103567829532742) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 6641539518842936737816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 1080969476167958586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 7305604285601620901902) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946378261) (lf 136350985707640) (lf 1946378261) (lf 1946378261)) (node (lf 11806492703664705601592) (lf 131952939335708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108203214782563297027211302) (lf 990890333842407438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162395) (lf 9445426601454356086804) (lf 3162395) (lf 3162395))) (node (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 8486340030305348829214) (lf 1925315) (lf 1925315)) (node (lf 9372026984762365821102) (lf 990899676335603763) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3408215) (lf 8117450182627737239578) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 131951597019160) (lf 129756331606096) (lf 13355835527)) (node (lf 1564857) (lf 136348770959456) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 1144019870012129344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889607277) (lf 107761266884616) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 7822230220957683957892) (lf 107213927809064) (lf 8781713142954398154832) (lf 7822230220957683957892)) (node (lf 103916399665325) (lf 900822190256504856) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 1144030867007455316) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926620958785) (lf 107761669537806) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12684861589) (lf 95666840535086) (lf 12684861589) (lf 12684861589)) (node (lf 1459212463387459588) (lf 8486340029205837201436) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 197920146882600) (lf 882790193923776538) (lf 197920146882600) (lf 197920146882600)) (node (lf 3326257) (lf 129752305074196) (lf 3326257) (lf 3326257))) (node (node (lf 2751782921) (lf 1035935129564659776) (lf 2751782921) (lf 2751782921)) (node (lf 5436465167) (lf 1026915284315570216) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 1153030368271532102) (lf 2056437) (lf 2056437)) (node (lf 3309929) (lf 8191345245313766752282) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 999906875724562468) (lf 1106053)) (node (lf 4228243471) (lf 16107765899) (lf 4228243471) (lf 4228243471)) (node (lf 184724396580942) (lf 1080969474959999016) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852564565) (lf 1062971569863491678) (lf 7852564565) (lf 7852564565))) (node (node (lf 1216014782356905990) (lf 837755301926486044) (lf 8781641074365243818044) (lf 1216014782356905990)) (node (lf 4362543129) (lf 1135033559263707238) (lf 4362543129) (lf 4362543129)) (node (lf 117661972889752) (lf 9297969756748374245422) (lf 117661972889752) (lf 117661972889752)) (node (lf 141304224719037) (lf 8117504215927661133832) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1261038683667218452) (lf 131952670761000) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298010295745849426076) (lf 6198817663272125448220) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 1080990369707769956) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 7674737325460087685134) (lf 3252619) (lf 3252619))) (node (node (lf 12819095695) (lf 107214464090164) (lf 12819095695) (lf 12819095695)) (node (lf 8486466154191170060422) (lf 9150611967044938924060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 200119438647396) (lf 135804584968228) (lf 200119438647396) (lf 200119438647396)) (node (lf 3440961) (lf 9445669795834234535956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1071977664975962148) (lf 1089541)) (node (lf 434227) (lf 131955623551060) (lf 434227) (lf 434227)) (node (lf 51132995625029) (lf 1144006672785342504) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 8781289765007005958152) (lf 974935) (lf 974935))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 9445723865418042146884) (lf 1812127763)) (node (lf 1531963) (lf 6198808653873847435288) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 7896044232040197341236) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747998) (lf 6936642382528994508814) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 32437673615379) (lf 13423370412) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114341567) (lf 8412471988117571960860) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260036) (lf 806229005224329230) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162383) (lf 9445732842930482954254) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 109964250529850) (lf 2617548835) (lf 2617548835)) (node (lf 876635) (lf 6862972508620426952734) (lf 876635) (lf 876635)) (node (lf 13503584176538450182222) (lf 17180917811) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342667) (lf 107762474844186) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 122058944790596) (lf 2617319431)) (node (lf 103916265447573) (lf 1117010364661170262) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 109963243782196) (lf 16443482325) (lf 16443482325)) (node (lf 8255266875) (lf 8707556831907562078216) (lf 8255266875) (lf 8255266875))) (node (node (lf 117108525670547) (lf 963877533244899358) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 68723839311931) (lf 711652310450946072) (lf 68723839311931) (lf 68723839311931)) (node (lf 995415378645057692) (lf 8412670162993851039802) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9445881518900173848766) (lf 8781343811501069385742) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6241361947) (lf 139649520590974) (lf 6241361947) (lf 6241361947)) (node (lf 17248559293) (lf 7895990175650529263644) (lf 17248559293) (lf 17248559293)) (node (lf 1108016365720846534) (lf 1062927585371848718) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490077) (lf 891794094777729044) (lf 3490077) (lf 3490077))) (node (node (lf 6912598055) (lf 1144021520219095098) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478226382986) (lf 1144024267119116318) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 141303419363537) (lf 1112511166905303108) (lf 141303419363537) (lf 141303419363537)) (node (lf 3277149) (lf 9445615755937240875034) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1122313) (lf 1116999920173121560) (lf 129757136912476) (lf 1122313)) (node (lf 1564851) (lf 138551552344160) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 116559776055380) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492541) (lf 122054918258696) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677910023) (lf 837761898996252712) (lf 8781650099156684619868) (lf 1677910023)) (node (lf 139100906021037) (lf 8486340027006813945880) (lf 139100906021037) (lf 139100906021037)) (node (lf 1004422578034032798) (lf 131956697792612) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304359002305) (lf 122055320911886) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 990895282651873428) (lf 1035923581135798318) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289221) (lf 1080969474154692636) (lf 117111747289221) (lf 117111747289221)) (node (lf 8255283307) (lf 891811142845382682) (lf 8255283307) (lf 8255283307)) (node (lf 3506485) (lf 8117414150532183326740) (lf 3506485) (lf 3506485))) (node (node (lf 2751766537) (lf 1116998270033264704) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 6862972514117985091624) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 999913472794427443) (lf 2056439) (lf 2056439)) (node (lf 3244397) (lf 8781650062872800903194) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 936857579513495588) (lf 1597573)) (node (lf 131404458745999) (lf 138551888011388) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 109962437853224) (lf 16174948559) (lf 16174948559)) (node (lf 16712114405) (lf 1153043562411065438) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671480967) (lf 109964250284060) (lf 8191246189211708604484) (lf 10671480967)) (node (lf 8120639513) (lf 136355549569144) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9150422825756193669166) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 9445669789237164769288) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893333) (lf 1134999474403246120) (lf 10268893333) (lf 10268893333)) (node (lf 4362592303) (lf 7895918118056491204636) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 1135043461646352504) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8781541969884674048014) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 1035935128759353396) (lf 122608365592719) (lf 122608365592719)) (node (lf 110514274869385) (lf 1117024659453181980) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 13154803780) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178821) (lf 9445723839029763080212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 711652313336627224) (lf 1153051255569743908) (lf 172037)) (node (lf 1482931) (lf 1135023663659057236) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 1117024660258488360) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 6936642379230459625480) (lf 2023639) (lf 2023639))) (node (node (lf 7748434236364146507923) (lf 1144000076588236828) (lf 8781713136357328388164) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 6862891440528599253016) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 9297996781644673400884) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 8117234003248553295886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10404369013426501148690) (lf 13087637600) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 12013649934) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326223) (lf 693635708891643924) (lf 3326223) (lf 3326223))) (node (node (lf 55528088969251) (lf 102263910301754) (lf 55528088969251) (lf 55528088969251)) (node (lf 1794253) (lf 6862999530218191224862) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 1112496872717058108) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260753) (lf 140747824168986) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764852231) (lf 963853892469833752) (lf 114362497499206) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 1144031962425442390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 109963646435386) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 882780298319003656) (lf 16980598971) (lf 16980598971))) (node (node (lf 117110136316053) (lf 1035935127282958366) (lf 9445804931310846591046) (lf 117110136316053)) (node (lf 35738221977629) (lf 900812294651707416) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616360984732) (lf 9298276008120105762874) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023841377) (lf 891790796242845710) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6241624093) (lf 837765197531136046) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 9297942725255005323292) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 12013699092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490079) (lf 1071938082556903444) (lf 3490079) (lf 3490079))) (node (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 14832738501) (lf 9298122870339612098590) (lf 14832738501) (lf 14832738501)) (node (lf 1153054011731837136) (lf 1112519962998456388) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3318163) (lf 8707755000186771390490) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972293469052934) (lf 1144021517937393688) (lf 130856782774366) (lf 1188972293469052934)) (node (lf 1564823) (lf 1035953271707844708) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 131955758039126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 7231970428395444469768) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659591) (lf 109962438205480) (lf 5838659591) (lf 5838659591)) (node (lf 139101174472885) (lf 109961364111384) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371950412022486253726) (lf 1117019164847833190) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 7231970431693979353102) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 52228882915343) (lf 1116988374428614702) (lf 52228882915343) (lf 52228882915343)) (node (lf 8412634141899923931268) (lf 1117002669220626460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 990876588403556378) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 8781532965983954173972) (lf 3424567) (lf 3424567))) (node (node (lf 12349415590) (lf 1144019867797536832) (lf 12349415590) (lf 12349415590)) (node (lf 14966989007) (lf 1080959579355201576) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 1071971067906097203) (lf 2056371) (lf 2056371)) (node (lf 3162479) (lf 13288128548) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 17180917796) (lf 286725)) (node (lf 1933485) (lf 117661167542358) (lf 1933485) (lf 1933485)) (node (lf 13893165199) (lf 1080962877890134056) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 1153035865829670992) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171595) (lf 94568470110236) (lf 8117450201319434911804) (lf 1171595)) (node (lf 9076653869361316282518) (lf 1135032459752079460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 131956697563236) (lf 14430052505) (lf 14430052505)) (node (lf 141304224768221) (lf 8781532959386884407304) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 9298122867041077215256) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348688) (lf 1144052857240010876) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9482770506747171700928) (lf 7305793436785970806798) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10551960982613777367054) (lf 864790093830291508) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027664488512300269574) (lf 1080981568782778396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764565946594) (lf 108863664209956) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391803) (lf 8707754996888236507156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1153030364848504868) (lf 1204363)) (node (lf 1071961176664227982) (lf 963886881576763476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1135017068535447592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549813) (lf 6936615357632695353352) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026924169) (lf 107212853477404) (lf 8191291225207982391364) (lf 14026924169)) (node (lf 12953526441) (lf 1135043454868357240) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 1144024268192858158) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345131196) (lf 8707863076682223829000) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253525) (lf 98967590363188) (lf 1253525) (lf 1253525)) (node (lf 8523341883) (lf 6641584557038233780252) (lf 8523341883) (lf 8523341883)) (node (lf 7315693637) (lf 666607519627640840) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 8781587005880947834894) (lf 3326217) (lf 3326217))) (node (node (lf 12953313433) (lf 1135006071473012788) (lf 12953313433) (lf 12953313433)) (node (lf 114912455598217) (lf 900812295054360606) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855504637150434525356) (lf 16577593424) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342661) (lf 846761396367818778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 107213927677976) (lf 120958896275516) (lf 4630814725)) (node (lf 31339638464533) (lf 117660831187030) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509764628) (lf 9372080988917983051816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018041) (lf 8781316786604770230280) (lf 17249018041) (lf 17249018041))) (node (node (lf 29138736029701) (lf 107213927727134) (lf 8781587036667273412678) (lf 29138736029701)) (node (lf 1126004373065261234) (lf 9297861658262689251352) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718556701) (lf 9298194940028278063156) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 84671925010446) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8043618172539944263818) (lf 16107536523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592317) (lf 109962706780188) (lf 4362592317) (lf 4362592317)) (node (lf 7449927751) (lf 1112497969141694478) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 7674539170375017906196) (lf 3424537) (lf 3424537))) (node (node (lf 10773348921001831055364) (lf 131953878720570) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925327) (lf 7822257243650597011486) (lf 1925327) (lf 1925327)) (node (lf 140203773452463) (lf 1112497972765573188) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391829) (lf 8781496940485470027802) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 1026927927625547800) (lf 140750776959046) (lf 13355786375)) (node (lf 516119) (lf 126456924258400) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 131954281644096) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 1062924286098178056) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822122132367603810436) (lf 1144001176099864606) (lf 8707863116264642429008) (lf 7822122132367603810436)) (node (lf 106115557187765) (lf 7896017195049270280216) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 1117024661869101120) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590881) (lf 1071934784022020110) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 103914386186389) (lf 954858787842981934) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 9297969746852769595420) (lf 1728707) (lf 1728707)) (node (lf 1621361843396968488) (lf 1153057304226037780) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3178801) (lf 114359142055956) (lf 3178801) (lf 3178801))) (node (node (lf 15503515783) (lf 1026926277485690944) (lf 15503515783) (lf 15503515783)) (node (lf 5436465223) (lf 810742502201393192) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 1112511167039520838) (lf 1007699) (lf 1007699)) (node (lf 3539297) (lf 8707800036183045177370) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 891820483057057828) (lf 548871)) (node (lf 1433647) (lf 125357748936804) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1080966176425066536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566565) (lf 999920075568562268) (lf 8389566565) (lf 8389566565))) (node (node (lf 2195484) (lf 878297595318222876) (lf 8781541995173441486908) (lf 2195484)) (node (lf 3825639449) (lf 131956831969382) (lf 3825639449) (lf 3825639449)) (node (lf 16711852185) (lf 1135043457082949752) (lf 16711852185) (lf 16711852185)) (node (lf 139105067049149) (lf 8707754990291166740488) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759285257) (lf 1026927928699289640) (lf 31337759285257) (lf 31337759285257)) (node (lf 9298023808194401697964) (lf 1134990677303361560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 136355548954720) (lf 6913040483) (lf 6913040483)) (node (lf 1157563659344281792) (lf 8707745986390446866446) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14966579355) (lf 954870335466537012) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489772093634) (lf 131951865102364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 200118431989860) (lf 135803645329444) (lf 200118431989860) (lf 200118431989860)) (node (lf 3350935) (lf 8191291198819703324692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1071971067906097188) (lf 1597587)) (node (lf 20401618990) (lf 1026937276360065108) (lf 20401618990) (lf 20401618990)) (node (lf 14698569875) (lf 131952670408744) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 8117206978352254140424) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 1035935127148740636) (lf 8191345268403510935620) (lf 1204243)) (node (lf 16711622825) (lf 1144052853146370172) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 1135039059170656302) (lf 14832853147) (lf 14832853147)) (node (lf 9445872510601273245884) (lf 5682263785514463297550) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1515673) (lf 105564660129856) (lf 1515673) (lf 1515673)) (node (lf 12953575611) (lf 7822176177757792567324) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 891811141637423112) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260685) (lf 9445723835731228196878) (lf 3260685) (lf 3260685))) (node (node (lf 1581213) (lf 864793392365174842) (lf 1581213) (lf 1581213)) (node (lf 647235) (lf 131952939352094) (lf 647235) (lf 647235)) (node (lf 1957999) (lf 15839158380) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1062934181702828058) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 837753102903230488) (lf 108864805060676) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 1035945575126450262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 131953073684526) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 7305604282303086018568) (lf 8389615675) (lf 8389615675))) (node (node (lf 83417800140907063963435012) (lf 109961767116830) (lf 8781641079862801956934) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 6862900447727854010392) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 9371810782835944980538) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106334) (lf 7674539167076483022862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33537051025429) (lf 136352529481848) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575613) (lf 1135001674567352348) (lf 12953575613) (lf 12953575613)) (node (lf 131407143526599) (lf 1112510063769780238) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195163) (lf 9932406804) (lf 3195163) (lf 3195163))) (node (node (lf 3154452519) (lf 1135009370007896122) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 9150422816960100646942) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 990899682174271556) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3424599) (lf 8191237158922709663770) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 131951596429336) (lf 130855843250256) (lf 13355901063)) (node (lf 1515687) (lf 136352529055840) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 16107765932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889607261) (lf 108860778528776) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 7822230220957885309060) (lf 783718703467708456) (lf 9445795929609149972560) (lf 7822230220957885309060)) (node (lf 103916399665309) (lf 7822257240352062128152) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 16107765856) (lf 140202699612375) (lf 140202699612375)) (node (lf 14167680482238421270592) (lf 108861181181966) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 14832345237) (lf 107214061436974) (lf 14832345237) (lf 14832345237)) (node (lf 1459221259480481796) (lf 1080966175619760156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 882803943590625306) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 140747421515796) (lf 3375413) (lf 3375413))) (node (node (lf 2751782921) (lf 131954281373760) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 131952939434024) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1153057307581481030) (lf 2007267) (lf 2007267)) (node (lf 3539307) (lf 8707854079378573721626) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1062957271447273508) (lf 1138821)) (node (lf 7449600047) (lf 16107765955) (lf 7449600047) (lf 7449600047)) (node (lf 22549241934) (lf 9298023796645367906344) (lf 22549241934) (lf 22549241934)) (node (lf 7852564533) (lf 1062971565836959838) (lf 7852564533) (lf 7852564533))) (node (node (lf 1216014783430647814) (lf 878304192388087836) (lf 8781650081564498575420) (lf 1216014783430647814)) (node (lf 8120705081) (lf 1135033563021803622) (lf 8120705081) (lf 8120705081)) (node (lf 136353804877976) (lf 837765194645454894) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224653533) (lf 8191291192222633558024) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428896601853558792) (lf 131954482937896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9298023808193998979228) (lf 6420178592157042720796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 1117024664285020260) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8117459183229922230286) (lf 3318163) (lf 3318163))) (node (node (lf 14966579343) (lf 1026919680415924276) (lf 14966579343) (lf 14966579343)) (node (lf 8486466157489704943750) (lf 9298185919634883772444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873125) (lf 129754385448996) (lf 132507057873125) (lf 132507057873125)) (node (lf 3506497) (lf 8191345242015231868948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73733) (lf 3342721) (lf 1153042459476590628) (lf 73733)) (node (lf 483379) (lf 131955624009812) (lf 483379) (lf 483379)) (node (lf 51132995624981) (lf 1080989266169593896) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040055) (lf 9445372551661757775880) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 8707863109667572662340) (lf 10134659219)) (node (lf 11585104751533025091634) (lf 774704908015468568) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698569883) (lf 837768493180338228) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 7231790287708884205582) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404368998033204142098) (lf 116559776407636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 8486258964412544385052) (lf 12819325103) (lf 12819325103)) (node (lf 134156258156770) (lf 1112473779885522958) (lf 134156258156770) (lf 134156258156770)) (node (lf 3211535) (lf 8781713106670514438158) (lf 3211535) (lf 3211535))) (node (node (lf 6644080675) (lf 954865384912748602) (lf 6644080675) (lf 6644080675)) (node (lf 1486246157188972610) (lf 7895990176750040891422) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503516619794991923246) (lf 17181335680) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178833) (lf 114359544709146) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 109961364463640) (lf 129755526299716) (lf 4764803079)) (node (lf 134702859460757) (lf 1117010368419266646) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 131953476337716) (lf 14832803989) (lf 14832803989)) (node (lf 17114833147) (lf 9445426594857286320136) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136283283) (lf 86870747512862) (lf 9445732873716808532038) (lf 117110136283283)) (node (lf 33539064504349) (lf 9150296712871999160344) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 8486457139288823463994) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9408965512754617893054) (lf 9445426598155821203470) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51131384569883) (lf 139651064365182) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559289) (lf 783712103512260636) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846502) (lf 1071955127135223822) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359007) (lf 936830091722522644) (lf 3359007) (lf 3359007))) (node (node (lf 6912532487) (lf 109964048818240) (lf 6912532487) (lf 6912532487)) (node (lf 14027432133) (lf 954849988864278558) (lf 14027432133) (lf 14027432133)) (node (lf 141303419347153) (lf 1062957276212330564) (lf 141303419347153) (lf 141303419347153)) (node (lf 3293533) (lf 7674737332057157451802) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9740061028098481635332) (lf 1134990678310223896) (lf 130856648556636) (lf 9740061028098481635332)) (node (lf 1466535) (lf 139647305891936) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 131955623821396) (lf 14967038151) (lf 14967038151)) (node (lf 70926889361469) (lf 129751499767816) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 5838675991) (lf 878304193193394216) (lf 9445804943405474496604) (lf 5838675991)) (node (lf 139100906021021) (lf 9150422813661565763608) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915530088606) (lf 1117018065336205412) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358969585) (lf 129751902421006) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1302559) (lf 1035935128356700206) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 954873082634993692) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960547) (lf 936833392875012122) (lf 7449960547) (lf 7449960547)) (node (lf 3522869) (lf 7305793440084505690132) (lf 3522869) (lf 3522869))) (node (node (lf 466985) (lf 1116999922857476160) (lf 466985) (lf 466985)) (node (lf 6375989263) (lf 783718700582027304) (lf 6375989263) (lf 6375989263)) (node (lf 2023603) (lf 999913474472263760) (lf 2023603) (lf 2023603)) (node (lf 3260781) (lf 9445732849527552720922) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 990900775847247908) (lf 1138823)) (node (lf 104465350049934) (lf 138551888470140) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948557) (lf 1026930677478359080) (lf 16174948557) (lf 16174948557)) (node (lf 16712114389) (lf 1071986465699643500) (lf 16712114389) (lf 16712114389))) (node (node (lf 11745353871) (lf 954848892238331932) (lf 8707755023276515573828) (lf 11745353871)) (node (lf 12953526453) (lf 138554572365948) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 1080969475362652206) (lf 6376104027) (lf 6376104027)) (node (lf 139104664527037) (lf 8191345235418162102280) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84122774184073) (lf 1135014319756378152) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 711654509474201628) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1144050660901109880) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 9445624756539425865742) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140077751713934) (lf 131953476067380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027399367) (lf 1135039057962696732) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 13289021510) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195205) (lf 8707863083279293595668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 303109) (lf 878288798956634136) (lf 1153052355081388068) (lf 303109)) (node (lf 1532083) (lf 1135023667417153620) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879364) (lf 1135039058768003112) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 7231790284410349322248) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 9445804930211334963268) (lf 1220629)) (node (lf 138001528627387) (lf 7895909108658213191704) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725718605853) (lf 1080969475765305396) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358985967) (lf 8191020979543525720078) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 102815008792731) (lf 125355869429860) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156740) (lf 882783596854009870) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227925) (lf 84672327663636) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 107214866743354) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925325) (lf 810734800788160542) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 891816085010481203) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293521) (lf 7231970438291049119770) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764917767) (lf 963877532842246168) (lf 120959567364166) (lf 4764917767)) (node (lf 1098979476296319124) (lf 1144031966183538774) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705007206597) (lf 131953878990906) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816747) (lf 891787497707962376) (lf 17114816747) (lf 17114816747))) (node (node (lf 117108525670533) (lf 1116979578335592478) (lf 8191345275000580702288) (lf 117108525670533)) (node (lf 68723839311925) (lf 1080956279746527256) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 131954818678848) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 936826793187639310) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10478164998020038606868) (lf 864786795295408174) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 6862999529118679597084) (lf 680003) (lf 680003)) (node (lf 8121016421) (lf 936847138716516372) (lf 8121016421) (lf 8121016421)) (node (lf 3457315) (lf 1153002877057531924) (lf 3457315) (lf 3457315))) (node (node (lf 15503532199) (lf 963875882702389312) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 1026907583170740254) (lf 15906480325) (lf 15906480325)) (node (lf 140753663541456) (lf 936857586157355078) (lf 140753663541456) (lf 140753663541456)) (node (lf 3375457) (lf 8781541976481743814682) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188972293469052932) (lf 711654512359882780) (lf 140752387571806) (lf 1188972293469052932)) (node (lf 2023615) (lf 131956697292900) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 1144031964640034902) (lf 14430150857) (lf 14430150857)) (node (lf 114852675792889672658419772) (lf 7305757404690416893960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429659287) (lf 109964250382376) (lf 14429659287) (lf 14429659287)) (node (lf 106115557073053) (lf 1135017067461705752) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 1144040762612105318) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751809) (lf 7305757407988951777294) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52228882882575) (lf 1116999921649516590) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670170696942895236) (lf 1144024266984898588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726115) (lf 417828) (lf 15906726115) (lf 15906726115)) (node (lf 3473719) (lf 9445615752638705991700) (lf 3473719) (lf 3473719))) (node (node (lf 11342758024) (lf 1144021520621748288) (lf 11342758024) (lf 11342758024)) (node (lf 16040730831) (lf 9150368779262130241576) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 1071971072536854608) (lf 1859795) (lf 1859795)) (node (lf 3211631) (lf 13959299108) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 882808885621522468) (lf 548869)) (node (lf 15839232173) (lf 13422911584) (lf 15839232173) (lf 15839232173)) (node (lf 16040845519) (lf 837761896110571560) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 1153035862407045200) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269899) (lf 107213927710748) (lf 9445615774628938547260) (lf 1269899)) (node (lf 1515577) (lf 1135032463510175844) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 136355549380728) (lf 16711868569) (lf 16711868569)) (node (lf 141304224768189) (lf 9445615746041636225032) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 7895918115861830975622) (lf 92368305651752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100905971869) (lf 1026904284635856920) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922204) (lf 1026937269984690260) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1157564759124410560) (lf 7674728318260832927758) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10671579287) (lf 878307492533633076) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 9298122869240100470812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 135802974158884) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 8781541973183208931348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539325) (lf 990906273405468708) (lf 1335435)) (node (lf 1071961176664227982) (lf 116557561462868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 1144024267790204968) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 7231763262812585050120) (lf 16443547861) (lf 16443547861))) (node (node (lf 1712271) (lf 1026906486276390940) (lf 8707800059272789360708) (lf 1712271)) (node (lf 12953526425) (lf 1135043458626453624) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 131953073061934) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345000124) (lf 8781650052977196253192) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268876937) (lf 107214464712756) (lf 10268876937) (lf 10268876937)) (node (lf 4228243487) (lf 6862945485923151052828) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 98415417786376) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 9445669792535699652622) (lf 3178765) (lf 3178765))) (node (node (lf 1581215) (lf 1135014320561684532) (lf 1581215) (lf 1581215)) (node (lf 13490495625) (lf 1080956280149180446) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368015970476) (lf 14765416540) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162439) (lf 882790193923653658) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 783709907374686232) (lf 122058407919676) (lf 10000343173)) (node (lf 33538661720085) (lf 1026938372113596502) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 109962841129006) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 84671522357256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46730922074117) (lf 783713205909569566) (lf 9445669823322025230406) (lf 46730922074117)) (node (lf 9224227824150620029082) (lf 6198817661073102192664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 1135039059573309492) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140204578824415) (lf 6936669404126758780942) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8043618171440365453450) (lf 16107536451) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575929) (lf 954857689472204828) (lf 4362575929) (lf 4362575929)) (node (lf 7449927719) (lf 936826793187762190) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 8117261028144852451348) (lf 3490073) (lf 3490073))) (node (node (lf 10773348927598900822020) (lf 131954483085370) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695883) (lf 837756398552432670) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017742) (lf 936856486645727300) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3539285) (lf 7305793443383040573466) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134610055) (lf 1035911486507892760) (lf 120960238452816) (lf 10134610055)) (node (lf 93696104730989123072213014) (lf 16107266144) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641470535) (lf 1116998272247857216) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034554964132026) (lf 1071931485487136776) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7822230220957885309074) (lf 1144021518340046878) (lf 8781650092559614853200) (lf 7822230220957885309074)) (node (lf 106115557187757) (lf 810731502253277208) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364451359) (lf 1135039060378615872) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590849) (lf 1152999578522648590) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 121506572230805) (lf 954870335063883822) (lf 121506572230805) (lf 121506572230805)) (node (lf 1859779) (lf 900822190524940316) (lf 1859779) (lf 1859779)) (node (lf 197918938923048) (lf 846775146571595802) (lf 197918938923048) (lf 197918938923048)) (node (lf 3211569) (lf 120956211920916) (lf 3211569) (lf 3211569))) (node (node (lf 8486285992611741450374) (lf 1026927930309902400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 109962706878504) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 1071965570347876403) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359079) (lf 8781587012478017601562) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 936856480001851428) (lf 286739)) (node (lf 3154436111) (lf 126457260105830) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 9297996775047603634216) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 999920071542030428) (lf 8389566549) (lf 8389566549))) (node (node (lf 17985404932) (lf 810733704162213916) (lf 9445624781828193304636) (lf 17985404932)) (node (lf 8120639541) (lf 1117019160754192486) (lf 8120639541) (lf 8120639541)) (node (lf 16711753881) (lf 1144050656337707128) (lf 16711753881) (lf 16711753881)) (node (lf 141304224719085) (lf 8781541966586139164680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 1035920282600914984) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9298023808194401697948) (lf 1135039057694261272) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6778806307) (lf 138554572243040) (lf 6778806307) (lf 6778806307)) (node (lf 3162371) (lf 8781532962685419290638) (lf 3162371) (lf 3162371))) (node (node (lf 10671546511) (lf 963869285632622644) (lf 10671546511) (lf 10671546511)) (node (lf 7896134315035445444742) (lf 8486529180390187106332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 200119438647402) (lf 135804450734116) (lf 200119438647402) (lf 200119438647402)) (node (lf 3375425) (lf 8707800032884510294036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3441023) (lf 1153035862406725668) (lf 1597603)) (node (lf 20401618984) (lf 1035944471856726100) (lf 20401618984) (lf 20401618984)) (node (lf 8043744303020015894674) (lf 1116985074618466344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 8190993954647226564616) (lf 1040503) (lf 1040503))) (node (node (lf 1812111379) (lf 131951865454620) (lf 8707854102468317904964) (lf 1812111379)) (node (lf 16711622809) (lf 1144052856904466556) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 900822192135553076) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 666610812592488462) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 107215270019136) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 7895963154052764991516) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 1062947927477813256) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293453) (lf 8707863079980758712334) (lf 3293453) (lf 3293453))) (node (node (lf 1581209) (lf 878307492936286266) (lf 1581209) (lf 1581209)) (node (lf 745551) (lf 1144008873956327454) (lf 745551) (lf 745551)) (node (lf 61030076833839) (lf 15972810803) (lf 61030076833839) (lf 61030076833839)) (node (lf 3244363) (lf 1071941381091786778) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 114362363281476) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 131955757768790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 837768498280611892) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523833435) (lf 7674539163777948139528) (lf 8523833435) (lf 8523833435))) (node (node (lf 83418980732527781374738436) (lf 109964250300446) (lf 9445723866517553774662) (lf 83418980732527781374738436)) (node (lf 35738222026805) (lf 900806797093486616) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 1026930678686318650) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099734106302) (lf 8117261024846317568014) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51129237069845) (lf 138550008963196) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248559295) (lf 6641611578635998052380) (lf 17248559295) (lf 17248559295)) (node (lf 127008828350631) (lf 1062927584633184270) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277083) (lf 846758097832935444) (lf 3277083) (lf 3277083))) (node (node (lf 6912548903) (lf 1135014320964337722) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 9297996769550045495326) (lf 1794187) (lf 1794187)) (node (lf 141303419363565) (lf 999906875724562483) (lf 141303419363565) (lf 141303419363565)) (node (lf 3490135) (lf 8707745992987516633114) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 131954482806808) (lf 140751448047696) (lf 13356032135)) (node (lf 1515671) (lf 138547794247776) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 138551888281724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019293) (lf 114358336749576) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 810740301231980584) (lf 9445804936808404729936) (lf 1237015)) (node (lf 139100906021045) (lf 7896044216647034552344) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 139651399532640) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 114358739402766) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14832607389) (lf 1026916381881040942) (lf 14832607389) (lf 14832607389)) (node (lf 11953940565910645915652) (lf 9150422815860589019164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 882790197346467866) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 7231970434992514236436) (lf 3391797) (lf 3391797))) (node (node (lf 2751766537) (lf 131954280783936) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1116987276863143976) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 990906279244038224) (lf 2007251) (lf 2007251)) (node (lf 3178861) (lf 8781641055673546145818) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1071964470836232228) (lf 1204357)) (node (lf 7449468943) (lf 136352864755832) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 9371810772940340330536) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 1071978769118249054) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014783430770703) (lf 878307490923020316) (lf 7674737355146901635140) (lf 1216014783430770703)) (node (lf 3825541145) (lf 1144040762276560998) (lf 3825541145) (lf 3825541145)) (node (lf 136353804779672) (lf 8412553062806469427246) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224653501) (lf 8707800026287440527368) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1261038683667218440) (lf 1116985075893731368) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564735) (lf 6641539521041959993372) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1135039062794535012) (lf 15504007331) (lf 15504007331)) (node (lf 3416479) (lf 8191246159524894654478) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 1026927929504596020) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614661) (lf 9150620974244193681436) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091627) (lf 135805524607012) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 8707854076080038838292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 702645114081869848) (lf 1071978764487606308) (lf 2483101701)) (node (lf 417827) (lf 1117009265149542484) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 9371972902526925963304) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 5682263782215928414216) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1134992877333479452) (lf 8781650085962545086532) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 6420169582758764707864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 8486340042399976734772) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 7305577264003856629774) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426501156891) (lf 117659288035414) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 1080956280014962716) (lf 12819325087) (lf 12819325087)) (node (lf 129757741859012) (lf 78068748419086) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244303) (lf 9445795893325266255886) (lf 3244303) (lf 3244303))) (node (node (lf 10699552943005363372067) (lf 963872584167505978) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1695949) (lf 783713203023888414) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 17180917879) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211601) (lf 120956614574106) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543626759) (lf 109964250251288) (lf 130855037943876) (lf 1543626759)) (node (lf 846777897163571348) (lf 1135024763170685014) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443416773) (lf 1135006073687605300) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 9127100424) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339658901) (lf 107212987695134) (lf 8781713137456840015942) (lf 99516339658901)) (node (lf 68723570860085) (lf 9297870665461944008728) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763637916) (lf 1035930175722487866) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105473) (lf 9529753614) (lf 2105473) (lf 2105473))) (node (node (lf 4093878293) (lf 810743599766863918) (lf 4093878293) (lf 4093878293)) (node (lf 1153027620231151800) (lf 8486285986010308657180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108012517094375590) (lf 1153019920428040206) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408159) (lf 990873288056274964) (lf 3408159) (lf 3408159))) (node (node (lf 11342766243) (lf 109964250579008) (lf 11342766243) (lf 11342766243)) (node (lf 14832771277) (lf 963857188119035934) (lf 14832771277) (lf 14832771277)) (node (lf 140753663541484) (lf 1071964470836232243) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342685) (lf 8117459189826991996954) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1188963496369373188) (lf 1135014318682636312) (lf 140752253354076) (lf 1188963496369373188)) (node (lf 1466519) (lf 139651063988320) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 1135023665873649748) (lf 14967038103) (lf 14967038103)) (node (lf 68727329366109) (lf 130851011411976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2080563219) (lf 864783496760524840) (lf 8781713150650979549278) (lf 2080563219)) (node (lf 106115557138605) (lf 9297996766251510611992) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144036915530023070) (lf 1144039663100477540) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358969537) (lf 130851414065166) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 17044242358287) (lf 131953073414190) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172896167502018) (lf 1026930676673052700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8255299691) (lf 1112503467505221658) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 7674728321559367811092) (lf 3359031) (lf 3359031))) (node (node (lf 335881) (lf 1135012668542779456) (lf 335881) (lf 335881)) (node (lf 7449731087) (lf 8412499016312405999656) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 1112511167710609488) (lf 2056419) (lf 2056419)) (node (lf 3309933) (lf 12616957988) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 999907975236206628) (lf 1204359)) (node (lf 130854635823270) (lf 139651399639166) (lf 130854635823270) (lf 130854635823270)) (node (lf 16174948553) (lf 1035937876733116456) (lf 16174948553) (lf 16174948553)) (node (lf 16712114357) (lf 1112519965682810988) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892837519) (lf 954870333855924252) (lf 8781541999571487998020) (lf 13892837519)) (node (lf 12416622761) (lf 138554572824700) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 1026930677881012270) (lf 6241869907) (lf 6241869907)) (node (lf 139104664395965) (lf 8707854069482969071624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253527) (lf 1144006673658003496) (lf 1253527) (lf 1253527)) (node (lf 8523358271) (lf 8486213928416270598172) (lf 8523358271) (lf 8523358271)) (node (lf 6778806341) (lf 1144052859924365436) (lf 6778806341) (lf 6778806341)) (node (lf 3178761) (lf 8117504219226196017166) (lf 3178761) (lf 3178761))) (node (node (lf 1302685) (lf 131954483036212) (lf 1302685) (lf 1302685)) (node (lf 114912455614601) (lf 1144046257217454108) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057627309) (lf 13959299123) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227973) (lf 8781650059574266019860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 565253) (lf 756688309610414104) (lf 107764756545596) (lf 565253)) (node (lf 1466531) (lf 1144030862913814612) (lf 1466531) (lf 1466531)) (node (lf 12544200348022960848916) (lf 1144046258022760488) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515448) (lf 7305577260705321746440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944596496403) (lf 756691608145297438) (lf 8117504250012521594950) (lf 15944596496403)) (node (lf 138001394393243) (lf 702645111196188696) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 1144024268595511348) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985951) (lf 8707529813608332689422) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 120409073901723) (lf 125357413204068) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 810742501396086812) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 882803942785318926) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 6936669407425293664276) (lf 3277077) (lf 3277077))) (node (node (lf 55528894275589) (lf 1026922978950807610) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679499) (lf 9150395795362336374814) (lf 1679499) (lf 1679499)) (node (lf 140203907735759) (lf 891820483057057843) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342673) (lf 7305757414586021543962) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9597689991) (lf 83572212629528) (lf 122059079008326) (lf 9597689991)) (node (lf 1098981675319574676) (lf 125353654517856) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 1135009372222488634) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816731) (lf 936823494652755976) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136348821) (lf 1116999920575774750) (lf 8707854109065387671632) (lf 117110136348821)) (node (lf 68723839311901) (lf 131952939302936) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690034719) (lf 1144024269400817728) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023808609) (lf 990869989521391630) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10537361557) (lf 878307492130979886) (lf 10537361557) (lf 10537361557)) (node (lf 811075) (lf 810733701276532764) (lf 811075) (lf 811075)) (node (lf 6913040425) (lf 1112503467102568468) (lf 6913040425) (lf 6913040425)) (node (lf 3227941) (lf 103364025614356) (lf 3227941) (lf 3227941))) (node (node (lf 11745419427) (lf 963877535526600768) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 1035914782559698974) (lf 15906611405) (lf 15906611405)) (node (lf 140753663525072) (lf 936857582130823238) (lf 140753663525072) (lf 140753663525072)) (node (lf 3440993) (lf 9445624763136495632410) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490135177) (lf 878288799225069596) (lf 140753327095916) (lf 13490135177)) (node (lf 1368215) (lf 131956697751652) (lf 1368215) (lf 1368215)) (node (lf 16711868629) (lf 16107536480) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792889672658288700) (lf 7305793433487435923464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671546515) (lf 954855489308098600) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 1144024266716463128) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 136355549610104) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224686273) (lf 8117414147233648443406) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 52231030431759) (lf 1135002772938129454) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412670172895966150788) (lf 8412670146501176623132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 1466404) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 7674737328758622568468) (lf 3506487) (lf 3506487))) (node (node (lf 101166412513416) (lf 116561655455828) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027448463) (lf 9371729708147047514152) (lf 14027448463) (lf 14027448463)) (node (lf 1859763) (lf 1071971068510322768) (lf 1859763) (lf 1859763)) (node (lf 3285391) (lf 14764703780) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p31995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c2fb855491cb0f3c1e38087010a13c40ce88e50dc6289c50188d491cb28fc4728a03819246524b9c029077e00541bf853f004a090c074826d04d609a404385570ab20eac2fb82cb12e6217c371886b13a221e24b9c029077e00541bf828b0c6603d45018a2b14be185c064891f12e629f2501c1bd1cb638e429280c91466174473249dd804a005412180e913b221444f280c9037a38e24b0c2a904d618d44b088ee938314442ab497384da09ac134828b0466021c4e88a630dd2045c54987410caa1c7416586cf0eee27042e0831912e6073413349d18b7615624b0c9d5140e1ba43718a1b1426287c32a86cf0b8208a44b0496590461dba47fc6610da11c660e781cd145e25948d38a3283db0a2c11981f303da447c128453d8e3a1ddc13342878c6a14f432382a904d623bc143848313ba290c37486e314ae293c52d86550d9e170438c42878c6a14f4323828711fe281c31a8647055e124c154826f04d6274431a86470552275431a864704d61b8c50182af10a91f9e41587e6940703c450f86550da213bc46649d1810e02148bc80f113a227dc47086e3033a13bc55649d18dd227524c7ca3b0dd22762481c9a50dd2261229ec61f0a7a187c00a861b0c3a186447783cf077e00944818483090e13440748a0713fe263c0de8a0a931f21540648f57097e286a48bc8790db621d2487c027003a1b3c36885c10b7611dc8c849038c3618642f5863511de291c52b8a430dd21b6c4ee8a4f14b60ccc2af86cf0b76292a143c287091223fe23f8a028e3308a44b442878e320a1c511848313fd1c66151853d931e120c4c44287804a005415182af01d20aa4477801d0c2e14f4318890f01920a1c241808303ee3492143c233050e277438c890290b71dbc38b8743022514f6154826d04d623bc04288ff10b62774481853d039a25a411385bd149d216e154848313aa120c47788ff10b6243c0648617050e09b431a89170bee155450386e912ee19542dd8a9c92ef1ba4371891f0cb62ab247fc85b11fd245e1358269010e0b2c477885b121e032430b828704da021448b891f137614f453381cd12d616f4113491f84661b8c4e8871982260b3c3a3824f0e321dca48bc26b04d2021c165863511de1b3c2dd85c5138a25dc0e6853c921f0abc154826b0c6a214443388fb90be45e4371886b10f219542dd86ce90b7073c42d853d11f6240e1358269010e26dc16586610cb6296c36e8a5691ff292c2418a0e91f709ac13480870906281c4d886e30596198450f485b8552277424189d48a7b185c11982af0c860aa414383bf0052005418c82cf04ce1ddc38e876d049e093406481bd10b6210c431848306f245e42d0853c91df021c48b86351226241c8d488f722f61b8c30c891f0c8e1954134826b050e0abc15186d10d9e0b2c41f88ef09ba17042dd88f3046623b448783190c62074c47d890308fe13bc47f88bf019203c48d5c113223b099c88e874091f718c407a82670efe1c643e7910711fe122447d51a9920e244c31a8087004e007415486470bd617c4301861b0c32187430f890b123623fc47786db0466247c19986d10d9e0b2c26e85c10b7623cc48781e70c9a18c4286828501de11dc48191238846448c88351a783c616f42ac51a58e8a20543c951a38c32191a8d0d1990da1467e2fd8284a33b009400e84770322041a8cdc6550c0146661e783c7034a13ca8cbc62904b9465604380851c42390c0bd8e36a32704ac041519183ce0a128c7c6e914cd463638c8746a3172a948b389c8a31313bc0ce5187890a461653583cf078e27cc8a586e90c6e46128b8c23d22e1461655286550d9a1b3c19f84f2a30708f431b86610c01460649e81bd124945fe11d825884bb08ec12e517d88fe13ca8bdc91b11ee1ba4483517990be21d43748850a2ef049c0415175864245ce32682b5846a0ad28b8c661220545be042916d825602aa8b5c82b0f91088e32a86ce8443088413c82228e7f1ffc39f5169895a050a12bc23b04ad1ab635685eb0d51459e11e865b059145962fb8534a2c708f416151618c461aaa8afc63903c2145c2aa45378a6e17b429e515d99ca346c36e8d1ca2b73ca40ad8f00a2b305b422f84d2a2af189c2995155855607fa3f5c475071d159e3d185670e2b1c543f547f38fe61e7e406879ea2a70a940ff915184f20d5a237c63308dd1d8e3b1914f902a1dea8a6c3630721452e5548a6b0dc627ca666c31b06420ca466641fd83fa09b4100514983c614442aa4941928215844745147807a4516045914384564506394881d0ecd44fe1ac852500720db2389c08b0e561c4c3cf836ca27b14942c6513b899644e639691378ffe1f4a89ac03703e601e2899c57b07a544c609080e28ec31f6c3b0512f8ba215ec2d2512d842e0252895c4b307a5443e01e910f011544a602a8078a24f01140f8852b0389449623591238bce1f2c890c823100d1e9e40d87a6a23f099c3b6911d90561dda889c02f0032444a88dc05b01294466393873390361cca88bc81b0e9544563a6881d0e69444e1ea837aa2231fdc3ed872ea21f0714886c72b0ebf20343af510b84c609941a55109897e183c33f47e18fc61f82883c42308d5441631c81dd0509440e19c82caa2030ce433082c6a1ff102c05050fd83c6156a68ccd190abe30ea87dc1dd0aa903f623d80fd0931) (ReplayFast.packedGroup 6 0x26d61df8029002a16642e8837f075526160f688ef039e26144598a6b010e009400a89b5035a27cc3748aa50caa27640b986a708b603a24ecc309129526d60d6914a834306844da498590e22684145814901822614125876f0e2e1d0c08980f501e2294c46e81a7136b452c435c33f10d5092e166828b0466092c12781bd0c22252c5408aa50b4208124c2c8b31342021c4c282e105aa462a4c2c8b31342021c012801510e2038c06082f99e7e054c7b941cf83da021c4c288b3136a073c17c8172839f26d40f689851166073c11d83cf077e05bc268862504bd26d60f68985116605b40f68985116605ac0d689b493ab189435349b594d627cc8a586e9154a189432a86a693331c6c3cb4985839e009400a8149130a263e09280e4930b05240e783cf077e134c0f681cf146e26142608a6a930b07b450b81cf146e08ec013801d130a21c41508485023e263c0d2918722962a6431b833f0b7617048c8498f94a629ac1e783c7010e237427984e31f2a052c7f5498581863d9a17cc2f9060e27cc4bbcaa512e71ba45354961a34a045a48bc8150e89240e19682c2839f07b40e788fb94a611f450b486b810e02140819188839f07b454c81ed14d618ac11d88ef039e0a744358aa90db62a9417d825890f302f4089486b8666219c17b894a90cf0a741ab41cf88ca29ac11d89f3229646143748aa5039e21c438cc48b142d073e2e0897b063616ec54781cf0caa11941488633010e042407a84970e32045c3a0871d0eee440c133823513911c660428073050f107c05541ed83da0abc143848913110a1e15781ed050e18d447789910e32186c32382a9130a240c371899d1352166432a86a311ca1a9238cc2af132211940148025079e10bc31a83d1004e265438c864704d209ac154898512061b8c4ce89a90caa180436785bb0a351c6631a85eb0c32240c4d286db133a26a419986cf0b76157c4cc466d8c6a186c4e0826d0c8d0abe31a861f0546191a0f6c63503da191c30d861d0c32180c2f588ef050e0abc3368719147628ac36d8a33147e0ccc36785bb0abe28ba38cc8ef050e18d40f686470c06186c30c861d004e19b415785f10bd6119400e8719150a1b6c53e8a8906661b3c36885bb0b8246640f3919d05091c661df83cf09a2119431a8719091e286c36d8a1f0666468238cc1bd0516090c012801501d21c6448b83330d9e21ac2af85bb10cd1c66119863301ea03241288f570eda13fc38e89728cdb0efc1e784d1005200541bf828b048608cc3198025144e297c5378423037a281c24780e910be03241288f571ea21db4336851f10090abe1458233055e1c645138a5f14de06f416e824d0ede1c5c3a18a07091e45e407a88518192044a38cc2af05161ba44c78a85037a1c648bc848f14351c6611980f50192216c128446d90461d0a157c3bf079e134400a8243004a27644f089e513ee06f425f89d5091e03a48bc80c91ead07b6477828b04860a1c3198635004a0054134826b0552190c1578961091203a438c846d13b227844288617019203d443c89ad03da27ec47d86550da2137488387c98f921c7448fc741022523ee4ec89e1079e0efc26889f7097e3d9a0f6c633064a07b243cc0870596196c33089f70db627ea236c465005200941e7842f04d609a4319887901ea11b451386170192247c2fb88fb1376196c8c18a6f0dba29d247dc6170c6623ea48fc087059626ec47dc31903d9201638e88050bcd11b607a826d04d609a4145863308ca021c37188fb08da0b2c48f8a33147e16ec501491f81ea18cc30b80c90226247c3a086d10e3a13744b9c7c9220d11b607a86330bee26d42ab842301920e04089846d22d61d0247dc6e3005200941e7842f051623ec2fb89b50c2e03244b9918312ed26d64c78655147d25ce374828b0466185c0648113123e1d0432a871d152627343bb81cf144523ee1e380290dc600941e7842f05160f4404380270596180428d88fb09e61b4450948fb8dd2090c47d89cd131e0c6430b80c903d923ee1e783bf11f61a9c0cf84d291f7239435185a1033e0c2a472c3cf077e26d243cc029004a0f3c21783d1077e009c8bc885f11f621e238cc28708ca00a401283cf12c2122421782af0c860aa413488ef051618d41e883c7077e009c00e88e5072a25cc38c917910be21e6371886b10f21954300851b0b321a8c35289b582de134a38cc26b04d20a2c1198633010e03d44ee8a270e32263c3718117147e1d0432a871d05961ddc4da8a238632099a4eec0f5046618cc04384230c2e032408a87410e861c7438b87c90ede1f14883824f08820b3416784ff22c626ea4b9c63313b2278442884230c2e032407a81150e821d0c38e87170f921f1488384ff088123964b08489055e190c154826f04da09ac13488ef051608cc1438635010e25cc47283a10aae17dc16589dd13b221444f28617019203d40de811504a2283e4b2874293bb009400a824301d20a2c23283cf078e021c04288fb01ea27744e884f1033a283c3718a13947e185c064891e941f0f3c23283c709e2289c52f8a7511aa03240de84e91eb127761458233022e28cc53e87430c2e03240de87170ede09424b9c9c10a220e6429c48e588ca00a401283cf085e005412180e904de09ac13489dd12e623ec4728a030a9a16ec3008655231e2a72501c26d04d6)) (q (ReplayFast.packedGroup 6 0xaae0d089b513c2082432a81cf13b20aac19f86a906170c2c2ce8204934318842cc86a2855723744d082090c6e29ac0d083cf078e0efc04388b3138a06c4155812b03fe09d413c82cb0da226b4279848109a6440c51b49e1834226d40e782e906020bec4f089c893f7076410e49e1936a26844598087138a06bc43880c11e7a04c40d388dc938b009400a81ec844f0cf42e081d9044d26b64e489ad0dd626ea0e7c1cf0342096611d829f0c4a09624e0c16d09a5073e0d081cf136b18d415691a293530cf42e449a594ce2a6437589ec8edf09e413581fe839f06840e781fd0256020424c42098ede452a0e7c1a10c46073c26786a70d5a17cc32a820913521dbc152835704f207ea477ca670dbe2a82104c8ef0341073e311808722ce06840e782090caa1a944d289a9953216744a549a58c6e23ba104c1a10412452c47bc63511df0ab4323420983420a9410488bb8c6a191a104c2a5079e0f1c0438a6b139226844598aa905aa0d5c19888dd09ee13940988fc283db049407141cf8c4607b435386ad0caa073a0f6c1a10c4607b4152808722ce082432a8689117623dc4d289bb05aa23ba4d2c6df040e254a104c62303da1a9410481ce91ef264436f89a8839f073c36f8a2e84130684152833306ad07b63b786550d4a07b40e7ca670b3a24e20d0c1cf034208243b7865511ee241c53386370ac2158c5318f3b14bd2676312825c91ef06843758209039e1dbc4f6865511ed253e0c1890f84ce453c3ac476f93c23dca104c1af0411073e10481a104961dbc52d8d25054e0ccc4a781a5121e073a4a7c3330c6e0a9c08f894123321b4436985fb151e0a124a0c3bf00520054240848506f1243e31b83cf078e17ac2f886d1121e13ca3bac3390d511c6e38d8774849f08cc12749358c6e195436649139022240e41187c490bf23ec08a477784760bec14e862504b51c7638e878305691c5e31c89c08d53021c143c23d0cc20b2a104c1a104120a1c483885f12720a643bb8a430d52296c54e896b039a080c5378605049618b416682f705fa0b9c38b88a3137608cc0608321223e093a354c9390eee217c4838025002a1954533859d0d521a8c4da89a50c42264445180e314be03040de8a528eef349453a89e10eee299a143c20903421b9436f89fb12060a1c556895305fe28ba481c91b11d2244c3bbc2ff0b3a1ab2143c9fb06660684372862d010e0a64481894f14b621d454e897f039a24941438935022e1d0438e877704ce0c844e6823d05ce0b0a49ac087046208cc11a8717139a0bdc1614287810a01cc1438a1a924b03d40788a5710d62382481c9fb0412021c32a8925128a0bfc48186ad14461a9c0b989c50b4218944578a7d133a0b540de8a4a924b27ec19986370caa1b3c10481a10c7a16ec49284950c461a9c17f8940924b27ec19986370caa1b3c2dd82090342021400e801510d624d4492862308fa1a8c04185d1015524d6199863704760a744874925804a005407489250d5a16744a04925810e269417482ff126a221449488c3124a440e06584c102623d1a4fdc1a10dd61b7c104863d049624b44f689fb0b3a195435486a30612188c24a886b03613dce4fd86eb14e93d7e3c98f3f902a204a47bc8f70c6e15842b189e913ca3cee2dd85110aaa09e43674a4381ea03c4521886b11a934965568a750db229ba556c6e50dbe2ab254ec085147d2a3e013801d0b7617040f34a5b94ce1b9454e48bb91461b7c45d4a53810e3d5c0a98f3a9497021c80581531f49288e01280150caa1a9c311862501d127de31086a691df0d5c19888d502623ec2104c1a111de0efc1e784d109a626940d68209144624e2104c6eb03da24b434d8208934b0c0418489a4930b045c47dd18d102d097e11d825e91df068422a845108a627dc0b788ef0d1a292c0d889e1130a1bac47b89ed13f618dc19f86cf0b7623ea4c2c1a113c2241c53a8637067e299c36785bb1309278636f86e113c1293e20f85de9497068417f834d12721b7c4a289530c6e1b3c2dd8940947f17041104903810e08f44814a338caa1a924fbc9f7040624e2511ca1714cd27de1e783bf0dca1b7c0f689f71446052426b808722ce28bc32a86a5040623a44218929128a249406082d50b3246047a74a2f9542285c4a949f784760a7412d41ed93ee07b2511ca13099e22bc4428a178b3a081a509c203129d27de36f86eb13f624b44f686550b3a1a924dac2fb060a269649686eb127126162b08a6291f715844f448ef839e1dbe48386e512351c5e4c886e51349092e0f68a6f0dce27820f6c6e50dd627da0e7c5610ac6073c3728a5f136a298a0e7ca85136a2a4a0d0c8ef03da073c4d08985049606a453588710342032451b84cf0e2d1c663a485050e361f920d0ca6b03421c5e55286e9035a27ca0d0c87102de0a2c11984cf146e125430b81a111ba03c408987430e2e1dbc12881bd12962a042d082088497261447781ed039e268414583cf077e22cc50984d309ae1c6443880c1142e092c3b787170e86044c07a88fa942f2684060808722ce272416a8f5e8e3326141df83cf09a607b438c4a13804a005422a80ea936b144429c498583da26144da8485142d277631085990a6617dc35149b5930a04ac0f68a6b078e00a400e81af13e6452c8c286e915322a942dd83950e3212444da82051295) (ReplayFast.packedGroup 6 0x10c41b9847f08b2115c531854d0aa2299c30086bd14d61c1c38586690d0e16f40a6915b1e5e3ca4266858f13f61f520a6c6bd077e028c87f8189033e0532535c34f06aa0a12533c3b9077e20a6120823f0061053633486d70d0e196c0a646b9a222163a0a6ca671c1e141c7ca8e9d21223fac3ee814d14b620ac5be8ccd10521ae2533ca671f3a3a940ac81f703fa2caa533c58f0fea1fdc3ff87db0fa61cbc266808b02b200d47214a63a1e643dc7cf803b02b20224398878d0fae13343348679212a0d4c2ec870c831f0ee41db8399071e18ec1c883db14c63cc487990f7031e07740518ea70bb207dc610418f9c2e0efc1db8a67093219140c780a10146083452d8ea694cf04947cf803b02b206a40448b750e5e12fc3ed87f70b1d298e1dc83b707320e3c23c84730c760e441ed83bf0a9a15445318241047e38347098031009636446b0852702b227fa531c3bf14ce29ac322864114c60a143008f29069e29d43848687040e31b253acf2f077a0eec37d8667057a3c04103867918dd29ae24c812d02560a141a7870b0b7a02ac0c790fe94cf1af43618601050a1904096849894c70ef41df83b70c8a0a14361821b21fe172c1de83bb0df6191432082850c020cdc3334a5b806a07dc8a24a5783d208ba517c3e720a5288e1f383dd20a6295c1ee83e507d60ef41dd83b7144628bc2e786c109ee172c04e84751e09295e1ef83dd07ca0f9c1f583bb076e292c5298f0914364262529c3e507d60eec1db85031e22286c8504a4ba172140c8564a438c8a125251bc7db0ed128be1f283e908ea427a511c3dd07d20fac1dd83b709e613c436081951e1d286e23a8a13832a13ca3a3c03f0e8d281e02583db08be0de20c7c18f03260a124ffc03b011e44442c649fb8fb61fda27ac4f9078613d24f9c3c5079a13ca4f4c5bf0b720f4a47fc637067223fa368c6370da1278602483a706f9277615681fe92ef08ec06b82a104b523b604382c3847a0b0a125c8ed049625da4e8c26f04d606724dbc27f04f206723d9c7b3076926c63ce87b6934b00fc4cec08b1313104c4bdc7310f1a1efa161c337058525ce15780e285570214155496b81161cac03c8723901a1c8a4b4c21d03c6171a4adc81d0fe1009e36b802692af1bd424b4925892e124c37a891b8c3a23da15bc23502620ada483c235056d23ce415882891db092c4f948c7894a05ec09a4855815e04d2423c745011520fe044800302691e7640e879c8f2f04d43c1d1170e4d1d1e3a380888ee31154269474786d61d16398878d0f49089e11381a1153a1d1c3ba8925107e256c476823505a61934148834b12461e4c3c78797102a20ac3cc87710e8a1e0c3f282b710aa222409888c710d625a40d1884701ea052c08948558eea2a744ad823510aa23cc0cf88c691e705dc0bd80850352211c4b581170a1201cc45fc40f015521560428f03060606a40cf8957108e231c308824d01e207bc08b483f845223cc169864d10aa22fc4838131110206a441f829306961c743c74907810e3eea42ac3cf077e067c26b8881120e130c83b4747923608a44bf46478f2e1e644134227844e021420f80810155089e3a382270c6e0ab4323861d002a0abc012897322de03a44ff8855131203247b64973815207f24a5c8150ee11d1e3a3841f1296281a3a3c2270c6e0ab4323861d0c060abc3ba808522de02ac03980810e8e26c416989a48e8f21543a3894b8dd2286a3a3c2931486045c3a387e30ee6289c4c888138192093a113c7751026272455282d30c9a25cc113487190561e0a113c0851df20214113897b0eea272449282b5042e1e144a5908110461e441a5829310e245bc465c5d10409204e3ba8085044e24944ce88cb083e204c50d49a5859a284a409c2950c5a181431f8813102a1e4c1a582cd05a6080c494492586320c6c4ad48cb933a0a543ba808522de02ac0398081134a204c40b88150fc61e4c3a388cb109a21d418c82d30695232e3ba811701ea442c49280f105a626dc43588ca934b18b431f8605143526761a1824a931f076410e826b03f5253e0a98f4091df07742ab48e5804a00544c742ab865e27ea104c0c1039f216c12740278342009c0e789b51349073e01381a1054a073c0fd42018c6a468a0e7c3d1078e09e414081d903ba172411188ef23462a62013c1a104120a9401385dd01520802013c1cf0412068415283d1079e0f1c014802705561a2c34e859903f609d413c828103b207742e6851b0da2180423881a709e50aae0e7820906020ba40d082a505560f441e385df069a02a40ff81cb050207640ee85cd0caa1b4426e841f035e069c4d8889910aa2334185c235064604c4316829b01e2253a104c2ab034226d40e7820911ca09e419f899d061618dc1e783c70b76274449a89d988ea13ca4cec307036245544a0c12b036123960d089b50412195431b82ab039e0f441e783bf0052009c01286cf0b762394185829f13c210bc225899c861726d410487750caa27a418548e5834226d410486550c6e1b3c2dd82ab039e21ac4f481b10902250447289dd13b127a60b789a113b1278632a8637047618944f086010b32146a4f0c6550c6e08ec31283070c021a8c28d84d308a214da4ecc9d90dd627942ae89e893b3297c2ae8a62935b0ea40ff46a9888e1802155c1a1136a073c15583051295))) (q (q (ReplayFast.packedGroup 6 0x5240b68163086237b47bf8de91fa937b625383e307d60fa46f68f191e363b2c75b8673011a3c743938aa1103605d47814ded87d20ebc6f686731f0a3f6c6f4c08d007602bc393872b103620343a5873d1bd137b61f18195014613741d78ded011a00d4393872b103620343a5873d1f3a37ac7c48e131fbd3e761d78f871fba384e0578de982720b5c068490f87b6243c7098de92185384e1d883e721a2384c84d490f87b60ec448790c3212e384e01f8a8e9bd3425c01f83b1151f453c045490f87d20fac1ed83e3121e3c6486b909d032a028c01f8deb1d1a022c86c872f06921f6c3b48a8f045d243e1f483eb0776292c33483e30ce6243c78d8f1d15421b040cf81a709e213546f3c47f0e0d243e525867307d213741dd83bf0cd20f8c0ca80a31bda00d4487808b02920b7c0a881570e5e13543ed8769045a0834050801f0286384a487c3e307d213745258673032a37b4046872f0fb61da4487822f03de3e746f59024921f0ec4046872f0fb61fdc394881d0e421c9c40d874b0e621e343df83e3032a292c33984dd07b60efc334834705a60d146f380a1009a243c6f59154921f00d448781eb00f1379e046872710361d2c398878d0f7e1cbc3ed8769032a13741f1820d045607ac4878deb20c9243e1f483eb07760ebc6f38de901ee3f7420c8163121d456e1b08049074e0dea8acc7c5218a0fcc86047c587d20f9c869446d88da1f128aad13d2141453e39787db0fee44f2525ca4b2081452e2538deb146613da87bc02d07a53af636584f69497292c75e80a920c22a6473650958d82172a848c87f034e225a847c2071695422e30c86aa9d7b0ec48618ebd14360dcc0a88157007e42fc7ea8f7f212e12b41ed9158a103196c1624fc386ce18027cece8f03de408a781c74b1e053dce27f84ca9e770a941ab4f03875e2152780c1511fb13af61d8818f218539f63c687309497292c1f58eec9c5f11442694a4b94960f9c0ca905e9c2711547a14a4b87d60fa41f383e31496384c78d8f191e2e3c7477e8deb1e2a0ec41b94e139c26422c0518a991cf9384e1f48a4b07ce0f8c1d880a31c263a346f683731d11384e54c90609c1b129c27b4ded9d163a3c7488deb894e2a826b0c5030831353631186a496f307dc1174a4b8762292c2c787f70fb61cbc1f58b791dfa286c046837302a200ec0a48f151d963adc0438d4a96f30ec4525858f0fee1f6c397808516f2028c73e8a1b011a0dcc0a8803b02923a247268e3f1a9702dc8b44b7994962a6601a8a1a94970fac78c908b069202141f18a4b103a1d9c116822f041a028402f8e8d151f07bc8104a4b8146292a529c0b70966050a525c7290fe20ec42c78e8d144700d40454a1b87621f5227dc63b0c6e13ea487c3ad09ae13540a684310e8d20fe31d863709e1159e13a85ff0aa906ee2b3836c811302243938729103620743a58721026a002403c414d829a20fc1ed8a1b03760fa41f583bb07720edc5258a991a96353423a8399144613cc278838d00de01b40cb890f0b760a14096819f09262de422c814b1d75292e0a6883f037601ac511c3b9076e35820a6c83f07b6286c0dd814d14460f9c1f5840f1e520e642ef80a318de3a7241fca1b0376288c1f383e907d60ec41d7840f20a620fc0358eea907f0f841dd83b9076e11d427984f1072a05d40c88195031a065c31b8a991e1a34fc76486c70a9a1544142812d14961804223842f01723ad476c814b0a4e20fc2c64a4b88a6190c24a4a1b8376053451183e707d20fac20784bb0a06286c5298a4a9437286c5474d6187321faa50dca1b0732028c2ef8ea918df07dc0fe8c2094370eec1db8a1a951f0eec1dc83b71e723ccc23a839909e613c41c6818d0b763b540a9819f16f106ee0a68a2307ca0f9c1f483b1075a0eec1db8a8f18de140c86c90db1bda43546f5819509ee13cc1b986cb08ee423c6b0804d00be01a47488285006a04b41a881b1029205840b580891fbe3e243938729015e206c40e89ff0e1e1c840088079037640926b0c3bf076e0284051820d14b63a42637ca8f029a288c1f283e707620efc1db8c6f213a426c85081951ac20284051820d1cfe00d4045872f0fb61fdc3b4858f0dd208b26b0c04d00be39fc01a808b0e522074390807903de4032666c03500f12a3e0a683e507d63c1478e83db0a063c520a6c14d151e0f941f483eb199a418a692c1a9093133361db83bb0d8213dc0ca8eec98df0f6c1f2905c8e9f1ffc3a7490f832a063476740f7826e04e407b890f03092a8636084f6951f053451183e907d62a3c5504b758092020a343c6870d261802556c06507364532554c1f1228d2a861dd83b708ea13cc27886c1032a2a6678783db1e552a3e1f483eb081e0eec1dc83b709760f8423a839909e20e341c786370d821b140f2806b00da3554142812d14c7191424b4a2f83c6087a41fc7ef0fee206c3ed874b0e5e20fa3eac6b90115053651183e507ce0fa41f583b1075e103c51783db029a007c009804d20be0e64032806b1c5e3cbc79480350faa298c0a481591d7a29d60928a6788b20392531c3b901121cbc39887db0f1a1fdc3eb858b099a1474218837c8fab00d41ed8f2909860224394881d0e420e460fb8078829b053482f43738cf2056c0c7c58f222202320a6c3db07720edc1cc838f072218ec2398479031e) (ReplayFast.packedGroup 6 0x18b431f46b78c5e1ada359c62f0d651aee31786ba8d6b18bc35a438986b60e221c1c35b07050e1e1ad8386849b08cc1264251846609421c2c35b07091d2e0af874a8f8b08f484047999bea1e361f287c48e931e643a4477f902a1dfa3aec8150eb91cee3c6873a8f9f1f8c3e747538fc61d4a0dbc803036d1f0641188068f63208c410478590461e123aac82b0ea91e2e3ed878a8023203400847ab901a1eaa3bdc81b0ef51c3e40d870e8f5f206c3fd47ad90361f622f3c80b0bcd1dfe40485e68af31fb42bc44258f8210921dac7b107691df63d783b48ef71eb41da42678efe099a3bcc77d04cd1d763bd82668e231de413341b78eba06da008c71100211c3e3878010a2370fc488d516980920dea4f0c36113c123be31c88ee844718dc1115149810e45a287fc6392291051604381448283021c0a04147810e051a1cac36307290e361b1838ca1fb021487f40a1810a0282366c6370d990b2e11e82ca859308f416446d58c6e1b52367c6370d9d050e0438142885f0d94217437986c20de2369c6370da502ee12080ba84b708ec12d45578c72155a87dc63921f9156e31c855a8aa718e42a945f58c7243ea2aac6390aa9156631c855887270d8c1c9438f86c60e3a28dc3670a350dde1b0837686ff0d841bf437d86c20df21bdc36106f506e611f81b888f718ec23d45678bea159a8c0c6fb1369068636b81a0a2f710c42694797829602bc3cb808ea2b31e74390512188060f4a701c4ab1c05281e1b18399140d38be1ed8e2ea20310044ec474b810a1d2a845c3b70786134a400c7db1001421e29385929fd701241ed836108a20e9c1bc4f9d807e14b4389406380c2018c1424f878a3a164a781c407094e13ca3f9c7f30b191c963c687249e0300ec01e8f4e9d2718843524e418cf2132a703c0551999381613385e722421de2153c29d054e038a701c4a90c0137d68ac83ed07de439a3c0c2670f321e0240ec70921161c2a3a6c81d0e9937ce1b083d506f137ae0fb807a9a971c84394c81d0e5131061b283d296f34214338908694a700d47804a4b847a44023ffc9e313fa1b7c4fa47d38fa61ffc3d0476b894e134a3b4c34909f51d8e0a8815b1fd51d2e0c48d4a8e7b197c36847318cf2163a27dc03503ee022c226d141045d022601a8088858f310461886df188907ae8a0822c81ef081c64440cd847a0cdc16340ad847a0b1a03ec07d07ca410c03e83f107ca3bbc03e83ed07ca02b40ca9068815b01f4066808507da0f9405180ad029207ac07b815102ae393c6a58e4083d707ac0ad90dc83d705240a8815702b6294a07bc149010a03dc0a881571fc6352c7c640f7810a11341f18deb03d603da226c14902a2055c7f28d4b1f1d07ae3398a98831f1e343b540f7829205440ab8a4a815b028c03e83e5019a0fb41d880ad1d2a3a5c07b83731d2503de1f180a3076237ac74d8673031d02b6056808d16f21cba056c0a300fa0f940668085076202b407b8e9306e63a5a07bc07d006a0234394881d0e423c02056c34907da0f941f180ad1d2a37ac74d40ad868a0d1c1a183ed07ca11348728a99006a023433482d30e4e1ca4395881b103a20343a587210e7a03dc7f18163095a13548b481b1086202b405b8109019e3e3207bc3e507da37d46f9805507e20ebc07b813903d602bc03a8f031f19113602a8345068e0d241f883ed07ca0f8c1d783ad094e37ac27d90ed1c0e380c7028a99006a023433482d30e621c9c394844d0f1a206c40e90ab0f4a1d2c390836b00f210c40f584d501ee058c7f440cd810a0fbc1f683e5076243ac873819506e64384066814902a2055c3b140cd87620f941f790eb07da439c0ca80a31d3200d4045872f0fb61cac406873d0e522074390872710361d2c3b48a9906e6438404280cd045e07bc8164f43884e1802066c3ed07de0f9402a8dfb1bfe0fc41d78343068e0b4c1a282dd019a03dc09c81eb015e01d47c88f03821205b40d840cd9fce058c8b481b10ec602b408480cc9e0307dc8944807900e179a529cfe114a63e2a3adc7e30eb5292e7c98d4b1fd11d8e7f38d4b1f210866133876304311fc601f85250e2501f603e904088bb1fc440e87b6889b0f6c226407d94961174781407b80fa000403d490f841a296a22ecf87121e292c7ce845d1e320fd4868445d87ae19a4339845d1e0205240a8815709ae136c256845f1e853c068c083d707c63c041fa8f1d0ba645e2780cf17011a1ca4054881d1d161c8401a87f7809e0e4222ed17b095a1174780815107ea3b2a22ec45d07ea1fdc7825181a3020fd41f98f1aa3033c5c1fb90d2a2f70f5c26b84d1029210c41d6917b07ea1d1c782517b875a1d1c84d444d86c211342685179874610827c4c45109a111763fb909a889b11742268dec9f0f3e74525890f20c219a41eb84a709a211441eb8669094e135c0cf84a707ae19a426b867302da05241d88f87214245e47c44f8787c60ec45508f8722f60fdc8bc8f04a2f70ec484f91798a4a27fa8b7c80d0e793e1e75b83f71f0d455679f87de8f9b20543e6514f83b2087a7cec0a7121d0b1611e82c48fef023439787db0fee0ec489e4f039e0641825bcc7db0ed22de2781c67920b9384e25384d69bdb0f4c6f4c5830b021802487c3b1121e41741b99060921f292c4878de920b60f9c82f4de98cd20ebc25384d709a2)) (q (ReplayFast.packedGroup 6 0x207a97cc03f108e0daa97bc3cd07864bd631c86370b8d4bce0278078a5e3054404652ef8ece1ca4935471386b21c4a976d115118d4bae0318082a5d33084679856319fd4b9e393808a871711ec1c58498a5cb0ff42e98420a5c715bc1f4877aa347013c8d18726a5c305d427952df82d60d4c0d852dd82a6128409a52db8e524b1296cc159230a44e426452d788fe0e3a96ac72b0f3e0dac21884d489b7016c1c344d589aa0eec26d52c98e521ccc964808e8d731ae4047514982c64522969c05b07094b46259818d09e5469e25091a68fa71f4c26652cf8fa61322966c7b508254b2e12980e2a593000404952c780aa0e12962c153258700fc04752c18b7a4afe0f18554a57b07640fd52bb822e142495cc7490fc94ade07a828d02261d043a1916b12ca11ac2f1824ea56b03c408b46598cae19641e952b38a7214d490ec04b07324872958c3290d6949d601e852724e94abe32586b4a55b183c14982dd10254aae304811311f618fa954c6dd254f0c7c1a552a58b761b4a951c31d069533ee4f486ce99eb0f548b44977860e25da678c0f110a1033609e80cc983f33c46118c1f0aba3072678ccf50ac615846784cf599f6157c67a52a18eaa1d0294fc31d1ebf1b9c14a863f1ebe0d2a94ec3eb082a1cec04a529b8af6169a94cc6550da14a5e1ec84209ee712747b9526382f612949318092a52b129c20383d2a527380c34484d0a52300f4045528f87621632946c3e908291df61ad877c94eb02dc53a528b867e1b52208c50308214a261e2928793e613c419f86cea4f3129c93c45a5879a1692942c163095a134a941c2891c094a06223845323ed49fe3928412823f04b408f8284a353101c8d4527d82a6128426443b5876a47d689b84c68f7f057c0c68f9c8b5716ac2d2865723e91cee39d87be8efb42042b7877c8e4b1c943df5269a4d20e1a93dc69509a11eae3d587b8a4f310242795277806a49d62c69273a222022a938c03524df200c936c97b011546de0ca91b6a4d700ec04552698abe44a23b2c7330ec937b61b18deca4cf1ccc92b5265803e020a931c73b0f654986314917e838b07140058078815b196c056525f8e4a01e292ec01f01d1496e25884af248549663c08818a4af016c1f880928efb1eac3be525588f20e3a929c2af092937b62018deca4a3085c04b524f80ca0d8c1d087daa25b0fdc896524d842e446c39b87ab2101492e23a85550729492626b84d30c46195c30052478cc20ce436751c980864722922c06f0aaa0e3225ac4b7096a490e29785310c01490638f923f8f4e420291ec8010e7148ee228839906f148e62b7858ca46301241b083dd22d20de429791b5246246ca91bc6210a6948d61f9877aa4670a8412d5231896e0f4a917c22917d148b620483d2a457129c26852298e421ca475e52278e561e7c89f522580ce01a41425223a3ee0f4a3e5c42308d6110448187caa4430f748cc521f809648761ee845906f148361b1920ca2ef011c8bb521b80de0a1290cc0b7242f011c22a812701c94856238842ea427024c88c808e88c30f7c34d846109b144ae2bd80872255478e8f18600a42347ec047520f89fe131a906c57b2241482e3a28424a41305ec3cb51f9a3f2446a903c2a503f548161fa817b012d480e071862b01c9480629f839487070fbc2a28382a3ff00fc29591fd811647ee3a2836ca3f31cd4394808aa3ef15fc8fac57d0c0147ce07180e523e318ac8bf51ef8c52097a8f6c0af0296231a8f5c387041a14fc2e440ed81da07028f4ce030c0215fc1e951e786c20f741e951e587ea20aa533c04b14cd47461fa91d0a3c702e421740ed8486039e076801701cd47860f791df9446352c66651dd8016443a8edc03503e646bc8ac8ccca3b306240504c418d361a247018c410c0125ae0f7896aa3af0cd43e251d5a3aa294a42ac175029621528eacd4b1445474e0ac843b0e8d47460bd8092a39f0ab40fd51cd8d1e18028e5c3df0d2a168a8e4c43b06d5471e39a872901194716393808ea38746cc1bb51c18e1a1c2c32a86d4a37f067c05051bd8672198436a51bb8a221552840c3ef210146e622c837ea31f0fdc8c751b7881213da8dac57f0afa46ce22484570c0146c673e808ea35f14ac1b65199809211648cc47a98f521ca404751ad8f4e1c7a8d4c6c109e1469e057814f0269469633280cca3471ccc04951a18ce2164a8cec589099944ae203912aa3330e9c1bc519580ca00c28c8c4750719463e027912ca317054c046518982be3e728c3c5cd09ea0e2629f8465071146160ac803b011d20860af8820886b12cc3f6442588760dba058c43508ce02c4212514b8c36144429a5107894202bc09c50818a8a0e1a7cec0b702853af601a808e9beb0f6c025845f06fd2a8625287968247013c049411b8236048c1424a0388060e3a415c04f0129191e323867e9047101403580a0904302dc072481b8116000404a48158cc20ce4162480d842e446a405c17b118e002404945b78ade085c2db4809809e1c9c399809483770d640dd4807880e452a389c03f0e2503f631d80fc8f2f00ec3cb480387ca10523f8c3590fe11fee1ac8f9c8fdb101c55047eb880e3af23f1c63714051f6e20087ea89f30fec27c454b8c62152a1b5c35906d50dbe1ac836e86db0d641b642b9846a0ae2235c63308d51f6631991068c7f) (q (ReplayFast.packedGroup 6 0x127491a4099815e0262179c2f323ad24f605b8140921714e41ee853491db1b4c47f83330621218e326867e8c2b185412746b589c64d1a33ec62b01b648ca113c22712790aae14d8608844f0aac5428227059a285c53e422790c6279433e89bf06321ad43c7887111da218c4f2867d137e1ad43c788710f263cfc18c822705562a1436b86ef15020a549d9863e91db2a2432882b491b30ba48b34863844e0aac54286ff14f91ad618c82ab150a089c36b834b052a2a0437d8a7c8cfb0aac54293a112790aae11382ab0cfa279437c8a7c8cfb0aac3ba89bf06320b4c33e8f5f150119f615582270dea29f2155c2ab0d6a24f2155c227055619a43838a5f13ca2a2432586d70cfa098c1498863091a121c5158a4722124c248b5881e8cfb19f415589e525522a2233ec227055619a43838a5f1512279418f878f0cfa23cc51593a708fe138452346b5859a080a33eca890556279418f864b044e1b5c3c7879111e61ec49d3910909ca0b3416988d911da26fa155c227055625bc1aa867c85572a2432582270dae021c04282ab065e242c4b487011502088410e8605053216b413f863f101e23cc35a86b3065613749cf4969865e0f441e3808512d2088233eca8914fa0ca432582270dae021c042870114be2a04302867d12160a6431f880f11e61adc26e84e509c223645238331114f040c0ce467d844e1c045408a5f0dae19f4958882f1e7e1f3431f82630536218c505848b090a28ac9848a468cfb16c453c81dd03f5089e33e8027150a089c4e28a88844f19f40138775137e089c54283cf077e021c0d681a7114e236452f84d702624bee2618fb6844f19f401389e5044e29f24e2c6db14bd2586078829312c24a8a4cac48d01c519f69dc89c5114e265449e93b5040a0b3417e82f10612161c4f289bf150a0c64308864d0cfa4bec15a53b9810e3eec49e83cf077e4ed41818305114e054c26b9076a76f21c48b949c5810e3eec0a4814b138a3db29dac20312794ece2f082b4a763184412753af853a4eb6312917ea73705bc9cd521b8dd63b56305921a9d87021c0428ed502963b0a9d5c94b049d4ea619e86d2a74f1b749d2c64b0d6d4e8e19a82caa347468c75e53a1810e0bcc8b3539f833a23629cec63f0cfe1ec440852058e7648120e3d10d038d3d7e3028f5ea6cf1a1c383478389424d9c3c1808ca7371a6426b53998ca21ada9cbc035009e48a69148078a72b0a7c8cb51eb8a3a48424aec95d035a2222537c05700b21d7251dd11d022d03ce151825a816703cc0594a2787e247aa059c0f101660ebc049489d913a29bc2628a26916f0f3c1df84d2913b227426084c31475227644e84bf116d4e4e362819709ed231e30d88f6813305ec463911501314e46927909ca71f08ac148822ca71b056c046524187d6013c0fb9240a7171a7c3005389894e0fec27b538783de08ba9c2c50326c902ce05980f102694cde0289336a70711e42a88284a703463c10b876482470fd409147658eca08aa9bfc6011bd20d9c94a537d87961732392c0550e4a200a8c8c40123214cf623a933ca6f70f2c01853798666102436953778042457c8a6537587f20e7c9b9c06522994dc62888552a6df0fac02784150e4b1c9403c5241882a1c94666512980aa4904894536d842e450e8a1808ca6d70a7c12b5369816a0474074536782a604d289cd13901194d964c49184a6c713f41f38416a6c30d4c2ee535f87d20f9c85b45a5877616929aec04906f94d6e205806b0a9a4532934c0390f6e1ed43dc879d0f4e1c8c934836ca6b30fa420b50f7810e12dc15f90f6a5a70fc49695357905e1ada9aad2ff262147ae02d87330f4e47ac04a52e1807e0daa969c7a70e66016c969809308ca4b829a9c3d70841476e02791daa6a301541c3458b8cd2162a8bdc14922f54d3e88f92aca69b43fc1bb44cb899646c68d887d68fb70d8c1cc87daa69701ac9a4c3630fb549ee253844587be49ea21fc4450bc610fa428c28d10a14d1e07c87d8823312fc3078444822304641318110a68b192c359521b851e18fa03bc03500ed01b6036921aa687039c9a0c61f054645fa99fc247167d4cf6253840109e149fe0a8880a80ef013c1f5927f00ed4cee0938498a67303f4248533780a614f23ddc7bb08254cd64c4808ea2430d8c890421980a60862999c06b080a0e3a87bd0f7028d4cc61cc8376a65f0f6c1bf532d8e561e7c995c045235d4ca6024837ea64f0fc4969532580160702091c17b0245317e0ab808e98b30f6c1bb4c5182e2039a304c6090c7d313e6278ed90a4a3b8a627c52b0a4e3c323a7cc4f0e9e2cfc1678b428e9f313c16882d518a104e6057803b0e9e04e262bc23b18be4c9462b82d9167d313e5a08c4f05b63162992cc5f05ae0b545a64c5f847a08ec62f8c4f05c22d02991d32318d2315c1678c5ea6474c8c62c82d718a14c8e16982dd189d4c2e06d930aa6430f9c770531f807201da98ec03f01154c6e0b793198d321352405d1170e660fd440553178e524c563db8414a62707c412381c8a62314941b6529b8b9e4a6a987c08103f945668ac9128a42300fc908530d820200c23a7c74f0e5a023a985c62b04b91c6e38d85e6a61313843ec530791e61f72982c0470155026602d83f101314c0e852817b1e0d4c061f58414a5ff26c420a52fd83ee07c473252fb90e2) (ReplayFast.packedGroup 6 0x47ae8f584d6a1b3493c86c51e382a6202a8d5c0650742020c47b84989d530fe4a41482b852e013c4158093039a46aa751cea91d3a1404751446187be118426c868923c5525625389c0a36300fc0ad91b1292719d47b95491879a1362a47c3e91e6127661fc89d8a35703c419391aaa3d705248f5548d816e522e0af80e2a79f493c867436da79e0db2a44c1531fc94e8603293a0a90f0ccc2e5543b848250eaa42c3f9073a4d4aa41c39d0841520647986b6a8ff056c0a88fe0a8fb12e41e94a8f8ade2a3aa3dc2af18ca322c3708c86a8f30e748a647d18fa23dcaa3bc3e727c151d60c69100a4e749cc2c9547387ea1dea9a1d343093151c689b84cca8df01941c9546d8bf21a8aa35c42f003e0e3aa28c43128a151a61eb84d6a8cf3b340a58eb8a8cb0fac980873b012d518e0ab815b1f355056092816d08aa5054a2451fd8a3a47f2a30c6350c6e1c2aa2fc3eb24d949ce01f9272a707100c38687090c8a1b0c036838f27064532a2ec06d2691516e01f83eb26a9516694581b0a2f7054c9cb479d8e521e748bd545789a21aa622986a88e8b00fc26884d7086205243a245b38c5e18c42d9545587ae48aaa29c3e924d903b600580eca8a319a47084d4b83de352c948544f83b2277298cc171263144f62b7913ca62300fc988544d82c64fb2a25c35302c206c2702c3191c09333601f8ccd014641ac045872b0f3e44fc737544988aa13523e2c32d05d21f12a23c16d09a95116092816d09aa06c498580e6a887058c2569092a837049422a941a8d73056433886b8a8830bfc0d8543f83ee44a2a1ed273247150ee11d80e8a8731e5c7ea44a38aee128c3bd543783c61562a1ac6210a7550ce35b93070a0d50861f49420a85f049c22a8498999b1fc46664e1182de1352666c0a3199a38448ff8e64999b50bc934902103de4a448a3872b27c2083439183e7199a4344a18c04d284950be7468e65285b200c70ac97b2521384601f808b27c21cac1d783e70e4601ac0fb84fb14b6333403d831b052608340288053284a208c70a8e1102ea062429e8ff10e821e5c089542b8c7a1262a14c03f26a9509e25387eaa84b10240ca80a0a847042c3c05159807244fc0fb9158a84315bc2da541f8c7618dc27a541d8cf2164a2e2c06b0b89506e0b680e48b8b11d40ca84f5072a171405046f38de6088a22ec45d0b2550661978356a82f18d424b5415a75a039aa09c66909a9449621c84332249504619986d2a42b112c90a537f8d0a1a449bf540f80724d52a06c4d108fe1c0aa05c3e726a9485605c9214a8130c1407341bb872a14fc0dd526987ca49a2a03c471235150163f98e56a80701ac23a8394a80315bc2c753ff88463812934c05524d2200a9fec4a125c54fee3d189fb0b254fe614f830304ad0476360870a816b011c08e80b501c94fde40189b193624caa0b2c165028d0b8e1a4867305c54fd608e80b5020d1fce292804526aa0ec43f94335866a087a9f9c4ef0e0d4fc610d8822a7cf10149f353ef801e03429f6c4ad02891a7e9f584d30d3e380a9f5c4d709aa114c70153e987760f342d353e78c7218ec0358394a12706240a24fc59f8a05440ad8fee9f8b3f140a99092a59f10ec96791c89c6f05440ab8e368e8b023c3a2836aa7cb0fa41f390f2a7c70fa41f28e8e9d5313f42818ea8a7c300fc936d26d08294f7e2778494a7bb18e41ca51e987be47a29edc3df0b460f3426852c787de4b1a544c72b0e461c9c3d383ed1512381a9ecc4a1093a3f8a9ebc241047a051a96ac14925a94f56280841282d305a425684d6a7a7147438953d188620daa9ddc72927754f3e4d88418a79b0edc1e285a8a79717ac2fb8538a79318ec0818284a78f0c3409e8314a77314ac9dc53c587be1a840b78e12a75f0db44d89362a6270104989526387ea498a476c93511d9206e1f5881a8f07054c3c15209894a482209cc14b02714aae14d92aa99e30a34678529f8c0a4a7a925c401249502c61ad80b0913b052444e51d386b2474a0dbc237036d10960218424a6d3011c9b453a7863e4e9a26dc3f109b54e661929398a42b12bc90a4435831a10d2883c14f220d1fce3f9836c833710240cd833d01414c2e17d93aea24f0a8498549778c4a25da6bec03f01161cbc3b08237224e35f29e1c415278326c41b6521982ce48629dfc4ad02c6135a9dcc36d13624a32965c065074245dc1b18047010e02dc01881d7277100460088736825304a496553bd82be062c49e832d03614bfe97f836aa7771edc9b153b9808e02dc090815f0106038c14f81faa76b011c0908820935326a42e353b38a2217d208dc11b25954e861d09176a41700fc9059184a2f74b848bd92c28e8f0d643a3539f873645a267ac3a519e94c7e02a931ea6a3058415d818b0281497e0c684b302c2050a926c49d25b11f5e3eb8e7d230948ee02d924ca46b0fec9a95233842e451a913c5450375475e1fc838ea23344640914d4b9a9601ea8dcc43125f1459e01c9166a34b0f4c7e1c3651f85459e913808a9513157c9a8496f83ee25bc89f4a85875e104a540ca270e3d29f603587da94f314741bb4a5f809646e23dfc4b30f7d291e25681631c5d1eee24e84cc899313241f391370f7528ae024839b06f1282e0f9803726dd27961ed923a827f04fc8d249c588ea124a4dfc3f5012525be92f87a492d3))))) (q (q (q (ReplayFast.packedGroup 6 0x4d1e2749346aa3718d431b8702aa3354645bc9048aa3319d433990aeaa2f0d84299551586c21664299551386c6155a68acd15153554460ab82f896f71b646194b2b9656158c5bd4d1982ae3de25cbcb970abe2ce268ac563122930d661a8d191a29542e26284c3145133e66798c210abe33e2a70c67916992d1e5a48b4d097e2d1a0edc1db2a154c9e0ec809d29c11eae40187ab264d242e4858378aa1f170410f550d8ce23dca8fdc03923f6288aa85c1d70061542632e86cca9bf0f7c253869524f6135c21881490e8d53762ea8ea8a677116499d52d988764b62a3ec5d1252d44ce042840b2265072634a84d4838744440464005839200140e1516583e207dc7304d138bd645922fec5fd0bee12e228cc02f037217f42fb851928f930d66898c350aba30e2689c5630ac2344aa6dc04f12df00e44b7522386c2496c911549787ca526239dd2570e76525a8d2c6890b2e1a6c8d247a988aa525226dc0350f52136a971c57b080e479a933c5cb0b8e078c2ab525387ba28aa8f6d2e324cd113e1578498816b1d3422a816d016a113c23d9252a22b47b488a8122a8eb12cca3a52d3a5a60f34513532d87f610828b9d32d2959320e229922a8437086c87e4c7d83b2536a63cc23b053e0a125d7c32322e52eae37a94e297532ea463c8bab09d2320a5d4cc7d175213845d74c7d89c6139463e515da9be4574a6e8ce8aa0f01aca12540d87b65032a82c049073601940414e5983ee07c472c54df8d5e537aa6ac3df29a9171620085c4a88b1154a2240b1893a02c22dbc3f70b6d4ee615493b884a3185c1285449807e529aa13c197284d4fd60b6944880c301849fa4df980be37e28c3c407230d49261e69248aa0719741e955018e6a1ca494854ff82f64b249b154fd8096049422c8820a9f7138c823534b873a4d2aa7cc7290f6e1062a7bc03f24dd53d61f589b1936210521b6c0450a560db2a79c5fd0a6953c64d4821ca9db0ea4a764591a2d2012428e83790b2210c4a5d54ef842e2aa2a76c5d5252d53ae1a18a569c07012c701525187ee4942a74c599246d4a761f5935500024a722f9c5f30da1539e32d82caa277056489d9184a9cb07c49b654e38b820cf436754dfa2ba5374a6f54e186760892a6ec6e129b9537e36c8ce6a9bb1b9c68f54db86764f22a0cc2a528311d963b28094a9b30cb479d4e038746380aa6bc17b234e445492b4e0388b237ca28ac06f0a29059e256816709a5170e2e181e30a29059625b816488c3380c23054d58d2a135aa69c51122995346024916906f2189c289c5130a69533e20385cd0b921b042ef54cd999a02aaa65d3cb0b4548c60439230a81b117ca4a47318ade1cc29bfc4a723521b04238937f2819522e3ed801313c906660cc84f68a2f04944e241e183c2145c2ab53b98e0222ea128c28d01920942756c15102ae3ab296bc48925ad4a6e1ef869525354cae0a9808e9c37054404741018856040405d49bf809e26fa70bc03d24ea0ec49364c3780d610148a6474d82da049461b41358e9a04d22b5c04704760904090948a80bf15ac02f8d9a9b2308ec12081ec9a5b011c8984c3788aa039a60ec40721291e8e3508e108ad734b46d6805f0ad600fca2f91ff1a7115ae2ff85f10a7215ac69381f714b651dc8ef820d286236422b5c27504d207fc20785fb04e60114995852b27721e8c3cf87150f72105420c83e307ce07c461a8c1d0ad60eac0358e170b9e17143688e1b0dbe30daa64c1f726dd463e946873b231d531e0f79146a96b058ca5a52958af60f7c94a4d2da93e34b251dc28d147534b60518d3a80bf35fc02f8a0b807a517a02fcd3b141634b41b0823f04820214018804d00be477c6954d2d86c208fc1208085006201ac02f8d2d24e2378e0f88d269417378c69d80491a56282c6bf4de39bc6012469554c5841a2aa26f1c04b1bc6356aa61c24717c9378e019801301161ca43db94c324e2296c20a820d07ce50946f154c3880a0e64134804904ea07e4019808b0e561c8c009823b03ee296c03d8c03041a03048df8b2aa49b13f492654c19b36017e042805ea97f4a74000945ea97b36c410b8d3aa5ab00fc90892d5011536161f384149a5b34b40f78d84a9770ecc26654b9806a49b2964c7b725921ed2933c7b526b1492e9338726a41b0f7c9064e178bfe09d49258e16a96f1b043845195847e09041b1919480bf017c414543b808e049ca1d54b5895a4f5a888d111247152ce00692e282cb02dc15f81648a2b14542aa540f87d2503a91fc03528a52a3e547913d000248fc3f75287878a11c494352818d2a0f7c9ed92810b45162e28e858a8efb01541f7877ca963189412f482986c2012441454af82a252b601e808ea95705d455054a9924e06f449f54a7807a00ec7a841c782ae091c0e3808ea44f01149dc4fc18a56489a70fc14b1f81387670e8e1f0509529631d849485f30be40a8815b1e8d05a61ef8168a9471a54384538b88aa11120b4c6a102d1467e34c81688d1b1a349c545f38be6467a724c2dd169938ee9058d5c889f113c05c80e499ff33fc67c8561184127061ef89c09c6f38dc724814b1c7552860b586a12891527e01f945ea93b0c0c07442bb894e44020c5c18b05765132a4dc39d2691526601f9317011d4c6622a9318a3af0e744e2439f80ca0e7c8eb549787ca104aa41c69527b5) (ReplayFast.packedGroup 6 0x35b46b883ada7d61a7c223868c871b052c7d1803b009e25aa0dbc51128f1042e31d8639071902fe0ac814b0e4a3f8405f80a71d9d02fe0a581590e4a3f8401d80bf009e07dc0858fed07b23aa47eb85b71fde0ff42bd8a80821747544b78fd71f960f5475440bf809e052c0ac87251fc235e46bd803b017a05240fb8c911852022c52d84fb0e4e1cac107821306861ccc39180750212043408580bf03621de40ba8093075a0ec4387927524ee143c0db4c918ba236747f74c6982b2052c7db472582961c940ac8fb68e4b052c0ab8c690e4a412470b8fa48e4b05240ab814b007631a46b38d6907be32447de8e2f08a212a425592431f4a0ddc0f983990e4a3efa648c14b02ae31a48ff8fa498d3052c63484511c221a8433481491c5e129c01d926d07ce2a647f84c8f8a023f4a634c14b007631a49e28c8d26fa3f32646c6a123723842634c14b0076103c03980ab081e333491f926f24da3f447e383e70b8a3f32633cc8d18d21b646334c8d8dc21b746464c6b992231ac3738c8ea3eb527407251cba4b64b8a8d0c6830d1e3f0a89ec68b0d3a3f0a898c49d0ce2483a897c62504b5353632c8d4ca22300fc35091fd0b451d6e191890703061d6c3c4509586363d7a70ec34904592a161ea83768f73129c9cd44c78f421e7c89b87b9150a131a264c4fd093a132253cc43114f137062b792749b6b12742654db189fa4d92404c69525f2202496a4dad8c9a0ada0fcc1d903f136a61fd841d07a528fe04e8a3e826b04d439a4da787f612bc1e94d39807e34e26cec1f7270136561ec912e9aaf01bc2a8914c9a73289c9734d2f8a3a472a3fac49d234219c427f91f50fe932ae28e943c9503015454080789953101c2e79094972712fc36d8b9291f7030408988fb1da9328e14d86052739328614a92a2993f33c4507881298970aa445d4c4786661cf2323c4c30c8e4aa25ffc251141e21425fec4b109e12fd618389d497d703d408b47cf89d20cac9a393a50f9e20c23c8c2930e861e44885810e81e7187c0794b97827a0b0a17ac61f05460972082c1052619045607a8114815b0bd4056430186021a9a404c4310a3a520a3d9c56f07ee1eca3fec43113c11fbe360881c848306b4673423f88621d1a038c5350bfe09d411f82770482155c0388b970b911ebe20481951c191d961cc8c368c9f2024511453597d6029c29a45b7806a50fa29ac27504e614d41128beb0be209a413b87af297a1d942db8c471c3916de3b2853517d616dc3d7864f26ea52f413a8273044a36742f882690a8a2fe462581f11b2a17542cd88bb1952158c65547658a6a2fac3d7864f26ea1ff46d887ef227a2fd46e085450ec92fd62b7937a8ffb2fac3d7864f26ea16dc13a82730a6a08946a194bd0a6a35542a28bf903e234e2327c5b704ea09cc29a822517d617ec2f882690ffa193c6a88d230baa07dc36788bb1aae52f45ff8bfd0dbe2fd2327c7fd0f5e09d41398535044a2fac2f8826904ee327c0fb804f09ce38742ea88bb297a193a64fc7fd0f5e09d41398535044a2fac2f882691a6234bc10b8c478baa22ec327c41f0c9d1ff629a87fd188e34c4a0987f98ade16343f7c7ef0ff21ccc73e912d0002022a623d4bd14b51ff66aa8d232732444451147af8a6a159a3b2c5351b62085c1fb856f0b6a1ff43948db48c9f32846238ca30b36157464f45b784d209d40fd44e7842e0fdc3b2409787d215bc3f787af0b661fe40c78733042e16dc8968097045a4e3c18f94b309ce29bc32793569b370fa42b785b30e66085c2db912d012e08b49c7864b063e52cc2738a6f26ad34b611d82411a59356e11e823b06a60c3a5f5c5351b42017c2c385d88a6b14d469d8dad1b422fac6ad83eb00be50a44018d9b1b3a3fac9278da726c636a26adc23b04821edc394808b011a49ac01981492262356a5f5cdad17d636b46d085351a56288c01a92410e5e49b49cc89fb251d4dee2c6851d19e936b60548dac9b6b022c948803f1b0536b62e985d11b5a09a413a81ff26f634ac13485f1117607dc6da8a2309f61cbc4fd85930dce1ba461754138a4e349a9ccc5271a714df61f3926c8a6b14d42c385d117d7017c6d045359b5a029c66694c10bfe17c429a826904ea07fc6f1820517d64dee2938d7e9bc707dc6f152238e5e211c4fd84312826164a8aac4ef067e040c36885f908f50c9e19380f10a79341e2989222990317243674847807e211c1b74c7786ca0d841dc84d708c52e6e5c695111735144e2ca851298e7199c7e1453b86c20ee42d3853a9217242c29c475781f2138c0c187590eae1f343c2846b0bca0ada615d0af0a4e4042614cf9702963fb25bfcd0716fd2d1e5a38c2918ee3202614c4c5098631ca596cc2b1852130c25f8b2c985730ac61884c1167530a66148b3098ef130463b4b9787a24dea5cac15302963e6a5c4c3dd06fd2dfe5ca8b7f097e2e225c9c64b09ca0caca1942b786460ada5c7c4e506564e9259ad1550a0d226644c889b00612cce5998b9717252cce5c78b330aba2cd25c7c5610ac62e3a685c3c126f93426479939896ef158c6134b2b96562dda683cd070982130c6844d079a0e13146854c29985213146185521876e0eec27b47638ec6411aa8fd04b208e140482155118dca2e7270fc3b90792134a17cd51105f2056470f551d82b23dbaa48c3bd2921)) (q (ReplayFast.packedGroup 6 0xbfc0d3867f01e21d6c26e94110dda26444f4841d0b3e11641f046ed851a4ec20c7c55b031e04c410182e705fa069c0a28f3d04060bf40d382e7028a02fa0c7c18f06661be46ce8203059a0bfc0d381af15a62ef45f18bd5051a030430bd3b10ee6463408980f517ae11f45e8424f86661be46ce8203059a0b9c17e82ff0ab6069c33f824e831f0ccc37c8d9d04060b3417382fd05fe156c0d3867f028a06bc3578343086213540c788d515a62ef45f180c3051a4ec43b6887122ea2edc127d4e30cba1f9a0c7c2350262063c5738b0d019613147a3418f81863d1c7a58d59098a330c376828d0c2e20d4127818f0eda08bc47d822c8cff051419986f9035e0d0c016801b0772038c26b867f0d9e17ac63b87cb10c2235c4528a731452030c098950b1e8d1f2e40983b909ae006c01680e3028a21343e588d0902720e484888911172227c1468cf10192283c9d8467f8772135c00d802d01c6051411a85bb0b8219fc409884d115a20e48488891111a18c40e9832301e20a3488e8cf0909b13047b3883d8196030c42548138cfe006c01680e31026238c43f883d11a2193463b8ca30c3a237a409c01b005a038c3e588ad113e31dc30e8627116a157445447cb8772135c00d802d01c604c479e87cb25f621da3e5c0c1134e26343268c77194618744d1467f846a218453288d713262294539896d01e218c40e98323051a030430ad11f2761156e0d3820305fe0bf417382cd06661be46ce867f109a185465c89cb179a2dbc66d89c904660a3407880c127621db43b9918d021e01cc3e585f70cbe19743f38c9b064e3364952855b1b520794a1280aa8fcf1be42e094111b52176c2cf922d04411f2ea7186cf193616ec66c83278c620c9a30ac84d06661be410182ff05fa0b9c1668d9d1376273430185eb0c3a186c36894e30d9e13742d687e701e218545ae8cbb196a32c426180c30f9632cc2418cae8c2b03c410182e7059a204c10182fd05ce1852409c28d046618c46698c971026074c5a84615859a157c42d930f0c291f9e30e861b0c062eec5e38b19179e2f245e28bb3051a130c060850d1026074c3b687730fce46343f0854b022249c428249cd8df2312a30ac28d16ce1854667485b851a2c9c60486158182216c30a49bb8df20ccc62586030bd6187436785bb196e2f2c66a828d193d213637c820305ce0ccc0d7867f15ea2bc46ce8ae3159a0bf455d82ff15ee1844261884d15d5213e30e93b8909b120c2448aef15da03e427180cb0f9519fe19986f9035e080c17f82fd05ce367433f86d129c61b3c26e85bb109a2bcc575930f15b12136166829b109a4c3c5b3884f01e22f0a427c29b041232ec65a86050dca130c59a863e909b213c426860b046618b4060824f0eda26ec6058ba317e60c9e0e983269377182c060824f0eda08cc31685611796326447dc1cd064d19fe10182e706661be46ce867f051e0a6c571484f9802158465b484d9c9e2daa33fc203059a0b9c17e82ff0c92213419986f91b3a213c33f8cb516d22f1c6038af08cff0b3433f8b5d16e22aec58c86e51daa205c8c692b5112701cc0fe467f8c92303c5718af70c161b94261867f104a3cfc76a484d937621344e68ca31125213e32e865f0bee18b410182ff05fa0b9c16683330df2367447d884f19ae32d45b48bc715e2156c119860b0182072c0f1824f192a2d46193876c909f197432f8649059a2d446078af3109e2bdc2dd92a50dca130c6d485db278a41da607cca3179e32ec603c0f10413182c1044b518cba197c2fb862d16ba2dc455d8b6b163208cc372855b1daa072c0f18b51101d23ee324863d04060bfc17e82e7059a0ccc37c8d9d181e301c72788fb15b3158456c48fb81e223ec65d8ca38dca130c6514c0784060b9c2b08c069c9f15845934c0f9c9e2e8a47dc8fb0dca15846074e538ac629ea2adc5bb254a156c1b1840107a636a42cf85da96a30c9c5a84e4f8ac22f32599c2f91665367614e82f706ad35ee2e381e30b9535e61ee837883c307842ab836700611dc61eb87709a1334243ee4d71842e415a6b6c2d7167d31ae0248df298cf319c6354d698926246c24b4d678c76505a69ad20526c534ce0ca81b0991b0fac4ce469f9a1a343c3738ce28297114470840bf817e052c1c6869f017a38dc6348149007634cc3508e1108a232347254d339c9e394c3f88e4b1c5e1144253931b1ca21c9472a469f98d20e340a5803b02ae1de48218feb1f921a7c7f2808b0a4a1cbc39589fb0f3e164ca28836e98530e842a693728ef31de43f8814b0d3e3ee24c4c98925211de6634814b0076055c0a487791fd630a2648c6d50e0d30a67de808b26361a641a987270e521ccc3db88031f8e01946b68d71074225040ba80a31d9249447e8840327064b5c9b9896b8b761c1a3bccfeb1fa6022c39487b710063f1c9278fcd0e4b0f9c280899c8d3f055c0a58c690d3e3fac7d9469f991a3ec21c6c0bf029602a472341b783e23f0205fc14b0076055c0a480bf071a1a7c0db80a71d8d06de1eb8725014e34d46998ed1075a022c395879f23aa44fc7658ec907f227941ce8451002606dc62c47258d4238442188451014e4be4764469f871a02fc392814b0076055c05e946720861a7c3508e110862114497c8fc88d3f3f94666808b1f921cbc22889fb1c2219a48438faa8a1f) (ReplayFast.packedGroup 6 0x2efa062c64d188e13742768235051a043c37683210eda03145ef8bd70c62074c07a853c818b311c26e84ed256e328c0ae8bd880c30ccc37c81af1b3a080c17e801101ce02f4012865f29c6311c26e84ed034e156c17f82cd03aa01845648ad70642031409993b0818b0a3c1458ad512362b1a030c55b0df206bc1018025188e13b41668061083e04c41918af90eae2bea030c3330df206bc0d38025188e13b432f86cf0b76004429a863704060d44a71830b05fa367498280ab01c6018c030802b050a079c9878924802314d431b833304060d4401283c30df2311c276865f0d9e16ec12781a729c6137417e82ff0776384c259855b035e0b346ce8209083601cc00880c503aa0c9c5698ad709861dcc5ca86e515aa10747c58f8129ee2b3c1d38f78883b032c5688489159d0c9e0988773064e2c0c2618b04864f04c419180f9076a19343ab8b0c83ab2b9456580f90bb5031606281d1017e07540988bb117820c8408893b70e8107563b98f4b0a063d120e8cbbd198604c40788616818b0304062810f0642030495b8bdb0dda04ce9db876c821f4adc5da40c5851a0304191813101e2060c950810e80230ccc37c80250cbe1b3c2dd94e3188e137427681a70ab608d40d7820305fe0bf41668d9d071a0c9c5a78ab7162a2d6c4458b5716a60a3407883230c9a1d6c95b92b5026603143a0875522d614f40c2846f03a20754008911a864f0ccc37c80250cbe1b3c2dd81a70ab606bc10182ff05fa0b346ce8327163e2d845cc8ac1051a19340c785be864f156c190820305fa1be40128c4709da0ccc32f86cf0b760e340d38235035e0bfc1668d9d03a610741938ac5157a03e42f087110f0a2eba2f0c3330df206bc10182fd1b3a2ae40128c4709da0a2c2f08ab2864f0c9c3a88297164a17869878d688b7f1d0495a432781e20a34193441d96362ac458b80f51475106e104820306a2009437c865f034e538c18580aa871b18c43198b82849f01b41ca42098df2009462384ed035e107c24b849302bb18746254025804a2a7412740258df2080c1998d9d059a0b9c17e82ff0ab6069c33f82b702ba0d440d78789061602ac20e841b071a51a401282091192238441d80c109863d9a1c6d50319f50096012801501c50c2e37c83330c6e14d438e85bf26f1082615b855b02621e240ae83330df2367410182cd05ce0bf417f81a70cfe05141a881af0ee61304261838d04120c2c32483b501e203e4580847f16090c2e31b85350da21b3c2dc85bf0e3a13cc055847f113a36a2104c6f9034e080c17e82e7028a057415b855b02621dcc1c684c306460ccc0d782ff059a36741048b11199203c414680c1076a060c2f093ab0eb108260ae82b7034e080c17e82e7028a156c1a883330df206bc17f82cd1b3a082409887730986130458083230eae2c1423e8afc841304c43b9838d09860c8c14d80f106161d5c1048cc10f96324a1c6c4ff106a0e347a547cb8c6e14d40e581d3050a331423b92a48f130adc0ae83330df2367410182cd05ce0bf417f855b034e19fc0a281af01524d842ef85bb0b7e167c26b89e9004a005407187890fce04c43b984c3106a2a4c4bf81d30f9520d627f84fd1fd11f9e46e88e11076193465147cb82621dcc2618aa5061621d23c4c333189617ac30e86d1113a13cc24188cd02621dce05f8f468ea72b2c6518bc08bb72b2c2ed8ae88c2f19343ad45db8c9a0ed6098875a856f0ccc37c8d9d04060b3417382fd05fe156c0d3867f06a206bc1a182b70b7617042dc83b50bd61b4430b8753106e176a3a9c5350c6e17042df871d051a1d4c46580aa8ea716e42e085bb046a01cc05494cf0b3e27a44ae887d11561d460788327864e1d0408b471da44a028230bc5b90b8216ec44785db9b5227a42cf94ce876b0ccc37c8d9d04060b3417382fd05fe156c0d3867f056e08142dd86f90b36167c4f48c4b044e22ac2ae88b2856f0ccc37c8d9d04060b3417382fd05fe156c0d3867f035e5044367865d076a20dc15b43b586661be4367865d2822367410182cd05ce0bf417f855b034e19fc1da888f056d0ed637c83331b3a080c17e82cd05ce0bfc2ad81a70cfe504436785eb0cba185c38e85db07691c7644482b68c2f0ccc37c8d9d04060b3417382fd05fe156c0d3867f153a1f9a2edc6110c164ee45d043b5851a0ccc37c86cf0cba1924a088d9d04060b3417382fd05fe156c0d3867f056e21f40c787410eda0ed4126807303de07f444043b581e20a3408b42b79b5217720c7c3210e39057619986f91b3a080c17e855b034e08d40d7815d11462afc58e8b5f049e03c41468b55031e01cc05481170e820c9c5c585bb0bb9063e10182fd02ba228c17f83330df2367416682e70ab6069c33f818f28221b3c32e8da90bb6167c1e984090155063e45189e90b3e08120c0d18d0225057610181a706661be40d782ff05fa0b346ce818f017a039c0ae8ad3177a2f8c146861682bb0ccc37c81af1b3a080c17e818f01ce10c405e855b05fe0b3419181310ea62c346618a7101e21dcc3a887590f0e05740c08183056e0fd424e865307691dce146891702251d4e2ad813106661be40d78d9d04060bf40c780e7017a0b346d687870f12252c3a9815d09761dcc57393b1051e213c58547739296156c32683330df206bc6ce820305fa039c05e82cd05ce))) (q (q (ReplayFast.packedGroup 6 0xf2c1b083c1153e1b649e581fb154609e40ec8c8090770f2c1e092f510891f4e1e5836107820d8c89e87d3283212cc551883b12f120464088a9a8c871f9c15489f08b57045417588cd0c6a1f5c3f388c90c8616ac4688a7f0b42237654f88d58dd229a2468c55f1229233608a88c69197157454d48c7918e2a6a464c2ad0fcd231e17586eb14d1227631b86551f8521d620f887c8f5727d42ae89e686172a1c3748a60822b22740fe8875022a02044254115913a07f443a83cb077246042d480a9055a4af447b861d0c060abc0fe80730a7e006c01183c1005a0d8c2ee8d0b261e28043d5899702560c2c43288b3022a455405047ab931606fc0958856837f0d8400d802d06c60424064830b1ea23dd47bb81bf24dd04561b08363051a03247ba8f771d6a04543d548b3932e28b44328a49051a223244ec875113a1674459855f0ac22a0c50684890abe28b454383c907720d8453084d103e212fc80848b3921a157447e891909120abc455c8f11147240448e83c907720d8400d802d091e1344484830b108212fc0648f78913b21d449f855f11d521d62cd853f10ea213c3e5488f81923d42446c0c90229222e2b08a18911312fc4524881954e2aac36d8a6c90fb0d841b18081075521d60fe88c70b320bac0408a19143a1b94504485f9432287436c8a2090b725444a686e51275213e1b38361109b186c29c484b941a157450c484586c60d9c2a983611b8a376c2a28a8c907716c482b483795362a34408c561122916ae1dc836706c20d9429c85aa8fcf0f2c1dc82011176186c2d147d784d217c445d47d387960ee41b380290782310432a89f68f9725344a1856111d51e263748a6c8f0b29a454f86e515351de64c986e313551dce0a98fbc8e7723bc47c453d925e0b3c49344dba72e136c2af921085d71e243eb87d30f961dcc1e483b9003600b43f38811029210c407282eb2096134ca3142eb8fae00b43b987cb0fa61f9c0a4801b102210c407280910f0a02ac1758d631aca0ee41b3853d1e960eb45ca453d87920ee4016814324be05d47d0873b250a13f429e42eb82920f24016877902ae032c06181472096212c175884490230fc401f92fe8fcf0fc4a4c47d78f9602443c2916c8fa71f2c1b18785218e0fac9f087728f971e2477c836320ca1dcc05192691cf11e26837878581521dcc05387890e4239e401f836303ee1e123c4c72926391e169798e071e391dce1b090588eb70f74683475981ea0a6c42f863e8eaf1af43854753967e39245a14751877a5342355c157295919fe1ed84512661185e04384ad24191856283860ba57204422f2c039275d178692e91768bb707dc9cb45bf87ce4f522adcf9309fe3e3229ecf9b0a023e52276cc69129e3de2259cd7b0e2e171a248c4fd19d911be3eb84cc88db1f4c212442f8026005c239842f07860e3a221c1571ef9107631a84908837321c64586df18fd0e366728ce30dbe33a2193d1cb07ba0dea185c0e923ea4d02179cbf90e2e2fda0f2c06503ca155a147c4e7042e00048a2428b8caa186437786a4849f1384479916b274a0994984424d81921bb204bc0972801082632d86aa83f3186c29941d18c0a3d7c31f82651309066625984090331073e078831d0a790456211811508da110a0c1c6050dca18fa070c28d0182184417081ce81af1bf462540d59a06337c1048cbf01aa0a8463881f9059a498467b80e11a0a0b7c5be80d727f22dda070c2a1059a498467b81d116ed035663881f901c2309c66f8aff1a06082465f80d5102e46340c18ca51a02093c0788bd305163344169824d1a090a2e179818f1a0a0b7c5be424f852a07dc08b424d8b3a0b3410541f999de337c6818209197e035440c89990dd60a541a5831b063232946688c7105d60bcc383904a81c3082465f829f19de337c57f8d0301aa20644cc8817231a1bac14a80e1059a45fc0edc62b093103861a5910b0636045c652807303f1035666f8cef0dd60a545108a1f0c1233ac31f860719ee09346139395053e035407081db03f5093614a863f0c0e33dc3028d050ac2340467e851129d108266818cef19be1bac76a8d0319be33bc1268aff04121bac14a881913324a8c0d18bd2849b082430586eb052a3b544088817103225948c68999049a442c08b807303de07f46134209859a0b746388d05142e34020eac0f517fd04f609e8337015907461828258831f0bc45cb4183845231c466f82f7053a49842b18cf6804b03e427186eb19420a543c98f3f0f9a0092099c61b2771043e22884d4818b0e9c5ba4061a62e0232012c46b0bc618fa008c3330df2367410182cd05fa06bc0d38025188e13b426e8011017a01840628b1b15624adc58b40c584060bf437c8025188e13b4199865f0d9e16ec030838d035e367400880e7017a538c26e855b046a0bfc1668323018a2b1455c8ab715822af42f081d301f21852062c0c50c9a043c5a7813305360a5c5b18b2509122492099c0f1031e247a087c64d0dda1db40c792b716a503165b292b7170d018619986f9035e367410182fd0022039c05e8025188e137417f84ed034e156c1668061018a0c8c09880f1076a060c2f2864d0eb2245c3e6846b02260a3466040c58df2311c26e84ed066636740628bc1256e2f6a062c3330df2311c32f86cf0b76538c26e8d9d0c9a03140e8875302ba) (ReplayFast.packedGroup 6 0x21dc4d380c1112d143e15781bf85d616ac0df85ab02e21b9c28782ea8dcf16ac3ff895912ca1b9c11d8625113916ae09882eb13ea16ac09889f50ffe20ec44e862113ce158c2ae873a92cb05c40a4801b005a25944bf47ff82620bac3bcc7790ffd16ae2d589f892cb04c4175823b0c4a22744b2823b0c4a22743bc497f81d611540b88149003600b407586230262045417586a30caa1de44b2c96513c520ee29a89f08dcf0bac1b3836106ca1bac37086e70c46118c3bc8a690c6e195429a86a88dcf05c408a883b0d5a225c373897182e205241e4802d1192051c4aed25f11fd23261b09051029e3eca44bc3611ec120ee0b881491c3d1b9e52080cb1355143e0a483c907720d8400d802d0ef229b431b8655107614d47e186230c4a134c0758a3913461304185c0cb1ef106f60df82ea82e3143c44b81bd06164d040b882f4861706f44ae8897022a0bac18586e711920bac183897e861706f44ae8897022a0bac4b8830b12ff1894519877892e30c0c4a6430b85d604541b09055154e19cc81f41bd837a0c2c4acc2eb037e2572185c1bd12ba0bac185894394d220ee3758a9a86170bac4ae81bd0a1e1de431b830b022a0d9c1b285350d1a20ec375820b129920ee536883b0ac6242241dc36706c623bc2ae8a648ef31de453b86e114d91de637586e3155506f64ae811505d620ec30c81bd0ef20a2c47b89090dc6248246acaa30dc629a23bcc6350a1e0d9c1b287d70d1906f641d8619112e143c185851d12ba04541758361037a17ec6c186a5061252a20dec6190c6a0d9c1b083650d1a3f0c145865b0ef206f480382cf137a1b8c4e9483b9076287428783c907721224268483b8616257428782eb07920ee44a188d5107613442af8881091228424a1c95d05d61ba4287890907920ee44ac430b92ba143c08a82eb128625c40fc830a92e30d8429b8a870dce2a0a4a1c36706c2250ca1a8a610dd62a0a4a1c36706ca18d40fc8a610dc629fc4a18a8a92cb1b7c4fe495d826224bc08a820492b323dc30e84d08a1f225c287813112b227e408a86ad061224ba4acc131022a0bac1b0853713ce30ac33890548a1f143c175811506c2415433890508a1f225c2878959022a1ab418482eb129a1bac49d49598a1e2324175450f8a1e25620fcc36706c207e24acca9f022a293c50e450f912e04543568307061218644a783611292460428788ea929f0d9ca8b4897826204541758897129e256445a88a50dd21b8c45c88bd0c32195435149598262225c4ac82ea929f04c444b82eb129e22d44acc6eb1149253e0988897127e0454175836706ca18d445286e3116222f44a1c5350d1a0a2a49fc3c90772135a492c6df1535246e1e4861d18ed23ee175801b005a038c075848d0f090cbe1979486918f22e445a86e5114923164758563127d22061b38363118d04c60988881022a081a440c1151292293c499485b8f1225e2287d4a91ff10ade68a8a7e82630bac1e483b906c2006c01681ad034e06bc0a1813105ee0bfc07184d709da0f2445888a511720adc36d88bc8263143c443802d0792050c1b0813109d9143e00d82eb005a038c17d82af10b504c61dc802d0792050c1b3836109ae0ba4462892b0262143a36cc88111f629dc36c8a7291f71b7c3728aae91c3188c231488f803600b4074836112e225644248967037a223a466c36706c616f487d48cb90762abc3718a72837f06fc464caa70dd629ca426c3cb07720d9c1b0884d0b45226e19f82228f1335c4775466d80be371a2d5c6e513c506fe37387888267069c050411586ce0d8c08a85ab026606fc2ce894d0cda226c2b188a3942223bc47e489b8b5606fc08a836706c619b42b1889b1146231e2dd855291474c3c488489b8a6a0bac40986e10dbe1cec532885f86ce0d8c31c8557227a09b48a8481386ce0d8c54b88ef12411cee1b383630e7627aa336c5990a6a0bac1b3836314f618e42a985570b7644f4136827915160d5c37089e6837f04cc2d5811505d60d9c1b181bf0cda154c2dd881310be158c54386d91515217e44082ea90270d8c1b381150b5604cc33685530b36155c2e885bb05d6217c633836106c60eac13f83c906ce0d941e0812b034e13dc23d84950fa7189c29c466d8cda0baa0dfc1330b56045417581bf0cdb2a4454a86e514c906fe1b383630aa60d9c1b188ef0b76246448e86d9124104ce2d582eb07960f241dc836706c2006c0168363055e04cc2a988ef0aae4b042dd866d0ba209b413c8201117616a430e87d3108a0d5c70882cd05ce0bf40a380eb113606fc2768882837f204c50e89a7147a123c0df88769137006c01680eb06c213b44544813803600b407583c9028e226c24788a3034e1b6c40988e7148226ac88189d291370d844c58a01113606f426290109147123c4c98861037e28a2422c9f913fa1b6c4f147d385d61f4c422822913012116175883b8dd21b7453b47d3923a1b74490464386c2401c0f888a311f904ce2d58115026616744a14133822a0bac54a8133152e1b6c5324133822a2a542d583cb0772190c4f58133002216a2321c2eb0dd229922d5c2eb107604541b38363151a155c13a826d04f21f9c46389f106ae44f43c24115822a16ac32188cb022a20ec2d58643102214fc2c3836114fe2a6c4f882a5142a21143e9827500be26b46e3484585d6)) (q (ReplayFast.packedGroup 6 0x282450284e1143a192c18986d714321c0c14c88cd0306258c407832929010cae50e8a210c960c4c36b8a09065628443768a190e060a64466818312c6203c19488f30d6e184426e87d9119d1bb638088c88657287418981bf91161c0450a40db943a288432583130dae28240f482a5142a14d438081bf1432181406d832b101e23cc376861112c631f4467432b8eda06bc42b40db9432181418986d7140a1384195882f1e7e1f340c18ed50eda098c425898b10ae4c249ca80db14010cae32583130dae1bb4195934512c6233c2d6932686570cac27493a48e7727d43d589e70ac61cea493c3672a29249611d86250c01246e31a94a48abb28e4518855d1459133e06f84ce921b250c4f848fb8c6a18dc3bc48eb93be13844fe48a39146248246ec01b005a227c07282f8854f006c01682a683db0d8400d8365005a07b423148d5924a29a2465c6191139036606c8623099f0d841b284cf08c523261b383630b8e154a460caa30b622a32451c8a309ca2302140c28104ea46822b0ca830ac229ea451c4dd09c21f6448248979302233454a489589ba139427088e30fb22962428c9190aba2432422c3cb077220f693085a28b8f0f2c00d802900460f0401683631af607842e34825925e0b7449347058c6a18dc38247ff95362a342ae8a7e8fcf0d9ca8945e3842e3bba235c0f50e821d248b5881908d6178c3b647d986ca0d8c081847a8f930f241e0818d09ed1e161b383610c061814306853315051db614d863e8e370a6c14989f48de70c4c36b89e313b612fc12787dd0a0d1bb62d892b08db3193418c82d305691ae60b8836506c6040c9f9847a82e305c418989f8837b0c4c0de8aae8513138c52e41c789520a22020c041038d1abe1e69288867b0cf4a87424f8db6093a346c3651b4d1a061d3933a8c630f64a6e46118db62e3a2fcc4031851143e1fc947885b30b646d644c587fa51f2251c3d70ed5035e30c80d6874b0e9463543318806355a196c3330de50c4e334801085fb51849c142898bf24a1a128c03b0d7109361d3923083ab0ef492441a587e6128a070c36706c623ba065d4a911d5004607082af02e2038400880cb091e275a065c987109e279c08a88530196276c4eb848313be14ac0ea40cb8912275a008c0e1037a0f241b283c106c6004413d827306660cc41968251069a29dc4e988e709ee187c23d89ab14ba0b5ca7d401181c20aa41ab801b005a032c0d282fd1b3a131417e80e1123600b41738289059a06f4017801b004608142c383130022224444a889f0c22193425f868111322094247894b049a20e2008c4c30a1e0044510450f891e04c47b34313837a004453b42e181924ada144c3c9077205bc26b41a5835a06f407081a5055e0c4a0d2c02d12aa25740d240cb92920384154835707920ee417e8d9d09ae23ec48d82a9022a312c3f3861b1162032c53f950b0a4a3e5a070c2eb01c21b940b889e305d6038437286d90f0a004449d4287835a22920d5c32d053a0b941ab40e1837a05c44fa8aab066603846ce894c81c3268c0b889f501c20b8414340e182e227d44d180e1035621cc37680c1050f06b445a41ab82e206bc4fa41a586660a1a070c17113ea06f45558333079200b43b6887101c221cc0d281ab11be050c45a8dad050e272a070c1bd15560d8c07080f101ea237c8aa8a5481c305c44fa89a3035a038445a41bd85d61abc0de86d884a30f2c1e4827d065a31ca119c91d03a7158c54341bd837a074c247848910ee120c53982af147a29644d384e101ea032414687c90fb1074e50e81bd909e0bac36d8a610c960bac36d862f022a18340e9848f0912218424182af145229140de899283a70bac36d8a08837b108c119852b0a3e1c6c128417185d60d0c0de86af02e106f60de884f05d623742878aaf11022a5431882af134e08cc1448a1d091228f434688f70906123c2f58a5910ee2eac07a898110a20c6c0e9911c8d1b2a1c2af891c8a1f0bac37481bd0a1e232c46e94e30bd623dc346450f837a143c17586e906ce0d8c465896d22aa0c6c52286330ffe0abc47b88ef132618745328233051228a40e98a09091e218407a934e8fff0bac46e868d1195143e0de82eb0dd2232c46e896d11ae143c346c68d109e2982346c9091102157c532450f86360bac374836706c60abc47b88ef132618745328233051228a431881d31412123c43092ad01e2447a185c59b03f106fe1b38363114504c641e898d01822162065ca350196267a08ac2eb02620c2c08a81719196211208ac50f061606fc31a8171029204c417583c906ce0d841b2802d0c3204543ff8fc30d1a196c0a385aa907723544f847ff8a6a235441d45ab817e3dbc0a88f40822b06fc30c850f02e2052408a83cb07720d841e086ad0d4643dc4648f608a1f143c0df81710292006c01684c4861706fc15781bf02e2052400d802d061613164ca80ea861704c43ff85ab130e27e40df817102920454175836706c20d9449f9519061e460c30e89db098a0c2a3ffc1bf0c321b9e3eb889c8b5706fc0b88149022a0f241dc8361003600b428785ab091a136407586e702e2052400d850f005a06fc2d5848d01d6269c51e80cb112d16ae2d581710292143c00d802d01c624fc08a83610dcf4154175867102e20b7c1b08f7912e22de22d5c1710292143c00d802d01c6) (q (ReplayFast.packedGroup 6 0xb820f6c147037e175414083b9078210844648271234209a40f6427191920ee41e0842104e207b641b808103fd06fe0a382eb037e009420f8288837f0bac0a38025083e07b20a3c66907920ee41b0801b00520f040168363004a1b9c13b814705d61de441d88fb2302213c24481f90a6a0eac15786ed00fe032c29e80e90bbe469489e900b2086131c7a7414784ee1b9c012827b037e518441981470b0e1a548d0805f1bde1224a1d91d31ab9051e373827704f606fc0fc8025106602040a387cd268209f6105853d01963fda0fcc23d0cb620620a3c27704f6518437381bf028e00941b3836506120c1c34b868703f2533404080cb1afd09ee0a3802506ce0d9429a887d05b209ec18483070d0e032c6c0427b828e1b9c1e483c104f6067c27b427b804a051c0a4827d199a1b9c00d83650052008c016836306ae19f423d827b04fe07842ec821d1a1515862b085630abe2a4233ec1470dce067c0c74357804a051c0a4827d199a051c177c14905de1fc487242ef86c600fca4b945f1e2d09f643e853507920d841e083630d2a46842ce8599075609c441f807f275a246c06584311b1e364c2648d8c84ef06b40a341ed81ae20ea0a3c025028e387c244814703da009437383c9077209f413b82eb27360094373827705d61a540408e1f0c4600b490b82ef04e22094897820701961fc46cb427784ee1de2177c3cb07720d9c01483c118823f0c34282eb149e0a2213ec0810cf909de36b82890a6a293c1e583b906ce00a41e08c410d4209c413e835683db20cc01241478dce009413b82eb028e06bc2478778828f00941b0836307560094373827705de051c0d883c9005a050c175801b0102035c33e8289124e177c42f930b01c607b448d913d1665051e17583c906c20f040168363034e20ec3bc85351176206424183ab04de09ac32d84f10146051c0ce42ef8dce09dc17583c9078218643bc81a709ee1b9c175861905121de4311836506c6125423d826f04f60d5c34e85de84ef1b9c012801b005a20b437f86fb10ae20cc03f81b104ee188c3499203040e12543ec87c905f2221a13bc82d0dfe009442b883300fe06c4666853507920d9c1b283c1005a220c13b868704fa20fc0ce814705de07b448d4883879200b4012882d10ae08240a3892710fa1bec00d888b08fa039417c88b51106158c454488b905a1bec24a83c90dce0f04278882d0dfe06c40128857041207b41e4802d028e33344e891f090af1bec29a836106c61a5c34791a1075618ec13893ad00fe07b424a482d8dce0f241e0888b10ae161c34186970d1e22640df81a709ee20b48d0863b031e1d8c458482d8036364417c882c9133006c31a8819027a017c6c881ed1aba37bc17c843b113d222e1e4802d27ae051c0a1865b034e20640df485791620094a66808100fe1b9c464802506c20d9c00d8365005a20dc31a8619091214cc0728a7f05f214946fc86869097158c545483386c20d8c1d5482d8a6a22c2412c62106ce0d8429c48198c6a18647e1453d8a7a24aa3e6c36706c250d2263c43b2392140c26347ab80be3622373c02510fa181c37386f111021f2c376c59d0bbd1b9e012887d0c0e19f406d82b68cfb006c0148023005a0d8c13a853503c220da303c6190dde1b9a274d34102d60bd2269c3c907821afc27844cf904a2542195c3610a6d0a0e48089db0452259a13bc36706ca09dc141868685b3188449342d1842e00fc8fc428991aa2a8a0dfc90d0e160baa0c7c18f14ee0a24473418f831e235c27088d2831f13942748a44827b0d9c1b2892481fb0d4c38640df8792189c63b40db8c42227206cc53501bd009650a853501b6009406c80df8dea232c0b840d981b6285401289d714122864375829505d61bc450e80d901be060c40c899901fa233c95182cd05ba19f44c540fd81b6285401281a301b1037e50c8a1d13ae0a5450486eb140212fc30488170fc228241b283630a0e137499c40d98932275c5048a190dd60bac3788a1d06ce0d9406c82dd05a6262c4d9862b230503665048a1913ae1bac17586f1143a4a7c84a88cf147e258a012c53513ae28241b3836114421b8c18f82eb01be2864383829501b2009442b84990c460d2c3c98d671e7e46843b686070a662832012ca09144203f45008481140a00940d188ce81fb0a5437186091032266495340d99412288406f8a19052a1b8c29a83c906ca0f041b1818f01b22804304880f22d606fc4bb898b059e26cc09e84f7119e03f49a38a04837f0b341e483b9005e006c011802d1132134c16d82d1131624cc4d986250b3a082206cc2cd005e006c011802d01b219f444c82db1315063e1b3802f00360d94011802d0932188c6b386010cb626cc16782d11316133c44c40df8dc60bac017801b004600b437d8a1d037e0b3416f82dd05a624cc44c898b136603cc06f8a011726063c46741bf8dc60bac37d8a1d037e20cc4cc882d0f62192c8848a0125520a4c2468856837f4e9c30884dd09c2233c3ec8a0481b7036c0df81af142a14d444e86230c3212620dfc0db1412288450a86ff05d61b7c06b8a1881b7287418980db0dee286430286d7037e06bc42b876d101e21c41e4802f0036008c01681a7035a233c44c814305b2292c4d941bf943a0d4c18940db943a0c4c06d88fd065606fc508432b8656287418986ed1442) (ReplayFast.packedGroup 6 0x25f411489f481b318ec20e4071918225e2017c011022a1af42e3401181b2004404080248023009406c802f00e200440b8870d1066122424180ef06ce1c241b286412306103c24786d7020e28d425f886f01be0a4c4ee850b0396294406d89c70fca18cc07a82350f01041e017827c81df00bc53440df805e00444f840db86ce0d9418f83191546460c4e340d980e200440b8802f0e0a037c1b383630e1a1c2432080cd0aae154c13a86bd1f85033653f88d1151900be066828901de004406680d90c6a14d406f807102e21b5c3208fc30c9200bc08380db148228b44808a3d13b6227c3068291037d036e00880db005e041c0168109003603940388171019a051c29a8635004a19047e18649079203641e0848309e20ee426886d7037a183c0c789df14ba228414981bf85be191a0decaaf117222540618f94831f041c0178535019a18d4038801102e206fc012836106c619047e18649075601cc24180db01b21b5c0c789fd11d61bca0c7c29317d61d043a1824f0f6222f416f9108820f01c40088171019a00bc0a3836106c606fc01283ab00e6120c06d86d713c628a45398a45114a183c21182df018611044818790805f01c400880cd01b205c401284830dae067c017818f14ee29cc52287cf11ad00be038801106ce033406c819f005e041c96080ef0505063e038801102e20d9c1b180cd01b2036c0df8361004a0eac24185350c6a19047e1819f005e041c2a985ad2582063c324807301de1b5c0de86b313fa24841148982837b20bc41889170fc2044421d8506820f236c54a8a9714622e4c532402f80e206fc012836106c60334241801102e203641e483b909a20eac1e585350c6a19047e18667033e063c016802301b60424083864900e6191407780df0dae00bc29f80a3037a16a42e782f10442079c1428317058205cc05e81110e8223cc8b586b71482297453b86b511cd06f61b08363037e00941d580cd090600441e480d9078213c40cf818f01460bba077c8750049036e038801102e2033406c80df0dae00942478483091221dc430887b10ca217442c860f097e093c325881f0a4a19ea066c0df06c20d8c012841f10fa0eac03f81d30022037c39d8025083e21f4008807102e21c1c44080ef004a037c066847d0ab90336008871b004a0d841b183ab00e601fc0de807102e21c1c06680df05150336038801102e21b5c06d81d1102e0b3416982df231a2fac95a89b91142234c33080cc837b037c03881bc81df00941b08363075601fc008807102e21c1c218827b092a01cc06f86d7050e1c6c077881705560a2e2b0891881df1f848c68071002205c436b836506c6045c08880ef01e210ec23d88d709ba141a143c02506c20d8c1d5807f01be074e43988650ac621020dec91d03a62a9a06fc071002205c4427870d109e00941b383610a7218a431385370a3a01c40088171003600b41b1841f0b9e166c1d584cf00fe03a4143879901be0c348de870681bf410c06f81bc850f00bc011884f004a107c43e836300e200440b883610a6e173c9b883670a72189c1d5807f092a11dc2f485f10c520ac438386c5050a079c051822081bf010c9e140db80e200440b886d70c0a1db431f829510a500460d6836106c60a1c18980db0e02009420f83ab002211f424586f900e20f241dc84d701bd050e302875881bf0f241e084f100e61b5c01681a706a6063c0a18763114222d441c829b08d62faa06dc1ad00220094245807106ce0d8400d802d01b6189c06f80e3054e0a2c422915685170f2c1b382f70a75036e01280db09120042143c01100e20a1c553828989120092143c0710022009413e841f10fa24740e9836706c21f4a13ec071153d032644f813110720324448427b892a4f7c3ec42778656036a0a3c147147a22e42608a72828f542c444889e802301c41e483b9003600b40d781ad09a203940088353062628f443b88b914e6030c2608f66802306b41e4802d034e050c00d81af01ca01c41dc84d1028e004417c88c705d61be44584011835a0f2401681a70286292c00d81af01ca1bdc0798011079200b40a183b909a228f445c89cf14e6238c88189a684e301fc1d541bd86c6410c7a793f71ee1035e0de8343079200b41a981ad034e050c17c88dd050e035c84841ed8c6a0f2c1e4801b005a08ec30f8fc30cce0b9407981ad01c9051e03883c9077213440de83c9003600b40d78353035a069c072814305f2237443f88a501af22f45c988b880e3035c0a38025083e01c43e680db86ce0d8c3ff88ef056d035e06b860701b60bac41d8147037f107c01240db81b618d40a3836706ca1bec343827504d20ee41e08421075207fc6f1891481b707e430c8071028e0ee41e0828b01b61bec210894f0912120c2478aa3119218bc53489c714fe28d44378a51151a08d432886130a1a03d4270912281b701c4175828b03f220ec8c0884f04fa01c4356801b005a506c0794071837e181c0f682eb037e18dc0a38025083e2434199832d00e2036c89e8f3b056d01c600d83c106c609d405380a9043a01c20f6c1bf0c6e051c1dc83c10de21bbc14091a108420ea400d802d004600a41b181e104d207fc41b41bf828e0ee41e081bf0baa1a0c210828103da18d437e81f9103204f41d484890906123c4ee8de3121223d448288f911e2240442088a3059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec4f8402380ba00940088115004600a437b848903da06b406d4029803627e4014805d0c6a0094008811507920ee41b3836106ca0d8c2448641090613444ed89e30e12277c21184bf230618cc21e90991b9a372c4d787c31f861934402802f0a86154c4f5402980ba0094008811507920ee41b083c10e021bd44f189f90912120c26889db11d613c425f90ac80470174247802480370174012801b05220a4c0118875091e21ba011c05d004a123c420401b868601740128011022a0d8400d86ef0df6008c46485c7005200b46ec4029803600a4008811500ba18d41b3836523421a1c105402d819a01c4040944e8053017400881150df62522011c05d0c3207e431a8011022a253c34180ef0b4204f429e401b80ba18d4008811507960f24011823b0c3e3f0c01486f50cce0174012848f0912017400d802d26820bb407282f48053008c11d805d0c6a187c7e1864906860094008811506ce0d94241870909a600bc8c1802500ba122424180290c660d9c1b1855307920ee4268801106c201fc858909f1bae42dc0a3846708d2052406484fd21520ea40538e850bb63c3a064ca65137a15242a18e0480ff009402e8489090600a4319836706c6154c1e483b909a2123c0088361151a15142a085471b7e426c84c8147029201fc4de886114520c6407a93fe80ff0094008836106c613f484b83a9014e39fc2ed8f0480530d9c1b1855307920ee4268801106c229645128a45149a12fc84c85452161008e011805d004a00a420f8875106601cc241807f01922412014c05d004a120c528402380520174008811506c20d8c01280730c820eac20f884d129e008c05380cd004a0d841b183ab00ba107c011801107960f04a2785c910b500a6232834300ba0094008802910ea122403f80d7019222aa03fc02500ba004408a841f106601fc1b0848901b60f2c1e486f50a6a18d43208fc30cce0ee426883c109e221d4178884f116616a40658c2b201e404c27e893a81b700b400d80e907920ee4268801106c2036a064c02500ba107c2448011106601fc43a834306ce035c18580c9258208a444740d780ba00441b084cf200e213c06540c9804a01742448011083e20cc03f8875061622cc2af8a9513360b74321402980ba0094244848f002221bc4cf888d1469008e02e8635002204541b3801b0052008c0168363119207842a982750d7a037a02ec0d700ba032400881150e1a220438340d780ba032407580250022045436b836106c62a4454a89eb0c0a0a54386841f075618fc039807f102e21a48c692b517d6236c35c8a4c80bb032402e80eb01de035c4f580e1047608f44cd82cf1385038607580d714ca017400881150d1e0f241b083c12342227431d883f152e29342708dd281af0174008811505021f9a064c05d002204541b180c90dfe0a0406b80e10e2e0ada06bc011022a032437f80eb151903260128011022a035c37c80c9261e20da064c0d70772017400881150df205c431b83c906ce0d8400d8029004600b41b1855303c21af413a8fc3026213440d6814701c63de40d780c881af00941b08363022e09c402e8011022a0d9c1b180d70aa6173c46440d78232035c0758869133603040d688ac82330d8c02e80eb0022045436b836702e2173c2a98a91152a2a5c4348a650c0a1db440788f30c22069c46d40d780ba03ac00881150dae0d9c1b180d702e2173c2a9814315222a544348a3114ca18143b68913023105c614e83cb0772169c17b884481af035c0a1c11700ba03ac0128011022a1b5c1b3836106c60eac039847d0e06173c2a98a91152a21a40a18a4c81af006c01680e901ad045e0128011022a107c38140d787920ee426880d681b703240a38f7880bb0d8429b836504ee14d402e8639002204541b380db0d0e081c0df40db81d609dc0128875022e036c0de889681b7036c13b802510ea00441b1805d022a0d9c2a985ad1102233436b878502e220bc79f863f052a1cea0b8c011022a1b5c0b8898312be0c7c95741718022045436b81710c964ac206dc277004a21d402e88cd01b5045e012836106c609dc20f805d075601fc0398011022a0d9c2a985ad1102233443a86d7022e24645538873155625f414b864b256220bc48b92b5034e237a08bc277004a21d4119802506c20d8c13b841f075601fc008811510ea1b5c30281170c7e1db414c8840822f09dc02e88cd004a0d8c075841f06c20eac1b3855300fe01cc2d68881022e212c4094117902e463440788f30022045436b864b255e4ac41308265022e21220dfc277004a21d419588c5129901760758a91037e2a543028277004a21d448882990c5a00441b0841f022a1b5c1e483b906c6072c1a186f914ca2a5c0d688ad09ae130c84c90a31b960f9420a87bd0f6a28dc3d3822d070e18fc0e6832900ba49620e5c0eb037e09dc01288751222107c4f5822912ea072c2e085d8839700443838114837f09dc0758a91004a21d448882d91ca5041e01a922881d703ac0088361037e4152075c1070a7e009407588750b361f2a075c025261e2042071c025003600b4075848b01c504c61e583b90c46189c2d140c9826203220dfc1070b0e0caa0dec91d045227e20c7c035150105c6490822913f9041e29f80250ffe158443a885081df004408a869706c236e46dd91a081bf19047e140db9232) (ReplayFast.packedGroup 6 0x1204a8291cf03f609bc134826b054a0f04065819d256606c40b9868b0176006c1258f931e4e43a49048fe8818b0f749cf852f0a6228ac21884030736042c198806514062ab4024857b0b0e017c1e080cb249e4acc96b812b08f203140f481fb054a27440d881730d16006c05d824b20ee006c28e81f9207249347ae41f9a522443c393800b0e663eec77c91d120f902ee201857b0176448206fc1b320b606cc82e858700be01242bd81f9080e04ac1d383611af214bc06f8d6723660c9c363801d0b9a263c06241f98b0e017c0d9804907ba143429e83a706c2142c8cc8d790a3a490c218851925221ca43db84110a821a2c9b190d50b9e0d4c0fc4541a5221ca43db872f0ec24d8c7c19313208d14f66c38d451bca14ee01e84fd191914667a9924d203d14361f383eb1e2d142e02483a7089235e21b1c3df06c513de27f849d259d134e0ad9172899f056c0a98ec6848f4f2c1d286d10965036e1ee825f0c5614c49944041848e1aac02080db0e55131e05f8ead1d6512d61ef84ad03b9127e21d8eb8891f00f401d8f54837b06f440580032389122e1ef87a888d702fc0a88f4488d300ec62f44679eaa3e4c22ec1f1026106ce22081b31fd61172230cfab23a240a2227c3df23d6168a216c20325350c5e8a08130850f4fd43a6812508aa1a5422742499abe3574300423b87be11549fa874d024a270448d86890d2a08ec25482af09320c5c1d54245816e057c8f941b5832e1faa061c0c325c106ce1419067085a11742d683dd00b60fc42c3828306b647547378d9f1b4a368c6d08ffd00920e9c1b0919903e200f49488d790a3a14bc7b2872f0e4e1cac218910f236605643b0873322de003c32492132236033c10980f1000a0914124910f036a06cc14387110ef6127c3e0445d88ba0a0c827445d850647fc7fe442d885a110614191d51cdd10f65a281ad18c110b6141842381463bba20ec30928810f4e2ab83cba9e217221e4c2ab1e150f0604384b5037d02ee28c8031085a02ea1dcc1f71cdd0e9613c871713510e7e0a98e46871310ac23d4387879a07b20f2c08d0e5a44dc39789fb03ca0bb21c2c16f069a06c2093c459024e039a1b3c0a31df50afe2078236847346cc3638bfc83cb08e4a0e40df81be0794062414582c20afc0a2427b8afe09ea1b2d24306ed0d8e0e8802724550d861ee915a850749c414143579ea23e9c3df901286570f7c22a816705010a0e141832b285a0f941ab926d00c200cc01d814902a638e453a8e4686af0e9ca1683e5100649b43da800100761e9c1c2812b08ca3d3422c8492850750b419583e506ae349c6948e611006114493680610f6e1ed40008033007605244ad87a7265e38e41c2851d08ca0a0c73285310a5e11821abd42d07ca3fac1d3880324da1ed4000803b0f4e3d5c1c2812708b21194249432ba85a0f949f08ff8865300f4936414b8d42052a10dc33f04350c7e70a928c862f490c52f4135826a495a189c40725a50c2e28e89e0860f1ccc41542f1815e06f2143c005221e09140d981b5050d0bbe90c83df2942028c14042ed8cf252ec1b942eba35a4b1a172c16b14cd0256393840700b61ccc3d3809524ae08340ba85c907123c0a170c50119190b66374822e85831c9c8c242b782b6524a155c57b19510a9e01e850319190a661a9820283db016c39987a7012a07b492b42958e3e4c7a008c0111c250a4674193c51cf50a2e13b87ee851309ac12b42878f0215e20dec05b03790a0e2c9866927e90a063d4827da88a2744a0a4143880e050a13bc40704ed09ee25881be84ef12c42c181be84e31a54a8d928084cb15f40e6424f894e10240df423d8d36320a11cc51d0ff908de6668ef4846b3b8c66690148467101c97b883e8447005c93241f98d7a1c220f6c175041a461a0f3c1cb097100460088d4c83c300446d44105802204120eec0112265074e008912a83a3004494a41cd802247a20e5c0110cb106fe00883d28063004401841bda5da47420dbd161093105c633c852508ba105208bc52703e2045a0a3c045036d050e36084b2827b0f441de937e82630d24117411982b6390208bc593000a0b7411741158d064732077c4990196125a075c15f1279039611b82390e1d038e16682c90e9d0386315829f04b9037e0ee871681b745bc9f740d7879a34ba066c17b07ea054c90940cb8c4e3d0a064c39f26ea33d41d293b309025412040c30518a101fe0089247252a23fa038c29f24c101763778222805f004439e95030da100b614981cf123d00a630d845726b90096974871719fd008e1ea83a325c9006e4b5870c8023004408a802500ba006c37d8489109e00b200dc01b0c0600a42c3894f004629fa016c01b005a2a1c3098a3c805b006c307860d145900a602e8011022a00a401686ef0b8d00b6014801b0c06017431a801107960ee41b0802d0b4637540178fc28053017431a8011022a0f2c1dc8361005242ec6ec91a1005a168a014c07f00ba004408a86ef06ce0d8c2a98071005200b401283a9289e033203fc02d00360174012801107960ee41b3836106c6168c84e84890aa6151454a860f146100b602e88250036180c426894e8053006c301805d0c6a0094008811506c219b47e1802314fe253c3418489153e183c51a4023803601740128613091228d200dc05d0022045400d80230dfa)) (q (ReplayFast.packedGroup 6 0x419a005c3bf062e0f740ee849b010a02ec0fe81c10772100c216800b0b9e2aa427d820d1046541c0ba8193033e00bc01e8411106a3fa45f48c330b3a113201ecfe321d2054c59886e31679002e1ee806b080629f4834800b007a054c1b6403d906a30b2005c03d01161cac391857b0d2e168c28e910f001644d2216c1c12086056c1018b23243a05ca209c06b23b10efe0358403298a47621b6ca5b166e08348df4317838247fc82743078e561c8c97941f3817639bc0e0c1f30176395c05d81c103e602ac04281d1006a49b41f3900083e702ec0f981b31cda02ec05581c10c2e07cc1ef80bb010a07740e8849b095612a41b693e70b0e017c7288aa923fe08347418823248605d46fa87971c85006600c851a83e70db40f981c1017647fc05583df0b0e017c0d9808503ba12d40e8849b095612a47ec8de52136490c9488aa923c2297c393820d009a3e0c88b885521f907ce05d80ab06da070404281d103ee47fc0f9851d0cfe414a155d2430cfd07ce8ee91de838302ec0e08e57038207cc7ff407787d600d427e91d3082601dc3da830726dd07ce0f981c103663fea0f9c1c1006a07cc1f384fd133907ce05d80ab0b8a40020e0c0bb062e39c41b68317017606cc2d681c1015610b415541c183e600f47058e0f25222aa41df8d4b23c21cbc27d800b00a2014c3b0871505260c6c88781c1266e1e04290880f0fd2486c2a58568862f02ec18b80aa88cf00f46464317862e0db61f38328862f0aac05d831703fa53141b688232a0e067c0c48ea31ca207c42e78153166d0db61b6842da98a541a1b6c1f115520834411819f03122cc40a98e50862f0aac05d83170a0607f4a6281f31046541c0ba818923fe0db47e6842d1fe90db60a984a101110c5e0f982ab017607f418b94c503e6208ca83819f03122cc40a9836d1f9911761ee83c1096e470a226c6dd186110b61cc85cf18410c5e1cc8c1a82ab055440542ab855606cc82e42ab850202ec1558317081606cc0f98aa90652477c10683af009a4764a1290fd1fb205d4208c15301110efea7c9290862f06cc94887290f6e0c5c6b08e90855702ec0d982ab1d12490478a42ab836602ec1df828124823c5c94887290f6e2aa46b0820d05563c721dfce29054e3a4418bd2910e521edc9b18e8b298a0aaa177c1531f6902ee05180ba85034eec94841158742280a06fd24f1e1503167f5905c817715ec05d80c501be493c2fc811507be185c17782810d4210442f885350a72168a140d043085a0a0401f846b011e1c9c2338edd2052202c7d54115818a01941d08a0308e611e419885f9249e037c18b84c708ba04541df844d204e40bc81484d31ea9113601f92910e561e7c22644c781be02ec8274317818a01941d08a0308e611e4198840326e617e492780df0176410c18b845d022a131c813902f236240a2263c47308f204ac927852b08ce4e840fd8847055a10c41c544678a56119a236cf1f24163ae2233d2910e5e28dc3b0931308cd11762c382691bde1eac0fd852b274238ea18bd043201e371c08a81f125220c5c855444d8a560dbc833843b1ec90c9e21d846c8503410c8078fc9215600f40a8834903e2113404740df818a161c02f80df07be104419380c501be185c1ef858700be019405d924f074217e41408a0308f211cc08a84c72892023c397872b146e1e7c22e91af264249b222eced91df611747884045808a13de29593c10b7d0c9e06280df07be161c02f8327082305bc20183a10bf2042c1d64327818a037c30b83df017610b49278281293e51242d5808b0e5e28dc3938c8d064e404c823845d21710c9e4058c8e81bf161c02f80c500ca02ec06f8327249e0e842fc8a03066211e4239811508220efc28c84cfa3a6133a1dfd24f077d10467848ed91e163c4494883e712f61042269c15909ed133e8ff8eae864f527c19343c9807e0fac8e993c30a563d32193c0df0b0e017c06280650176493c1d085f914060cc423c8473022a0c9c1dfd3a102d64b2c0fd835113a22502193d449064e42b417090b2864f512419340df818a02ec1df80df079214642c3805f00ca133c1d085f9140611e42398115007e023c39487b722e6358477343c9817603141df80df1d923c2476c8efb295e1cbc3948a370f6e2aa40f88131041a4d8c1e48f1081bf527c2c3805f00ca493c1d085f9140611e4239811509a642147e590ad2166054406f44d3864e00f48038fa7202640640ad80de877f03141df949f2596134c28cd1ff1dbd134e8e98eaf09a63aca1dfc58700be031403280bb249e0e842fc92cb140611e42398115077e3c2477d8f0b1d6a3c4427e849d0cea44ea1dfd44901161cbc51b8327210a42cc09881f120210c9e04587290f6e32349b1850321710456201810b0662173c535811505f906e60dc83bf006107e629f856881bf0fac280880b2599031606281b30176037c80d90970a564c74423872f08620bbc3b087a31efe4c4c82140df836602ec826803f019747fca2f8eda818b06cc05d80c5203647fc84b40c5836602ec062803f23fe3b6c80e83eb23a64bfc9808f5308621edc095804710421ca49628fa8818b15ec782900d21320a9c01e8aa92142083464685cf183a13f484d40bb9fd6037c1cd80652692037c06283dd14560e6c0328a03273e14bc298840302160cc455680490af6) (ReplayFast.packedGroup 6 0x1262365d1bd061d1b1e34382fc8d731acc1dc81fd0d711af60ad9139023103f634c80fc8bdf17bca7946b7840a2512359c3a7040a31b2353cc7f0d3b2eb42728c8a820b0e9c082868081db0424076404182ae0102007c00f221d04160248a2b06fa0edc8a58aac81c3449c0708082805700ac08240efa0d203bc34e86a7216a1acc75246a781de02ac83482830d3a1adc0778ccd00d6101485c8e83006a288c0fb84fb14b6477c9368a1b0e5e0d0c10680090cd21c544118413237e1c340ba8fcd0d4e1e0c26a90ac8d3b1a7483c46b9840a2fb235acfd90f2e3e0a353c40500d618f42b4847f24011a7683480ef03fa1a9c35a8399184103be83c80ef0d391ade3f8909a81df41a4077907883cb056c0f2466d8e1a0edc96b40ef8092028c09583a71de619b42ae8205131e25146269195042e40046d5907b0a4e0cc42fc8c851a26473c07746b58506385c80f46b3999a00e4a648f2e8d57149c29290128d4f07dc0f88e628d3b1fc4829468fa9f2288a345d41d208d1a1610b94208cdb0a0c82f45b58ade085c1fb87f9051e157c2da45918e5e1cb44fd91370b2118be3c386d881ef19e407b4561897e211a0b4c639008a1b5c00585610cda1ac40b489351fd607f41dc8c3e82d3002c36b8169008a0f7431786cd0cbe3e22317c6d71a3e1ba43728ce90c5e34722b0c66d0d6218e4005856102d119b617086398016011428083e7050605a435886388cc3142c92183608c7318e41cc8cec8c730ca4811462f82ba312c29893da82d31b5c0b4461f817e18ba16bd5090d9a197c0df41699a22504449a86270d3d011616b9069008a18e430f874b0016510c0b482d7208e12b40b183490cc20fa49f090528cc30f7c7cf815716e61f142bc461f85ae0114005861f208e0d241419053263a1cbc51b822d041a18fc7f990d302a201ac2028133237e2dca30fc63905ae002c0b7905320f60fa401f86a10c3e4bfa31cc2d720d20b5c838800b05ae140c83d83e91312400216bc2d70d0a198431c86b1008a1b5c00581630e96510c9238b9f02d2410c0ab8f6485af19b41ac86850cc218e41f986b1007e1a3c00586d707be410c1a48fb5094a054404787270ef615b434586d3237a504449a826b107a0b5a345d0431f6a0544345468f8cda1a141ef8639008a1b5c00586a10d1e542405185a31cde14748fd468f8c721a14330816f0d622e7c05f94a11ec91a163308639008a19b434290432362419a345cb9f035a33a2342c68520b6028c2db8e6e8d0b1ac436b800b00d6101434291d92752419c27f8d108d0b19ec83384ff1f6a054c96c8f6502d62e3233ec1531f9119ee9ec84a51fc119b682786398c72198428083f3134918e602286d7001618e436993a90326208c333c283209918e633085010c71198617083e70a0226240059002808b011477780450cc253bc7fe4661808a0b86005906c808b0114170800b0cc23bcc1f486d70016085c800929113121cbc51b8e1d045a547c37486a1044232b20f5c1eb2639198685b903729ea3cc2170c50107ce2624170465984422d62323c50107ce2622170c00b0c8e0b8476b464d8f6a1ccc3db8729042e206a323c3e70a022624801461f8c3e10c4a4840458016011403b83e92002191c325cf290a062622323c2a720e101de81b90f3054e3cc2022c077008a191a03bced70c8e01dc170c3e70a02105c3da8733225a00041704077801601146d783e70a0240cc7728d9900ee00fc9b28e6705064cd47ad902302a64b2c7d746478c5a002c9af8643882e1edc39492911ff118fe1f493e08c731ac46884635aa121b3449a94ca805b03c40164633a1c210ec7c8438d9e6613f479642d59696315416a8c5c862f0c5c1c686eb0dc63472317cf9902a63d22316c5030a0242b2315c1f322c6021c0df46278da61b3413585eb117511c6238850d8812284a082c0170209104631b841087cb0f94286423d87be08f203fc77500fd00a61d380288c3f0f7c88846178a6a4692309c6332249183e00594ce839f0a4c0e7460d82b65382303d0c91fae202c78a460582b6171a1c4c49326d20e240744603a17e474c7bf43cb8af60f2a2f4c5ed0bee1a9a2e7d0472086132484440d581aa0c5c3718cdc8b93017c6ee45c79f7e054c84445c1869e0d5409592ea885702fc7b142d786920b5a082c42b020916fe7e3815121050416082847a8af306b426b4563a63a02340a88fd2865f0cbc10e456189fe419a2aec0650742464a29ec065098e0e8429e455388060cc42a5c10b0a79152616386db0dca310a2a3d0a309fe42922a1c0bf28ce00fc7c68f45019a3e2a2a0cd111a1e1b74671453d80da495414242cf98c2314c1678c5a8a730efc82142d7999632f416b8ce68a4300fc2654101820200c2114cb73166e08a45ac4519858e2dec61744ef88b6039a263c63b27b912d69e488a709de35ea10ecd7b043a172a226d03f02a2056c7e5442da8fe410a19dc33f0676172a208c62323350efe0ad81571f150db65a68d6d16810c5e6888d0d0dc2338a08dc11b1f690aae8a6847d072907ce33282c483bb065c36584f483831ba4169904a83670e6499940bb867e4a62005c00b03823ff2005c1c10366416c05d80ab0382002c18b8da107be077425484ab27ce0aaa08dceef101641a2005c0bb0156002c0f9403d82d6046a005c00b0382))) (q (q (ReplayFast.packedGroup 6 0x202c11fc0a31e09035e005879927c1018e07780632156431c00590ef028e40ba031c12b0016018c06b819d87be4e6c1a9816f09565164a5140d780c6413c82183df0d2a4efc9fa846b0d2a0f7c3a280d72421018e031823f033a0d4c34b870d0e121904322904f033a002c8de825d0292028c00580ff1e261244860419d85f2067485280a309c108fe031812b001608fc1a981610d2e1b2c35b425d84ba0c3a11fc06303af067482741b9901a3c1a0cec00b0a72028c30180ffa5861c9c399874701fe203431940ff893e3c7a031c12b03ae03fc03190a521ba3f8c0a99173205103ee84083830e8e03ec30940ff9aee37246f8891b02a608fa031c1d70016028c031814902d6137a031c1d7025634b40518047001615ac1a9869703621c244e8928b067e018c2fb857f279606742d1827f01fe06e22b5c42d09bf137c270d0971f9206f478344df885a3bbc248d2c30e4e1ccc4058fd5101a3f9a0ebc15f030e18ec31b8df12a361a5c821815b09c237da0c3c56b02564ef49da80b7008e5234043800b0922069c0c391c10546122403182850106075c0184491a77a02dc0af81411f3a512c0f9443fa496023208ac06502290ce698d833901f90d3e0b5802b82420e9c22c8a6711ca00ac249400f801e1e0a19cd2d7076e0f0c9cd42b9a4464c7214fc49d09fa1af2077c34f0922415438580ef07ce0ae4248829f069e137c21f833929723a1a19cc3e705060ce4a5c8e7e887f0a7c34e834f09221c2c07783e7040e018425d85ab017e11540928c7515be10fc3e387492972044234ec4df01de0a7c25681632126062410388150d3a1b9a348d08302ae3dd2271d1191445137e15c80aa888720042da433980d64c6c07e840525ad0b6e99f936b16450ae6051870b09220a7c1a780ef05720b6c37b905885b70ae4271869120b21a641a980fd040a4f1c9fa82f48573082c03982db18fe0ae477d8fbd241209f47b742b9928e0f9c19c808d16961cbc393819f035a06a44fd8bad18ca2b7c26f84e5063a0d1c95a877b19161d042b98a4b10e2317416982b90b2605ec627433984fa16aa16dc20b02c60ce45a58bad034e0b6c825921908850b6e1058c65207e058c5a5921905b51c2e1a78491209d1c1693f872725e11246248947701dd1c0614189b120411bf614191ff20411b2e38482f50d951bee0b19149036253ac11146f98256058c8a4944d1282536411144e1971a2e142708b9e81034fd422a80808def05bc34c83530e121bce102917106211a461028bac89c7081419c42db85be0b6c6448c550d22097a19cc175289a0ce447f8c8b09ca31fa19cc175289a45240b194b5010e31fc27184e518f6322c0158339237a25041d083550aa51246835849120dd1bc66668eee8ddf14dc1058c8489230d3c248829e8d8f022c395879f262112462928537190a082c98d8431108d0a7e14f849120e513ae1f39314892303bc275829f092213f436346eda71a2582248c29f01de13ac31483a1092113ae835829f8dda0a7c1a780ef0fe20f9c141909909fa2624806429f89d60a7c1a783a10a6e149467944eb853e1bb4077834f20a201cc1f384fd093a4d8c9b289890f6e1ed47a890190e521eb4090938d09d6401a14fd4cd01de1bb41a783e7053e52e4740429f87ce13f44ce80e9806a39aa05cc4030662280c8a681fb04de0a7c15680e901720e2a376c34f0fe2413a236c49d263a1cb489b872706b211b4a398f650d730564905843b233911b6292846c8c530a0c865828120410d3e314834f0d721b7614190608d8f07f497e8c2c8c5318a47f5862908a219fc1cc80ab186e14448a5923709321b0e0d484d48d6f1c2c8e0833f036118a631486b9069e03bc839849d09fa0f9c20b898926ca1edc3da87290f5a4e348248073025640ec275c35319c62c244b08111052613ac8c68795254d18a61a786b90c521adc07783e7082e1edc39486c314463a7a361d38d209118a605586b901de0f9c35b834f073230dc361804b08b205ac092837d01ce1444314890a8d8741cc9b28f6a8d6f1ae41a780ef09fa41ca336d2910e5e1d844fd81f11552149c08b822f0b2642542b246578a4e48e21a7c0ef0d720d3c36e441185063d8a1a7c28307ce028c1a784111312105c4ce87b5000200ec3998edb1ea6474422c93b51f5110461a78feb050613f482e434f80920f9c2ae81e9069e262420b899d0f6e1ef43da800100761ca451b8733011a08bc0a4834301462504082817501263aba1a7c4fd1fd604141a79076820b1164082434f874e1d4402486b7232a13f42ae81e901463fac370872f146e08ac117820d0686195c032812b074e100c2fc8a03069e104417e46578cae0a3c83a465780ca3fac75d8f2b24d600ec2b7872f0faa27ec51b8669247208bc28e8343273e19b44f0434f82560e9c6b380651fd6100c2fc8a030aa611cc1a786c30d8e0bf440e82070cae322c19d84e517591b7636e86b901de39e41f394b88dcf081c63f46dd8d7203bc36e828307ce10543db87292522288c72e46dd81de1b7435c46e1a52249ac7ab46dd873207f436e8a4708a2281c33f931b04162fb405581f7186e38dc8a58d2516951b761cc86dd0096049422c849906fa452c61b80aa8dbb07f436e916518411b761f384fd26ca262461681f71c711b668869312882319142e584730822) (ReplayFast.packedGroup 6 0x1d1a02cd0bf05a23c7a02bc0a3249e016401f808f0e4e1e9c399872f146e0d6425084390866015c3bd405987ee0fbc7894057a49e028c26e85750aee015c07d8f1280af15dc2ba821705a244b49288ddf00b2015c0bc87c1271e1c4209ac18d0256512a001c3f100b604840b581b102ea04d40019212867710b43df8538867305440ab832f9fd21efc7c9430b9fce1efc7c842ef84661efc09e42558f7e3d920dcd0a90372425a10ec525242107e6292927283eb10d417781438d820fc421f808d02ea1c9c1c387ec823b050c08e80630256028c26e807303f20b34110906f20da0d4c0fa41f980c6493c05181f9043a3c8c86190df05a23fac853421d80c6028c927904303f204ac26e821d1e3e3c4c7f58a8f1e0d087610e8149011a110c397421d842e08740ab8658843b01cc12a8151043a20347bf8fd5243242fa10ec2170e6a1ce44ad8a3728020b7c11641f9a1d643847f587f12151050e03180a320de047409584dd00e6050c1668353044241b40fac5e302ef329c64e8ae10a120a4c3f292bb1332442a0a1c11d00c6410c051924f02b605dc234814320d905de92780a303f2493c05184dd1bf643ac6ff90c51e4a3e443df808d043a3f9c397872702f205dc2508a370e661af488d8509041e1f7c3ae834703ea08ba151c30b0ff109565c68255158508ce7f38fd51d9a0b447e4421da18a10fc79241f9811a050e39387330e5e27ec3988f23101a430a09ecf911efe3ae41688f76823b018c0518407046604748378da10d82419ca13813d043904760318233080e493c05181f920de1b041518353023a52dc32086691b420bcc10e828702860cec3f581dd0292548424d848322d20cba0f6c3f103d90cbe8c2872d226e133421d904e85e70f34a038de88547018c837843503f202f425d8173040e410c25d8063054643b4356860c8547081c82184bb0466101c05186c1050e160c2c082a3077a01241d383792366458462b42a38146101c3608287079a1fb41e884bb07c2069c1454287843a0cbc19d8940832306441198407096a29ac322811c83f33d9425d8063050e00a6023924f02560e9c8cc84590d020df41de81f90052050c45d428780c6485411984070256028c83786c1050e0d4c0b589411a5a06740cb8de904390a1e031906f07c21efc09584dd00e610b410382870533067c0d687ed079e0a2a143cb49156a0956305850883f3011c15182ad0bc1067612a84ee81330faca47406381de04ac0318feb00920f741d380a3233235e4218809900160ce414181f92a0a07a4143819d20723d749269034850f3ce487a90f90a7640f20fccf1d204a53bc86d4099874e028c095800b1ace07e4005840d07ba46647f585870132017c141824d0856023439387290c0e1edc9b190d31e2e53bc80f41f9874e04ac6b380491af20d84298852f0a160f74a82806527660e4c9b9847f078a0f1c41486010d06169c14c870c813307e47778099218240a402d81f109cd02660fc83610a3a002c2c38217013209a413982750b921eac11281fb0a8a07c4179409983f2085c005840d07ba46642478feb049a026404587271552478c7d54099a17e3e2c7f080bf013107e6005840d07ba46647f58f25218a43848738f911bfa535c1268fe6833b0fa44c492330719018e0ce8063050e0e84077849101460f7c005863503f242f478894ef203107e60fc8ced244e340481c8ee709ca085ca324287833a018c1d080ef0922028c00582868923028c19cc00b21de3c9c10b8aa9205d0a1e14390b321720a0480c428783f20a1c1f489b120710a1e676922709fa40d20fccf3929ea40f20e6c63d03f106760778063033a0194095800b00e6073416683530d2e0ce438687090c8219148de815504ba028c1108149050e1e245708c9d033e25845dc4287a5861cac394879f0f6e0a1c94690f323923e7a143d2c30e5213aa0e6c0ef00c606742c3805f074204ac005849107be1a541438271277e028c28e81cd0862211c2d5808d0e521edc9468f0f216e3dec9048fd0839b1a541ef83a11ace134424c83c3079e12a432093730a220732248c0ef00c60674051806301de002c248849f09c216fc26f8f0b042e2aa480945bf8b7e346484245bf82b6547226fc12b00e6137c784821715524042270d35f216e3dec6d890b0893f04ac03993a1259607a424f844d09c24db4785456b82b61dca270c4df26da3c2226fc4fd26c62c245c687b7035a067c3948ce30dda2f8224fd35f1e1e3f4485b90b11f8a53fa248c00b092218fca3b90f323a63e7a248d2cb070718fc01f8fc5011e1ca43db8d8526023cc20ced04f074204ac005849107be1a540ce8287277e410c051846b0705124600580d706a61a5c38687090c8219148de815504ba05240b080a3070700fc047833f82361c9a0c3cf251fce43848f190e682ab0d4c09593a102d6028c96581fb136e06c206bc0d70a72028c005906d02aa3c7c10b8aa9204d05568e98eb929ca3d5206bd043007e002c9d080a3259607a4045872f0e4e28dc06b85e30455035e7928fe721c20554873406381ae018c141906481af018c077800b030e035c095819d0506426c84c82812019035e07780d700c5061e06b800b0f320a0c84d81871eea1a4401d933509fa42641ef8695277e3f1c904823e830f0a0c6e2909b030e3f1c2df808d0e4e)) (q (ReplayFast.packedGroup 6 0x2de8278163016b149415c409782c61b5c5c68097173a1ba436d8b73173e069c47f93ec812f058c36b80972086062c94c8b9f0dc62dcc0d382e927d9025e0b1834916e6069c3e293ec80b3015c01486d7012e437c01486d700b2025e023812b016901660238057025600a485190bf21ba00fc045805b0e5e1c9c3c5873323a2495c7f08175291a025c075824320860acc171405789760244095802900b202dc338805727b203dc063819f023a03fc2a38fc926062f8208ecf8d1e8a06f47bf40f7812210ac276805b0a85015e02b816100520164048812b01ed031e36b80c71f1a3ddc2ad849d0a4103de05b867101ee0564063c4bb0dae2b0c5ce811d170210ec06385471b6a429208ec8e10c4651b207bc4bb1f1a11b47bb40b7a14e43942698f8e80b3015c25d8029012e04ac0b5819d017a0b3425d83e101221b5c03980590cd2009c35186490396195432d840d0b5a02dca4480f701ce10c40a98fe31f923eac29687f481ef1b5c18282fb28f502de5618b9f16da0444192874110e223cc48386bb10161f4202cc16b0a6e02dca44867102a6016205bc537173a2e4433890a70a5640aa04bc16b0256067402386d702ca02dca4686a326a204a436880971176457204bc1a7035603aa02bc4bb00521b5c82186ad0cea0d2404b8057077e018a04bd043069219d425d86d70d5a51fc031c2411739015e014812b008e1b5c356948d20860d24122829d19cd00a602b806302f2018c02b80290b0e017c04b83a707ba01241bd852f1af204ac6b391b30d7e1a0c381870908fe069c27a409780c6493c04b4083842e4a448a3872703d21ccc041804d2259025e02b82830052018c0518097082203dc78291d329be3c5207bc3eb082200ec936409780c61efc02b80290016028c04b80cf85063c1478d8ecb29be4a3478a92db0f6d025e98087b70e521934141909f1fba202496290cc8053015c03180290506493c830402980ae03dc01480630506028c039812b249e3fac0678d431e3a3c5475b81e5230a3bf404b8727026a0d4c78d91171d964ff48d3886d12c227ba067d24f0506033c83240d183ae02ba067cfeb249e0a0c82e83eb249e0a0c03981e5023a00ec0ac918526ca1cbc393872b0e5a27ec51b8801222e45bc89b81d7015e033c21a8d73012d033e1418191026a16d47ee40af894202bc8d39107099a033c0688baf051a08ce3c389172569075e21884bf1f0e27820c8c283211a36f46cd9400812f46140ac812b074e359c7f580a3080e1b0421a809706a652dc33486930b220bcc1dd95211af64e4c0c891a8823b493c20840f780ae018c07b828327220a0c051924f023903de02b828300c6493c3f8904c812f10d40b982f9211d00a602b8063012e03dc014816b03ad08861a8834d0509075e34082af024d00a6141822103ae0a0c014422182d611641028c751696130463f40f780ae03dc03181798506493c83240f780ae0a0c04b806301ee05e40ebd24f2632432a0bcc283249e4c643f8909881ef018c04b805701ee04840b58353036205d414187bf0146493c7ed8f1902a60fac964841481ef018c927806300ae0a0c3df80a301ee1fc478240f787d60a0c03081530fe23f1a04bc06300ae025c82580f7281a05e414193ce82f30a0c0f290d881ef03dc04b805700c61efc09084dd00e6493c82585630e521edc14180bd1fbe01f48678151082e05b430a8ac281ef015c03180970506436425d86ad01ee412a04bc05700c6025c14181d702f2015c1418063012e00a6a0680a3249e00a422c8f15054643320bcc057012e018c0bc828303af028c92780291e32435ca77902082f3015c1418063012e0794a0687bf249e171c03e806082e31494377409780c6015c04b90490506493c3f89082812f015c14180630146493c04b909d023b527c78c409780c6028c02b87bf0506025c927811d024202f426e807300fa4bc40a8872f0e5220043db84170a0e1f7c48b8111158605b41f08f1502e216d4866409789760f8402b828300c61efc051924f02e2025c82490831dfa3efc8468359258a128473e87b282e3028c20386c105320a1c1e883cd0516069c3f6409780fa0a0c04b93e12139025e141867902e236fc7828097213d04767658fc728b63f6a080c38f26ee040207fc525064d01667d585271a2d015e08e806300ae052402c93c5094e410ca6a833880b3015c08e806300b2438c0ac8153065d016619d81490d2e0d4ca8d8d5b0e121afc330833b249e0d4c0a480a300b206344a04059801602fc07f823302a601648514177a04e054c7d540ffa1c2054c1854057823a018c02b906f1fd6028c9e283df0d2a4efc25394d502da410c93d84a70016493c11e8447046604f401d86952a36002c70d87270e6606e42278da123ed015e8378179023a018c34b83532a361c2435f80571b42198202bc05700c605e408e835301461374095924f001605dc85f80ff214505de0bb8f0723a63ae20bbc00b03ae0b340398217044205da0ebd0e12152474c7c84179823a018c02b90430016028c927817900920d841d3851d1af210c4020c1d7091e023c393873305a2203476e80411d710b462478f7f0082406a0ebc48f205a01047c84179a49e075a07dd4ef2035015e08e922100c6493c05e811d0016028c1778057238e06e202bd24f014635f4170805900ae) (q (ReplayFast.packedGroup 6 0x3c1492792cb1e163b249b1897b2315011e00180630016025c05a804707d6529c045899d0e5e13f44fd90550cce493c05b86ab0d15011e001809700c602d4090866700ca011c92783a10aba4b2c05b80b90ad610c4264905280c7025c031949f1de1018e04b80630792133a05bc53508060e849b985bb0b7a02da031c0c1000602d41a9812102d606c404b828300c602ec063c0cf1e29018e03180970182002c0b58003016a4d844a080c701774b2c92789d102a9018e03185d90005018e04b80c101ae04840b5819d07c2000c29a80b50a6e018c62783e3044e03dc03292cb022a02ec26384731bd903de14186fd0ff63b6a06bc3eb00c705ac1668121008e000c03980b50a6e1b5c1a981b100c64b2c2ae924f0742274419881fa80c7018c38040cf8506282c80e40c18182002c04b80cf2596493c1c140cf800602d400580c7807e4c7439487b7018e1efca2f80ce818f1e3420a40c1840e000c2ec80b507c2025c06080650806131c09080470a6a15741d0924f022a0cc49b980b908f211fc535801b22c224c40e540c180fa4f8205dc40300ca0484023855d0742493c08a80b908520cc49b9847f0972481c0e5801a812f000c04b86d7016b177c00585dc812f413c05180b5012e493c06b8eef001635f4166931d0e5e1c9c51b87330176085c8969251045a4e3c18e92a30f262aa46c58a6e8177493c870902d030e4b2c295920b1f21025e005808181023b7404b902c8103020479281471e250206a778080816f01941d08a030c7611e41988a6b08e6100c8a685f90d0e006c32086450c0214f40fd82bd27420d0417a819f061d02d68278077807e1b1c03b40638a4a211c21892730cd2018c5838ce112c22dfc0cf8bdc80ef47fc81540638a4a1584939405980b23b72014c761146e27ec86f8117204d000e05a8feb016e02d4001806307ba4e7c2978531001600a40518049249e15749598639013201dc0f480bb042e192c77040bba28e3d649c29030816f018c00180290146493c06081691e4102d603180030052493c0224063814602ec00180b5001600a405b8feb0506018a05dc003005202dc05a83dd1fd6466405d40c5891e4a44047902702b23d52060c00b02d240a4a7790e6816f000c0058029008a02dc05a80a305063bb4060821705064f142459041069207ac11692ef1ee9030614193c5211a427c1a481eb042e418a05bc0b5050600a400180a3001602dc031cedb1e2a3c6c2818062816f02d40148003008a02dc05dc28320ba0fac141850326ca0a9c7a940b78f7e0a0c505901d201a00fc1f582830a060a9c99a81531f5102d6211800305c248ec82d4097a476406a040d0a923fe40b202bc2830189000e3598057000600a404090150506427492786472169020601f800300ae333401486fd249e527c11a84f71e5d018e1f4898880af000c3f8802900ae0a0c11f924f01463b643238f0a80af1fc402b80030052199c92786d700c60204a53872520a5018e92783eb0c5a190a02bc17100ae018c1b3405780060a0c0b880290dae0fac0319083249e547c646841700761edc7b787292596015c226808c80c700a4339834900060a0c0b886d70416025c6448c650d5a06b403192190d222d2a04bc20b1912319498588d9035a0b5204ac1590ce24614128872d076651c202cc46100b6406a02bd3a127ea09643a6400380061bc48274003a0d6000c014805700b202540b780b5209d025692780c7012a00ec3ea83b3012e151c89d90a2812f0ecc935872d226e02da031c3a100521b5c37c81a70416319202cc029208619cc1a480570006493c36b8063012a016407b409583f23dda02cc157012d015e014800302561b5c96593a100ae05ac0ce8d2d010207a4048828f00b102060b5812b033a011c22a91aa80b30164046931d0cfa428a02cc1e90742493c032872f0e4e28dc0c3822f0456100c50185f906620d0c10684c708e611e43008de90b9623fc364865518f20c3a02bd2cb00520e8436b90430ce602ec3a682af285d000e8358081000600a402b812b00e603040b780590cd2384c70883b7077a044409480911eee3dfc09e931d07e20252088c12b031a0954968926b08fa1cbc51b86fa80b33d94935803b00b21c9c3ea81b10e660ecc0ba818d24ae50e2060c00300520304063c67120cd03067b2926b00761cb43ea9137209e0ecc05bc6b920cd020601480570006410c3398091010211ac046872f0e4e27ec39985930a4a425c18981b8810300a482186730dae000c1a480b700c71ab429c80628007015c26e812b00e602f406080030976020456f8c7f0e320442001c057018200a4833816b0f7e19c40fc8fc9212e12840a98b4b173a0bfc00140c18f7e00a436b90430ce602ec3d493f50e9a0edc31286a50caa38340cb886726820c5a05dc02920860d2436b86ad085a018a02bc05720d5016602c82ff0eee2b7c5a580c118a901665878c89173a030417b8cc680af016402b812b005201cc83380c7017619a4339904302de3844218811d025319ac339926b017e1cbc5618b8d169628dc3748b73045a08bc0d382e704260a5c5908b6d04660ad208ecf8d1eee3dfc7a28359108e016c2c49262817703dc0b78f650dae02fc5c68b9d16960bfc20e8b7301761b8c5cf40f7a08603dc048926b08d60cfa07bcf8d0e0a3d12063c05720ce) (ReplayFast.packedGroup 6 0xeb484594d2816f0e641ee83770b524f3408591b4816346f447686970621026622889e5073219fc21780978a5e14c422883dd01b24a4c9214083816a16ec32293668103077c10f406f87ba15fc8da836480cb101403588230266068c161874f01e6076c12f401787ba101403591d9031205843b290ff03c60cd40a0801707320dea02bc2831d1d00a601480568093042c024405b87ba4d32024c3dd0a62012202cc2c50cc618aa02bc39908021f6c23a91910216004c03791bb0aaa0dec2fb83bb220213c40cb86cf28ba047c5314049a3ee0f02023c28320c500a620380290732042a015c2831dd900a61cc8331080611d48c881dd0a9a047c11c89c4801f3c6c0058f18800b002c82a4003808e3fac00180b5005200ac2ec8697008e0f741a9804900b2000c01585d9016a011c0148057000a1a5c1a980490a6a04ac1d383611ace19846bc859b0d7e1c1c23f82f509ea067c18a400580ae001401580470f32028c141804902560e9c060800f09fa434c80f80831e2d015e0238003010200ae0148003016a02dc0518003008e00a405a8005001600ac20386c1086a0a0c05c842b00ae4184002808d0e521edc20c80050506002c046872d226e1cac8b78727222e1cbc38a8a3713f6011c1d38751000600a405a84070d8202e421a82cd00e6075c02d8fa91ea600ec057405b955219b4106853f0c1d00ae1f28283069e417c02b84fd001f0a0c4c493651ea500160518003016a00a400785d90d2e011c1ee800506a60124015805980ca0e6c929921d01c24e7c2cd852f249e157418685f5237a379ca37402ba18a03ec789400f800a00a400180b5016e416a002c0a3012e003c0148003016a0d4c023800b000a05bc34c931b08be1bcc102870705ea0c52007c0470052000c05a800f000a025a007c3db233d00160518003016a003c0029069005610d478f8f8b017e050a015c1f51ddd00160078029000602d426e800b059a00ac33d80051e463c7c6a38d4928ce3b747668eb90a4e52b409c8aa113fe1cbc73e83230ca60ad42b889fb01621e1c2c986770efd001626e867b091e0fb41ad838100b6031439787271cfa27ec51b87610e661dec072805923a2495c88d81f11fc23f946ba8f4502fe05f4107822f0162149c2b885730b26001433b9282805705841a9894102ea0314393873324ae3bba007c029000602d41a9812102d600ac04c9069036205d400580c71e463c7c76e8ecd0a4e07c400740c78286495ca808176817304841d384590d020b943a8822313c219148a592bd0b99026609a9068805700a40b58381008e13740154029814600a2040d2210bb1010622f94468053011c7f583a70092000c29a80b50082157492780290102002c1b0921d1af2036c2cd8599276610c4a37847f0132411c05c924d09fa3d3c2338eb28173402c5058efe813301c404c87670e524e3437040818052011c0208003016a176429a83a70256359c198811508f229ac2018aad074e0cc47f580490aba493c095810504164dac0fd86450932006c22b820901023c0482383e7133a13f48224081874e0b3a014c04700920104927855d074e000c05a8feb208600a40058361243a35e406d859b0b324ecc29c946f08fe01c41a1843c80e31c1c8de93228083011c1d3812b000602d46b38feb009214d4020828300e20d846bc921f0cc2036c2cd85950b32030404086bf01723bf4505900881030e9c0248d790862487c0058feb081a093404082f90b9d030614180c681734e340ad872f146e0264383847f09ea067c3a940998256359c1a18a570b8102061d3921f01b619847f5824d05f205cc1b688850cca479a038c003008e02d402085d900e20a0c7f580730416020404c843505f205cc0468b490e5e1c9c395872d13f6445c8b79137017242247808f71209203447df40b984160a0c05c81e500ad02e68108f8503e20b6a04cc2831fd6411c86881e521910206020804705063fac3148057053e13f477e8467201101c634086f5268211648cc83a7025601240938389033e5482020c0471fd60e9c02490430052002c1b08d79243e14742188539008100a60238feb000602d42ec8071074e00a429c9043011a1cbc3b08a3713f6082c040843502e62d12040d029022e4392014c0471fd6000c05a80710a72410c046872f008e3fac014849d20d6023439691370e5e27ec17681d7023101c61d3812b1ace3fac02485352332116434083b7077627849da86f50c8a10b4046872702364e4ca9092eb033e01c40934077a7c20f9c04c40478146011c775804700ee020405c40bb9552405a05cd05729de3fe2040c00b20aa385c7fc4077a09e011e051808100ee011c00180b50bb21a541ef93bf23fe3b5c8018fa3042e537ca32817b2001020603b803f001647fc3f8945f1dc501de0518077008e020404bceef1ffa53bc8364081801600fc8358ffd0a56022c15c8727249e05240b1811a80ef01dc333904e80ef028c01f80770506032a03bc081001601da031c25f2682095c14e85eb1921011e051806320a2025c0318283008e02ec7878f0507d202e475a936509fa037a05dc063012e02ec33383eb249e3d846d890528177011c03180970cce493c96580bb042e282c7d38d35202502ee80b8281216d011e04b80630506011c78280b91d6a4614394924f0f6e4d8c78540b98506))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4a015c0011c55006e0008f22802f100425381be8013021c2568617277d001e32883b4800b19a400d40018002103c0014001800200ac0048e6a800300241418e6d00020f9c1d88009000a014c93a8e62800300241418e6d000200142c383990806032c003805300b5001e4c480091cad000600b82830012000402b8e29042e52fa000c017000a0004003804113ca19fc0198caa800f0e640048005009200a2000c001001200142c3840f1a6200a4003401780c20fa400b406180ca00142c38399186e01840a4807d0cfe043c288923680fb29f4020c05b0001005e00482831d1e00040028587081e29f4003cea70a02017a000c0090002001c1f483e727c629f4753400780020a0c0028009133a105c041803b0f6e1ef41d9849b0e52256c51b88010b1a163c0468669097a052403e8089041a38bc0208e888003001400480170f6e1ed4394895b0e6649ac045808d0002001c0a483b30936163c25e807d225a38840608e2c80fb39140608ea0800f001400480170f6e1ca4045800700f9010620295070082104c2528e4680833a740208e4281130014115855f2841020e002899d000e002403ed1ed1ced019614180091cd9017e2ec80ee80b7002473984fd1ce1014e0048d2b005101260768d22808f149c72b400980560a0c023800903ee52e49208a5b23be0f9c782820d009a509484d4009808e00ac01a8a230e561ca439187b7001207dc27d924114b60e44946807b0526350469e831b00a20862004c0050056288c39587230e4e445c39789fb006a011c20281f709f652e43478a5b072201ec14983af07620f9c50d820d0636002402880530b1a1ba441195070826148c0ba8dcf1ba23f34044813b0f024b7416f882710c5011e1418047009249047764049808e00ac141800503ee288ca5c868f14b6477c39783af07620f8c1f3814d041a01344fd858d014214740ba8a5f032a476435a4047881e02ac0fb80050b0e103c53e8399266630dc23c804706624d6c999847308f230dc9f381fd18de14d405a85bd14d6208c0c993c90106082c5f340478bb2159c0778c210dae1dbc88286d3054a0ab406a400f816e3122002c283001e0014736400f800a1b74207800b0506001402392412046003c19494c723c21e641069430808f0014141831f1ff5001600288be802f105c9ac83eb1c650016002805f1cea011c04c804707ba103c005806b080a4f9c042804914fa0e6490e8c37266611cc037801723ce17f425c92bf0aaa17ac0e58665237e04cc136825c8093103c005804707ba10149f38085040629f41cc921d186e4ccc239806f23ce126c032841308ba0624024820d00b601f42d48431090219a40d88149011a450c396947122c9019661b820303fa0be40b985fd16464afc0328e58816f48bc631407d816e169437f85e8808f00ac7354005917e0014023820503ee07f40684047808e103c005800500be01f404c93e506523ffa03ec1fd03ee011c00283dd081e002c035840527ce021402f84bb01ae0e6490e80bb186e4ccc239806f00fa06fc96b837501b246fc209861f1655036661b840f001612ec95f85fd002e080c5f340d783fa07dc023800507320fa460d84fd0652400205dc399266611cc90e83dd00d6101404280d706f501f61ee808500b60ddc8df924303962cb2023ca7d000b00ac023840f000a3fe40f7905727023baa023c02b20aa00ac207800b008e4d7c1948ff8808f00ac207800b2a0e0834023928d0175011e3db8729144500ae023802b2809011e06d802b80725324023840f199a00e406f80e5005601f49aa83e71de501f62078ccd050600e407980f7081e49b497c8a1b28a201f2015c0e5008e103c666803900560364023840f199a039401587f31dc214942f2402b81be011c2078ccd050603cc07280f7081e333401540f7807211d44b7852503ee01340dd40e5808e0afa06fc0df008e103c66680e481db4d248c8804d0a7e44b491e868481bf037c07640e581ca388a076c0db01cb011c207918f281e08da06fc2172539036e73a8047881e002c0238e77008e489c72b40c783de44d4076807a80ef076438e404780ee0454207800b008d01de06d80c70072517c207800b01ca01da063c0db0b0e017c9f3840f0016031c97c843100d610141b493e101be040407d40df8392243c8df40db881e02ac08a8587081e036c08a80f701be474c01c840f0016288c97c872f0e5210c43b087b726c63e7c0b5812501ce40dc12181ef264a478207bc0df00d6103c005819508ea143427a80f70962066c34b86ce81bf044408a94771afa103c0058587208e037c70c938d23a607dc27d872b23be0d1c1a2872300a6014413381811bd5045601c9452822301ac202840f0016541c0ca847509ea0e540cd8a2e820b1b0499e40e1894e0f7c99e82bb2716115407041018bba011207bc409001611d4a839101280613d41dd81e3067a03da07dc3e907ce43e207bd1bb0b86168a079c40708023c6a072c3df081e002c253879d0f6e4a3477b40e1913648aa06fd0f3001643c206dd073001641d206cd40b1e51035e024810081a30e645f340cf82de1daa065c9e508a219fca458013085e280c8a684790a9a452c1c592370d85031e1ef8405010a129c13d81bf0afa11d4354927b0d5d03160c6944c81830f6c22f8df50b16136205cc16f01b2) (ReplayFast.packedGroup 6 0x1d4016822e822f138c7e540eb824600ec036802f0186049405e812f007a4ef4511872f0e4e27ec51b87610e6603ac823811706ad03ae4df817501d607cc8c4412380da02a473580c38076049401784030186485423a81d901cf0e740c7810b0a2e464424b83bb0962116c2a692e50fae1802061c02f007607641ce81bb01ce057c0c680c3037a0672061c091073a06ec08190f11fda048c39b872301850636a6d80e682bf0e74092815f007a46e49a140e7807600bc0ec80a91ce6039c05480910206063498e872723c6391a0c6c0a91ce1039e048839d0376040c1988403021602a4092815f277a076c0c685531d4a3a7c1378e6525221cb489b803d20920adc75585d314d606dc3228756807b04949de8403073a057c0c6810b0aa60cc4054803d06a2094c07381fd25ae0ac20edc403073a057c0ed818d8a6a06349eb41db824a4ef40af839d0aa61494423843101ce1264129934083b3002c0b3c0032999024e0d59054805f00ec05e8091005e06ac0b3905503b2174c054810303b639fc6e18dbf21424264027803503ee288c33887270e5613ec52d8a990e661c8c10782190125076e0ec81670152078a0ecc0d902cf00bc0d58166833b47fc7d6413d812202ae00180aa805f00bc826820900160ff42bd8227005e289c393813d2522396a017c223044e0824005803b005e06e40b5819d23fe39747d481bd83ee45ea0ced1ff203900be104803b024a088c113809103b200bc0ce81bd03b6056c8ff900883b7176c8b98e5c837b3a248ed901c833b002c1ec857b0d2e4f4c2d1402f807606f40ed802f033a079c2ed8e8a805f002c1fe83d90af6021c9de81e9005e07ac2d141e780160ff41ec857b25861d1c90887270e5a10c428e91370b4619a40f881fb13aa079a0edce8921121da486741bda37206f20ecd4a1065506f600583d90af607640de85a303b65022111c2230411089e10480a90015088e2bd800b07fa34e2104c167209a059c0fc81e3a3aa39aa0b3c1f90fe2078c8ea8e74820711540b583d702ce040c13e41e39d1a013c0f141fba3c63dcc7ef41dd9a12050a0c7c39d2692004c00f812508ea125c4ec91a9033e25ca0b5c16d08aa128a081c16b024a1d3422a8771288a4c6415784a9092a1264081839d08f501b6001800b027201b407240c380721fda01dc03b018607ec00583d907fa06ac2bd8ea903ba07ec0c781b9045a00ea0c7c03b018607ec00583d907fa06ac2bd8ea90412063c0eec13d1ee9063e01d80c303f6002c1ec83fd0af644540c781dd044642640ac85da844700ec0fd800b07fa06ac2bd813c841307ec00581ab07fa0f64754803b018615ec09e909a831f00ec06181fb00160ff40d5857b027a3f1a01dc1fb031e06e426e80c300160f641fe81ab0af64cb475483a91cfe38f47258a270e4e00ec8c28e1b05223a020c7c0c303f6002c0c780a91c79063e06181fb00160f641fe81ab0af602a47548e7f031e289c1608e80831f0774a4282271c9602fc73f82f11d05030e061822303f6002c1ec81ab1d5215ec0d5800b07fa07dc0c78f628187088c0fd800b07b206ac1198ea923a6417400583fd035615ec51382090f36030c26d423380160f641fe857b03ba08b605f85da8413002c1fe81ab0af60822111c22303f6002c1ec83fd035615ec0548ea91a7238fa113c3a926a5088e0fd800b07b20ff40d5857b044606e499680a9017e474c9618727144e089c1ce8e88844f002c0d583fd0af64b0c3938a270e8e10c405494df00160f640d58ea906c63a42111c1fb0446002c05491d31ce1088e00583d907fa06ac2bd935303ba02a405f92c30e4e289c1ce8e8b1016393210cc02d00e907ee0ef81fa842f1e3c9514209944e0a520dbc5d3073a0cc408f855306aa19140db82fc83f707e473587f11cea07e6054800283eb191424c41f18bee195493341eb8bd2499a0f4c4b3074a00ba0f3c15f01cd079600180e480db536c06c403d8026007c01e806c83c747848104135800604d20efc035144607dc18341dd810e12b40df41db80160f640d5857b037a0c242d141d980160ff40d5857b048d075e0f381be827b07dc0c74061827a370403040af829e02ba063c037018d00461fd801080130f7c004416989ba05a20e9c4af08e106f66ca800a8377131400541b9830e074a0d5c5d10015067625d86048323072c3514145896e05120c6c3bb0841062e51191851c71061e1ec800a83030ff400540118022128a000c001085905fe000853882fb00041dc417b8002123a0bcc00127b105de000824882e700042824171800234820b2c0012085058e0008da082ab00046fe414d800238220a3c0011c01050e0008508827b000474b413b8002430a09cc00120d504d60008e948267000484b412b80023c1a094c0011b8d049e0008f64824300047c6411d80023e2a08dc0011f2504660008d5e822b0004873411180023a62080c00121dd03ee0008f4481ef00047da40f380023fa2076c0011fa903960008e6e81bf000483340db8002416a06cc001209d035e000906881ab000483740d1800241b2065c0012189030600090c0817700047bf40b78002406a04cc001217d02360008de081130004863408380023a6a03ec00120510196000902e80c3000472f405b80023ff202bc001204d014e000902c809300046c440418002)) (q (ReplayFast.packedGroup 6 0x641bf4081a86e125424b83ab06e246cc040851a81f3078c053819524f213d4362840909e612c4968941f0dae028c26e8125025a1c74165914f035206bc01b817d16522cc45938b2f1626050c18c80f90fba1d540c24225823e290a08ec0a702c500de05f80370239078e053800b199a028c2e2822503c604ca112c0a70146039453e802e830f1b5c05a8bec8107000c0414181814e067204bc451012e0dda0add31d0e561c8c529819c814b09d42ff853503020fec04a80a5030e3aa42ab80a702b608e410b81f7007245648948245079604da0c3c3d90a6a060404a818704ea09a405281ff0be20f642ff85350302025429983bb2696155c29a8c3519f2120c28640a5830214d41fd83a9014a108494b82590489061e11c87f1048906060c083fd0a6a061c1ea9178830f06041fe85350bfe09d405382390fe209142bd81871d520f4a0c0c0a704e609d411281370bf61b5429a82690152056c2b381ff03ee30fc61c85b117f5057e0af81e7050e19c4701872f0e5a06f44fd913702b209441d98180851f47540f2428d873a0e8c145c25503cd04e609c83ff07f207941ff83fd03de02a41ff85b703390a1e05481e71c060a0e8c281bc842702a41094181899a29e42c94139800603940c0827b01ae02ac09c849d08161014068877d01b5060600180e5015610140c0828181a209f62db80da805b297c28e802c84f710241fd80aa84db08d432b818e828f011406a408d811a50fc0a34267982e31143748c3284bf089c1a481b684bb02a40554259815206748b3825787aa088a12ad1d5039d094e9f3808c849f0214127400f801e3b0a126c00f189d09260078d52848f003c6a74245801e3542121c00f1c61061600781848483003c78c423f801e3c32095c00f025508e60078d3e846f003c75f4235801e3c6a119c00f1d9108be0078ec4845b003c7694227801e3ba2111c00f1dd508660078eb6842f003c6a14213801e38a2107c00f1c4908260078eae83f7003c76841f3801e3ad20f8c00f1d8107be0078ef683db003c77e41eb801e3c420f4c00f1e1d079e0078e2683cb003c77641e1801e3ac20efc00f1de5076e0078f0a83b3003c79741cf801e3c120e3c00f1e3907160078f34837b003c71041b7801e3be20cec00f1c4506460078ee2831f003c76d418d801e3cda0c5c00f1de9057e0078e3482b7003c6914041801e010209ec00f1a6d00ae007802a8037003c00d4137801e3552097c00f1a75048e33293a2822f01548f04111832a049496f40fb801e3bc2066c0cd037d03ae22883a305ea316424c82a1232d039e1e6857d0afe165ca2b40e3838e1a3200bc39d002d033635784f1096219740df40c38d6213fc619401d873a464200bd349003a005a059d245071d02561ea83a3265900561d18014812317541384017a3224d2428a8016802b48d425383d708a231646f9922b002a188428981e080db0aec99e84750346255a023c473095251aa007c1df03ca02a400780471ced013e0ac846e808f53bc72b403b8006044201bc15902a603ea016c1ef006e1c8c3af81c4801f00b409e83fd07aa0e8c01184210376003c01d8535015239d40278029008d013e0548e75040a07f40fb8be920f213fc83f4047a3aa418201dc00f027a00b41d181bb040a41cc1ea83fd0746108429a81bb0046380c523845118b201b46f9803d1a2617bc009812d035e06a48cb80e309aa4124100803381724ce2007c02d027a003c03680a9074607f41fe804f07aa108429a80290376008c701803301221cbc39389fb008e025428e9113150a0dec2248457002a37a40c882772366146c2dd81ed03ee00ec83240958b2619c48ea9064808f27ec73c8671008e164a019c13d005a0ff41d1800f00da02a41ea84210a6a00a4019406d874606ec1ea845128aa1dac0678c590c42067c403404f9ace068ca0f40339ce2475482e400f827a00b41ea83fd074610840dd80a90046380c102800f006610c4048872f0e4e1cac396806d146e1d843998723226e013c01a809503ee08ac11780751b6e3db46d9900520fa083c1498527262626fc0e78216812b02548988f6881234a440c5406d8e5a39e489b80952262390a019c4bb07462a1401e8d13035226845a3400f827a00b41fe83a30376081405481fd07aa008c7018033009e00d4511872f0e5628dc391800f22ca01d45f488e9021200f422b819117e23ffc83b86e9270d00f61d18df3150a126424980130bde186c45d914b04de143c23d400f94461cbc51b89fb040a291c2288c590a3a344c01e8593041a19a470884d523de0b240d6800f264607dc16c904a806702a41d18e7108a231646f9851d0066022c39789fb1cf2164c33986691c2239a201ed2770762193a01dc671058e3114618815d0dc63052017d1d501b500b601d802f08060494016921508ea039c036402d818600bc201803b012201b41ce81bb0206048c0278035005a024c85a90af08420fd406683bb1f9e462401e81752092056c8d1402d824600d40278091007601b408180c3017a03ac08b8dcf1ba23f34856815309424cac39787270e5607dc51b8733222e1c8c1158075045e084c10780b3005a0a4c8d181370eba18bc50d411781d6048c01a804f012200ec0368103018602f408b8a23019a1cbc393872b1ad635bc51b87330e4647944df820f03ee) (ReplayFast.packedGroup 6 0x56c03c8041046900ae00d800703c2001c0fb803f0032003c3df803b25861cac391807900560106026949a8077054c117402b800e00862db81e48037474c0074017800e005c3df80150032003c0549475003600a401087a51cfa288c141402984aa009a010c525227e10940de4017802e001c11740178052001c00c801714461cbc38a8073002a0084092828d03ee47540e78475003a125c29f863d049a1592010c7f1004100a600380190042003c0a98015043a009e05481e68043001c00a800f0032005c0a980210862009409291d523ae0902010c747047d005e0038017001e005400dc23f23a608da00bc0170036003c03984a1002a006400391d51446296c3cb872b02ea1e7c89f81cf051a11d400e89d909f20eec99685bb0f11006e00381e0802f00640038017015206f200bc00f0942005400c814f015239ac21d804301fe149433c836f0f361e8488b873f226e02ba00ac0190152001c0c08015002e16dc0f740178032001c052802903c9005600c80150356025200ac01907aa02a41b4800f000e005400b80a5074600a4011828f02bd005e00c80a9000e09141218017006a023c395872314a600a41204015800e00540c54017801e001c0a9815903f61efc11b4015802a005c00381370052475411a4017802a006400380a50052288c39789fb006a50fc1364015803202a4003819c802302a400c400f800e008400d8017004a006c05480170022003c00d83d70f72001c107816b002a06f473581570439005e0108011001e006c1eb8007004e47541208105002d009e008801b002a1fc403980110036003c003828d23aa48d403681ce8037001c010801b000600ac0088a230e561e7c8ea913f0082522c0954021800e02ac008800f094e535434a927b07f617540d6819f22fa1c32008c00701f5003e00380fb00420064003801107f6129c00784f3033e0182007c01900fe0064003803b0152004402c8027051a003c10e4059800e00641eb940d292a10c497c8222804300640088021094e001c02c820702de0186a348027036d016600c801107f6129c02c81a3035213cc24088b680b324e41fd83d70842137442181730fbe1f7448b875500b21dd454e892912460c8403b88c3034e0184149892c80ef03c40c24061810e21ac0cf8937110a03d405f811280b3021c25384dd2712065c0cf81a728d2539c49c8953125224b437181dc802300641eb83fb094e06fc03b85810022108429a85b9271213c40cf8058802302b4051801907f60f5c25381bf00ee09dc0da856d007600840408011040e0b140d680a9083e01843ea8c6518ba070463f40ad80320fec1eb84a7037e01dc2c08277107e001c781819f094604bc35440a3802a0062040c3d7014501de00c83d7004201dc1fd84a7019a06fc04085850bda01fc35280a388fa033a040c3d707f6072c03fc47d28a901de1fd85d70841018601f80e880b3129c1fd883f00b100ee0038021031500960548242804300849e28007044e006401d80c5045e05440db8349094e01840d6892d13da285ca2a824b0c3a02a40124061a8d222bc2ce888480b3128c21381d4804300641fd84a7107e0744010403b87ae0fec03f8059066e4e22012c1a1004e23dc8a9824a804308f405283d707f6129c0df80e304c900660558007814e078c06880a301ca09f40f1800700320654035819b0d9e12c48804007803202d4051817d032a13d423b847500760524010800704f201842428487004901860a487af032a13d423b8199283e047469982210001001e01d80610f5e065427a8477029200840cc91b7283e047420484dd0e3a048c0008037059a049456e8ba7187e3034078800680c305243d78199025a34cc1a8800080430654a0f811d014610243b78021025a0a94699403b8f5e065427a8477236e12c40cc941f0146047400c840909ba00ec3b78021055a0a9418b80d480772e9c6168b37187e00ec61e8bf5180a01840a181dd0fbe303479f80ad1daa09ac1008c3a80c31b7c3718c3b18261864180403b8db6184498381428033047400c402180ee0a1200cc019004211fc23e8481014e065436b80a309ba05f40fe8c23174a2b6c60d829b01e2050c3ef87dd1e7e245c3aa8ed50306044c0c28c03184a02f418e87771821008600c8475014e1b5c051819509ba008401d817d03fa0eac6118ba5183630640a187df0fba3cfc3aa860904c2098c0c2403b814e028c0be801908ea074c2328195283e078c204808500761d6c5c480e500265094106806100a6045c065406180c2531c05b406185d6381a01dc13b00ba018401d405d80aa47840d740218032029c0ca86d701461374241848702fa07f45d28adb1836306407881430fbe1f7448b875519e20614601826110f20bd200cc1e3032a13d43628019104601ac2048395257e153c10f401981f2065427a86c5081213cc25881e3014e27cca0f80a30032509438e802100d2089432284970ab20eac1b8851b236500660ca941f081203e427a86c509e612c40f180a7014627cc00c8111041a0394040823900ba2eac10193e8803308340ca941f081203e427a86c509e612bc25883bb03c6029c93c80a301ca27cc04294370102190402e8bab0c020064249846304721d6c2d1401981ca12241d58019248608e609d8aa9035f16dc029413b819602dc6e0813a8033))) (q (q (ReplayFast.packedGroup 6 0x2c34a8689011a0c5c00386cc811b05a4005832d0836001c2d08045022a19fc2db80c08117004c03f408798261ba461e407380e607fa008c1f90021006e01d801a810b0f7404b407d877a039a00ad4b1002901ee030808c80f3009c1c24077800205da032c00102fd00de000803680af008496b4053800e04d2028c02b0289012e000817a807309ec41f40318002049a016c001024100a6000811a8013000405d40038232000603b80db000201fc22c804b07320df428e80670a7e04940018011144607dc397871528561592000c06500ee000c008800107ba4874a7e8099016e03b401a802d02a61cac047400180ee036c00180110002008400e890f008d0006005800100121b5c06c800302fa004401c8359000e019405e808b25f21cbc393872b0ec21c5439180c700f601e402b805300fa014452d8969255616bc2b44009800e00a2000c007001600240008029816a051a004c43100ee052406e80d300121d1c0994009803a00248af80308013007401082aa8003019403b80090896116c0b191f70006004409281f70052000c0fe80008053000c00881b1068613ea000c023004a00a40d3802b010a0594000822916522c8c2cf859d00662cec09f82d3164d021600580070d2e021406d92d70d6e1c1c2cf928b0cbe00ca042c69700162c8c5f480b117e21c1c26192d70131019603280770006004404281670266288c1ed872b005a02da042c00304750196503845501b2059c00580e102da072405a804523fe0192040c0b501dd01fe0b380d880ef000c220400984a60022007c00f001101d6127800880db06cc004400d801a075a035d3f1001101a610d800880cf30dc0044063a3b20022030d3e7001101664118008809b00348f34047a37e0022021d0fd001101060508008807f01a4004403d80ce002201dc40b001100ce00681be80630034018402b83120022014c09b0011009e0c98008804b02740044023813e0022010c40500110076035800880331a7c00c86e90dca339200ccce70dd6346a009c0a70011003604280098156008401580190316002400e8525004219c405580a900224fec89f4009803a006400680090156380c0098024803306ac05583d91d52006405581bb0752008a00cc019001202ac7018028803302ac0d583d91d51003600480ab1c060064013823f0c6200341fe94ed0515003600480ab1c06009c00c823f0042003409c94ec804f02ac0108027005702a40064027804e00640c5402781560ff431894ed0047056c0f2401d815600247018222803302ac05480ab004200342e983fd0022288c395879f003200740554019a27e0062010c0090156040c07d401d8fe20a32004c0070011004e0c6852503d50026009822301560084011800923a6475410c400981560e74011800907fa06ec01380ab0012174c0118013003a05648c2872b0e5a1e7c89b91c903b6024ca8681ea803b00740f9402781560e7400c91d3003b1fc411b4009801203ec12e800c8027077c00e828f0026008c013801d01560f541cb92e5036e127427f81e1015600d41cb81bb02b2132c338818a804f02ac00680730192084a011c00901f5004e055838101520a3c0084009800e002401380ab07ae02940118451074631646f981bb007a344c2f78013035204b4087820100663a4a013c1ef004e002405583a308a2316428e8a47014a0f5c015818f04120fe402380bf012e070c0c8402b80123fac00880ab03ee07f41d1845118b214745238dc10056086412080bf029652b436c81ec8057002405583a308a237cc0098c5901d602941eb83f9008e02e404b90490416530c11b4027801207bc7f585b7002100260048222803b00840554009801200740558525004b47ec010c0a90021007600380ab046e00741fe8025007e02ac51181f723aa1cbc39592f904821c5439184311bd601e4084804d073a12640e6914c803b07640e28249048e02ac012801786b2288c8fd84fb14b61c9c39585290a3e4be418d8211034a1c8c21b8deb0bce0434a11400984ba056c12e81e1003a02ac1fc801107ae3aa41ce86310216002405f801704be13ea00ec011042e288c3978a37015607dc8fd92f90a3a10c404887a3038e04c40f6401b873215442a5811f03e9005e1b48747242210c43d1824c801b003400b401984ae1082006c1ef003215bc008803507e6288c1b987d50e5e1c9c39586770cde19c440089690e4616cc1af800d06ba370409e8035100a1e3c0fb8a5b09f601d410a82930695006600881ef031602ac00d801103de062c00b80ab09ba00643b786d300420e740db84ff0d6233ba00cc3d909ba00841fc81b703420b5c00c401b8b6e18c40f2401983ee030a00bc00703bd0056144806280230604072400f810a0ffc0df4007800e003c00c83fb002a005c0088027006a07dc00d81cf28ea0e74318934908ea007411981bb03d6013405984a102a64cac2f6872b0e5a1c8c89b80750212271424b8d690862057445d927d099a1f8c01d401b800e005c00c80150022009c01a800f287e294c0f4872103721ca499582328023001c00b8019003606ac00883d902b63aa40f2401b800e0044015800f003606f43df839f25861cac3cf803f0032056c109839d27a2145a01dc6690db6099a015c0110036001c01f8019001e00ac0f887bf045a4b14395872303ee) (ReplayFast.packedGroup 5 0x46f4008889303ee0b34334805f00020d0c106909501ae006400f830f02c203dc550817500b200ba00fc30305ea2ce200cc007237a02c418684e917dd005e007801301be001c00980170cd2004406b8a230e5a44dc0118f72802f005c1a184fb0021005e00b80130dae02d400f80070022009400c401780261b5c00b4025855a23dc03985eb04f21b4200fc029001e00440098007004a1b5c0a48065006e00ac028802711fe1b343688141003e01a2014c0130dae02d40128019035a2e6a012c029034e003c014802500261b5c0cf802b006e02d411440298022243c02086d70026001c0198043016a00a401f803d05520ccc2f94029805207dc00840418dae001c3138033800e004c36b80b5006500e6511872f146e4e1c02d40338026035c0b482050d4d005e05a80168053021c616402783ee152428c402382b200c200bc0170a821ba43718d1e802f150467486db19cd003e009800f002e00440fb8893040a061a00bc00f0026005c0038080802f004c007800700be003c00b8013000e03bc29a8451004601841cc80670037006c013806a8047004c0178010802f022c007c011001e00d400b81ab002601ea007c013001e008c06c800f002e02d48dc81c88047005c22881c90169003e008800f004603641e1802902924b0c8fd8a8914b60834023801d01b5008e0078149002212a400b8535010a07dc1cc810700aa036a007c011002e14d403e83df001e01142288431004653540a4874701b1008e00b853500fa0f7c007804508a2036400b853500fa0f7c00780450862008c26b81491d7a1cac3cf803506d5008e00b80390356167449a80170a6a01f41ef800f006601040118ba900510116022801680830f7c00b853500fa003c0208045888a02d2020c03907be005c29a807d00660084223847b04fe09bc23f847d08a6003c00081ab00821a542ac801100e64e6c2bc816504b601c42cd8c1e80830f7c00b853500fa003c05a80168073005c29a83df00ea129c01c807c802f004c02080d5000e005c0a580448083002c00b86a107be010400380fd26364e6c24684ab0e1201e436a404186a6005e00b80130053001c06b40178026005c0b2800b00520f7c0878451029213449ed804b095612a428e85310a5e01dc0088ebd00f61cbc92187612626012200bc029002e147438980d8802f05a400583df0b464f6c2bf857d088e114c03b80170c0209c40a64017846204a40b88155002e0042014c0130d2a002c0b28053010600a408081571d7a1cbc51b81f70b6e0224115801d004208340038063008241f4a5580f280a705a4029816506921a6c34a808d189626d40fb8c12811b)) (q (ReplayFast.packedGroup 3 0x1c00580ef016a003429a803b0032475452d80c1041a007400a806302f1006600b8011000e002c07780b50686003429a849d005e005600e80610732019c00d843100ae0014027400d801601fa000c00f0002037c01891850e561e7c8e480d88003005c06a800f01be005c003805f07ba004401a807b0002017406d801d00420e64036806708e6224c2b3806f009a126c00781f7000e296c018820d009e018c0238431001a2cb2000c0310022001c00c816505ba00040fb8893002a080c5f2401982b20044334834303ee224c00f820d00321c1c01182810021008e00e802100ae011c596401f94b6004200cc017000e) (q (ReplayFast.packedGroup 1 0x1c00580ef016a003429a803b0022005401680031446475452d872d0012083489b801d0732018c0338037003610c402b80050f75005600b80110686) (ReplayFast.packedGroup 0 0x13002200e4009800f01be000400b800f0686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31995 : (runProg 6 (evenMask 217) (s31995,get4 s31995 0) p31995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h24 h36 h38 h52 h56 h72 h80 h82 h85 h88 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R (R (R Z7496 u21 21) u82 82) u85 85),(R u1 Z3 1)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R Z4556 u36 36),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1995 101),Z5340,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2945 121),Z6624,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z186 72),Z4126,(R (R Z7632 u21 21) u85 85),(R u72 Z186 72)⟩,⟨(R u91 Z1391 91),Z4682,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),(R (R Z5492 u22 22) u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3183,Z6842,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1542,Z5027,Z1542,Z1542⟩,⟨Z2443,(R (R Z5785 u36 36) u56 56),Z2443,Z2443⟩,⟨Z3308,Z7123,Z3308,Z3308⟩⟩,⟨⟨(R Z745 u16 16),Z4416,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1765,(R Z5161 u56 56),Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R (R (R Z6352 u21 21) u82 82) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3579,Z7259,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7536 u82 82),(R u65 Z26 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4588 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2058 u112 112),(R (R Z5378 u36 36) u56 56),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2977 121),Z6731,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z352,Z4160,Z7740,Z352⟩,⟨(R u91 Z1423 91),(R Z4718 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),(R Z5546 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3204,Z6872,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z602 80),Z4312,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1564 27),(R Z5069 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2545 52),Z5923,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3352,Z7147,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z806 80),Z4458,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u108 Z1853 108),Z5190,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,(R (R Z6418 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3637,Z7286,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R (R Z7579 u21 21) u85 85),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4620,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2140 u44 44),Z5415,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u108 Z3090 108),Z6756,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z471,Z4192,Z7771,Z471⟩,⟨Z1489,Z4916,Z1489,Z1489⟩,⟨Z2342,Z5630,Z2342,Z2342⟩,⟨Z3245,Z7051,Z3245,Z3245⟩⟩,⟨⟨Z665,(R Z4350 u22 22),Z665,Z665⟩,⟨Z1603,(R Z5090 u22 22),Z1603,Z1603⟩,⟨(R u52 Z2595 52),Z6131,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3432,Z7178,Z3432,Z3432⟩⟩,⟨⟨(R Z904 u22 22),Z4494,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1894 101),Z5245,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z6534,Z2841,Z2841⟩,⟨Z3706,Z7347,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4096 u112 112),(R (R Z7602 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u27 Z1363 27),(R Z4652 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,(R (R Z5454 u22 22) u36 36),Z2162,Z2162⟩,⟨(R u121 Z3144 121),(R Z6800 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z505,Z4246,Z7806,Z505⟩,⟨Z1519,(R Z4975 u56 56),Z1519,Z1519⟩,⟨Z2388,(R Z5732 u112 112),Z2388,Z2388⟩,⟨Z3271,(R Z7090 u82 82),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z700 80),(R Z4382 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5122,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2656 52),Z6214,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3495,(R (R Z7217 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z977 91),(R Z4526 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1957 u70 70),(R (R Z5294 u56 56) u112 112),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u57 Z2915 57),Z6572,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3762,Z7371,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R Z7513 u82 82),(R u1 Z9 1)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R Z4564 u36 36) u112 112),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1999 101),Z5357,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),Z6628,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4134,Z7699,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1395 27),Z4690,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),(R (R Z5504 u22 22) u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3192,Z6850,Z3192,Z3192⟩⟩,⟨⟨Z565,(R Z4288 u112 112),Z565,Z565⟩,⟨Z1546,(R (R Z5038 u56 56) u112 112),Z1546,Z1546⟩,⟨(R (R Z2460 u16 16) u44 44),Z5805,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R Z3314 u112 112),Z7131,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4430 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1791,(R Z5172 u112 112),Z1791,Z1791⟩,⟨Z2758,(R Z6370 u82 82),Z2758,Z2758⟩,⟨Z3595,Z7264,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R Z7541 u82 82),(R u65 Z30 65)⟩,⟨(R u24 Z1206 24),(R Z4596 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2096 121),(R Z5383 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z6739,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4168,Z7746,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1427 91),Z4726,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),Z5572,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3208,Z6877,Z3208,Z3208⟩⟩,⟨⟨(R u108 Z607 108),(R Z4322 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1571 27),Z5077,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2555 52),(R Z5976 u82 82),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4466,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u108 Z1862 108),(R Z5214 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2804,(R (R Z6430 u21 21) u85 85),Z2804,Z2804⟩,⟨Z3644,(R Z7311 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R (R Z7585 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z1327,Z4628,Z1327,Z1327⟩,⟨(R u108 Z2145 108),(R (R Z5424 u22 22) u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3105,Z6768,Z3105,Z3105⟩⟩,⟨⟨Z475,Z4202,Z7782,Z475⟩,⟨(R Z1498 u85 85),Z4923,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),Z5650,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3252,Z7058,Z3252,Z3252⟩⟩,⟨⟨Z671,(R (R Z4356 u22 22) u56 56),Z671,Z671⟩,⟨(R u24 Z1621 24),(R (R Z5095 u22 22) u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2604 52),Z6139,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3439,Z7186,Z3439,Z3439⟩⟩,⟨⟨(R Z909 u22 22),Z4502,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1898 101),Z5252,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2855,Z6540,Z2855,Z2855⟩,⟨Z3716,Z7354,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R (R Z7607 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u91 Z1378 91),(R (R Z4660 u56 56) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,(R Z5462 u22 22),Z2188,Z2188⟩,⟨Z3158,(R (R Z6807 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z509,(R Z4254 u22 22),Z7811,Z509⟩,⟨Z1530,Z4989,Z1530,Z1530⟩,⟨Z2401,(R Z5749 u56 56),Z2401,Z2401⟩,⟨Z3280,(R (R Z7096 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z707,Z4390,Z707,Z707⟩,⟨Z1712,(R Z5131 u112 112),Z1712,Z1712⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6252,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3550,(R (R Z7222 u21 21) u85 85),Z3550,Z3550⟩⟩,⟨⟨Z989,Z4534,Z989,Z989⟩,⟨(R u37 Z1961 37),(R (R Z5320 u22 22) u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),Z6595,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3792,Z7376,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R Z7525 u82 82),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1155 24),(R Z4572 u36 36),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5363 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),Z6677,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z300,Z4140,Z7718,Z300⟩,⟨(R u27 Z1399 27),Z4700,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5508 u22 22),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3196,Z6855,Z3196,Z3196⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4296,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1550,Z5054,Z1550,Z1550⟩,⟨(R u121 Z2516 121),(R (R Z5849 u56 56) u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z757 80),(R Z4442 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1814,(R Z5179 u56 56),Z1814,Z1814⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6382 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3615,Z7270,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7552 u82 82),(R u65 Z34 65)⟩,⟨Z1254,Z4604,Z1254,Z1254⟩,⟨Z2117,(R Z5401 u112 112),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6745,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4176 u56 56),Z7757,(R u1 Z415 1)⟩,⟨Z1446,Z4904,Z1446,Z1446⟩,⟨(R u101 Z2316 101),Z5589,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,(R (R Z7040 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z621,(R (R Z4330 u22 22) u36 36),Z621,Z621⟩,⟨(R u91 Z1585 91),(R Z5081 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6022,Z2584,Z2584⟩,⟨Z3380,Z7165,Z3380,Z3380⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4474 u36 36),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 Z1880 37),Z5222,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,(R (R Z6442 u21 21) u85 85),Z2824,Z2824⟩,⟨Z3666,(R (R Z7321 u21 21) u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R (R Z7591 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1331,(R Z4636 u56 56),Z1331,Z1331⟩,⟨(R u108 Z2154 108),(R Z5432 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3118 57),Z6774,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z484,Z4220,Z7788,Z484⟩,⟨Z1503,Z4928,Z1503,Z1503⟩,⟨(R Z2376 u112 112),(R Z5671 u36 36),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3260,Z7065,Z3260,Z3260⟩⟩,⟨⟨(R u6 Z679 6),(R Z4364 u22 22),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u80 Z1644 80),Z5103,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2639,Z6158,Z2639,Z2639⟩,⟨Z3454,(R Z7205 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u27 Z951 27),Z4510,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1903 101),(R (R Z5270 u36 36) u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2888,Z6551,Z2888,Z2888⟩,⟨Z3742,Z7360,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z139,Z4110,(R (R Z7618 u21 21) u85 85),Z139⟩,⟨(R u91 Z1382 91),(R Z4667 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),(R (R Z5472 u22 22) u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3172,(R (R Z6812 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u27 Z518 27),Z4264,Z7834,(R u27 Z518 27)⟩,⟨Z1534,(R Z4995 u112 112),Z1534,Z1534⟩,⟨(R Z2429 u112 112),(R Z5774 u36 36),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3292,(R (R Z7101 u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨Z716,Z4400,Z716,Z716⟩,⟨Z1752,Z5136,Z1752,Z1752⟩,⟨(R u37 Z2706 37),Z6256,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3566,Z7239,Z3566,Z3566⟩⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),(R Z4540 u56 56),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u37 Z1971 37),(R Z5325 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),Z6608,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3811,Z7389,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7530 u82 82),(R u65 Z22 65)⟩,⟨(R Z1174 u21 21),(R Z4580 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5373 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),Z6683,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4150 u36 36),Z7735,(R Z326 u5 5)⟩,⟨(R u27 Z1403 27),(R Z4710 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z5527,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3200,Z6861,Z3200,Z3200⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4304,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1554 27),Z5061,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),(R Z5863 u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3337,Z7142,Z3337,Z3337⟩⟩,⟨⟨Z765,Z4450,Z765,Z765⟩,⟨(R u108 Z1846 108),Z5185,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2790,(R Z6395 u82 82),Z2790,Z2790⟩,⟨Z3620,Z7281,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R Z7560 u82 82),(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4612,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,(R Z5408 u56 56),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6750 u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,Z7762,(R u65 Z441 65)⟩,⟨(R Z1473 u21 21),Z4908,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2325,Z5595,Z2325,Z2325⟩,⟨Z3236,Z7045,Z3236,Z3236⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4342 u22 22) u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),Z5085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z6114 u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3388,Z7172,Z3388,Z3388⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4484,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1890 101),(R Z5231 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,Z6494,Z2834,Z2834⟩,⟨Z3691,(R (R Z7329 u21 21) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R (R Z7596 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R Z1355 u82 82),Z4644,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2158 108),(R Z5443 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3137 121),(R Z6795 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z498,Z4230,Z7795,Z498⟩,⟨Z1510,Z4940,Z1510,Z1510⟩,⟨Z2380,Z5699,Z2380,Z2380⟩,⟨Z3265,(R Z7085 u82 82),Z3265,Z3265⟩⟩,⟨⟨(R u6 Z689 6),Z4372,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5111 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2645 u116 116),Z6171,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3463,(R Z7210 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u91 Z967 91),Z4518,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1934 101),Z5289,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6562,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3750,Z7365,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4118,(R (R Z7624 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z4674,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),(R (R Z5481 u22 22) u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3178,(R (R Z6817 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u27 Z531 27),Z4272,Z7848,(R u27 Z531 27)⟩,⟨Z1538,(R Z5013 u36 36),Z1538,Z1538⟩,⟨(R Z2433 u112 112),(R (R Z5779 u36 36) u56 56),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3299,(R (R Z7106 u21 21) u85 85),Z3299,Z3299⟩⟩,⟨⟨Z738,(R Z4408 u56 56),Z738,Z738⟩,⟨Z1760,(R (R Z5153 u36 36) u56 56),Z1760,Z1760⟩,⟨(R Z2722 u21 21),Z6269,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3574,Z7251,Z3574,Z3574⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z4548,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1985 101),Z5335,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2940 121),Z6618,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3817,(R (R (R Z7491 u21 21) u82 82) u85 85),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R (R Z7499 u21 21) u82 82) u85 85),(R u1 Z5 1)⟩,⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R Z4558 u36 36),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R Z5342 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2946,Z6625,Z2946,Z2946⟩⟩,⟨⟨Z191,Z4128,Z7688,Z191⟩,⟨(R u91 Z1392 91),Z4684,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),(R (R Z5493 u22 22) u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3186,Z6843,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z557 91),Z4282,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R Z5029 u112 112),Z1543,Z1543⟩,⟨Z2449,(R Z5787 u36 36),Z2449,Z2449⟩,⟨(R Z3311 u112 112),Z7127,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R Z747 u16 16),Z4420,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1786 u36 36),Z5167,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2740 101),(R Z6362 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7537 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4590,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R Z5379 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2978 121),(R (R Z6735 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4162 u112 112),Z7742,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1424 91),(R Z4720 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),(R Z5548 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3205,Z6873,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z603 80),(R Z4314 u22 22),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1565 27),(R Z5073 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2552 52),Z5958,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3353,Z7149,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4460,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u108 Z1855 108),Z5196,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2800,(R (R Z6419 u21 21) u85 85),Z2800,Z2800⟩,⟨Z3639,(R (R (R Z7307 u21 21) u82 82) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u22 22),(R (R Z7580 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z1307,(R Z4622 u112 112),Z1307,Z1307⟩,⟨(R Z2141 u44 44),Z5416,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u108 Z3094 108),Z6759,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z472,(R Z4194 u22 22),Z7773,Z472⟩,⟨(R Z1494 u85 85),(R Z4917 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2345,(R Z5636 u112 112),Z2345,Z2345⟩,⟨Z3246,Z7052,Z3246,Z3246⟩⟩,⟨⟨Z666,(R Z4352 u22 22),Z666,Z666⟩,⟨Z1606,(R Z5091 u22 22),Z1606,Z1606⟩,⟨(R u52 Z2597 52),Z6134,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3433,Z7179,Z3433,Z3433⟩⟩,⟨⟨(R Z905 u22 22),Z4496,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1895 101),(R Z5248 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2845,Z6535,Z2845,Z2845⟩,⟨Z3707,Z7348,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R (R Z7603 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R u27 Z1365 27),(R Z4654 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2168,(R (R Z5457 u22 22) u112 112),Z2168,Z2168⟩,⟨(R u121 Z3149 121),(R Z6801 u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z506,Z4248,Z7807,Z506⟩,⟨(R Z1522 u22 22),Z4979,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2389,(R (R Z5734 u56 56) u112 112),Z2389,Z2389⟩,⟨Z3274,(R Z7092 u82 82),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z701 80),(R Z4384 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5124,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),Z6230,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3539,(R (R Z7218 u21 21) u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z980 91),(R Z4528 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R Z5296 u112 112),Z1958,Z1958⟩,⟨(R u57 Z2917 57),Z6582,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3763,Z7372,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R Z7516 u82 82),(R u1 Z10 1)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R Z4566 u36 36),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨(R u101 Z2000 101),Z5358,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),Z6653,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4135,Z7702,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1396 27),Z4692,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2264 108),(R (R Z5505 u22 22) u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3193,Z6851,Z3193,Z3193⟩⟩,⟨⟨Z567,Z4290,Z567,Z567⟩,⟨Z1547,(R Z5039 u112 112),Z1547,Z1547⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z5841 u112 112),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R Z3315 u112 112),Z7132,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4432 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1799,(R Z5173 u112 112),Z1799,Z1799⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6371 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3603,Z7266,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R Z7543 u82 82),(R u65 Z31 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4598,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2106 121),Z5388,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2982 121),Z6740,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4170,Z7747,(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u91 Z1428 91),Z4728,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),Z5578,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3209,Z6882,Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4324 u22 22),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1572 27),(R Z5078 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2557 52),(R (R Z5978 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z815 80),Z4468,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1867 u116 116),(R (R Z5215 u22 22) u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2805,(R (R Z6432 u21 21) u85 85),Z2805,Z2805⟩,⟨Z3645,(R Z7312 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R (R Z7587 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z1328,Z4630,Z1328,Z1328⟩,⟨(R u108 Z2147 108),(R Z5426 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3106 57),Z6769,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z478,Z4206,Z7784,Z478⟩,⟨(R Z1499 u85 85),Z4924,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),(R Z5659 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,Z7059,Z3257,Z3257⟩⟩,⟨⟨(R u6 Z676 6),(R Z4358 u22 22),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R Z1629 u16 16),(R (R Z5098 u22 22) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2620,Z6146,Z2620,Z2620⟩,⟨Z3441,Z7187,Z3441,Z3441⟩⟩,⟨⟨Z936,Z4504,Z936,Z936⟩,⟨(R u101 Z1899 101),Z5253,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2856,Z6545,Z2856,Z2856⟩,⟨Z3718,Z7356,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4106 u56 56),(R (R Z7609 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R u91 Z1379 91),(R Z4662 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),(R Z5463 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3160,(R (R Z6808 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z510,(R Z4256 u22 22),Z7815,Z510⟩,⟨Z1531,(R Z4992 u36 36),Z1531,Z1531⟩,⟨Z2406,(R Z5760 u36 36),Z2406,Z2406⟩,⟨Z3283,(R (R Z7097 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨(R u80 Z709 80),(R Z4394 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5133,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6253,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3551,(R (R Z7224 u21 21) u85 85),Z3551,Z3551⟩⟩,⟨⟨(R u24 Z995 24),Z4536,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1962 37),(R Z5321 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),Z6598,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3799,Z7383,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7526 u82 82),(R u65 Z19 65)⟩,⟨(R u24 Z1156 24),(R (R Z4574 u36 36) u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5369 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2954 57),Z6678,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4142,Z7721,(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),Z4702,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5519,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3197,Z6857,Z3197,Z3197⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4298 u56 56),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1551,Z5057,Z1551,Z1551⟩,⟨(R u121 Z2519 121),(R Z5853 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3322,Z7137,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z758 80),(R Z4444 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1815,Z5180,Z1815,Z1815⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6384 u82 82),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3616,Z7271,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7555 u82 82),Z35⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4606 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2122,(R Z5402 u112 112),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6746,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4178,Z7758,(R u1 Z417 1)⟩,⟨Z1447,Z4905,Z1447,Z1447⟩,⟨(R u101 Z2317 101),Z5590,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3232,Z7042,Z3232,Z3232⟩⟩,⟨⟨Z630,(R (R Z4332 u22 22) u36 36),Z630,Z630⟩,⟨(R u91 Z1586 91),Z5082,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u116 116),Z6106,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3382,Z7166,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z833 1),(R Z4476 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1885 37),Z5223,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2827 u56 56),(R (R Z6445 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3670,(R (R Z7322 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R (R Z7592 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z1345,Z4638,Z1345,Z1345⟩,⟨(R u108 Z2155 108),(R (R Z5433 u22 22) u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3123 57),Z6776,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z492,Z4224,Z7789,Z492⟩,⟨Z1504,(R Z4930 u112 112),Z1504,Z1504⟩,⟨(R Z2377 u112 112),Z5674,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3262,Z7066,Z3262,Z3262⟩⟩,⟨⟨(R u6 Z680 6),(R Z4366 u22 22),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u80 Z1648 80),Z5107,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2641 u116 116),Z6159,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3456,(R Z7206 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u27 Z954 27),Z4512,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1904 101),(R Z5276 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2893,Z6552,Z2893,Z2893⟩,⟨Z3746,Z7361,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z141,Z4112,(R (R Z7620 u21 21) u85 85),Z141⟩,⟨(R u91 Z1383 91),(R Z4668 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),(R (R Z5474 u22 22) u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3173,(R (R Z6813 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u27 Z520 27),Z4266,Z7835,(R u27 Z520 27)⟩,⟨Z1535,Z4997,Z1535,Z1535⟩,⟨(R Z2430 u112 112),(R (R Z5775 u36 36) u56 56),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3294,(R (R Z7102 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R Z722 u70 70),Z4402,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1756,(R Z5144 u56 56),Z1756,Z1756⟩,⟨(R u37 Z2708 37),Z6258,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3569,Z7242,Z3569,Z3569⟩⟩,⟨⟨(R u52 Z1005 52),Z4542,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1972 37),Z5328,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2935 121),Z6609,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3813,Z7390,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7531 u82 82),(R u65 Z23 65)⟩,⟨Z1194,(R Z4582 u36 36),Z1194,Z1194⟩,⟨(R u72 Z2047 72),(R (R Z5375 u36 36) u112 112),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2974 121),Z6686,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4152 u36 36),Z7736,(R u72 Z331 72)⟩,⟨(R u27 Z1404 27),(R Z4712 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5529,Z2276,Z2276⟩,⟨Z3201,Z6862,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z592 80),Z4306,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1558 27),Z5065,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R Z5869 u56 56),Z2537,Z2537⟩,⟨Z3339,Z7143,Z3339,Z3339⟩⟩,⟨⟨Z770,Z4452,Z770,Z770⟩,⟨Z1848,(R Z5187 u56 56),Z1848,Z1848⟩,⟨Z2792,(R (R Z6410 u21 21) u85 85),Z2792,Z2792⟩,⟨Z3632,Z7282,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4054,(R Z7565 u82 82),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4614,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,(R Z5412 u56 56),Z2135,Z2135⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6753,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z455,Z4186,Z7766,Z455⟩,⟨Z1476,Z4909,Z1476,Z1476⟩,⟨Z2329,Z5596,Z2329,Z2329⟩,⟨Z3237,Z7047,Z3237,Z3237⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4344 u22 22) u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1596 91),Z5086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R (R Z6118 u21 21) u85 85),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3390,(R Z7174 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4486 u112 112),Z887,Z887⟩,⟨(R u101 Z1891 101),Z5235,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,Z6496,Z2837,Z2837⟩,⟨Z3692,(R (R Z7331 u21 21) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4090,(R (R Z7597 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1356,Z4646,Z1356,Z1356⟩,⟨(R u108 Z2159 108),(R (R Z5444 u22 22) u36 36),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3138 121),(R Z6796 u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z501,Z4236,Z7796,Z501⟩,⟨Z1512,(R Z4942 u36 36),Z1512,Z1512⟩,⟨(R Z2381 u112 112),Z5705,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3267,(R Z7086 u82 82),Z3267,Z3267⟩⟩,⟨⟨(R u6 Z691 6),Z4374,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5113,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R (R Z6182 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3465,(R Z7213 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u91 Z970 91),Z4520,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1936 101),Z5290,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2909 u88 88),Z6564,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3756,Z7367,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4120,(R (R Z7625 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),Z4676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R (R Z5484 u22 22) u56 56),Z2222,Z2222⟩,⟨Z3179,Z6829,Z3179,Z3179⟩⟩,⟨⟨(R u27 Z532 27),(R Z4274 u36 36),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1539,(R (R Z5014 u36 36) u112 112),Z1539,Z1539⟩,⟨Z2434,(R Z5780 u36 36),Z2434,Z2434⟩,⟨Z3301,Z7118,Z3301,Z3301⟩⟩,⟨⟨Z739,Z4410,Z739,Z739⟩,⟨Z1761,(R Z5154 u36 36),Z1761,Z1761⟩,⟨(R u101 Z2729 101),Z6271,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3575,Z7255,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),Z4550,(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1986 101),(R Z5336 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2941 121),Z6621,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3818,(R (R (R Z7492 u21 21) u82 82) u85 85),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R (R (R Z7500 u21 21) u82 82) u85 85),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R Z4560 u36 36),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1997 101),(R Z5348 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2947 57),Z6626,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4130 u22 22),Z7691,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),Z4686,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R (R Z5495 u22 22) u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3187,Z6846,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,Z5034,Z1544,Z1544⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5788 u36 36),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3312,Z7128,Z3312,Z3312⟩⟩,⟨⟨(R Z749 u16 16),Z4426,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1787 u36 36),(R Z5168 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2748 u85 85),(R Z6366 u82 82),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3591,Z7262,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7538 u82 82),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),Z4592,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2086,(R Z5380 u36 36),Z2086,Z2086⟩,⟨(R u121 Z2979 121),Z6737,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4164 u112 112),Z7743,(R u72 Z386 72)⟩,⟨(R u91 Z1425 91),Z4722,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),(R Z5550 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3206,Z6875,Z3206,Z3206⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4318 u22 22),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1566 27),Z5075,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2553 52),Z5963,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3359,Z7150,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z809 80),Z4462,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1857,(R Z5198 u36 36),Z1857,Z1857⟩,⟨Z2802,(R (R Z6420 u21 21) u85 85),Z2802,Z2802⟩,⟨Z3641,(R Z7309 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u22 22),(R (R Z7582 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1321,(R Z4624 u112 112),Z1321,Z1321⟩,⟨(R Z2143 u44 44),Z5417,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u108 Z3097 108),Z6762,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z473,(R Z4196 u22 22),Z7774,Z473⟩,⟨(R Z1495 u85 85),Z4919,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2348,Z5645,Z2348,Z2348⟩,⟨Z3247,(R (R Z7055 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z668,(R (R Z4354 u22 22) u56 56),Z668,Z668⟩,⟨(R u24 Z1608 24),(R (R Z5092 u22 22) u36 36),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u52 Z2600 52),Z6136,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3434,Z7180,Z3434,Z3434⟩⟩,⟨⟨(R Z906 u22 22),(R Z4498 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1896 101),Z5249,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2850,Z6536,Z2850,Z2850⟩,⟨Z3708,Z7351,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R (R Z7604 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u27 Z1372 27),(R Z4656 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,(R (R Z5460 u22 22) u56 56),Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z6803 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z507,Z4250,Z7809,Z507⟩,⟨Z1527,Z4983,Z1527,Z1527⟩,⟨Z2392,(R Z5747 u56 56),Z2392,Z2392⟩,⟨Z3276,(R Z7093 u82 82),Z3276,Z3276⟩⟩,⟨⟨Z703,Z4386,Z703,Z703⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5125,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6232,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3545,(R (R Z7219 u21 21) u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u91 Z982 91),Z4530,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1959 37),(R Z5314 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2924 57),Z6584,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3764,Z7374,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7522 u82 82),(R u1 Z11 1)⟩,⟨Z1148,(R Z4568 u36 36),Z1148,Z1148⟩,⟨Z2009,(R Z5359 u56 56),Z2009,Z2009⟩,⟨(R u57 Z2951 57),Z6654,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4136,Z7703,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z4696 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2265 108),(R Z5506 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3194,Z6853,Z3194,Z3194⟩⟩,⟨⟨Z579,Z4292,Z579,Z579⟩,⟨Z1548,(R Z5040 u112 112),Z1548,Z1548⟩,⟨(R u57 Z2490 57),(R (R Z5847 u56 56) u112 112),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3316 u112 112),Z7134,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u80 Z754 80),Z4436,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1812,(R (R Z5174 u56 56) u112 112),Z1812,Z1812⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6372 u82 82),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3613,Z7267,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R Z7544 u82 82),(R u65 Z32 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4600,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u121 Z2109 121),(R (R Z5399 u56 56) u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6742,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z406,Z4172,Z7754,Z406⟩,⟨(R u91 Z1429 91),Z4730,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),(R Z5582 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3210,Z7037,Z3210,Z3210⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4326 u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1580 91),Z5079,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z5994,Z2560,Z2560⟩,⟨Z3376,Z7162,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4470,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1878 37),(R (R Z5218 u22 22) u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2806,(R (R Z6438 u21 21) u85 85),Z2806,Z2806⟩,⟨Z3661,(R Z7317 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4074,(R (R Z7588 u21 21) u85 85),Z88⟩,⟨Z1329,Z4632,Z1329,Z1329⟩,⟨Z2148,(R (R Z5427 u22 22) u56 56),Z2148,Z2148⟩,⟨(R u57 Z3112 57),Z6770,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z480,(R Z4214 u36 36),Z7785,Z480⟩,⟨Z1500,Z4925,Z1500,Z1500⟩,⟨(R Z2354 u38 38),Z5662,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3258,Z7060,Z3258,Z3258⟩⟩,⟨⟨Z677,(R Z4360 u22 22),Z677,Z677⟩,⟨(R u80 Z1635 80),(R Z5100 u22 22),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z6148,Z2632,Z2632⟩,⟨Z3443,(R (R (R Z7202 u21 21) u82 82) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u27 Z941 27),Z4506,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z5255,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,Z6546,Z2858,Z2858⟩,⟨Z3719,Z7357,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4107 u56 56),(R (R Z7610 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R Z4664 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),(R (R (R Z5469 u22 22) u36 36) u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3161,(R (R Z6809 u21 21) u85 85),Z3161,Z3161⟩⟩,⟨⟨Z511,Z4258,Z7816,Z511⟩,⟨Z1532,Z4993,Z1532,Z1532⟩,⟨Z2420,(R (R (R Z5770 u36 36) u56 56) u112 112),Z2420,Z2420⟩,⟨(R Z3288 u56 56),(R (R Z7098 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4396 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5134 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6254,Z2700,Z2700⟩,⟨Z3563,(R (R Z7226 u21 21) u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u52 Z999 52),(R Z4538 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1969 37),(R (R Z5323 u22 22) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),Z6600,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3809,Z7385,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7528 u82 82),(R u65 Z20 65)⟩,⟨(R u24 Z1157 24),(R (R Z4576 u36 36) u56 56),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5371,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),Z6679,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4144,Z7725,(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),Z4704,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5525 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3198,Z6858,Z3198,Z3198⟩⟩,⟨⟨(R Z589 u44 44),(R Z4300 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1552,Z5059,Z1552,Z1552⟩,⟨(R u121 Z2525 121),(R Z5857 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z759 80),Z4446,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1817,Z5181,Z1817,Z1817⟩,⟨Z2780,(R Z6390 u82 82),Z2780,Z2780⟩,⟨Z3618,Z7278,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3892,(R Z7556 u82 82),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4608 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2124,(R Z5404 u56 56),Z2124,Z2124⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6747,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,Z7760,(R u65 Z434 65)⟩,⟨(R Z1469 u21 21),(R Z4906 u22 22),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2320 101),(R Z5591 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,Z7043,Z3233,Z3233⟩⟩,⟨⟨(R Z640 u5 5),(R Z4334 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1590 91),Z5083,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6108,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3384,Z7170,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z840 1),Z4478,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5227,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2829 u56 56),(R (R Z6446 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3689,(R (R Z7324 u21 21) u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4082 u36 36),(R (R Z7594 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z1352,Z4640,Z1352,Z1352⟩,⟨(R u108 Z2156 108),(R (R Z5439 u22 22) u56 56),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3132 121),Z6778,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z495,(R Z4226 u112 112),Z7790,Z495⟩,⟨Z1506,Z4934,Z1506,Z1506⟩,⟨(R Z2378 u112 112),Z5675,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3263,Z7067,Z3263,Z3263⟩⟩,⟨⟨Z681,(R Z4368 u22 22),Z681,Z681⟩,⟨(R u80 Z1651 80),(R Z5108 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2642 u116 116),Z6162,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3460,(R Z7207 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u27 Z956 27),(R Z4514 u36 36),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1932 101),(R Z5278 u112 112),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2899,Z6558,Z2899,Z2899⟩,⟨Z3747,Z7362,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4114,(R (R Z7621 u21 21) u85 85),(R Z162 u8 8)⟩,⟨(R u91 Z1384 91),(R Z4670 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),(R (R Z5477 u22 22) u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3174,(R (R Z6815 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u27 Z522 27),Z4268,Z7842,(R u27 Z522 27)⟩,⟨Z1536,Z4999,Z1536,Z1536⟩,⟨(R Z2431 u112 112),(R Z5776 u36 36),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3295,(R (R Z7104 u21 21) u85 85),Z3295,Z3295⟩⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨Z1758,(R Z5148 u36 36),Z1758,Z1758⟩,⟨(R u37 Z2712 37),Z6263,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3570,Z7248,Z3570,Z3570⟩⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),Z4544,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u37 Z1973 37),(R Z5333 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2938 121),Z6611,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3814,Z7391,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7533 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4584 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2053 72),(R Z5376 u36 36),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2975 121),Z6702,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4154,Z7738,(R u72 Z334 72)⟩,⟨(R u91 Z1421 91),(R Z4714 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R Z5538 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3202,Z6869,Z3202,Z3202⟩⟩,⟨⟨Z593,Z4308,Z593,Z593⟩,⟨(R u27 Z1559 27),(R Z5066 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R Z5870 u56 56),Z2541,Z2541⟩,⟨Z3341,Z7144,Z3341,Z3341⟩⟩,⟨⟨Z776,(R Z4454 u56 56),Z776,Z776⟩,⟨(R u108 Z1849 108),(R Z5188 u56 56),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2794,(R (R Z6414 u21 21) u85 85),Z2794,Z2794⟩,⟨Z3633,Z7284,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4056,(R Z7566 u82 82),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4616,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2138 u44 44),(R Z5413 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3052,Z6754,Z3052,Z3052⟩⟩,⟨⟨Z459,Z4188,Z7768,Z459⟩,⟨Z1477,Z4913,Z1477,Z1477⟩,⟨Z2339,(R Z5604 u56 56),Z2339,Z2339⟩,⟨Z3239,Z7048,Z3239,Z3239⟩⟩,⟨⟨Z647,(R Z4346 u22 22),Z647,Z647⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6129,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3415,(R (R Z7175 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z898,(R Z4488 u112 112),Z898,Z898⟩,⟨(R u101 Z1892 101),(R Z5240 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z6497,Z2839,Z2839⟩,⟨Z3694,Z7343,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R (R Z7599 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R Z1357 u82 82),Z4648,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2160,(R (R Z5450 u22 22) u56 56),Z2160,Z2160⟩,⟨(R u121 Z3142 121),(R Z6797 u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z503,Z4242,Z7803,Z503⟩,⟨Z1513,(R Z4948 u56 56),Z1513,Z1513⟩,⟨Z2382,(R (R Z5713 u36 36) u56 56),Z2382,Z2382⟩,⟨Z3268,(R Z7087 u82 82),Z3268,Z3268⟩⟩,⟨⟨(R Z694 u16 16),Z4378,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5115,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2649 52),Z6202,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3483,(R Z7214 u82 82),Z3483,Z3483⟩⟩,⟨⟨(R u91 Z971 91),Z4522,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1937 101),(R Z5292 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6570,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3758,Z7368,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4122,(R (R Z7626 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),(R Z4678 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),(R Z5487 u22 22),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3180,Z6830,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z548 91),(R Z4276 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1540,(R Z5019 u36 36),Z1540,Z1540⟩,⟨Z2437,(R Z5782 u36 36),Z2437,Z2437⟩,⟨Z3303,Z7119,Z3303,Z3303⟩⟩,⟨⟨Z742,Z4412,Z742,Z742⟩,⟨Z1762,(R Z5156 u36 36),Z1762,Z1762⟩,⟨(R u101 Z2732 101),(R (R (R Z6349 u21 21) u82 82) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3577,Z7256,Z3577,Z3577⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),Z4552,(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1987 101),Z5337,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2942 121),Z6622,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3820,(R (R (R Z7493 u21 21) u82 82) u85 85),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7512 u82 82),(R u1 Z7 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R Z4562 u36 36) u112 112),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R Z5356 u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),Z6627,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4132 u22 22),Z7696,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R (R Z5503 u22 22) u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3188,Z6847,Z3188,Z3188⟩⟩,⟨⟨Z560,(R Z4286 u112 112),Z560,Z560⟩,⟨Z1545,(R Z5036 u112 112),Z1545,Z1545⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5796 u112 112),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R Z3313 u112 112),Z7129,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u80 Z751 80),Z4428,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1788 u36 36),Z5170,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z6368 u82 82),Z2753,Z2753⟩,⟨Z3593,Z7263,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7540 u82 82),(R u65 Z29 65)⟩,⟨(R Z1200 u85 85),(R Z4594 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5381 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z6738,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4166,Z7745,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1426 91),Z4724,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),(R (R Z5568 u56 56) u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3207,Z6876,Z3207,Z3207⟩⟩,⟨⟨(R u108 Z606 108),(R Z4320 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1570 27),Z5076,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2554 52),(R Z5974 u82 82),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3372,Z7151,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4464,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u108 Z1859 108),(R Z5204 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2803,(R (R Z6426 u21 21) u85 85),Z2803,Z2803⟩,⟨Z3642,(R Z7310 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R (R Z7583 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z1324,Z4626,Z1324,Z1324⟩,⟨(R u108 Z2144 108),(R (R Z5421 u22 22) u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z3100 u116 116),(R (R Z6766 u21 21) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z474,Z4198,Z7775,Z474⟩,⟨Z1496,Z4921,Z1496,Z1496⟩,⟨(R Z2350 u38 38),(R Z5648 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3251,Z7057,Z3251,Z3251⟩⟩,⟨⟨Z669,(R (R Z4355 u22 22) u56 56),Z669,Z669⟩,⟨(R u24 Z1617 24),(R Z5093 u22 22),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2601 52),Z6137,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3437,Z7182,Z3437,Z3437⟩⟩,⟨⟨(R Z908 u22 22),(R Z4500 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1897 101),(R Z5251 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2853,Z6538,Z2853,Z2853⟩,⟨Z3715,Z7353,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R (R Z7606 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u27 Z1377 27),(R (R Z4658 u56 56) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2181,(R Z5461 u22 22),Z2181,Z2181⟩,⟨Z3155,(R Z6804 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z508,Z4252,Z7810,Z508⟩,⟨Z1528,(R Z4984 u112 112),Z1528,Z1528⟩,⟨Z2398,(R Z5748 u56 56),Z2398,Z2398⟩,⟨Z3277,(R Z7094 u82 82),Z3277,Z3277⟩⟩,⟨⟨Z704,Z4388,Z704,Z704⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5128 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6250,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3546,(R (R Z7221 u21 21) u85 85),Z3546,Z3546⟩⟩,⟨⟨Z985,Z4532,Z985,Z985⟩,⟨(R u37 Z1960 37),(R (R Z5317 u22 22) u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),Z6593,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3784,Z7375,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7523 u82 82),(R u1 Z15 1)⟩,⟨(R u24 Z1154 24),(R Z4570 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2011,Z5361,Z2011,Z2011⟩,⟨(R u57 Z2952 57),Z6655,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4138,Z7704,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u27 Z1398 27),Z4698,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2269 108),(R Z5507 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3195,Z6854,Z3195,Z3195⟩⟩,⟨⟨(R Z586 u16 16),Z4294,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1549,(R Z5052 u56 56),Z1549,Z1549⟩,⟨(R u57 Z2497 57),(R (R Z5848 u56 56) u112 112),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3317,Z7135,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z755 80),Z4438,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1813,Z5178,Z1813,Z1813⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6380 u82 82),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3614,Z7269,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R Z7545 u82 82),(R u65 Z33 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4602,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2112,(R Z5400 u112 112),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6743,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4174 u56 56),Z7756,(R u1 Z411 1)⟩,⟨(R u91 Z1430 91),Z4732,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),(R Z5588 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,(R Z7039 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4328 u22 22),Z618,Z618⟩,⟨(R u91 Z1584 91),Z5080,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z6018,Z2573,Z2573⟩,⟨Z3378,Z7164,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4472,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1879 37),(R Z5221 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2819,(R (R Z6441 u21 21) u85 85),Z2819,Z2819⟩,⟨Z3665,(R Z7318 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R (R Z7589 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1330,(R Z4634 u56 56),Z1330,Z1330⟩,⟨Z2150,(R Z5431 u22 22),Z2150,Z2150⟩,⟨(R u57 Z3117 57),Z6771,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z481,(R Z4216 u36 36),Z7786,Z481⟩,⟨Z1501,(R Z4927 u36 36),Z1501,Z1501⟩,⟨Z2374,(R Z5666 u36 36),Z2374,Z2374⟩,⟨Z3259,Z7062,Z3259,Z3259⟩⟩,⟨⟨Z678,(R Z4362 u22 22),Z678,Z678⟩,⟨(R u80 Z1642 80),Z5102,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2636,Z6157,Z2636,Z2636⟩,⟨Z3446,(R Z7204 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u27 Z945 27),Z4508,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z5256,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2887,Z6549,Z2887,Z2887⟩,⟨Z3722,Z7359,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u56 56),(R (R Z7611 u21 21) u85 85),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),(R Z4666 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),(R (R Z5471 u22 22) u36 36),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3166,(R (R Z6810 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z512,Z4262,Z7817,Z512⟩,⟨Z1533,Z4994,Z1533,Z1533⟩,⟨Z2427,(R (R Z5773 u36 36) u112 112),Z2427,Z2427⟩,⟨Z3291,(R (R Z7099 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z713 80),Z4398,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1737 u38 38),Z5135,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),Z6255,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3564,Z7238,Z3564,Z3564⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4539 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),(R Z5324 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),Z6606,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3810,Z7386,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7529 u82 82),(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),(R Z4578 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5372,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),Z6682,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4148,Z7733,(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),Z4708,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5526,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3199,Z6860,Z3199,Z3199⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4302,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1553,Z5060,Z1553,Z1553⟩,⟨(R u121 Z2529 121),(R Z5858 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3331,Z7140,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z760 80),Z4448,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1845,Z5184,Z1845,Z1845⟩,⟨Z2781,(R Z6392 u82 82),Z2781,Z2781⟩,⟨Z3619,Z7280,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4050,(R Z7559 u82 82),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4610,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2126,Z5407,Z2126,Z2126⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6748,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,Z7761,(R u65 Z437 65)⟩,⟨Z1470,Z4907,Z1470,Z1470⟩,⟨(R u101 Z2322 101),Z5593,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,Z7044,Z3234,Z3234⟩⟩,⟨⟨(R Z642 u5 5),(R Z4338 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R Z5084 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z6113 u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3385,Z7171,Z3385,Z3385⟩⟩,⟨⟨(R Z852 u21 21),Z4482,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 Z1889 101),(R Z5228 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),(R (R Z6447 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3690,(R (R Z7326 u21 21) u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4084 u36 36),(R (R Z7595 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R Z1354 u82 82),Z4642,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2157 108),(R Z5441 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z6793 u21 21) u82 82) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z497,(R Z4228 u112 112),Z7794,Z497⟩,⟨Z1507,Z4935,Z1507,Z1507⟩,⟨(R Z2379 u112 112),(R Z5688 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3264,(R (R (R Z7082 u21 21) u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u6 Z688 6),Z4370,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1654 u88 88),Z5110,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2644 u116 116),Z6166,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3462,(R Z7209 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u91 Z964 91),(R Z4516 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1933 101),(R Z5285 u112 112),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6561,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3749,Z7364,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4116,(R (R Z7622 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z4672 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),(R Z5479 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3175,(R (R Z6816 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u27 Z524 27),Z4270,Z7846,(R u27 Z524 27)⟩,⟨Z1537,Z5000,Z1537,Z1537⟩,⟨(R Z2432 u112 112),(R Z5778 u36 36),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3297,(R (R Z7105 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z735,(R Z4406 u56 56),Z735,Z735⟩,⟨Z1759,(R Z5151 u36 36),Z1759,Z1759⟩,⟨(R u37 Z2714 37),Z6264,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3572,Z7249,Z3572,Z3572⟩⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),Z4546,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u37 Z1974 37),Z5334,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),Z6612,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3816,(R (R (R Z7490 u21 21) u82 82) u85 85),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7534 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4586 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R Z5377 u36 36),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2976 121),Z6704,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4156,Z7739,(R u72 Z335 72)⟩,⟨(R u91 Z1422 91),(R Z4716 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),(R Z5545 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3203,Z6871,Z3203,Z3203⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4310,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1560 27),Z5068,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2544 52),(R Z5871 u56 56),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4456 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1851,(R Z5189 u56 56),Z1851,Z1851⟩,⟨Z2795,(R (R Z6417 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3635,Z7285,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4058,(R (R Z7578 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4618,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2139 u44 44),(R Z5414 u56 56),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z3075 u44 44),Z6755,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z460,Z4190,Z7770,Z460⟩,⟨Z1483,(R Z4914 u112 112),Z1483,Z1483⟩,⟨Z2341,(R Z5616 u36 36),Z2341,Z2341⟩,⟨Z3240,Z7050,Z3240,Z3240⟩⟩,⟨⟨Z660,(R Z4348 u22 22),Z660,Z660⟩,⟨(R u91 Z1598 91),(R Z5089 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6130,Z2594,Z2594⟩,⟨Z3417,Z7177,Z3417,Z3417⟩⟩,⟨⟨Z903,Z4490,Z903,Z903⟩,⟨(R u101 Z1893 101),Z5244,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2840,Z6533,Z2840,Z2840⟩,⟨Z3696,Z7344,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4094 u112 112),(R (R Z7600 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R Z1358 u82 82),(R Z4650 u112 112),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2161,(R Z5452 u22 22),Z2161,Z2161⟩,⟨(R u121 Z3143 121),(R Z6798 u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z504,Z4244,Z7805,Z504⟩,⟨Z1516,(R (R Z4962 u22 22) u56 56),Z1516,Z1516⟩,⟨Z2386,(R Z5716 u36 36),Z2386,Z2386⟩,⟨Z3270,(R Z7089 u82 82),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z698 80),Z4380,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5120 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2651 52),Z6204,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3491,(R (R Z7216 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z973 91),Z4524,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),(R Z5293 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6571,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3760,Z7369,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4124,(R (R Z7631 u21 21) u85 85),(R u72 Z185 72)⟩,⟨(R u91 Z1390 91),(R Z4680 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2252 108),(R (R (R Z5490 u22 22) u56 56) u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3181,Z6839,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z550 91),Z4278,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,(R Z5020 u36 36),Z1541,Z1541⟩,⟨Z2438,(R (R Z5783 u36 36) u56 56),Z2438,Z2438⟩,⟨Z3305,Z7122,Z3305,Z3305⟩⟩,⟨⟨Z744,Z4414,Z744,Z744⟩,⟨Z1763,Z5159,Z1763,Z1763⟩,⟨(R u101 Z2734 101),(R (R (R Z6350 u21 21) u82 82) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3578,Z7257,Z3578,Z3578⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z4554 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1988 101),Z5339,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2943 121),Z6623,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3823,(R (R (R Z7495 u21 21) u82 82) u85 85),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31995 ok31995)
