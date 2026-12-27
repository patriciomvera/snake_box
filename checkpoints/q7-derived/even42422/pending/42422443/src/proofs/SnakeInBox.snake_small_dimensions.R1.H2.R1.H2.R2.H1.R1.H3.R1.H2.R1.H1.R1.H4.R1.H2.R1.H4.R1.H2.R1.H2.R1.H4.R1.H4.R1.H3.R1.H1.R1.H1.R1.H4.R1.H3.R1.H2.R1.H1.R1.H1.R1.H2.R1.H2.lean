import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s42200 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 6778363945) (lf 9371846792941266337816) (lf 6778363945) (lf 6778363945)) (node (lf 1477224663142154248) (lf 12013748250) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762365821102) (lf 7231916388498450808846) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206988891270258698) (lf 954870333855924252) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 9298023791147809767454) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879364) (lf 108857020432435) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523849851) (lf 792721500716531744) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642899) (lf 1144021520219095098) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1135032462503542884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890863261) (lf 5903597689503081414664) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260681) (lf 1071964470836330564) (lf 3260681) (lf 3260681))) (node (node (lf 120957017759884) (lf 131951865495580) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575611) (lf 1112510063367127048) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 639588118269378572) (lf 16711983273) (lf 16711983273)) (lf 3277117))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 9371702679952213475356) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 1112510064977739808) (lf 1695949) (lf 1695949)) (node (lf 2056437) (lf 8707754993589701623822) (lf 2056437) (lf 2056437))) (node (node (lf 96216999387271) (lf 878296496611885096) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 9298167911833444024360) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 135802974634054) (lf 15101255893) (lf 15101255893)) (node (lf 70926889607261) (lf 8781541979780278698016) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 12416393353) (lf 131954818703432) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 9298167925027583557696) (lf 4362543145) (lf 4362543145)) (node (lf 1585337444088807456) (lf 693629117995892744) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3195157) (lf 108860241739846) (lf 3195157) (lf 3195157))) (node (node (lf 720663361889681550) (lf 105565197041728) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8657575969) (lf 792710503654096908) (lf 8657575969) (lf 8657575969)) (node (lf 16040960235) (lf 720652914783420428) (lf 16040960235) (lf 16040960235)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 107212853870620) (lf 13355786375) (lf 13355786375)) (node (lf 102266259734690) (lf 1135006072613863452) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480269) (lf 1112496871911751728) (lf 15906480269) (lf 15906480269)) (node (lf 8121131109) (lf 1071934785230585870) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520417976457) (lf 1026927928967725100) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849681) (lf 9150449846254446313516) (lf 132503030849681) (lf 132503030849681)) (node (lf 1008923978503880856) (lf 14764925020) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139104597410012) (lf 1071944680835235872) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 981886983952629915) (lf 1026943873429831776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 1135039061720793172) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8781442887394336833544) (lf 15906676963) (lf 15906676963)) (node (lf 3490079) (lf 15972810832) (lf 3490079) (lf 3490079))) (node (node (lf 10625756967207516225564) (lf 131954818285640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630403) (lf 12013633548) (lf 1630403) (lf 1630403)) (node (lf 1639378441399468076) (lf 8117459182130410602508) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 878287699444989976) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686285) (lf 8412724189696705167388) (lf 11879686285) (lf 11879686285)) (node (lf 184723389923400) (lf 891820490371940420) (lf 184723389923400) (lf 184723389923400)) (node (lf 991351) (lf 8707755000186771390490) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 109964250480712) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466419) (lf 1135039059170656302) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 2023552) (lf 1810525) (lf 1810525)) (node (lf 70926889590849) (lf 1071953475720052784) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6241394717) (lf 138554572242955) (lf 6241394717) (lf 6241394717)) (node (lf 8388976669) (lf 693629112828510216) (lf 8388976669) (lf 8388976669)) (node (lf 131407143526599) (lf 1071931485487497224) (lf 131407143526599) (lf 131407143526599)) (lf 3178801)) (node (node (lf 106113677861009) (lf 139654084034686) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687899719) (lf 990869989521514510) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 9396289548) (lf 61030076833839) (lf 61030076833839)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 160535408902184) (lf 9371954879332323426328) (lf 160535408902184) (lf 160535408902184)) (node (lf 1646791) (lf 84670985691162) (lf 1646791) (lf 1646791)) (node (lf 132507192107185) (lf 96766553096206) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552966797) (lf 131954482839580) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458762415) (lf 837768498012176424) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 990900781685899334) (lf 14832804037) (lf 14832804037)) (node (lf 8523833435) (lf 8781442900588476366880) (lf 8523833435) (lf 8523833435))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 9371846811632964010042) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 639585919246123016) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3195149) (lf 8781641078763290329156) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121423) (lf 774711504548495400) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325103) (lf 1062947927477813256) (lf 12819325103) (lf 12819325103)) (node (lf 16711753897) (lf 8781289767206029213708) (lf 16711753897) (lf 16711753897)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 9297933718055750565916) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695939) (lf 1062937480237834272) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 9530114062) (lf 2056439) (lf 2056439))) (node (node (lf 113811198828687) (lf 954870334661230632) (lf 113811198828687) (lf 113811198828687)) (node (lf 11215908654132681343016) (lf 9372062974519473537064) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950551) (lf 1466448) (lf 16711950551) (lf 16711950551)) (node (lf 70926889492573) (lf 1062937480238071840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 50029859659795) (lf 963886881576763476) (lf 50029859659795) (lf 50029859659795)) (node (lf 8120639529) (lf 1144046259633373248) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 720650712538939400) (lf 7181492323) (lf 7181492323)) (node (lf 3326229) (lf 990900778263347270) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 123157383086176) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 882803942651101196) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943843) (lf 8117360102938608271372) (lf 16040943843) (lf 16040943843)) (lf 3424585))) (node (node (node (lf 13355901063) (lf 107214061830190) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 7896071240443822080028) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449747535) (lf 96762392371248) (lf 7449747535) (lf 7449747535)) (node (lf 7852564565) (lf 7231916395095520575514) (lf 7852564565) (lf 7852564565))) (node (node (lf 720655664502898824) (lf 1116999921515298860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132504104607917) (lf 9298059827641410191404) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867118911640) (lf 1071977669606621276) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140204578824383) (lf 107763951239216) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2214830107) (lf 1135030264486920288) (lf 2214830107) (lf 2214830107)) (node (lf 138001528610971) (lf 9298276029010826690656) (lf 138001528610971) (lf 138001528610971)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3326241) (lf 130850474541136) (lf 3326241) (lf 3326241))) (node (node (lf 106113677910173) (lf 131955623592020) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 1071955127001006092) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 891789700623810572) (lf 132507057823917) (lf 132507057823917)) (lf 3473751))) (node (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 9371954881531346681884) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107603027) (lf 135802840023108) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 10335420442) (lf 2040055) (lf 2040055))) (node (node (lf 1243039678521868306) (lf 16107724980) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1482931) (lf 1135009372759359546) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 5239505895649074839560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 129754184122416) (lf 3162371) (lf 3162371))) (node (node (lf 237581) (lf 1135043458626453624) (lf 237581) (lf 237581)) (node (lf 11658900736126495326236) (lf 792708304630841352) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16711999717) (lf 8781641045777941495816) (lf 16711999717) (lf 16711999717)) (lf 3326257)) (node (node (lf 7084274890716363292816) (lf 8264843990133075312664) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127008023060679) (lf 1062947927880466446) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503584176538181550126) (lf 7231817309306648477710) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 7084261378811794538524) (lf 6912598055) (lf 6912598055)) (node (lf 13490495625) (lf 882793495881351200) (lf 13490495625) (lf 13490495625)) (node (lf 958563) (lf 882783597659455502) (lf 958563) (lf 958563))) (node (node (lf 918828892453732493) (lf 878296495940796446) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226767) (lf 1135006073419169832) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364932) (lf 16577511494) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599003) (lf 107762877497376) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 1116999922857476160) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 8265042170506912530496) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 8781289765007005958152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326221) (lf 13154385988) (lf 3326221) (lf 3326221))) (node (node (lf 88521357615255) (lf 864785696119324716) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 98415418540040) (lf 17114325167) (lf 17114325167)) (node (lf 1117019166727536808) (lf 84671790792716) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 12416589993) (lf 9371729701549977747484) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 1071955128343183392) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 8707854072781503954958) (lf 2056403) (lf 2056403))) (node (node (lf 927837191354318991) (lf 1116999921246863400) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369129474381414440) (lf 864790096044884012) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101239449) (lf 135805524607056) (lf 15101239449) (lf 15101239449)) (node (lf 114852675792889672658419804) (lf 8707854082677108604960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590957988797898440714) (lf 131955624009812) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 1080987069293789256) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 8781370829800298774536) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8781713137456840015942) (lf 3490073) (lf 3490073))) (node (node (lf 53328528793625) (lf 138550545875068) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624206496) (lf 891789700019830796) (lf 106115624206496) (lf 106115624206496)) (node (lf 2056427) (lf 7305793435686459179020) (lf 2056427) (lf 2056427)) (lf 3293515))) (node (node (node (lf 22541666164743) (lf 109964250185800) (lf 22541666164743) (lf 22541666164743)) (node (lf 7315267629) (lf 9298023790048298139676) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 990888681219186736) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 882790194729222170) (lf 16712114357) (lf 16712114357))) (node (node (lf 792721505079361672) (lf 954870335063883822) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030800529) (lf 1135039059036438572) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241869851) (lf 15839158380) (lf 6241869851) (lf 6241869851)) (node (lf 140204243271870) (lf 8117459201921619902512) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1946378253) (lf 1117018065000661092) (lf 1946378253) (lf 1946378253)) (node (lf 4362559517) (lf 1144050660901109880) (lf 4362559517) (lf 4362559517)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1062970466929311836) (lf 3309861) (lf 3309861))) (node (node (lf 123705863954577) (lf 1135030261064368224) (lf 123705863954577) (lf 123705863954577)) (node (lf 1459221260487139394) (lf 1112477078420455438) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 130307497500845) (lf 1071933684510752780) (lf 130307497500845) (lf 130307497500845)) (lf 3539291))) (node (node (node (lf 7379454317793767399556) (lf 131951596429336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123601455) (lf 9298275991627431346204) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 1112510067393658948) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 120956614574106) (lf 2039929) (lf 2039929))) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 12349513906) (lf 1026926280237154368) (lf 12349513906) (lf 12349513906)) (node (lf 12839492374438441811996) (lf 7305541231908302716936) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3326211) (lf 1062946277673500720) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397517) (lf 711652313672171544) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 891787497708085256) (lf 4362592315) (lf 4362592315)) (node (lf 16175128745) (lf 9127854088) (lf 16175128745) (lf 16175128745)) (lf 3473719)) (node (node (lf 8265006124671490523280) (lf 6346436649659320827928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8486466154191170060422) (lf 806232304564568090) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735759) (lf 7231844330904412749838) (lf 140203907735759) (lf 140203907735759)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 1112497970349654048) (lf 876623) (lf 876623)) (node (lf 811091) (lf 8781532962685419290638) (lf 811091) (lf 811091))) (node (node (lf 9961593097067773902854) (lf 1026927928028200990) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458745999) (lf 9371810772940340330536) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540295949585793046) (lf 1112519963132674118) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17114816699) (lf 891800692518862880) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893321) (lf 963880284506996808) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 9298113881832055013440) (lf 2023591) (lf 2023591)) (node (lf 53332555735073) (lf 8117261021547782684680) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260687) (lf 990900775847329862) (lf 3260687) (lf 3260687))) (node (node (lf 105014166282383) (lf 1135001673762045996) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543153) (lf 720652909616037900) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 8117288045344570212364) (lf 7449976939) (lf 7449976939)) (lf 3293509))) (node (node (node (lf 79187223900077411688054791) (lf 3408255) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550791341) (lf 954862087518715932) (lf 12550791341) (lf 12550791341)) (node (lf 15906480325) (lf 98417029152800) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 130851414065166) (lf 1728691) (lf 1728691))) (node (node (lf 97316511015053) (lf 878307491996762156) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 1135006073687605292) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 8590909520) (lf 15101141145) (lf 15101141145)) (node (lf 139105000128748) (lf 130852622024736) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 102815008776339) (lf 1008923977362178134) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 9371972920119112007752) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 792708306576998408) (lf 7852630117) (lf 7852630117)) (node (lf 3277083) (lf 1062970465587003472) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 131954281414720) (lf 53330676293661) (lf 53330676293661)) (node (lf 581699) (lf 990868890009886732) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 8707745985290935238668) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244369))) (node (node (node (lf 1188989886728839174) (lf 16107724944) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 368653) (lf 9298059818845317169180) (lf 368653) (lf 368653)) (node (lf 130855776862350) (lf 12013928496) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443547861) (lf 8781532969282489057306) (lf 16443547861) (lf 16443547861))) (node (node (lf 679955) (lf 1116999921649516590) (lf 679955) (lf 679955)) (node (lf 8855234388183685070992) (lf 9372080991117006307372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 15972884590) (lf 14832853147) (lf 14832853147)) (node (lf 70927023808609) (lf 891809491833110576) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51129237069837) (lf 1117019164512288870) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389091357) (lf 806221308240166920) (lf 8389091357) (lf 8389091357)) (node (lf 15504007367) (lf 891787501600555016) (lf 15504007367) (lf 15504007367)) (node (lf 3457321) (lf 15972958318) (lf 3457321) (lf 3457321))) (node (node (lf 123705863938201) (lf 1144039659342381156) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412634141899923931268) (lf 891811142040076302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368015970476) (lf 8781641047976964751372) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277149))) (node (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 7084324430306089467934) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995625029) (lf 16577495108) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623416) (lf 10335813658) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10671562903) (lf 1026927929907249210) (lf 10671562903) (lf 10671562903)) (node (lf 466995) (lf 1144024268595511368) (lf 466995) (lf 466995)) (node (lf 123709890928845) (lf 8707493781512778776584) (lf 123709890928845) (lf 123709890928845)) (node (lf 3424519) (lf 891820486949388356) (lf 3424519) (lf 3424519))) (node (node (lf 87971467575436) (lf 774704907478728732) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228341807) (lf 74774777298952) (lf 4228341807) (lf 4228341807)) (node (lf 16712081637) (lf 5903597691702104670220) (lf 16712081637) (lf 16712081637)) (lf 3440955)) (node (node (lf 1368227) (lf 900818891721736216) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 891811142845382682) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773255855) (lf 87970459942926) (lf 140203773255855) (lf 140203773255855)) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 160531650773026) (lf 1080980469002698776) (lf 160531650773026) (lf 160531650773026)) (node (lf 13490512069) (lf 1062947928685772826) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762097385646) (lf 7305703364793423233038) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95118293082253) (lf 1008913529384468508) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524477583) (lf 9371846796239801221150) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 108863664291910) (lf 14832804051) (lf 14832804051)) (node (lf 8389615723) (lf 8117360113933724549152) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 138554572701820) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 6493893499862860808200) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293449) (lf 107760730112068) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1134992877669023772) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9127223304) (lf 12953575599) (lf 12953575599)) (node (lf 16712081609) (lf 8117206980551277395980) (lf 16712081609) (lf 16712081609)) (lf 3309885))) (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3825606697) (lf 810742501396021276) (lf 3825606697) (lf 3825606697)) (node (lf 1679555) (lf 10737836064) (lf 1679555) (lf 1679555)) (node (lf 2007267) (lf 8781541969884674048014) (lf 2007267) (lf 2007267))) (node (node (lf 96217938927759) (lf 107214464679976) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622121) (lf 9371954888128416448552) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 120958292295760) (lf 16711868629) (lf 16711868629)) (node (lf 68727732019293) (lf 891800695740088352) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828750302635278472) (lf 1117002671837872200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 9371954901322555981888) (lf 4362543129) (lf 4362543129)) (node (lf 15101304993) (lf 6493974564656153624584) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 120959567364166) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802187414) (lf 109963243552840) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 70922862469153) (lf 806241099718197260) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 7231916387398939181068) (lf 15906726115) (lf 15906726115)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 107212988088350) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 7084387479601361141788) (lf 128654538801314) (lf 128654538801314)) (node (lf 1062970472097415308) (lf 891809487940640816) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121131093) (lf 7231844337501482516506) (lf 8121131093) (lf 8121131093))) (node (node (lf 97316510998665) (lf 131952938418187) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 9298023798844391161900) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867253227672) (lf 16577691740) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087))) (node (node (lf 981886983818403986) (lf 1035951072684589152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341787) (lf 1117024664016584800) (lf 4228341787) (lf 4228341787)) (node (lf 15369789637) (lf 882780299124572168) (lf 15369789637) (lf 15369789637)) (node (lf 3522847) (lf 1048656) (lf 3522847) (lf 3522847))) (node (node (lf 10625756967207516209176) (lf 1117002668415320136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 9396215820) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 108861046964236) (lf 139104396091627) (lf 139104396091627)) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 107214464548888) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906250925) (lf 1080987066340999196) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 1112497972765573188) (lf 184724396580942) (lf 184724396580942)) (node (lf 1040503) (lf 8781541976481743814682) (lf 1040503) (lf 1040503))) (node (node (lf 5704458259) (lf 116561320247380) (lf 5704458259) (lf 5704458259)) (node (lf 483379) (lf 864793395116638266) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 1071986465699643500) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889394241) (lf 120958090969136) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 2214830093) (lf 138554572243011) (lf 2214830093) (lf 2214830093)) (node (lf 1423172670513840156) (lf 806229004821676040) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 131407143297191) (lf 74775381278728) (lf 131407143297191) (lf 131407143297191)) (lf 3211569)) (node (node (lf 123705863905425) (lf 6198808653873847435288) (lf 123705863905425) (lf 123705863905425)) (node (lf 98530627489893313900199942) (lf 990890333842407438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538450182222) (lf 8781713105571002810380) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3211631) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1117024659184746520) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 98416626499610) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 8707655914397899292686) (lf 16175194289) (lf 16175194289))) (node (node (lf 774704907479523460) (lf 1116999920441557020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221903) (lf 864790095776448552) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 1112510067527876678) (lf 16443482325) (lf 16443482325)) (node (lf 8255266875) (lf 7305793446681575456800) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214797335) (lf 1026927930309902400) (lf 2214797335) (lf 2214797335)) (node (lf 2023609) (lf 1117024661466447930) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 8117206978352254140424) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244301) (lf 990899678751719492) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 98967321968680) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 1071955126732570632) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664420122824) (lf 639588121490604044) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3440961))) (node (node (node (lf 107761535877253) (lf 3187075) (lf 107761535877253) (lf 107761535877253)) (node (lf 10920724719606218145800) (lf 1080959578549895196) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794255) (lf 1062947929088426016) (lf 1794255) (lf 1794255)) (node (lf 2023651) (lf 1062927584633421838) (lf 2023651) (lf 2023651))) (node (node (lf 783713206245908614) (lf 1008913530189774888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369121227842879528) (lf 9372080988917983051816) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255833) (lf 974928) (lf 15101255833) (lf 15101255833)) (node (lf 8658067565) (lf 1071944679627030560) (lf 8658067565) (lf 8658067565))) (node (node (lf 85231410240267290920763402) (lf 1008922877850550356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 106993846205060452603936802) (lf 8117288043145546956808) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385))) (node (node (lf 18144022470681) (lf 125356406341732) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 1112496869495832588) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846282987) (lf 96766418878476) (lf 16846282987) (lf 16846282987)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 13087703184) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 98418102501424) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 792718202181648410) (lf 16980582645) (lf 16980582645))) (node (node (lf 792713258540826760) (lf 1135014320024813612) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030833297) (lf 9371846803936382615596) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 1071977665580089436) (lf 1794139) (lf 1794139)) (node (lf 140204511772910) (lf 8707746005082144538672) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143888236557) (lf 1144037463741677664) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845856923) (lf 9372063005305799114848) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 8781532959386884407304) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 129757136912476) (lf 3195173) (lf 3195173))) (node (node (lf 88521357598865) (lf 131955757809750) (lf 88521357598865) (lf 88521357598865)) (node (lf 1459212463588810818) (lf 98415686975500) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104396091565) (lf 990868890010124300) (lf 139104396091565) (lf 139104396091565)) (lf 3490135))) (node (node (node (lf 7379454313395251101828) (lf 1008913529116033048) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 1117024659453181980) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 990899676335603763) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 1062934181703188506) (lf 2089207) (lf 2089207))) (node (node (lf 151738241974290) (lf 136352529547384) (lf 151738241974290) (lf 151738241974290)) (node (lf 1532083) (lf 900825490670551104) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 5903588682303826657288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3195139) (lf 130853695766576) (lf 3195139) (lf 3195139))) (node (node (lf 6241361933) (lf 1144050657881211000) (lf 6241361933) (lf 6241361933)) (node (lf 1423205655862673436) (lf 806241099449761800) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 15504023721) (lf 990866693402886152) (lf 15504023721) (lf 15504023721)) (lf 3359031)) (node (node (lf 8264866511433774596240) (lf 1080949682676662296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8486466157489772093634) (lf 1112518859862933518) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507192090799) (lf 693632413309550606) (lf 132507192090799) (lf 132507192090799)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1080950782456741916) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 1112496870838009888) (lf 13490495625) (lf 13490495625)) (node (lf 958515) (lf 8117450176030667472910) (lf 958515) (lf 958515))) (node (node (lf 918828892453707908) (lf 878307491057238046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040583343) (lf 8265006128515753967656) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1062958375723958342) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 8707745996286051516448) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 1135014321366990912) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564839) (lf 9150485886046581620800) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 639585922467348488) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3162383) (lf 8781713136357328388164) (lf 3162383) (lf 3162383))) (node (node (lf 88521357615247) (lf 900814493138354220) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 135798813884424) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664419893416) (lf 7231844329804901122060) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 11879653513) (lf 837768497206870044) (lf 11879653513) (lf 11879653513)) (node (lf 1925339) (lf 1071944680231256096) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 8781641049076476379150) (lf 2056371) (lf 2056371))) (node (node (lf 927837191354310790) (lf 1135014319756378152) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783085) (lf 900818893063913516) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 130853897093200) (lf 16711852233) (lf 16711852233)) (node (lf 139105067180253) (lf 8781641058972081029152) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 9150593976835685220424) (lf 16711622837) (lf 16711622837)) (node (lf 59930162520133) (lf 720650715760164872) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162395) (lf 1062958372301406278) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 900825488254632000) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 1112497969007476748) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941613) (lf 882782498147827724) (lf 1941613) (lf 1941613)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 116561319952468) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702989) (lf 9371810766343270563868) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 990890336124108848) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 8117450182627737239578) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1144046258291195948) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765696388745191374874) (lf 16577822828) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70927023841401) (lf 108863462883376) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 237595) (lf 1135032463510175844) (lf 237595) (lf 237595)) (node (lf 8389140539) (lf 1144052859924365436) (lf 8389140539) (lf 8389140539)) (node (lf 13208400242012121219110) (lf 108860778528776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326245) (lf 1071977666184069212) (lf 3326245) (lf 3326245))) (node (node (lf 123708011454623) (lf 1144037460319125600) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 806241099852414990) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007368016167116) (lf 76974404534284) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178845))) (node (node (node (lf 106507) (lf 131954482806808) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 9372062967922403770396) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 13153894451) (lf 14430134419) (lf 14430134419)) (node (lf 1693423836756623476) (lf 8707854079378573721626) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1677910023) (lf 900827140340645946) (lf 1677910023) (lf 1677910023)) (node (lf 134152768102578) (lf 131954281709632) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890977949) (lf 630578719991365640) (lf 123709890977949) (lf 123709890977949)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 756688309945958424) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592303) (lf 891811141637423112) (lf 4362592303) (lf 4362592303)) (node (lf 16711999689) (lf 8781713103371979554824) (lf 16711999689) (lf 16711999689)) (lf 3506487)) (node (node (lf 1335331) (lf 8412471985918548705304) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 792718200235491354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735727) (lf 7305631307199385174030) (lf 140203907735727) (lf 140203907735727)) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1080956280014962716) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 98417028759584) (lf 647179) (lf 647179)) (node (lf 811059) (lf 882783600880680974) (lf 811059) (lf 811059))) (node (node (lf 9961593105863866925062) (lf 131954482855966) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 9371846801737359360040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 108860241657907) (lf 14430134471) (lf 14430134471)) (node (lf 16846119099) (lf 8117459193125526880288) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 1008916280780783688) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 9298122889031309770816) (lf 2023575) (lf 2023575)) (node (lf 70925010313249) (lf 84671522357256) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293455) (lf 13288210502) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 1144008873016803372) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543137) (lf 806232303625043980) (lf 4362543137) (lf 4362543137)) (node (lf 7315742819) (lf 87970325725196) (lf 7315742819) (lf 7315742819)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 15772016813) (lf 1008905283047260188) (lf 15772016813) (lf 15772016813)) (node (lf 13758931085) (lf 882802288551682096) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 9530507278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520417992841) (lf 900827139401121836) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524493969) (lf 7379562415175108132908) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 16576938064) (lf 16711950489) (lf 16711950489)) (node (lf 139105000128732) (lf 10738466848) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 120409073901723) (lf 1026938375871692886) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1144046260170244168) (lf 12416524441) (lf 12416524441)) (node (lf 7315693637) (lf 8117360100739585015816) (lf 7315693637) (lf 7315693637)) (node (lf 3293467) (lf 1071977664975962192) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 1135012668878323776) (lf 53330676293657) (lf 53330676293657)) (node (lf 680003) (lf 990890333708189708) (lf 680003) (lf 680003)) (node (lf 1639370194860933164) (lf 8781532961585907662860) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3260753))) (node (node (node (lf 1188989886728962057) (lf 136352529252472) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 892973) (lf 9371846795140289593372) (lf 892973) (lf 892973)) (node (lf 53331750412361) (lf 16577331248) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547829) (lf 882790197950447642) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 1135014320159031342) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 9298023799943902789678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569883) (lf 1048627) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 990888681219424304) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6241361947) (lf 1135033563021803622) (lf 6241361947) (lf 6241361947)) (node (lf 4362444829) (lf 1112466082901360648) (lf 4362444829) (lf 4362444829)) (node (lf 16040911047) (lf 990866690986868744) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 1071986462277091436) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 131956831551590) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 1112497969141694478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298226494919463764140) (lf 990868892426141708) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293533))) (node (node (node (lf 147336437276682) (lf 107214464581660) (lf 147336437276682) (lf 147336437276682)) (node (lf 91277957943850287122137102) (lf 864790095105359902) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933445) (lf 1062957276212330564) (lf 5704933445) (lf 5704933445)) (node (lf 2040053) (lf 8781713113267584204826) (lf 2040053) (lf 2040053))) (node (node (lf 10268893319) (lf 131954483085370) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 131956429193312) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 8781280757807751200776) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178761) (lf 990899676335702084) (lf 3178761) (lf 3178761))) (node (node (lf 120957017759898) (lf 98966516662300) (lf 120957017759898) (lf 120957017759898)) (node (lf 4228341791) (lf 135798813491208) (lf 4228341791) (lf 4228341791)) (node (lf 16175112393) (lf 6493893502061884063756) (lf 16175112393) (lf 16175112393)) (lf 3178813)) (node (node (lf 1859747) (lf 8265006119719660945432) (lf 1859747) (lf 1859747)) (node (lf 44535120453641) (lf 98416626106394) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017742) (lf 8707583856803861233678) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3441003))))) (node (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 1315106069726691362) (lf 1080987066072563736) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 13490512069) (lf 1071955127940530202) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 792711605111881742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112711552868493) (lf 1026927927893983260) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 810742502201327656) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 135802974240838) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 96767761055776) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429708439) (lf 954870336271843392) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1080969476167958586) (lf 1564857) (lf 1564857)) (node (lf 121510330736797) (lf 7231763262812585050120) (lf 121510330736797) (lf 121510330736797)) (node (lf 3326217) (lf 120959433146436) (lf 3326217) (lf 3326217))) (node (node (lf 18144022454287) (lf 98966650880030) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 12013600776) (lf 12953575583) (lf 12953575583)) (node (lf 16712081577) (lf 78074720927756) (lf 16712081577) (lf 16712081577)) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 3288670217) (lf 7379472334386467536924) (lf 3288670217) (lf 3288670217)) (node (lf 1794253) (lf 12013797408) (lf 1794253) (lf 1794253)) (node (lf 2007251) (lf 891790800135438350) (lf 2007251) (lf 2007251))) (node (node (lf 113810124972175) (lf 878307491728326696) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605737) (lf 1135039058768003112) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150809) (lf 135804450734160) (lf 14430150809) (lf 14430150809)) (node (lf 8389615725) (lf 990879885126402080) (lf 8389615725) (lf 8389615725))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 1117024661869101120) (lf 8120705081) (lf 8120705081)) (node (lf 15101296800) (lf 7231844327605877866504) (lf 15101296800) (lf 15101296800)) (node (lf 3277077) (lf 8707854103567829532742) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802187406) (lf 116560313319508) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 96718788228421268019740704) (lf 792710508217499660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 7305703363693911605260) (lf 16846266603) (lf 16846266603)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 107213659177000) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 7379562406379015110684) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695823) (lf 891811144321777712) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 87971265249306) (lf 8389566565) (lf 8389566565))) (node (node (lf 97317584773261) (lf 131952938606636) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 9371810775139363586092) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117010369560772760) (lf 1062970470351863900) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023726655) (lf 882802289357127728) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 981886983952621714) (lf 131956429316192) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751532957909018) (lf 1135039062526099552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497681093) (lf 8117450172732132589576) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211553) (lf 1071986461069115472) (lf 3211553) (lf 3211553))) (node (node (lf 88521357631641) (lf 1135017066924834888) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 16577036300) (lf 1859779) (lf 1859779)) (node (lf 139104127639725) (lf 8707754992490189996044) (lf 139104127639725) (lf 139104127639725)) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 878307490654584856) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 9150593952646429409308) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580936) (lf 107764152664132) (lf 184724396580936) (lf 184724396580936)) (node (lf 974951) (lf 891797397205205018) (lf 974951) (lf 974951))) (node (node (lf 5704491033) (lf 123158390014048) (lf 5704491033) (lf 5704491033)) (node (lf 417827) (lf 1008908583192756282) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 1112519965682810988) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926620958785) (lf 8707854091473201627184) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129505521677) (lf 138554572824700) (lf 51129505521677) (lf 51129505521677)) (node (lf 1423205656265441324) (lf 806232303356608520) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 9076870067985174806694) (lf 120955406614536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337)) (node (node (lf 123708011454617) (lf 6346382606463792283672) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 990869991333789710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 1062926486464200716) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3514795)))) (node (node (node (node (lf 9518817198302440800262) (lf 3285391) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 3154452519) (lf 9372080980121890029592) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 882793492458659872) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 8781442890692871716878) (lf 16175177905) (lf 16175177905))) (node (node (lf 918820095555379332) (lf 1135014318951071772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745419407) (lf 900818892795478056) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 13289021510) (lf 16443416773) (lf 16443416773)) (node (lf 17114833147) (lf 882793493264105504) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910025) (lf 1035935129564659776) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1135039059975962682) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 78074452492296) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3260685) (lf 129755526299716) (lf 3260685) (lf 3260685))) (node (node (lf 10551816850933027127318) (lf 131952670801960) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 17114325179) (lf 1112519958971924488) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664420122792) (lf 7231817308207136849932) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 9150368772665060474908) (lf 11879653543) (lf 11879653543)) (node (lf 1925327) (lf 1112518861070893088) (lf 1925327) (lf 1925327)) (node (lf 2023635) (lf 78073916162062) (lf 2023635) (lf 2023635))) (node (node (lf 927828394321764486) (lf 1026927928699289640) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369129474381430828) (lf 7084333445201925619756) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239497) (lf 2023504) (lf 15101239497) (lf 15101239497)) (node (lf 8658067549) (lf 87969520812064) (lf 8658067549) (lf 8658067549))) (node (node (lf 85232590831888008332066826) (lf 1026937276360065108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 9372062987713613070400) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 87970057289736) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153))) (node (node (lf 53328528793629) (lf 126455917969510) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272048) (lf 891789696731340812) (lf 106115624272048) (lf 106115624272048)) (node (lf 1958123) (lf 8707655913298387664908) (lf 1958123) (lf 1958123)) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 107214867136570) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 401453) (lf 1080969474154692636) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 96765009854512) (lf 7449731143) (lf 7449731143)) (node (lf 16712114405) (lf 8117360110635189665818) (lf 16712114405) (lf 16712114405))) (node (node (lf 792721505079378060) (lf 1144021519279570988) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106114751733905) (lf 1080987067414741036) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869907) (lf 120954869743667) (lf 6241869907) (lf 6241869907)) (node (lf 1148555360443678910) (lf 8781532981377116962864) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214830107) (lf 1035953271707844708) (lf 2214830107) (lf 2214830107)) (node (lf 1126004372998078618) (lf 9372081019704308629600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079493) (lf 882780302345797640) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227941) (lf 130856648556636) (lf 3227941) (lf 3227941))) (node (node (lf 106113677910169) (lf 131956428898400) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259681833026) (lf 135799082319884) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 132507057627309) (lf 9395896332) (lf 132507057627309) (lf 132507057627309)) (lf 3539287))) (node (node (node (lf 7379454317793297612932) (lf 1026927927625547800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 1135039057962696732) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 990899682174271556) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 1071941381092147226) (lf 2023655) (lf 2023655))) (node (node (lf 151738242007058) (lf 138551552802940) (lf 151738242007058) (lf 151738242007058)) (node (lf 1466531) (lf 954868686199095360) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 6493884492663606050824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3227907) (lf 11812208688) (lf 3227907) (lf 3227907))) (node (node (lf 761885) (lf 1144052856904466556) (lf 761885) (lf 761885)) (node (lf 1423205656265326620) (lf 882803942382665736) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 16712081639) (lf 129751499767816) (lf 16712081639) (lf 16712081639)) (lf 3408183)) (node (node (lf 8265006124671624773784) (lf 9297861658262689251352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7896134315035445444742) (lf 1071955127135223822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735783) (lf 8117261024846317568014) (lf 140203907735783) (lf 140203907735783)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 810740302372732956) (lf 15503532199) (lf 15503532199)) (node (lf 1646729) (lf 891800691847618592) (lf 1646729) (lf 1646729)) (node (lf 1007699) (lf 107761669537806) (lf 1007699) (lf 1007699))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 1080969474959999016) (lf 16040452239) (lf 16040452239)) (node (lf 1540295949585891350) (lf 1112518863621029958) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17114816747) (lf 8781532972581023940640) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954929289) (lf 1144021520621748288) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 9298059838636526469184) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 6493947543058389352456) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 1062957272789778500) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282395) (lf 1008900884195442732) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 806222408020246540) (lf 1581121) (lf 1581121)) (node (lf 1117024664285675688) (lf 7305631306099873546252) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 12416524425) (lf 864790094971142172) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398220994) (lf 1112519960582537248) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1859795) (lf 990869991937769486) (lf 1859795) (lf 1859795))) (node (node (lf 79724190736521) (lf 1144021519011135528) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 1026919682630516780) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711852185) (lf 135805658841168) (lf 16711852185) (lf 16711852185)) (node (lf 139104664527069) (lf 990879887542419488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120407194837147) (lf 1135023667417153620) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 9298167929425630068808) (lf 12953526441) (lf 12953526441)) (node (lf 7315693667) (lf 7231916385199915925512) (lf 7315693667) (lf 7315693667)) (node (lf 3195163) (lf 1071965571556163654) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 1008911879311720512) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 98415686582284) (lf 106115221553312) (lf 106115221553312)) (node (lf 68726792478821) (lf 8117450174931155845132) (lf 68726792478821) (lf 68726792478821)) (lf 3178833))) (node (node (node (lf 1188972293469052934) (lf 123158389719136) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315267629) (lf 8265042150715703230492) (lf 7315267629) (lf 7315267629)) (node (lf 13893165199) (lf 990888683031461936) (lf 13893165199) (lf 13893165199)) (node (lf 16980549845) (lf 107762474844186) (lf 16980549845) (lf 16980549845))) (node (node (lf 188435) (lf 1026927929101942830) (lf 188435) (lf 188435)) (node (lf 7084346957107568115856) (lf 9298276000423524368428) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 15972810803) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841377) (lf 8707755012281399296048) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6241361947) (lf 1144039662764933220) (lf 6241361947) (lf 6241361947)) (node (lf 3959791645) (lf 9372081032898448162936) (lf 3959791645) (lf 3959791645)) (node (lf 13208400238163494748198) (lf 8707754990291166740488) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375401) (lf 130857722298476) (lf 3375401) (lf 3375401))) (node (node (lf 88521223381137) (lf 131956697333860) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412670172896167502018) (lf 882803942785318926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167084) (lf 120955675049996) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195229))) (node (node (node (lf 122891) (lf 1116999920173121560) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 9372080982320913285148) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 13154803780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 129752707727386) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 954870335869190202) (lf 5838675991) (lf 5838675991)) (node (lf 134152768102578) (lf 1135012671294242880) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733455517) (lf 8117197971152999383048) (lf 121510733455517) (lf 121510733455517)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 900803498022076440) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 1112497968739041288) (lf 4362592287) (lf 4362592287)) (node (lf 16711999657) (lf 1062924287440945160) (lf 16711999657) (lf 16711999657)) (lf 3522871)) (node (node (lf 319523) (lf 1080956279746527256) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 882803943590625306) (lf 1646665) (lf 1646665)) (node (lf 132507191861423) (lf 720654011073822734) (lf 132507191861423) (lf 132507191861423)) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 9150341751067296202780) (lf 3288670247) (lf 3288670247)) (node (lf 876635) (lf 990879885126164512) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 8117459183229922230286) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105864873598986) (lf 1116999920575774750) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 1080987067146305576) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 108863664685126) (lf 14430036119) (lf 14430036119)) (node (lf 9372081034554964132026) (lf 108862389141536) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805780617) (lf 1026930679290298440) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 1080987068756918336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010214945) (lf 8707556831907562078216) (lf 70925010214945) (lf 70925010214945)) (node (lf 3326223) (lf 1062958370958999622) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031887) (lf 864786795630952494) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362477601) (lf 720652914179440652) (lf 4362477601) (lf 4362477601)) (node (lf 8255283307) (lf 8707583855704349605900) (lf 8255283307) (lf 8255283307)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 3211649) (lf 10134560903) (lf 10134560903)) (node (lf 12550774947) (lf 1026919681556774940) (lf 12550774947) (lf 12550774947)) (node (lf 15906611405) (lf 882803945067020336) (lf 15906611405) (lf 15906611405)) (node (lf 2007157) (lf 8781713106670514438158) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015049) (lf 954870334929666092) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 8265006130714777223212) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711753881) (lf 14764703795) (lf 16711753881) (lf 16711753881)) (node (lf 139105000063196) (lf 8781713116566119088160) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 837756402579759250) (lf 131955758227542) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 9372062992111659581512) (lf 16711622809) (lf 16711622809)) (node (lf 7852564549) (lf 96766150443016) (lf 7852564549) (lf 7852564549)) (node (lf 3326235) (lf 120954869743696) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808796184) (lf 954873081829687368) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 990868891822161932) (lf 811075) (lf 811075)) (node (lf 1639378441399517228) (lf 882782501369053196) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3293521))) (node (node (node (lf 92918464454791) (lf 138551552508028) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315234829) (lf 9150539909450900865052) (lf 7315234829) (lf 7315234829)) (node (lf 1513262256791076936) (lf 1062947930162167856) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 8117459189826991996954) (lf 16443416757) (lf 16443416757))) (node (node (lf 10403111059) (lf 107214867431482) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 9371846805035894243374) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846119067) (lf 1466496) (lf 16846119067) (lf 16846119067)) (node (lf 70927023611969) (lf 11811815472) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 2214830093) (lf 1144040762276560998) (lf 2214830093) (lf 2214830093)) (node (lf 8389140525) (lf 806222407751811080) (lf 8389140525) (lf 8389140525)) (node (lf 16040911015) (lf 9127460872) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 123705863938193) (lf 136355549151352) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 98415820800014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007367613317292) (lf 129751768203276) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342685))) (node (node (node (lf 147337511018506) (lf 878307490923020316) (lf 147337511018506) (lf 147337511018506)) (node (lf 12819243183) (lf 1135006072748081182) (lf 12819243183) (lf 12819243183)) (node (lf 6241820741) (lf 1071964475467087940) (lf 6241820741) (lf 6241820741)) (node (lf 2039993) (lf 7231916398394055458848) (lf 2039993) (lf 2039993))) (node (node (lf 14429659287) (lf 1116999922454822970) (lf 14429659287) (lf 14429659287)) (node (lf 417831) (lf 1135030263480287328) (lf 417831) (lf 417831)) (node (lf 123709890928797) (lf 630578723212591112) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211529) (lf 13153992772) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 900805697045331996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228243487) (lf 990866690986631176) (lf 4228243487) (lf 4228243487)) (node (lf 16175112361) (lf 7231763265011608305676) (lf 16175112361) (lf 16175112361)) (lf 3195197)) (node (node (lf 3020234787) (lf 9298023787849274884120) (lf 3020234787) (lf 3020234787)) (node (lf 44535120437257) (lf 84670381948954) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762366017710) (lf 8781370833098833657870) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178861))))) (node (node (node (node (node (lf 548871) (lf 3342701) (lf 548871) (lf 548871)) (node (lf 160535408902178) (lf 9298167903037351002136) (lf 160535408902178) (lf 160535408902178)) (node (lf 110514274869385) (lf 1112519960179884058) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 8117360104038119899150) (lf 16175194349) (lf 16175194349))) (node (node (lf 95118293049477) (lf 131951864864796) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015240155279) (lf 7379472340983537303592) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330785989) (lf 990900775847247923) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 8707655924293503942688) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 963877535526600768) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 9298023806540972556346) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 7305550239107557474312) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 8707854102468317904964) (lf 3178765) (lf 3178765))) (node (node (lf 18144022421519) (lf 864777999537930270) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114341567) (lf 16577003528) (lf 17114341567) (lf 17114341567)) (node (lf 16174882985) (lf 8707502790911056789516) (lf 16174882985) (lf 16174882985)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 3825541129) (lf 1080958479038251036) (lf 3825541129) (lf 3825541129)) (node (lf 1925325) (lf 16577200160) (lf 1925325) (lf 1925325)) (node (lf 2007219) (lf 990869989521752078) (lf 2007219) (lf 2007219))) (node (node (lf 113811198713999) (lf 900827139132686376) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908654132681343016) (lf 9298275998224501112872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255881) (lf 655411) (lf 15101255881) (lf 15101255881)) (node (lf 8389615709) (lf 10738073632) (lf 8389615709) (lf 8389615709))) (node (node (lf 32437673631771) (lf 1144024269602144328) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 1135039060378615872) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3293461) (lf 8781641079862801956934) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802154638) (lf 117659824947286) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691323553) (lf 882782497342382092) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941739) (lf 792710505600253964) (lf 1941739) (lf 1941739)) (lf 3408201))) (node (node (node (lf 13355835527) (lf 107213927612460) (lf 13355835527) (lf 13355835527)) (node (lf 128655344107682) (lf 7822284264148849655836) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436465223) (lf 1112497971423395888) (lf 5436465223) (lf 5436465223)) (node (lf 8389566549) (lf 8707583863400931000346) (lf 8389566549) (lf 8389566549))) (node (node (lf 97317584773257) (lf 131954482970668) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751766673) (lf 1080973873275011116) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253129368) (lf 1071977664975962163) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 14093889002893577470014) (lf 8117450194722365145136) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 1144046261780856928) (lf 12819325083) (lf 12819325083)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413)) (node (lf 3277089) (lf 129750962896976) (lf 3277089) (lf 3277089))) (node (node (lf 88521357631633) (lf 1144024266179592264) (lf 88521357631633) (lf 88521357631633)) (node (lf 1613893) (lf 1062947927746248716) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 8781541968785162420236) (lf 139104396091621) (lf 139104396091621)) (lf 3424599))) (node (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 9298167905236374257692) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 107760126132292) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 990876586591518746) (lf 974935) (lf 974935))) (node (node (lf 151734483877906) (lf 125357413269604) (lf 151734483877906) (lf 151734483877906)) (node (lf 417811) (lf 131953879056442) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 129754385612908) (lf 68725987057693) (lf 68725987057693)) (node (lf 14167680481138641207360) (lf 8781641067768174051376) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 6241394717) (lf 139654084452478) (lf 6241394717) (lf 6241394717)) (node (lf 1423205656265441308) (lf 1112477078017802248) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 16175128805) (lf 8707854069482969071624) (lf 16175128805) (lf 16175128805)) (lf 3309873)) (node (node (lf 123708011454609) (lf 7084252369413516525592) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 12013649934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538449985582) (lf 1071933685718958092) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 6198817663272125448220) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 882803943993278496) (lf 1646789) (lf 1646789)) (node (lf 132507124990128) (lf 7305793436785970806798) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 918828891648401540) (lf 1144021518205829148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 131953476304936) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206597) (lf 13288529990) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 8117450185926272122912) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214797321) (lf 131954483134528) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 9298276008120105762874) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 8707502788712033533960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293453) (lf 130855037943876) (lf 3293453) (lf 3293453))) (node (node (lf 10551816850933027094542) (lf 98967590404140) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819226783) (lf 74775381041160) (lf 12819226783) (lf 12819226783)) (node (lf 1080990369708572840) (lf 693631313797922828) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 1794243) (lf 1071944679626792992) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 120955809267726) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414786694) (lf 131954482937896) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1369129474381430824) (lf 837768498280611884) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950549) (lf 129754385449040) (lf 16711950549) (lf 16711950549)) (node (lf 8389501021) (lf 120957017227296) (lf 8389501021) (lf 8389501021))) (node (node (lf 85232590957989897477251082) (lf 1035944475614822484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 9372081002112122585152) (lf 12416622761) (lf 12416622761)) (node (lf 8634112179769926238370) (lf 8707583853505326350344) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473689) (lf 13288603718) (lf 3473689) (lf 3473689))) (node (node (lf 35736342749209) (lf 16107602064) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624272032) (lf 891811141905858572) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925347) (lf 8781442889593360089100) (lf 1925347) (lf 1925347)) (lf 3195211))) (node (node (node (lf 1122313) (lf 107215269789760) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 9150449837458353291292) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 135801497845808) (lf 5302181903) (lf 5302181903)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389))) (node (node (lf 792721505079378056) (lf 878307492130979886) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132504104607913) (lf 1117024660526923820) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255152219) (lf 120958292590684) (lf 8255152219) (lf 8255152219)) (node (lf 140204511772862) (lf 891809488611885104) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 51129505521691) (lf 131956697751652) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362559533) (lf 1135043461646352504) (lf 4362559533) (lf 4362559533)) (node (lf 1099008066820260036) (lf 891787498379329544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260709) (lf 14764998748) (lf 3260709) (lf 3260709))) (node (node (lf 106113677910161) (lf 1117015862554853472) (lf 106113677910161) (lf 106113677910161)) (node (lf 11953940565910847266882) (lf 806232303759261710) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127590573) (lf 1062926485121794060) (lf 139104127590573) (lf 139104127590573)) (lf 3490139))) (node (node (node (lf 7379454317793767399558) (lf 131951596077067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 1144046257217454108) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 990899678147739716) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 84670985928730) (lf 2023639) (lf 2023639))) (node (node (lf 151738242007064) (lf 139651064430718) (lf 151738242007064) (lf 151738242007064)) (node (lf 1466515) (lf 1008911881727639616) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 7231754255613330292744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3252619) (lf 8781713125362212110384) (lf 3252619) (lf 3252619))) (node (node (lf 6241361933) (lf 702645114417414168) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 1112496869227397128) (lf 1564735) (lf 1564735)) (node (lf 16175128777) (lf 130851011411976) (lf 16175128777) (lf 16175128777)) (lf 3424567)) (node (node (lf 8265006124671624741008) (lf 1080950782188306456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486430125394151096454) (lf 98415821193230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058031) (lf 6493974567954688507918) (lf 132507192058031) (lf 132507192058031)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 7084306414808068325404) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 891811143248035872) (lf 745551) (lf 745551)) (node (lf 1007667) (lf 8707745986390446866446) (lf 1007667) (lf 1007667))) (node (node (lf 43432789794823) (lf 1008913529518686238) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 9298023796645367906344) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 1071965574978715718) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114816731) (lf 882793496485330976) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805780631) (lf 954873085252239432) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 9371846814931498893376) (lf 2023615) (lf 2023615)) (node (lf 70925010313297) (lf 7231817306008113594376) (lf 70925010313297) (lf 70925010313297)) (node (lf 3244303) (lf 1071964472044535876) (lf 3244303) (lf 3244303))) (node (node (lf 88521357582479) (lf 131952939237420) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862583857) (lf 806229005090111500) (lf 70922862583857) (lf 70922862583857)) (node (lf 1925227) (lf 720652911562194956) (lf 1925227) (lf 1925227)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173576) (lf 900818891990171676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832738501) (lf 87969520574496) (lf 14832738501) (lf 14832738501)) (node (lf 1859763) (lf 129751902421006) (lf 1859763) (lf 1859763))) (node (node (lf 88520417992845) (lf 107214464712748) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030849709) (lf 131953476337708) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 12013535312) (lf 16711950537) (lf 16711950537)) (node (lf 1139548161054703836) (lf 129753110380576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120409073885339) (lf 1144030866671910996) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 9371954905720602493000) (lf 12953526425) (lf 12953526425)) (node (lf 6778806341) (lf 7305703361494888349704) (lf 6778806341) (lf 6778806341)) (node (lf 3244315) (lf 14764703824) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 1026926277821235264) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 135799081926668) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 107761535320076) (lf 68726792429613) (lf 68726792429613)) (lf 3211601))) (node (node (node (lf 1188989885655097350) (lf 125357412974692) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 59926672416781) (lf 1080973872201269276) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 11811577904) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 8707745992987516633114) (lf 16980549813) (lf 16980549813))) (node (node (lf 221203) (lf 131954482987054) (lf 221203) (lf 221203)) (node (lf 8855301943827497320616) (lf 9372062976718496792620) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 15973376110) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841345) (lf 8781541988576371720240) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1946378253) (lf 131956831969382) (lf 1946378253) (lf 1946378253)) (node (lf 8389091373) (lf 12013461584) (lf 8389091373) (lf 8389091373)) (node (lf 16040911075) (lf 8781541966586139164680) (lf 16040911075) (lf 16040911075)) (node (lf 3424553) (lf 15838740588) (lf 3424553) (lf 3424553))) (node (node (lf 106113677893785) (lf 1117018061578109028) (lf 106113677893785) (lf 106113677893785)) (node (lf 7822338331541218279556) (lf 1112496869630050318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855504637150434525356) (lf 8707854071681992327180) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244381))) (node (node (node (lf 221195) (lf 1135014318682636312) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 810742501530239006) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 13154312260) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583224) (lf 130852219371546) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5838725143) (lf 1008913531397734458) (lf 5838725143) (lf 5838725143)) (node (lf 16376045746) (lf 1135017069340753992) (lf 16376045746) (lf 16376045746)) (node (lf 139103053766813) (lf 76974940848136) (lf 139103053766813) (lf 139103053766813)) (node (lf 3383707) (lf 8707755023276515573828) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682637) (lf 711654512695427100) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523358271) (lf 98415418146824) (lf 8523358271) (lf 8523358271)) (node (lf 15503794345) (lf 1071931486695702536) (lf 15503794345) (lf 15503794345)) (lf 3359035)) (node (node (lf 811043) (lf 864790094702706712) (lf 811043) (lf 811043)) (node (lf 44535120453701) (lf 891797393312735258) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 8117288046444081840142) (lf 140203773452463) (lf 140203773452463)) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 9297915703657241051164) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063621130) (lf 990890335050367008) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 108861181181966) (lf 2023669) (lf 2023669))) (node (node (lf 87420906365063) (lf 1135014319085289502) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365801) (lf 9150593959243499175976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108003719927611542) (lf 108860242059334) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 8707755003485306273824) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 1035937878545055816) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 1585337444088905760) (lf 8781343808202534502408) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3178773) (lf 1071965570347958342) (lf 3178773) (lf 3178773))) (node (node (lf 7010483411371519295630) (lf 102266662158394) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8657575985) (lf 1112477078286237708) (lf 8657575985) (lf 8657575985)) (node (lf 13355992209000642732130) (lf 8781370831999322030092) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 15772115117) (lf 131953476206620) (lf 15772115117) (lf 15772115117)) (node (lf 14832738445) (lf 882802291974373424) (lf 14832738445) (lf 14832738445)) (node (lf 8389599349) (lf 1062927585975828494) (lf 8389599349) (lf 8389599349))) (node (node (lf 97317584773263) (lf 1008913530458210348) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607919) (lf 1080969475228434476) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867253227720) (lf 14765416540) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1139548161054703836) (lf 1062937481580478496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 9372081006510169096264) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604257418382426180) (lf 8707655911099364409352) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440927) (lf 15838576720) (lf 3440927) (lf 3440927))) (node (node (lf 10625756950164884652056) (lf 1008916277358231624) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 9395658764) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 891789697402585100) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342673))) (node (node (node (lf 84122371432581) (lf 139651064135806) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 9298113862040845713436) (lf 7315234829) (lf 7315234829)) (node (lf 1513262256791076936) (lf 1071955129416925232) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298276040562678857908) (lf 108861986488346) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161240211) (lf 107215270084672) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827363070096) (lf 1080987067548958766) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1126020867820241050) (lf 1048695) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 70926889590881) (lf 1062946276331094064) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 270365) (lf 136355549569144) (lf 270365) (lf 270365)) (node (lf 8389140509) (lf 1112467182413004808) (lf 8389140509) (lf 8389140509)) (node (lf 15503777959) (lf 1062924286098538504) (lf 15503777959) (lf 15503777959)) (lf 3440943)) (node (node (lf 123708011454621) (lf 138554572406908) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 135799216144398) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 130851279847436) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 1206988891270258698) (lf 900827138327379996) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702671) (lf 1080969474288910366) (lf 11879702671) (lf 11879702671)) (node (lf 7852433477) (lf 107764153057348) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 7305703374689027883040) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 1135014320964337722) (lf 10671546515) (lf 10671546515)) (node (lf 417815) (lf 131956697628772) (lf 417815) (lf 417815)) (node (lf 139103322218701) (lf 5682236760618164142088) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 1062957271447371844) (lf 3227913) (lf 3227913))) (node (node (lf 120956816408716) (lf 1008892088102420508) (lf 120956816408716) (lf 120956816408716)) (node (lf 8523341855) (lf 990890333439754248) (lf 8523341855) (lf 8523341855)) (node (lf 16711983305) (lf 7305550241306580729868) (lf 16711983305) (lf 16711983305)) (lf 3244349)) (node (node (lf 6778331171) (lf 9371810764144247308312) (lf 6778331171) (lf 6778331171)) (node (lf 1477220814650114056) (lf 990890334647713818) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 720654014295048206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p42200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa847c82b0e66423c097509b84d642661ca82aca12f003c820509588660922849c47709dd42464068780a11b09541298dc4a0af1e1c38846e78dce41262258e1ea00f106c20b9006900b1224285407f883601fa373c6e70306112420d880503263cb48248e5f0ffa20ac399908d20ae370a846c4450836105c05b908d211f0d0414a85ad049200640574805849a111420d8e9d20920e743ff8805105a1f7c3b1870f055a09ac8478d53007602bc05a807f1b85423e74e9049073a09343ff882d0ec620f23a3c80d0e8d42360a9812ea1171d8c15650898b5a09a4122505782ae415a3eac82d0fa9421e2d68600a10b16b412480210869420e14a80b0a1031fcc411883aa0ff02dc831800f01591b9e12686e71e5d41f64018fab09d941ee2d68434a0f302c4059907580760342373c44b0dce387a837c6550d711b9e83784191e5616f43ff882d0dce41d283bc03b016a02b283ac763088a0e7c156826b016202d46a94b1b82ce13b2373d06f08323cac2de87ff105a1d8c22286e7016e02c41358a81873e0ab241ec22505611b9e14e83b108323cac2de87ff105a1edc837883d0ec611141cf82b1055a08a413580b3001e006c83a86bd150241dc23286e71642014c4fe84b109562c6458d80f70f8941de28e85171d3541d63db843f20e611941fa83fd20023bd2839c51d1d3941c601d80bb015941be795903f1b8541b61a0906b8b5a092203fc16300fd26ee56180831375412620c90491e55418e21f80b720bf05dc046504984aa16f2821c7670f7940fe20c9054a07b40f421b906320be112422584211c5e41247a6503da0be40fc224844b0836105c2108f110a3a40f470a8f0f1d22011c8218f0d087e36dc12e81931caa060c21f90651b6d41a605f9067851602ba832c07d0e0e20ac3998151200d418e82f84490896138428b903d1c76011c21090451eb1417e223905f20c3145c797505f888e3bd422384371e453ffe0a5903301ae3ffa39cc80d0e714176013806ca0b7010420383eea0b308e43025057900a1f7c387807aa0ab413403e50538d5e097c0b785bd1eea01fa3edd02b0fb54146211904f85de0bb4011504d9eea16f2825c225040541260239044a08f046c03450458ab610141f75043852a02ca820c295015d40fe21e8439207b3c4481dc5171e091d9e3ef8766a0731efc3ee845f082e13aa81bc011206b11040494fa5887a3e92819c07302ba01ea818c19703320c727aec20f1eb940be28c8464a05b02047ba85baa0571f7c40250298876024a7eac66b071a3f52813c6930d714096013841107b50bce174833105e5408e02b87138e2620ac37d47b38f66107a810c7930f6d407e03e901d88be406e38887870f7d40661c383aca02f01f43858059202b206c37f501388ee1422808c82d0ffd403e1848305033d20d641b8834a01b0c541d9500b83be0ec2804c1db0761401e06b812ca00b3fec03e50038e2a1e4e4168792a00312241eb4fff825a3ddc3834ffd80f60f2c7fdc7110f0e1e6a7fcc7a110361c5a7fbc6651eb91dde41b87769feb0c540914ff38a8218ea367c66b0d9e0c5424f4ff1823a01a27f7c11d03d93fb6241863a9fd70e141d94825872217fa0d2c65303491f1633086431ee219dc41287c49fd3195c17a4fe78cd61a3436547c190621f027f2cd951b260fdc6cb4fe385d20cb432b82f28ed70c0433b876b104b20dc40e481186521984412475990221d627f0c5cb0d79208641188209fbf194c35d4fdd82261bcc41342f785d20bda7edc68d0d71209611586770eb220444124fd985d20cb417941a58b8e1ae20d0c1a1062a06923c6c6570d751bd637a878c9faf0e1c1d948138f921fd640887f48def1bdc409861c9fab1a643674fd38dee1dac180478b8f161d5e41187568fdf20dc3f74f8786023e1c395472f8c660c72193c3270456044c3ac88110e5d3f4632d82f49f9f04740364fcd87ee2dca398c68d0d751bce37987309f970bac33586990c750bd617482f49f9320dc3e24fc78d1a1b32392c80d0e491b0626c813e85e30ba417846bd8d82188435e47898caa1afa1dac373074a0c047c3878887630ed418283b09f8b2c945a786d716a13f0e0bb8fc1805202327dfc3870d9d3ef6400879590361e527ddc3130759126633384989ecf00a47b3427b84f60c043af88230edd0fbe1e083ee9f7300a421d808e9f6f093c03e8fb585563ece384882d0ec53db605680af00d601a4082838f06763db27d8c2810bfd1bbe03e870b0dde1e541e64faf89da3eb63868fab901a1f627d4c3b70a760f327d3c6530c753e962d384349f47168421a4fa184ca175a7cfc3b7079a081c7cec7990ea31f7c3a84f9b88fa13ba7ccc273013501f6039807c9f2f08947cac3f91f2700c402c409b80ea026a7c8c27f015d3e3e00c80131f1b08cc0354f8b866e0eca7c4c83110291e76415879c9f0f20dc3b54f85804200642ad83ee9f07043c0df4f81806e026a7bfc3931efb1a347b74f7b8e0e3de64158712822b045418e4f7790561cca7bac8050fbe1c3a7b9c70b0e9b206c3a64f7188ce12527b7c66b0d9d3db6336821506393dae1c6869906993da622b80b29ecf10ec1ec4f6586ea06cc1d245f78cd617dc7b1c2170ac903f624f80fd09913d860418268845b08c4116831c9ebf01241f94f5d8a4e154a339c6610ce5) (q (ReplayFast.packedGroup 6 0xf2a1e7c3b7079d0f461db83d0879b0edc1e6434585c60d1224ac66709291f963338f708cf3198433c46758cc219d233bc6610ced125e33384968d8f198c36343e787720f9a095c077025504c603b8130825f01dc09743e587720f92096c0770259027603a809c813301d404c43e387720f8a03dc07300f5020603980808fbf1eb485947d188ae43123d6c44721611e3e22990448eb71e3c3ad47438f1e1d0a3c3c8230f591be641186f88073208c01c46f18f0e1bc23c2c7870f091d4e3c387528e7b1e1c39e47298f0e1ca238ec7870e39107e416841e801b20b4006474b905a1d2a3b9c7e50ee51f2e3f287ca8f571f943d5478190621e023e7c831105d1ec641887ec8ebb20dc3ae47838fbe1e0a376c81b0dd91e8640d87a08edf20ac3b746e990561ba23d7c82b1011187640c861c8f5b205c30e459f8ff6167a295c7e90a55134e3e884d28ee71f3c269441f8f5e107a3b8c7b1083d1dbe3d6841e86031dcc180476d8ee20c0237cc76f06011bae3b6830080731be401c400d8dd60032378c6f100191bb6376800c8dd31ba40064f81889e01d47c05159804e0f62812c3bf20493f1e3358fc69f7f19ac7df43f387820fca1f5c3c107d53d7e1e08f5e8d9719ac36546cd8cd61b3223ac3c308e90f5e1df83d68da319ac36840e185de03827b1c66d1ec51596336856487e30f041f843ed87820fb2297c3c50a5d0f561df83d487bb0efc1ee43db877e0f6a1ecc3bf07b13e162298f84893f19bc24f429788ae0a5a7b3c3bf1ecd455e23b850aa2ab02fc8a9c04708aa3e42832c07320c908f600e823d028545463c986fca29f13648a6c5231009452e2298434a1bf135c86f4805886e20128a4c4210856142a8a3c2830639203e3ef880ea28b150c2a5863aa287115c8a0c28b0bfd419e22b9066a25b031421f912ca27f031c038c41500e144f612e853b0ddd44ee3498246a27301d437e871500ae0264084818303d544ae01e912aa26f0e9c14482dca26b086c899c5510b1d44c624484c0a25f031421f8177225b0984048511d80e64472890c0c1224144ae01f831ca0bf10fc82f51298a6217027e1c437018a3f0a893c3010ede208c3af8278a24b1a7c2658508a2473ef42dd5121887e05dc88fc025011944561fb911508c11c163c38704a23b4454889511b886e3f0a88cc4930212130288bc1730d8144563db870900f5444e1fd8460a22309ac1214071823a08cc037c06f001e01c2887c6530d7144362d682810485442e20b91098d5e13b27c4c3010c3a3e243b64297808a0a5c057510783360c7286fc4d50c7542ce86f90b2a20b08d418e477586021e3c3ba51039452076c5614735905a1cd2880c335075542a62d790a88a5b16542c9852d0ac943fe32586b8a0030efc21b8413004e400287ec6fd0e1320b438450fb878610d287cc10f00ad43de1248f6b85d63daa406c909122a1b6448847d98fb220343cb47118e221e1c3ee8f9aa1eb0cd40f850f3a1e237540ad8d90a1e3055c0b78e70a1df1a5c7b750ed8d5e16f2553caa715421b6455550eb9f660ab2874c29106390d36175838b0699438e14a8f68902b106420b86af1029426628d84eca12f0bac1a6508f852a16b4121507f8d561abc75a47ff873a0ab2373c5b10c7501fe373844f088e01fc714441b873e0da203fc07f0dce1134223844521c6106c3ff81931e8239a484b815b1e6d1ffe22286e7088e01fc87180b720fe113420d80ad001e005c84e90831e76056c736441b80fe438c05b86e7089a111c222841b0832105c3ff818303263d0479f8e69212e093479b86af0b7a423c3fe47ff80fe438c05b86e7089a111c22280b1052a1ffa3f9c8230fe51ffe22280b7015a02c41358043008a41fc20c84171e8a32cc65a8f3b04aa1abc2de87ff100620b440687630fb213b428a8291063a426408f81eea1cf16b412250e582d205b46e547698f0e1da2871c6e7088e09346e68f3f207e43863558f42a1bf11347a0507d88da18ea40ad07d0b791e0640a861c80ff1b9c223841900fe3cdc79f8ea70d5e059c12a839d0b7a200c406878106d926ee4dd8a50a1770a542d690ba8e830e7c75647338fca1d0203fc6e7089e111c714807f088e111420c8f431e7e3a9c355839f04aa16f43fe87ff100620ac416880d0e661d8c3c090e10306057c22684471e8211141b490df09b2401c73450df868210fc86f50dd9372437455f407f888e10646e68f431e7e095c355904d00fd422e3ff882d211543861ce9077107a357286fc295210943760418a4c80ff111c6e6807f1d4d436e27590d98faa1eda86bc17b011943563ff882d0f6d434e13582aca1a31bf4390c82d0e411bfe37f881b0ec91ea641187a8a19f03b4391c81b0e45208641087e2a19b1ccc41587908f8f208c3e350cb878a16bc21a50c98b6216bc31d50c7807602d405750c5852a421a84bd063016e425a861c03b004a02d403550c18f7e1d263c38748a17f10d42d4c5ab0b5218ea85ec39d038142ee1248019016542e61df802708220f6285bc18303811b9e3738f2b0d563cba85ac2ad038209ac0c180b2a1673c6c858c4491e5942be06b80e68dcf1b9c78d50ad8d7a05b44c150ab8682091a854c1fb0491429e3498248a14b1af453650a3878a18ea850c10f00a942760b8909d01191df6416877ca13f0cd41d6509d884a) (ReplayFast.packedGroup 6 0x4baa97dc5310d3e176a97cc693212d4b9e12892e6a5ef15242078f66a5eb103c979c5311ecd4bc62209202a5cf166497392aca5df44140334f9d9f3a0812976c0b925d909ee1bc827aa5db098413f808f015e109c00c8242a5d73e5c974c53b230d4b9e8158770a5cb14ec1e852e3806e113c04c52e1893a0fb296fc21b25bb105403751fb882647ea83bd077071e431a85fc453217d4b6e139809ca5b3042c7c452d78816208e22a804107de208c1f652b5804a4ad27ccc4511f314b5621f817501194b4e354851b09e11d5e3ab822aa59f4b3c07452cd80620fe496652d1881247fa967c00300ad4b3687c92cba2a24712964c0c3258f099c04752c58b62046a961c4dd09b615122a6c531040d15162a2854d0c7549fe017927ea58300bc87c86fd0df61cd47bc927ea57f06148ad52bd8912100c1eb52bb82ea00a421d92b984c2024a95bc02908764ad606192b384c2023a8dbc077077200dc0c2800d236d4ac6014843b09124abe20783d6a55b14ec93a52ab8aae483a954c43d0bad4a7601d929ca20b08bc88252a78242046418e52a5882a00ec034806b0242046411790e9063a067405552a3817a09fc8fe5147815a451c05752a18e521f7294fc3c9121543a614690e8a28f0e3c8a3529d817a3e4294dc31d0cfa165294cc5990bc94a5e1ca82d6a52b0574949c599102d4a2e0ae928aa5230a6483c528f8086011418e5107833a441a946c45507823e92945d26b00f546e62688185237204b27e9cfd30eaa08aa944c34706961b32943c6010ace181290ec3c124394a163a38718a50715241ea528180960c7293fc185200f401c04c527d81ae03a293dc60d0bad49e601b844f030a052c93bc0991ef601ea93ac5990b7549ce284869f0b8149c62cc85b8a4df00bc02b523ba47601ea936c709206549ae3859269a02a43e2933c38905354976220925ca4cb00a41329028a4c715247b35261804a0304046525f8ab6163a92ec2650125496e1328090a4b3110406282670121495e14880aaa4ab3fec8b7525380f61c943865251849e01f291bc6b30c7648dc2ac924f83f614ba926d2391f01492e349834ca4933f4c3958112a48f0e0c1d652458176115c14b903120e1490e05d92418076410622b9040a47f14540f5523d8a4607aa834c45720d148ee7fd83cca473411438a52378b4a48d62d1863aa467196c17b523187ca09ac2a885fea45f1a7c274522d8b4a168c08d522ba1be18ec2d28434a4530a541245227877e10e421a52258c961aea911c4dd0696050a40dc3b71035488613185d6a43f151c35d515d8b42114c303915ca43b16848a55207849e08949038f92a4370ccc17a4ff987ca3fe47c0521989ae136484b5217849e089480b521584d6484e2d382630485484626d863aa23b02fc88e828b052e06640cb9031045a0ea416e520f887a174c906c6b521f71acc86f90fb0c75482e21e85470a82437c287850b0d663fb2904c24f1f2e481e87e807c903705ac23e881aa39f473c03e520588820094060920384ca023a900c45720ed47fe2298f6ca3fb098c119860d05b11e1e24984c08d071a0c3c3859ea3f710e42a49158a3f33dec7c051f78b4e098c8e351c1804e47028fac3dd065e197417a51f3818a099c7dc51f1872a07ba8f7c69f0ba547b61128fb6a3d702bc0e380b2a3d30e3434c86cc9fe7151c7f951e7884210b42eb51e58fea1db28f1c26b0555478605680430639477e2d086090bad477684b869323b718342ec517b88a245ea8ecc5a10c0e175a8ebd1510795046e242848d0c75045608d8114a3ab1e6c8e9d05700f547461fa8ff0a39f0fe47c98201079947361c49096a397195435d51c98f3a1bea8e3c4390c1a15242eb511183e644428e2c47d079546b68d691bea38714ec8c051c1880e010403451bf81ae055409651bd8d360d32081c0ff0206008a8ddcf79013146e639c8719013146de38a8098a36b148c28751b38cb212428d8c6a90b8146be06282612352004c04545b58b6a13ba8d6d0cd22dd46ae00b8068a353098488651a79faa18128d2c55b07d5468e29884051ecd46861ec83d7090a19642a1863aa33f14c41ec519d8136466e38d876705554666135809aa32f10441eb5195841203b48c9c53108ee0f728c8c41300d1463e0208022a31b1aa42de518b894a0fb2855c0d709a201d48c4826b01361c5439a800d22ce07cc8555189848609140f983410dda1cdc0985187a2a20f328c2c0d70259460e062917ca30316ec7de916ea2ff1ca44034fc188763f028bec2611f7145ee0178f98a2f3031c0f7517788aa011c13580b2825f134409751758b7a45ce20e84eca2e3004c121516f88fa0f428b6c11100a945ae40785e4a2d305ac040516789a2035c0985165882601ba8b1d1111f0145862d6915f88a645762ad85fea2b700bc04c513d84ae01f288ec0bf0516115c0585113805e026a862c42d048542ee22a8047208142ce22a8047016542c62ae8218a08b1c2403e502d84e63e027ffc00301313ff62cc82730bcd3dc620483ee9edb156c1f74f5d808e1e3a41bc455008e02b2418c7071ef2026a417c341105b115c85d482b84fe02ca411c03b1ed9206e0398ffc903301dc7ff481780e640b207ec66f01f92026223911c8ff7111c88947ed876e44f23f4c6651eb9155633285548aa719942a943cb876e))) (q (ReplayFast.packedGroup 6 0x410e28e83a308c6410c156549b82ca02022eec2950bb9526615583210559525e1298db8a92b09343ff549382ea024aa48c25322d1523e034858700cd5236112824f0561522e22594898a2e50eaa43c2250555036e06d80f102594f969f2853ea90b207c33b5483808e008aa40c24d2841466e8bd8273233551fe8d3906aa76f3de49db547d8a32118aa3dc4310c0947268e490f8a8f300c4a3bc3fb21f13e0e0b08f82a8eb124c263544b873e512aa39c225214125ce0878972a8e30894a29433186620bc2a07c10f281d51be2d68604a8af515c04d546d808201aaa35c347048151a605c934ea8cf035c39087350efa039c09581af06c55196071800ca8c7109c12350d9a1b213b2a30c26112f1517e13f80aaa2e309848b8545d8066061c04c5323a646015aa2dc3870da1516601790f896271b7458954578e36203c2f354558306042428a81eea8a7112c0178461262e0162a28c3fb0ff64c5c7c95269a4d21ee2a27d031015551361398fb50101512e3568368a8931c54a23c70926c5511621f8175223d064606e8191027d510e19782f0a883059c85e543f808e47faa1ecfad010150ee9b49362a87302cc0e880aea07b118481e8464a86f11247875435804e0f6aa19c6af0b324132a18c449238a408499d542f85c60dec3ba542d841e50ae2938554a85306248ad54278892118a976c5a1087a43bc21a483b90761b1a918c0371ef21e74918809aa2e302e413f9171011e003c00990c5015d45c613f8421084e45c4976542584c21104a11c5a7011e004c8eec243048e09f48ee5421873a0ac2a0fc4d1029e04b28cbc0250876465aa0ec16301014dee86a85baa18f0ff41e55077a18e41dc9bd541b881e12249e95419805e080402c45c3887a10cc2e18510a82f00c41f25415a1be1422a09c419282309742dd5157828e455a8e9c257207d1f7627691d30fb9503e112805aa7074e0c040540d81ee1f92a05d3a9034d4a060249280a81310ec1eb5401a8023adaa03c3930289501622393b4a68f00bc2258057202a4d1aa01c8290ced500628e8f3ea13f0b3484f53ff80520f729fec02f08964ca6994805681fb03f425f53fba50a07029fcc2d307614fde52293d914494fd615e824295db0e140d18309075d27de51a89f701ca2bb280ed01d00f5452e1e0914aa7e71c243db8464a7e308843b553ef81ca4f027c4c5271f114fb60a5807aa7d7011c22a83eca34b0ff46b64a4b88a64692523ca45148e0f2452553e9866e0eba9f3d0150f7211929f2c6770f62207a9f1c20106d94f8620183d4a7bf0ff422f53dd889211827fac3371fea0eba9edc43707b94f6616383b0a6ef113c9bb53d78896117a9eac16900f54f4e21b83d4a7a310fc0bb8090a79f0e4c36853cd86b60d5457153cb94462abe557835115614f26017932300b14eae06b93ab02614f1e12c8daca78b2ae45588353155d4f0e8c393c187fa015a9dfc44b0135408e017902301354ef6017803117b14eee147829306394ee62a18557249d4ede3da8460a76b1c243db8460a767150486f53b18cde19a426153af8202008a9d6c2ed03f6437a9d5c7390e1a02029d4c38f071641aa3c5c373054608343c553a78916437a3f0c8350fc14e96151820d07694e8e2258460a7434084230535fa6be11829cfd00507954e762238460a73719b433585faa733035c0765397805e01629cac04907dd1bbe1db86eea007400c7c0539380624d12986c2ad00fe1d9c98653919ef23e029c7d12b00d90fa624f83e909914e362cc84490edd46ee01791bb0e0d4e2e23285bb07ea14c41ed538984ae16f29c3c025018201a29c2c16b26c64e0e7d684eaa7034d9c1fb937f8f6e1e4c8e2537d89460fb2289c03707c9143628684250a254b060a492c0a6971a4c9a5537b80d201ac10992a6a6f33eac27852c9804a4b22826d04d01014dde01b83e29047009c2038822a6eb1abc27751bf89a246fa9b9c26526e3169c123536f88ae41c23ecc7d909dd4db63c287dca6d70f2c3ec84eaa6d3406c231536787ee4c629b2c70f00f94d8e0b5807aa6c300c41f1535fa0420f2a93fc10f0292035c074871f1ef23ddc93f478b86421e2a964c4412591177622b90c68bab175421385dc9023014c408478b84561e2c1d2468f8d1e1a4421a535d85320664058535b881a01048ff535987ee117a9abc3bf086e10d29aac68d0d6d4d4e1c09096a6a3077c1d7534f808e1154057534d872217cc7e3534b82660d329a4c419268f1ee423053458896118438e809aa68716842ec5341818a024299fc25d00f94cf698987fa8eaf1d5c419533b8a2e117299cc69f0a114cde2cb869f0bb14cd6285851309961a7c999c76f0ffa16f2998c7f30f8e154c30c8494a23b182c88e532f82e61364285532da656406c98c532b82ca01ea994d31708bd4c9e0bb9258a64b047c08b831ca64746ec37d52358bba175c3479234a6431bb4385531f8a92476298ec5a50b46123c243863aa63746ec3da471d8e3a1efa8dbc0d7236d4c6628c845e8ea71d4c40353178e0a1efa98ac03125154c4e3d087b8a623406c03d530fa1b213c2986c7bd08c14c2e2dd8f759eea01f2984d01b00f94c1e268841ea60b1ee422e53039ef21d8285fc3c1217d4c0600b806ca4531684300516b8b5a48a23b8d16b0ee14bfe0028058a5fb060c0de52eb87f2) (q (ReplayFast.packedGroup 6 0x502413187cea2f30204a5a8362986f196c1794c0989ba48423e7d1790f9e52b462b843d186e094c03e870f0f064ffc12982e30d3e0dac1b28157073e30228e6c247239a090a61bc7cf295a30dc62b843d05c605cc26c825300fa1c3c3c181692a7254a261bc7cf18ae0b8c129807d0e1e1e0ca8e816906c60e7c61b54ad8f9e5024666d52b04a601f4387878305c605a41b1839f199952a61e59433a0421192a04d52b18a14ffe2d385daa79b4da403d53c3884210b42ed51e1a06247829dcc66f020a0c729d5c56b05ad1f3e30681690f9d2dc61fb8b7127391f3e03d870f0f060b8c12c87cf06d614c49d2c69f0ba94d9e995901b28f94d7612f9432a6a30c849d251b7889e46da8d0c40f234146e60a791b8955f4f34557533b888e4d9a990c3fd2785493e0a893aaa2cf112499d505380e6414a891c25f2a3d320632086768a570cb49a843bd877a14aa0e6c3850399310e05b94a897ef0ddca634513889e144a5c7c5af27712df622b935c96d305548b34b61a2460f323abc02928111cb621d93fe8c3716bc92742f98cae0bca098c42d0bb104ae5b88460812f186c0958b7d087a1cb404b83b700ea0b9c172813104b201f438787070ece1ba40178b6916c2136490e8cd504e60ab41cf8b8e8257013c30d85a716fa1cb404b85b32a5652dc125807d0e1e1c243a887830f6e0be4095824b087a2fdc6218c1509b205cca9685310eae172c640850f089652b23abc43d05c64c842e942f985f2185c17e861305c60b940b1951d06d60d8c1d082030eae1ac2a5bc61b0b4e2df421e872d012e096403e870f0ea21e0c095825905c6310ca9685310bb64c8634f8c9b073e0d925bec72d012e54ac1db807505ce0b94628825300fa1c1c3748037005e321c0958b7ca4a713648a54b71a0420f32396c2630e5904c61db807505ce0b945b8802f02611cb639692532a560edc03a8b7d005e05a4990472d84c6186c3969253887a18342d385d722f314c43e7c2592a6601f2396c0972a5604ac643461b876e01d417382e5006e04c6374870727a904ae206861a812f0544396952b076e01d417382e3264201ec38387091eee1edc0958097197a10f465387cf295a04c23e7c4772a5104c603d87072a5632f403a83b7264200bc5c182e705c63ddc09884cb0256060c38787830a121a7c1b5836724a6094c1ca810922f2315a396c2e705c6054403d87071eee04ac0c28c228c3705a404a8ca70e5a013c1ef807905fe0b9c17e82e500f654a4387870b0ea21c8c07387cf0c36033412c829d064e080a3e7c07b0e121edc387878308960b8c3e783c908be06ec12c83628f9f01ec387875105ca54c2396d13f009e06a42d9952b05fe0be417386170c260b8c3e794b70e5a3142a5bc43d0a4652dc5f9c4d902e6143a3e7c2ff05f20b9c30b861305c62fcc396d3d502d2094c387870b0f061c8c1b1836b01ce0e7c08986b10f9e1cb2a5bc2e30d3e54ec5f993d502d2094ca5b553b8a4610f426c81730a1611dc0b49528aa7311dc1b5869f0a21186e02782ff05f20b9c17e861b00f654a4385872301ce0424089806f0e561fbca2189a3079215544d5856b135954a6173952900f554de1d182acaa6b0e0c14d527b8a6249eaa99c70f0ea254b2a8ec2532a3954c612c8206a6430b9c172932100f5209641285faaa570b9c9b1847d2a55495692a9362aa5f145c231552d85ca081aa95c16b2a53433c38551578796455c03d5527804e50d4252806ca05300a48145525821e039aa91c40722b1548621d90b8a0970b9482540eb88ee03aaa8fc2e302de1abc1b5551d85c6058c1ce8362a4a70b9c929551b80624f02a8cd37f2631545e22383fb282d4ab612892acaa2b09cc7db55139ff645a2a88c5650b1d543e953806caa1b095ca85d47d2036526a7f8c03b01763fc2a84c19922093e3601384131f19541e3db93a2aa0b14c48ef550382f63f02a80c021048553fe1fb8fa8a9fb009413080c3011553ee09f842b015953e605b826527a153de9d08fa8a9eb4e848e25139805e44e2a79c43d0a154fbe384807b0f72405401893eea9e31be43f1851ea553169c95452cf808e4b42851c3c3214540e605c90668e5314641fe847d021e058481c87050e524b3a93ec14924f94dee9bd87faa9df0894a2854ed8faa4044275841d0b754b1691886faa1970efc21a90cb25893ec62d6860b1f6153ae12e94e980fa1c243db87faa9cf12841f554e58a620f52a71d0150f721feaa70c4d902e64532a6fc03121f153761328fb8a9b71524a0d54d988720fd42a483d8a9af10e42019282a9ab169c12154d3821e278a95ec027080e0f5a8dec437257904ee09d91bc9f3b3e741e654d180521224a0454cf88964c62301c03b017a419a0e6c1cd27d117f6301842d0bf95336029822aa99718fc33a54c987221b42a63c6d7298b1a0436354c3889646ee8dd807aa8af1144a2b54c18f7a118a7b9cf73040d52fe1c88f7ca97b14c491d54bb806600d437c54b9870a0ebaa59c0f329650cce199865105e948c62279230a96f0daca5ad0910e1952ce07880db082e02627ecc65d1fb152c686a85bca95f405402a54ad8a2a118a929d25301cd52ae42a8022a0330ce480c54a9832605c484e808d002e108405654a782ba0702a52c2b11f660202a51c2170535528619d831ca93f0274a4ed3030559) (ReplayFast.packedGroup 6 0x36aaad8c51708c956be357815b09d956b69a48ddcab570e7c6e455a98b5220927b8c4551ee1569e33e831cab4b09a412155a38b5a51faacec193222d42be1178415220a4ee44d5c669098d1dce5e28bc120610cee4d5833b0ee60dea7cfc25b021e057c0c78f9e8fcf053408790ae86f70dec76e47438d3e14321bdcd5d1f3a3cfa0c7c00901cd036e8e287971f561c943c88f7708fa055406b84d1219a2da407484eb09de036c1bd86a9031e14843a187e6ab171664226876ea5ff1664226841e9f3b3ea429d8251044a1e6c7ce870525fd20be0c1882eaad70954999c6af26651dce19d89ab2b1655ac3b9959b88923baa3b9d4f72b3518763b9861caad7562cacd959d259e3a14aba956b27be568628e8eecab3f09ac2fe559da59e562cace959aa6f34de43cb559daada34daacdd58b1dd156669678ed49de31474778558ba692562aacbc7f72b231f2c24a558bab22562cacb93dd1d7a53bc9678e9eab2f1ee480a822500b200143db874b044a093410155958a2e3afaac8d3492b16565caca93dd07be5642acbc7b9202a503aac8d5911ea95656ab08f2aab274f747aa5563aac65102ac8d2cf1e55563e8e2958d8f2a1ee49ee557f80ee55faac5d3491ad9562612a95878d5e56162cc85bcab070954357917582ce45d2071c0e30dd155863fd946f806249a23f8c7810fe21fa2616c7ef103a19da19dc9ab067630b45db8cb1189e3ea4ab08798985b0cec4d5946f18b64d2405a90a1185a0c5c18583ab073a560630789b8aaef1bdc40e546f978a0cea850c4570cd619b483bc29528dd0cee8508edd214226ac19d90770bba554eabb85991e8141de8508dcc867742846e78025016a32bc01d85dd082a430c034907704360cec1178421085a554aabfc4d1271955f62cc9576aaf71e64abcd02b0b81559e29d956681bb03740115257833a495aabbc53b04a22d82abac4471da555ce28c8ee2a95311f4a54556f8e46039a850c9ab214202d420a956f08ae183c4e055718892111c798556f804a02d401d907710a2413a871c03b21c542866ee89ab214255b622380972ad71edcab4c7931f511ffe12a87feaa1f1054a8750a1a142370aa9cc7950f72025a850c03b0782428405a8025209e4b5a850d0a1178e36b42069538a14326ac7d4935b21414d267d4853b04a21e549a48b60aacf16645b05565820a068aab1c2ad22ef060c8bb49f3829a42f24d5c9f3135654a45ba8b7b07f232125bac3fd07ee2dd2a94c4552a5126ae4f986690c56187c18b831b0cda0fd41e389ab176e32c462780b50a9e14ec2c595610f3245bc652843f223e05d430781a32401558681592ad0bba32d24d5c66f0cda0fd401d83f10c56187c18583c707ee2ecc64a80b50a9e0bd429d89aaa1db0954876518582924612948c269252155661fe83f71aa554f62689558a14336ac3cc902b255a377a4f9c3c721420c44181830f0c4e18dca9e8caf176a312c60d956116ee153c11b8123044a14ec08789f2aac332bc31b862705d20f1c01d8025209e153c29d88e6aa7b0ff41fb8b850c6e189c1e3803b2a7a2ebc64980b5004a413c2a795518a76215aa9ec03b0782413c0128bc0a1434284a9e95512ab9557e84888030b814cce2cc93328f0b1e144035549aa921702aaecf1b07f23572aadc00901d955660a784eaaaaf005c21f81750d82027c0465555887e524aaa8d53d07ea00ecaa880b5004a430c83b8069043608bc11a8421085a115caa9c08f049602d401d8119254e3cfc76e955303e643a4124838b0155554e1028f40a16307e48585551aa7a3732973c3b725cd4a4601d8457052a16b47b482430336067400981f9220a4a44036554fa71a1ed2aa6c7bd28f954f61fb83fd214254f46a9554382ea1364288553da14254f405a802507ea41dc210808f0496115c21690c3046a08bc10d803b00d20fdc08c92a71da60fdc795803b07ee3cb487480ab071609240f982058a764ab43a98204aa7b0fdc8508dc2a5230484953910725214286a9e954321423cfaaa5c47d09d5428676e83f5287e3d046ae8ea7044a14ec12892ad100240543a68205000a4282aa4c2b120221d8aaa3c1752a8b13640a05543aa7a0fd422a90771b9954f61fe953d1a7a0ff41fa8d6d287e35bc2248d2d255a40ac3de954188c614746b8553f8a7609442dd553d88aa0fd483b8dab2a73115483b8ddd08aa41dca9c84491b364ab481587bd08c654ee28e8de0aa73115483b943f1bbd54cea9992aca0ef00ec05a802520ed494e21f9252aa6717943d787fca74f143c9d3850caa630a1c058838505b554ae268815909d954a6336866f008e0fcaa8fc1930281547628b8f58aa2710f42ea85c30bb53fee0408ffb0795531e05f8287033202aaa5bc4d11a3543368e290cd237d52d62248f4ca95b11242238d56a813145c6b853ff888e354a984d513238948ae9848460a44334cc28b8d2aa097169c9104ccd8892111c7504c578a2e3aea419c66d07e51f3e21e922a8263108409846b189a239a230bc5a704fe0912309c4ed09e2105c1e4845e85ff0bbc175814285fb14747a7409787ee118201ccc57194e1f3c125807d0e121edc1db807305ca0b9c38386e90e1e1e0c3a88ccd09c2025c17f861705fa184c17185b302d20dac1b1839f0d6220cc825803924230fdc9ce4c578f9e098c62b4ccd999a)))) (q (q (ReplayFast.packedGroup 6 0x32547db822f046a09aca27507388924a6222dc0db08b644f4387902b20e64b3c83c92ad1d7141e689e870f205641e420c953ea0f344f438487b70e1e40ac231851d255a4b3c7ac50738c5a0fdc74e80db08b644f438487b70e1e40ac31683f70a76504c3b8d0cd08c5187606c80d70c39116e06d824f08b63d5422480db00fa1c243db846328023d5a22dc62d07ee036c127807d0e1e1c3438487670e8e1edc96784571d3e1dc422d907307463cca839ce9f00f20ab413590790306529a3b8c4630a3a3cca316c0db0ee218b43f68d3f20e63bbc224846124561edc3dc87090f26405403d83cb079a0804072805aa0e7566422390729db3057488a4b7d8a3a3b623b8c0db0ee244f438487b708ca095c9cf846123a6139434f8515088a105c9ee870f0ece11dc5be90e900fe011c7a6850d02e647ac73b826b249e0d4c15650e9a59e01fa866c51d1e5d420e74d87738a3a3ca23b8c0db0c5a1dc496787729de3093c91547739de21dcc6aa507388c21edc3c993ef07953bc6a778f2a92eb0cb418e462d80763bc405d811d20e618b422a952908160fb441b806f093a1cee0cc8c59220918b64ba90731de2036caba825d023a02ec20a806f046a08bc1e390830332065c62c90af220a4ee4291861f0c5a19a439d50839f521e6c3ca90570f72020422e8147247d41ce778811d017600ec06d897504ae44f438787090ece1edc2308445015e09ac96f82aa92eb3bc408e80bb007625d422a840b07de01bc2b889c092eb036c77892432ae2047405d84610f6e1c243c9807b0796105407289749de3036c5be87ed1dd12df65be80db1de244f438487b727ba119496790639d723ef628e8f589de33bc406d87718ee2564a778d2cf16fb036c5be87ed1d0e3b540ae84471d0e01ec38487b71de2117a5bec0db16fa44f438487b7273a11947cdd0731e5d399e28e846499670bac176906a96fb036c7958773a73a1dc63db87378e12494219dd40500f908163db939c825b060c83240db8ee23b7419d8773022e1dc47348b7d0676036c3b98771260a0fd48f087371aba0fe405b8255196620dc0c18e670b323cdc268815b21da08943fe82051eee00240964e679e7614ec26891ac996701dc78c8f1f00fe310e26892e68e6f0fd48f080b720c64f4421f852302ee00541258d5d07f23c6c22a8837269e060c11d843509961cda5bec33b0ee602dcadd80db06760fd43b980b7052e2df422b8117078e418c8508295208202c49a78019008641ac175834d063a4c9431886210cfa127c39dc4910989047e22a9070822f53ec62140db8ee20cec3b980b7260a1cec06d8117001e53ec0568e4b08ae3ea429d82511cda1e648159274822f036c982833b0ee61dc462190631c96399c8418fbc81b70cec3b980b70e764c143b881a9012a3e6c00780ab015a115c76e811701b6433208bc0b70a4605dc0f5957d023e045c6598cb521d13e6e19d8773260a1dc48319083219a13440ad86af1f521e5c7d58f9aa19b3cecabe8edaa1070cec3b980b70e76115c841473ba60a0cec3b980b70ee2064c39d8e4b219a003c7d4879920564ab48208e6c9f7b3ef473650cd8326418c7338fa90a7609443cc902b236239ba39dc73b260a1dc486695531db94336007833b2b7a1dca39dc33b0ee61dc4866873aaa6732b465490308e77418c79b473781ae054c096873b0e6e0424ab753058ee23cfa866c183219942ee287848b204d3ef62cc91c51f7a43b23b9cdcd0ee30cec1db877321760fd41fe83f7260a1dc40128d3c8ee302dc6218ff120c6345469b8d3f1a7601dc0238455259e4d3c1f794b71a82571413585510b321dc2982d5bf07ee0ff41fa80b7260a003c01295c5234a354c22a934f07de09ac2a88d6f0b3254ca982d5bf07fa0fd41db8c431fe2418cae2930507fa0fd47f88d6cab7f0ff41fb83f5016e56ec7f895be8fb71f6c2e0482fa37e20bc5b455bfa59e354a8f0c0251fe142ee19d877321764782999c449088e3b5a85dc0b7217656fcae0933329f60edc7758e4f1f5214ec2cc879116c255fc12593d11dc54cce62195c12b7e42ec1db95c71dd64ccc72755c7a0c63b8aae0d3492b7f56fc77455b9ab724712adfd0bb016e56faa7dc00f002202dc0c9817129f556fe7aa822527ba51443db87b91e561e4c80a90c7238a016c7a580e5081205dc4be50bb816e56ecae090bb20c63b8c7d4853b04b656faae0d349217742ec77455b98f2e3eac977c4d108fa055427550bba9de02dc85d8f2aa483045497751e186761dcc8f092411a794cceabf87912389490619d95b70ee547868f092412b72570499955c5889235baae0c02522423fc420595c11e4549068f080b724820a549a78d52a3c356e4adb91e1266755f46b753059ade346c6b2825500ee134499951e1888e0f7c05b845716fa0a5c85082950b5a41040588019005a010c0c9906b05d63dac84b91e1264a1f4430286310cfa15442b7849f07ca131c3d085152609570e12a86af0b8157067d4853b04a256fe357957aab7b02dc820473b82a6035c0f581f103060e54096873b0e6e1e0c391836d01da1a7c23b850cab77003c82055b99ada56de01295ad882a3fc2920c0b724811dce19d95ad07fa0fdc3b955b5832e56ce882811500dd1dce1fa8dc3008e11541f78cf701760474838855f00de08d43b955adab5a) (q (ReplayFast.packedGroup 6 0x4ccb09824b02d2420ab0ad36900f9584e2158421229241bc287508381021c3c81583f50a2a12c4288869f034a291c9b490831d520e847a350838a7617024bfd2a3017a0fd4119806f227e01e401d8603030209fc05780ab088a05a40e6852505aa092c040870f205625fc79f853b0b7617042cc86af1e7525fe04087090f6e1c3c81583f712fe584c74f497fa8fa420c4bf56138a76584a16ec23300de073416e561387ee3a7c93a8ea0ac23120c23a546b84fa51aa7ffc1851ffe507ab07c4d109dd58360f986e8ac0b0f341e5853108ee544a984d3092c0a096440d93051e6d582e2239358ac0b582cb0255eb9c724d6c70f530984b24c22028c203000601440735309ac0a57ac9848e2eac1710f4a5ec60d02d252f2a0cd4190799582622393df0f6e1ee43848793202a473ab02c7ed1e7e5814b03d5dd27a9038e0ff80e2ac0b1fb471b5603a2764732b00c60d2bdd57fea048d64abfb098c2ec55fb8a2e344aafcc5170d5a184aafbcbd917b618eaaf5c07d0e161e54af583ccabeb156490751338a6244caaf9c1f9049157c635684f0850b4e6c14255ef8a62412aa5ed4bd209550cea1983cca74b4e9430955ed8a3a35aa0d6c1ad036e4c8aaf0cf792bc11d763ae8278abd714c430695e9887a412a8f3c60d23cd567e2a8959eabcf144c9bb92e31f0208447fb95df90265032142c31d050a0b741c38600850b0a14aef55e58cda19a42c955e38f2a1ee49d155e184d60272aefc289063957763849506abb7182c14082d8abb3406c99555d7845a0b6294dc22d253525d61748974abab0a0483555d380fa1c243db87071ef2112c999915b03624f5a843c281210d574688680191ed1573e3ce8706ab9b09fc85955cb870e0ce41d755c988961edc3da87b90e123de480a807b22b606ac93755938d560e841b64b7581f2048a0c7d13f031e02fcac9934f0fda2dd4ae055c7885a0922ae0d5c11e420fe46b155c187ee0ff46ac55bf85d60bb4124559384fe063a6abc21b05a92dee355958496eb44fc0c787ed2a5a2dd45bd83f922aa355a5bdcd6116ee2dec88e4d579e3e3214641911c96eb54b43f6913f031e45541fe83f71aae2dd45b9911caa5b0974a024f759906353e1fc8b76980f41cc4078c058f7a4f725bcd06900320a2c850911d05d641aa37bcf750b8116766028c07063911fe3549584831f56fcac987ed227e063c6b183f9247e3c820c7c25f2b2656fc89f853b267e1c3c3a8870b0f2a4b9491f87071ef21e0c815818f1a12353c35585bf0b36167489f8b792a5a0a747c0816908f611fc37b820906da1d5410683210455063e3f6825f031d56fe3f683fd07ee564c12f913f00fa1c3c815923f27723562aded23f1a0d56ee1fe8d70ab331e5c39280eeab271fb412f818f2afa14ec89f8d7700fa1aacabcd5790e1d55f612f957c831f14ec03e870f0e161d4439181690412081c029818eaafb166429d930aaaf7153c2c855718032004c034556f9f5613baaa9c04107e1553eabf87fcaa8b156430d5323805e4c8aa9fc66b0bf954ceaa793dcaa3f112471c54fb8aa241caa36c67d2501408e81191130e2a1c243c9807b01ca0f2a274c41d09d1513e35589dea80b16648265401881227029f7c53b2af63ea2826c1690d56413292fc40924bd4ee629d935d8d561702999c07d21fa49ba982c44b24554b9e6048144a5bf1034a36529182de4d7291fc4530ab63ec28abc7090f26455a7f6c48b1fd948f602383eca1331aa484c51e18cc619942f150a9aa52322a373c24921521b9a5bec5992615116e224922a81b7116c06d8edc8c5b14ec2dd40db81b618b489e870f20564ab422d8f41259e2df28d6c1732a892df622d8f1b0c5a4bac5be51a582e61364a8f51858cfa0cfa64bc16b0d524132071c0e300ad2df65be845b1ab92df65be811d0176116c06d862d082a3fc40378011043608bc11a92432a66095c08e80bb007641c4055826b230a469464b8080a34b051c0f4839505521d8c80892aca30b10ac29d918501021c3c3a88208a30b051c0a8813f1cd9325e387902b192d460688390b296fb2df422d8ea6a1d30e8c0e14b7d81b618b489e870f2056116c5be90e3192d42be1d18f4296fb036c316913d0e1e40ac22d8b7d192f4ab47a04b7d8306105406d862d227a1c1c7bb870f2056116c03c8cad19524a447349185083a54fa39dc4d9028918b679f845b8c5a0ff422d8d3d08b618b41fa803b16fa1154a9483ed093a325c05d811d20e21cec0374c9781b6116c64b8e851dd63db622490330e121edc623d5a108c52df664b845b0c5a0fdc1fa80db1daa3b5c6238c45266616645be80bb023a01bc29d825d045e08d440b91812062051c91e8ed096fb0fdc73f90330e121edc5be8462992f4b3c31683f708b63b4a363c6530a9d116e06d862d07ee0ff41fa8073076e116c0d48c97215e011c22a83ef0aa243a412b913d0e1e1c1c384902b101e1edc7b695c508c635bc2cc938d20e616f42f1868504e2138c36a86c70fc2147a7b6c45507ea011c7b650e987ea0fdc64b91a4a15f036c31683fd07ea0fdc22d8d53192f02ec08e806f0436325c9a7907984d63eda7dacfb52279325e10d811d017600ec83c8257227a1c3c384902b0ece1edc155826b015e02ac22284570332065c2318515046a42bc9568c96a0f3086c05d803b1926) (ReplayFast.packedGroup 6 0x14ec12e8816905706fc0c1882aa80b097ca02816900f61c2c391810f04be14ec7b9800914794ce624d93389f5b3eb42785649ab0a40ac3de87faac8f14c49bd557faafe1ed2269c77509a54ece2a393b2a6f716649bd564584ba116ab21ce671bb559062158510ac671d4c1035611881e563623b8756a83b1994a0b4367a2e20d9a99cc0df2c214c8605e8cf6a53b3eac8e3c7bb28f9153686f933886cf15341e38367283a471c2a6929d07ee02f43158cf900620fdc22690f9202a1ee4b128de4a53b4a7430683f7089a02f499095192b1a33d2990c031021e557c990529d8c1a0f7c2ef80bd2c6633f494e83a1156e26bc1638af2ac7700c41fb87b70f6a1ee43c9879d202a0f34a8b80590a62154410d858cac6700c430683f7089a043ca8c90f92642405429887b92c4a57a46ed541da38e15341fb941d0c563672a0ec60d07ee5074ac6c43d209614c4ac683cca83b0fdc6cc94311b414f4e1fb9314a38f153412c83f727a5349607183cc98cf4a0c91691c68a9b3494633854d13ca5074b0bc2591b35557e1009450a83b27941fd941d089a0f7c2ef955f1b3a36848b38d99283614c493a902b0f7a585a8b3d16721aa11faaafd283091206046cc816d2c8150761fd93d3889a48aa935c40f0b1d27961fd80312c651536753854d1b9925be0af825b0d56557a2a6cd2518ce1534087815d006206044b7825913ca0ad4a0e926b0e1e1c2c38683f50ea21e0c39187471ee603bc0048477040e14c41ea83db0842109c00780130166060c12481bd037e0d041d0836b09ca3cf22a6c48900620964a0e870b0e461c3c3a8810f24d63dcc1fa80090a9a4f4a94ec2f70cb658ea633cd25253a319ab20c5490c1a58ec51f563f8b4e489a94ed1f7253958f62578595058a25eab1dc33305ee0bc4197858d2c73188c1838564a53b02f494e963919f233d4675844d2a9b096c357958520565532b1cc44d017a58ec2cc825d2c7234ac64b8d32ac7311340ae9639010158ee69793671acd58e638487b72c4a51f46b5529d817a33dc22680bd2c7212240398437089a0ee42cc825d2c6e051c99a8515253958e669790330e121edcb128d74ac6f0974040870f205658be93a8531283558ae1a08144a9d711dc941c439081e4a0a963c34106d534969638d2500620d9c1fd94eb1b26043c02b90150f72399c6de54ebac6a58bc747816b1011349622680bd1a86349467790330e121edcb128d4ca58f02f4963962b1d1a364ca758e92ac5702f4b1592c6ac6b0fec98a562bac5600c498a8db32c6743e498b93dcac570fec77e52c79a86349467790330e121edca13851d1a9949ae935941c86cf45c41b347c388824b1a1b3c7c306ce319c1fc962b1b2e206c752562b87f252f46e5810f02be11f4acc91c4a97b0fe498a4c67817a35721b3c7c32c5658cc1fc80312c6a10f41b38c671b2d0d9e21e803107f252f40af861704c6169c1a0860d0bb21a7c87c8dd30dfa0e843be8366a97b0fe4a5e56359d524a2c6e75633817a33cc05e8d5f2c5f10f4633c60d04b2587482581f30a6228f23e1d17118ce58ac77f80bd1a863a346d9860d0062043c0ae87c31df64cac3859315202a1c8c1fa80550436039c0048db31d1a05740c08259147a279429882c70b2a0ccc78183a11469319eb158eff0c1a09fc30b826305b60e0416c8231075d25be0c0897b066225ba3e1c4e102ba043c6338259283a1c3c385870d0ea21e0c80a87230e8e01547b980ef043e089c00480d901aa081c3248f0309020e843e181bd285e0d8a1dec1f7077958ae77e962f017a34a41fc87ed2c5558c63549270ac5f45c405e962f1f530fe40188fa922a3454487c562f8a761664679825d02ba205aaafd55f2b2527964f28331144558b635784f0ac5745c46cb4f9f9f521e5c392853b1f3d1e1632b82f68c07009c2088ff0843345c46ef40bd843202f401d8f8c84331e1410c86031e1d58a61df8027209d589e0c980ad0856051230bc2630c2d589628e8462a12f18c435c4785a2e21e127b9c15f01cd1e1689f80bd0f0a092c84b84151f1d1e1605e803b1f1a0864b128d931ee6057c6de8b7b0f0a564ab12c0bd00763e3410c96251df95016a028f02ac4b00ec05e844904323e347489623a066588638487b72c3f118c951c51d1e214a7603e901b284d3dce05e803b1f1a08649518f0c947b05a47b9808085bb435493a4219a2e2086430182dd1bbd086689f8233043118aeac68fa8843302f4b0f83f500de048408c803b00d6004c95182dd078e4a7413f9153085a02ac7f295bf049218ac198838b063a068c10c81332c420fdc51e8dceac43371451ec53b02be28fc2b38a3cac3f4a8c16e803b017a10540378f8f02324a7413f9097085a02ac124824b06620e2c0d181332ace36740af8a36ac3b09fc909561b8a32366ab0cc4491bbd585e22e9613aa76366aaecc33100dd33966718ce5063955ee07a87c4a18b576499d42dd882a0b7284bd29d04fe4312397c72f212d0b7689f827f05ba02f401d80af085a02ac119806f023204847c7824905e205a41c581a3026628da841c009040d18ae334866d0c3e18acabd42fd8a320bf24bfc51b1e6d0b7605e915304fe0b72397c6290e5d0b764bf80bd07ea08cc037811925463e3c89f803b015e02ac2228421085610b416e81cd05aa09241c581a30696))) (q (ReplayFast.packedGroup 6 0x2f3a4c2c08700be2614b2a803b008e2d94a778c16930b017c126829d061a0c0c1d589ef0b7a20043a685b30c66189c17582e914fe307c35f93c5156a3f040a3908313092ad6174808302da290253fd40517e2035c0a9898493df1aac61c4985849a00a421d85bb10021c8c3a680ed232a11dc112875708262d92448c41d09dd20c629890b880bf31647c18c252cbe017a3e9d39d28fa067eb2e8be2810f0efc014904e80bf2f9c22580870fa606140a5805f04960bb4175807b0e0e5784120405f810e1f4c0a580811062112c0c287071ef20264016800525c61c243db93650ea20c341888125033e224401382e9130a0ba453b889100be0b2c16389ef14fe3344a138ab518fa4d6c6304ab58a76081a53fc1bb14fd224617682ef11222ad4165889b00452ad6421904e9123224482748318fa60614043814b29862e123e9c0870fa600dc4188ab51802300e1fd95d2980330045b14ab5810e1f4c6058831006e31d46008ab50e1240043db8c0298170fdc9844c03889659a2600c44b2cb2051c04087070e123de43db8c0b013120c63e98037010e112c17682eb049609746019659028e0904135883100f506b622583fb2b92577422f81ad00f51f4e60087d3010e59640a390330e121edc5c2844b2986302e0c1873b28fa32fa55ad33f18051f4e3e98087156a1cec819901b08965894605473b85d60bbc39d4ab5861a0c440d347d3991a33440209629010e112c3e9936718d91f4e29d80790fa60604b2c47d3a4aa2ffa0a7c7b728f9021e31b8627029e2f04ab087d3010e030c012918f156a00b401b9629209e324c2a7955118c12ad6012918f191a112c7bc809903062ad4601965b0f6e1e4ca7f92b717e92ad617582ef028a109495a4087829e2f04ab096610fa6112c17682ef2cda59bc0168037005e2dcc5c483c1004600a40438ab516d959be7bc82ed05d60bbc04c809b030609ac84ad095028959b60a7956102f65986b2c8bff180618cc31382e90d7e1abc0b38a408fa755845e0814f08961bec38f87b50fa65984b2c9669a8fa2ffab30c1472cce2dfc01790f9021e0fd41fe8c6d0eae11dc07747d38f6a1e44ab08bc1004a463c95b96610fa6324c99d8c7a8fa71f4c63a851908fa20aab30ccc5191253fc636565b804a463c0618bff17f24ceca818bf4aac32f040a794051801507e1fd9560a38f10fc95a414f889659848e38bc71776053c268965b0fa642645e551c7861a0c44092819f030a112c06b9669283e1ce48e35669830a112cb348f79257e4b8c5bf8c892cd700948c756698292061409286fb2cd22dfc061817b12ed59a6017810f258249fc9e083f508ee1d5c6365667889651f2b32c44b030a456cb31cf790f6a51f2b30c30d062204940cf8bc1087e5984b3192b51711598e960927f07ea0ff423b875718f559860c282e904c2096c53b55d585da0bacaea565fac463162b2ec3f720022f52b2dcf791eee3ffab2cc30d06220bac17781a70279498e1fa9262956b16cc31b862705d2096c29d854f156959561df8029209e0c3c18885311ece104c202804caca31abc4d8562385da0bac1319370a8230ff49844f839f0630928e7c7090f261c148e753d3828e05ac0a88c1f246a2fc27c1cc59017a59449e98b852caa1464b118bc126c61c343a394111f055956b118cbf28364b3c2a48cd7037e3342b11d6552c46593e1fd8c8cac47588cb275655acaa59645d79033021e4a2c38580030e463dcab2cd5612cab02f45ac8b7302ba111c80e851d17214f4eb288c59017a5954b2b965927a655845ac87ed2ca62e229e9d3d3175d5966b2b8b6d17524c5463056579f9a2db41fd8c609f9b0ff47e65655817a0f0417682ef008e00ac01153d3817a5954b2993d2acab21bc7e687eca7a7324c9e98b88aca70bb4b0e5651a2e23162b11c2ed05d6588ab27c0bd17160d9c5b9562d8516115c2d086090bfd588e145906aa31f0bb417783c1231d50160ba9234a643111c1fd803124d24c6291ec03b2c5146e606b91b8a46b136417f5203888200949015177887a48d435a85d4941704ec8594a038a8e1f3a4fac30706260eba000c001000e4e32438c525099121be1fe87ec9057059cb1647c184be2dea0dfc1bf06ce20ac6e18771889240cc240c7090f6e1dc20dfc1bf264220aa0dfd4051056593c087804708aa54a405e8405247a0fbc2a887c1037e058422a8405247a011c1f79529017a12046ea47c189021f020dfd4270f7a1efc3a4880f037e45dc83947c18a323752240c49d078e1384b11941b0912145425584a90ace15ac5019427141621bc43889f50f6a190c9c683290cee11a440f87c10901593e0238455089240cc3878709101e1edc230942707ea48f41f7855120e609ac85981050a2a0bf4023845507de48f4a9480bd2c47156424d9622905702f46ae882b1b9950460c195cc90575014415836720661c3c815859928223c64790825d192d5046a0d8531282120ae819870d0e8e05740879405008e11544158455080a48f424d849d008e0fbc2ac9529017a1454b118f370a363d0ab11c3bf086e506c244854b0ad20fa4091830321be18ec3478508a80b5014b119321a642112405e90330e121edcaa05623a80a592cb118db6ac9b05846da56238892588ab25c3fd0c55501605e8599280a33cc6a1815d2c955016a028dccac97) (q (ReplayFast.packedGroup 6 0x3de43c987a10f6a0f2c9bb935908ee124c28a811d082a13025c4d13f00bd262e05e80da827b0bac17781710279027e04f8cd0837310ec0b8911e813f027c0dc91fb012a0efc18782ed06220bbc0118a8f0099027e0dc809f13162fa45c491fb16b92e265c48a7f17292e26a6c8b89151f10e45474b89809e4ef45c4498b83722f1c4c54b8995e2405ca748b88978f10e42a48c2a97132fc4622498b83720efc17682ef0046011c016923d00be0c3c18182e91712324c62e83fb046e089402c86fd0e1249445e380b71315027e60b81b9077e0bb41778023008e588c64980bd171200b404f824b186245c45e34c31888e0fec03e87070e161c243ce90150f6e0f8c02b845f081e124c08485150982122467385171989027e05e81b92c462e241df82ed05de008c0238c9307f6017c05f809f081e264a615c40f07b1305eb118be8951f152420283d8837306e40148bc0837306e45478be680a300140284a8f84b22a3c668844b00fa1c1c7bc911304d62d962d395be952309ac6594a8f8372009c014800f16b22e2412c807d0e0e3de45478b5d05da0bac835826b0f1e3e045b94a8f861e0c34b118a8b8b4e2a2614d95be8373009c01481b916b22e24b298b6b142b093c928870f0ece169cadf826b055a0e7c5c841b9804e00a402f830f06060bb417582e919a206e4b0e8639046e2e8c112898b151e2a242e58a9106a60d6454581db142925ce17582ef2c4d06e65788973037230943d6922a837301f438487b7037125ce03e87090f6e593c0dcd4d7001e122465f92d119ae1124231851719b9067e2a4926a813f0bb4175809d849609fc120405f861e0c0c188805f053a027c0cf809d01b606e46158c7b247a03445c48237024608944b941b980be30e492887090f6e2d940dc8c0f8ff62e125b6c59726ad06e60dc809d013e017c14e8b6501a24d3c61c92510e1e1d9c12b8c1717e20ac41d18c9c96cb02746128c3900be0a740cf809d01b648f460792510e121edc63e84492c4a31fa0dcc05f18724944387876704ae0a740cf809d01b609ac0dc923d181e54dc63f41b980be30e41358fb7044a494438782570ece0ab438487b7053a067c04e80db16ca2db414a899d0892509ca3e81b92c6e2dfa612c2ed05d645aa04ec09f00be0bb4175809d04d630945ca827320d62f22612cbe7013a09ac0cf805f05da0bac1398c2504ae41acadf8c310b2e109c219807d08961c3c384902b0f6e16ec2de947d08c61a7c66485150a12122429d8c7c984b0bb4175906b19c502760cf809f00be0a744c2824b184a2f1c615809d17d13096612805f18721ffc9368762813b112c636807d013a1c3c38487670f6e0ab40d9846298db1c5438d8f790e121d9c3da8081055a06e42314c39813e2f02605c45718163da260fd0c10381302e83a80b0973717dc2c94b97887215242e9473ba1d602020cfc05f033e0e7417685a705d6092414e830d06060eac04f8b9b0fa6028c5cb8c0b02f21cec0c04c0b85d228d25cbc2eb05de051c0b1814d027a2e5a5cdc30d06060eac06687d295e3092c31c49ef8a32546423e841726d518e617682eb26e1067e02f819f073e30e20cfc09f1736017c12993d301021c3c3b382ed05d6169c86982488143111c88a409f94fe027c63a89ef2cd6017c14e86370c66189c31c80db01422fa460095f6814318dc313809f00be27bcb358c0b0a9e0a7406d830d06060bb4175898504960eac57883f7006e4d24050906b04d6067a578c2e9192614ec1ce8af09817017c4f7966b182e30ac600c3f7269127c6223938093df017c4f789f1053a0c0c1878237044a0ba44c54bf587fa4d224f8c29d061a0c0c1d58b65073a1f4a4f7c9f104ca017c04f829d019e27c404180db13dd27c602f829d019e29fc4f84ab5873a22e24f7c3110606048c187829d046e303c5b6822513de043c63689e3280a05245fa49f186060c3c02f829d046e027c18880db181e31ec5b68251044a048c08789f093df0584a694985861e0c3417682eb0482091c2d6829a8fa70ba44d0409f94fe017c4c2829d061a0c0c1d58087005a10ec18782ed05d62ad42cb85ad013e59ac01d829b0482092c050807f0fa627bc3db9011106216ea4f7d47d256233223e9c07f0c6e18cc3138639033e09cc41895f724ea40ac3de87d281430c3c1868303062233945f48273033d027e02f839d0b5a10cc14e830f0606028411d823713de027c4cec2251715027e02f839d06060c3c14e823713de027c067899d04e608945ae409f873a0a74ac0839d06060c3c14e823713de021c17582ef013e020c0a2839d05d208945b1814d14692fc61128b728143021c17682eb1f72090405080ce956b29fc02f8985053a0c3418183ab05da0bac12482470496021c14e830f06060e7455a823713de0e7417682eb049209ac016822517121ffc3b08f7917e24efc5ae4bf185d60bb412482e90142268255ac26b15692f8e98187fe956b021c01d966b005a067e1ce86370c66189c31c9495261a01fc3b087671ef21ef404d947d033e57da53fc2ed05d64dca4f7c2e9151526164c2859713de30ac17682eb156927be02f824d0832021c01682ed05d61664618906b04d60a545e7965501361c5480889ef0b8126164c28c2b14fe47ec5b24a7f810e498c53f4ab584ca091a53fc05f044a5144a298c17008e) (ReplayFast.packedGroup 6 0x367c1b38d94ad7f1ab43558f06ad7b1b4c55156bb80420922b5cc25f0d5e28a2141c045050602aa9a9c69326a55ade19487c4a92f0954a4b558d87ea5632b5ac0b51045459608e9164ad67047496e56b1884217fab57c11d0082102c9c356ad882a4414b3b414f8896053ab55d261069600749735447a88e1edab54c53123b15a9e0ba925cad4b15e426456a3904a3df27fcc037089e3fe2a49c43f04ce524cb50c0132351599e225818501323de43da9666ad3f0944a4354a1804a02d404740f988ae00ec14b806900d60e3c07c94a0ad3b3f542fe569bac1a0922b4cc28121cd5a5e34a86caad2b11f49c25693a10603b2378c2e505ce1bc27d1c4571f454c3e28c930f263103fe7ea83930342069c87780ff02855a462d38244ad1f1a6c8e646358c6a18bc26f4cb38faa4044659568d8c4218bc2a7568b86260c1411b568988963ffca675687a5c61c74b0552d7816a4b5ab42c385075940760b5901cad0759cc85f5681816e4cb2b3fc44726cd59f616e9426a65300c499454afa95e1c2a4fcca3701ca27e2b3dc55918bd44562258073222959e600e8144acef01bc0359675807e4a9aa98c4272a613da6104805301cd0a6614c8f68ace7137426d9144ace30cbc7f44ae386ae2b8a930c34b0dcd48d6215842d0d392ba61a7835d15d13f169308fc5246a2ca2b37c041080e009c8e0806b094a15acaa953cb88824f2ab36c02904ca49747dc8177019d59a621d80b5223d3e4e1128f92acc7009c203804100d949863619260a45f1b6c91752d785de4b5ab30c1a906cd574614a95d0a1630a3c8584c578a32315a7fec4511ff906e606081b8a673136c99c4823a47a208a7b8c0471ee1555e00795569837017c60d4caf813e32ba855c1552155597e2d9930ca7e319849f8518980ee4622a33c15f28cd597634a8434acb7064c05f8836acb3031c7c65655888e598c81656539faa4a1a88cc4892231593e7bc879d2bcd4c6e0c2931aab17038c02c531b889600bc98d93de9ff318042fd826b0aa23fe28b0c26b22c14e2e1dc958aa7074e0c387870908ee40ac3db938aac6f112c9b350478076491405d9046ac53437c83d562787ee4c128c5d523286a10848c54fff8f6e3ffc3da55f7804a4972af0c22500b1280e2a08a02abbb09942ed55d780522a3aae4c73f031956b61fe9470ab0702e406d5581a02a55861129396aaa314640879328aa6316ac8d0551987fa536622594f4a9a7419c021828b0c1654c4aeb54c38f6e138ca1354c187fa206aa0cd0150f2a5062a41c51927f94cb622b932ca82740aca605403849e4c129e9c4491de14f2e13285a7011e10d4009813b048d4ef6b0185daa7131e3c0078a8ea653111c1fd9328a70317ec41290eea58b0fe4962537d828e13c29b9c4a127d54dc62cc9388a6cb10b42e95359890a0f5a99ed25902e25092996d0410b5a0a5400c801b086a02c409d906aa5b7114496d531d87ee0f2a8c8c027232146ae00891aaa6070ba419790309f5f05ac7d791688d9b17cc1c886cca3f347e4928526b84ba3c32931c389048d49867e29261246b1b6c91a52618da62c9a91ac6e116a548be36986d91641478e15c8335248d1eae3d58826a3ab47541e8519f9e1a09446d1518f888245ca84fc381213d446e05b911aa2e705c4930516b8a621cb2874d17101b5434e23b922ea183036c0655075817e0d9a7ffc7351ef23ffa7c1d31d26ad339e02083ef0ad601aa672c08f19c7004c8e64cdd8a3251f43db87d52022560a668c3b1132133260c292e2998b0204387870d20563eac659d1730b7d324e0608fc098fb03c463dd42f28051fc633285270fe131b60988600955f4f2c5578a33069e28d207dc24d278903e607c80fb0159317e2d1852e98bb12cc9be4c399ef24662615c29522b90e3e057838f015911ce1fd84472659040628d90e881c311cc08080e0980b09849a04bed80be31925ecd33d2a2d2f561c0869c9793027c12e805f031e4c145ea845b267e48ac19d8bed0e1e1c245ec902b0f6e10143c79413207a003c8cf4973808e11541f7409f813e25cc63a4ba38896444a4b9ccd12c4625ca5b2c3fd16b12a2e0b89258933b10244ce4a15a5963e5a4cec55b0b2525ce4b98cd114fe26741fe8b6b142a2d624cec63916ca092c135899d16b22e8c5458225184a0aac5e48be98ece30124ced22b260a11245f48fb7044a26745f8cc2516b92fa662f8c2517a52f1e1fe93dd0e3a45ea545cba328e22e52177c2ed05de0f04a41497399a229fc5f4800f002a25cc6158a8b178e2fc41fb935b191930c60b99234978f112c578922a951729fc6158a7f15162fc49ad863916ca092c1358bc695170c3c18683f7175e4d6c545497394fe017c17480bb18b225cc08e841500de30c41fb8baf1ee215c44d74c3185d2268a4b9caf100fa1c3c3b3805f017625cc618811d082a01bc10d8c39182e2fe261cd1e3269d30c6578807d0e0e3ddc02f8c3107ee30e422a8c8c987341c40c19065237e132c7d28cbe986301f438487b727ba309466b4c2b972a2bc45f8935b18552fa66688a7f00be2fa4ad68b9515e2463c615cbd9182f0fdc19d4bf1861e0c345454be98896334453f863916ca463c125826b178e0fdc5d7807d02d21c1c3858f790e46026c0028003147a0f240764bc7978e4c145d74bc78896017c7c087150e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x5446548c31009a090465f809f00f61c3c815825b0d5e5614aea8cd6848305ac65f415198b2021c0268ca9179209042ce83110d7e0fec0a88bf88b3b05440b58bfe8623027c187830d06060c440a8933f04ba46f4a0d870f001e14c4815878f24ea167235fc15116c5090662c804d04821afc65f809f04b6027c8de941b001e14c43c7929319ad1afe62c804d1792090435f8b7f07f6322235fcc59009a027c5e4807b0e0e096c38587231ef21c3c3a881a900e61afc5ae8b6316e60ee401b92e301ae1ba40c580e703ea506c193853104111afe1fd8bf92836035c2988f68848318cc2708627013e16cc35f81c505d21abc581408780be32a2026cc61176a45c4120808708760c3c18892b50099090601482ed05d659ac1778c7f2c4609848be824116ee2f7460d82bd0fa6320c5fd47d3995e18cc31382eb05d2501435f87d299074b04ac6927e98ff18cc31382e9018a47cc7e18caf0d7e59446514c61a90e017a5ddd1bd001e4b42578c40f13811f4e12d93c48d13074c05641c58d122bc40e2824b0fa6183a578caf103891a26b118688972309745da4b85a8c64ad2344c689195d2d860628fb88d13096c0e2c689038a2d84176961d195d07163448b61038a31848b88b8518fe2ebc2cc9291267e415438786ab205658bc6674b858d122d845c88bbb017a0fec5c24bbb8d122d8465b81c50b3245c48268bb49723318434481c516c22eec5c8917117692e463448b61038a31845c88bbb9776116c8b88bca9777459c641845b22e22eea641c05f1f86116c5e04c618d122d8405e81c518fe318464191712331320e05e956707ee353a630cc8318c2595cab34c7f8d1207145b08c7f22a547e622a804727d615bc1f9519998ca595c22d8ba898ff02e405f81bf18352d9605c8fb896c32d843448c7f176a09843448b6516c231fc5da80c3004a0bb41759463011d31fe5b086892c4632bc5c881c496cb2d840e2868916ca2ed4b118caf1723166482a86ab196d2d965b2868904c21a2417682eb1f720b041204b6596c2071434482ed05d618345ee8b7718ca32bc228802f0b3214ec2dd87fd1ef209848cc824096c3071434486370c4e47e4a478b652dde017c062809f0b6618cc31382e90d722d8463f86ab13612d8604f85990a76027c2d986270c661ae41748b6107fa2e443558b0096cb47e4a47809f038a52ec93a88072056415c3de807d27ba2d945d454bba91e071404f85990a762ea48268c7ea91f071404f948f00fa1c3c81592750a62506c04f859920aa52ec3558ccea9774a4404f548f80be1a24a43d18317814fbe271938aa3f3017c89f8688838b071466b50fd8da62452845c27308a246727cac07d21fa3e52828c5cb0da6244a5f7c001255920ee0a392928d1307145f78ca8800311242cc87fd0f5e478440387691ef209cc7fe8f99055a52641bb800129761a2441d4c53889216648f08f7904e63ff47cc82ad29321a041bb94bb10752fbe04f85b30c1d2f9e01b844f04e646725cac85f130b1b6c42d47d3984a26120e2c60b0c0e07145ca8caf195230943e94b6b84d63de49df47d385da0bac5f3906b04d61f4c7768b6b07fa1aac9f747d3a6920ff45c8853b0fa52f9e187831118ea021c016804d080a3d9c29882ed05d641ac1358be71dda2fbc5c88c4b844a3116225919c97cf1f4c62c4bd384d64efa5cacc2519522f046228eed17a62dac5ca844b00fa2f9c3848c3d0f6e1e3c231800f0a2e46f465f4c4585da0bac835826b170a01f43878767290d2f9e1fe930517cd2e5662294e916d51f4e355839f211617020e2c6070c162e5401287d3131600ec900923d016a2fb4828948f038a447a3e9d35b195e1f4c7768bd3188a312c225805f2242314c354851708c61edc3da90111ef216f47c0859704d656fa3e9d35b195e18cc313830305da0bac835826b248e1ae43e98c83196e2f747c0839f29391f4e174805f224203043e99651199d1f4e1cf87d2972b182c9ad82ed05d641ac612826b23f25bf45e58baf172a111c01b8f81268a3de41fb87b51752118c800851717755bf603e8c8d0e0e3de47c08be6a3f3312c5da8c8323f22f723a1c70f200a40ac23b87430b815bee1c981051ede18c424f56f98f1e003c2028a4b084e16ac1eb83d908da4512b7bc5170a363a324e9c3fd0799273e4e789d10da6274ab7ac4270b624682b79cd3b02d633b2802d00507a15bc61e183bf0846143c24856c594c65b14535469d8d3a428ab77c60d0a9d28c63698a30ad9b5b3431f8a5eaddb287c3698a20add70e0c15e83b29683190c31f8b40ab3345bc23e959898db1684636564dadc659346c956e99b1a05546da56e79bc2095c7ab56e59bae14ec6da56e382d6057474756e181a2262c06656df870a0e0cb6756dd87f21fb2b6dc53b1dbd5b6606d8ecaadaf093c1288dd6adab009481a56d3884610c42ed56d187fa48aa410c37f298919ce33988210a3d22164428022a8f710a4a3d56cf807602aab66c6430c8e29c2539c6df0daa29ca41ac83529895b2e00e8248ad93136428447ab8f560ffab20c4410ba5391e21096409c87390c0b3815b1c8d390e758814d1ce529d653a8e8f029a394a53ac16702b6390a534c6d914e9299e5328a670da629a2b63ca6d0da629bab62c6df14d95b0e70d93091b155b06211842f0a15349e1b38d269b2b) (q (ReplayFast.packedGroup 6 0xc94b8d8a9b06de2b2c152835b1eca2a0a1b7d71b15362cdc58b8a0103762cf457c867910521bd4372832506e60dbc56e8b3b04722c241a98b3f0b96296a1b9c3a51dda0dcc56e82b5138d296e14e836f15ba271c11c8b0906a23d8452d571b95f20cbc17a865d099119e658b8b370dca0c9433c53f1810603321adc35d167e0d3c1ad8b092696296a59cc33505860eb22e6c3ad04c6409a1b7c329053a0a8c4e38b17065a3f4459c8641201e0ec41b78381070a06a40f08b091506280417180f127e217327c5c1d71f150eae19a82c307555c662818fe0ae2f104482e53b5a76a0202b8ac1e727b15c4e33383010f961262b88c32b19014a3e94780b29b1b0394431414982d2364c0a48d8c9fbb007483545f183c23e2a042c2d31f7e3f54a2d86970be617c404290848b9b3f7433b4085810a1734844500f865a0eb210bc66d042e0c727f5d00f1fd53ffe2258fff08c53f4e1b9820d06423f4a8e9c6a90a2e474ab87c5a10c0e17eab86c51b2be15c2e858950eae130e740b194a4958b4be41244ac195822b12b83c585099126ae33789aaa827145ca0991b0ae0b168421e84572736428c86f8fa2ae072f447d157018b324152b7fc4d70d1e1442b0ac44b2c29474e8e9966aadfb2d0c5a286e116394da69b49250acd74da489e5657ad6654260cb9508ac53181c9a142e188ee0b82b11c47713f20ccc26455b38cde19b41f54f7ba27a3dec7cc53f589aa135c5a6d14528352c8e21b84d509ae45141ea848f16452d2e2a88f70964710ac21990df0ab214bc00c83ee95b32d2c5a686e116452b5e304934295ab437c24385a926ad2b0e1848305034d2abe8138aae95832b5456186d315812b5636d86d715a92b1656c8ac50dc22b5a5e8c4d50856280a5e7c25b24ea45fc0764357ab6637ec1ab84310846008400a962317a22f3c6bc93f5011d588e1d88356abb70e041c1906aab670efc6f883c11be6588c1df8df12b6635e41ab9309076156ce13283bf1be20f046f99623002a108c0478357077e37c41e08df308620ec41698df50bae111cac6c53102550d5e6fa83572c520efc6f883cd0f2a1ee41e092111be50d5e1df8df106ae14ec6fd958d0c1a37fc1cf8deeab1b0efc6f8853b1bf614c4b1483570862108c2eb8dff073e37bc98482671af12f461df8df12c524c221abc3bf1be20f046f996231206243c1ab857b12150d5e1ab8dfb077e14ec6f84bcf877e37c4b14958c86af56cc45c8357049a37ba1abc3572b6610c421183c500420f0c5e88bcf0c1a175c2a3913b0c7556ce1ab91db8b96243a1abc357049637fc8ed8def073e0ec4ad986ab1bf610c401095db11e20d641328d7901021c3c3b3824904d65152aedcdff23b637bc1cf8357049656cc3558dfb068209946bc816922f10d5e6ff91db1bde0e7c1d895b30d5a37dc45c824f06c20d5c6bc887d11be23c40ba83331ed643f448851db9bfe56cc3558dfb0862108c13191daab670efc6f895b32bb658a4ac682631bf558a61df8df1078237ccb11c3f71be9576e46595d504b637eaaeac4310846476aad9cdff1bde0ec41cf8912ab1b1fb41308d78aa731e5c7d58799205605b435784ef29cb10742dc54d383f20a34a6a5101ad164402a67c2650b4e115c14a94d5048a006401080b30276353a389c2250e2552ee06b847d238a1e5c39280eca91f111c1fd9318a0df1a3c8375487887e024aa31c0bf2b3a064c00b80aaa8ab0e7c12682aca75f112c04c871d299d4cde3ea841f266e13b29d0c26720694daea9c91c4a5bf08cc962c2612bb544de3058233018e44dc08a527f88ee5392403c25724ea201c82b913ca40f0104206806ca3e708948cd51998a86152cb14518787f6481a8b5d45500a9459e1998ab6a2a7112c1fe93a0a1b711c426f5095ac061762411c0bb10453da61a3827d2129353e2d384410869084e19a8213046d335e06b800c98332f44a948c18999f0ff401794190e2e4efa646c0db019d32261c781a298ff461c9cb4c618c021a5c08d45638096158c1f74c31a1b61172607c26b17ff0994a6a4bf989c64dc25f6d2c5272d2f261e6853104ca47625c8c71d012d2e26220826529411c4e01793970e263e623b4c2730ffa201c81580010f5e1da43de8ffd055a1b74a134b858186540a5bfd453268a11849a3821f044e1ed47bc809906fa03c48934b7388ae534a5b1c4d126d52d761d794b9070205025abc64308ce1e0257fc0f502251f4e0ee87a781060602083c107275d1afeb4b8fe70bb118de224952e8c4f08cc96f459d88ee45aa08ac115007e00f4ad9411580d201ac117811488d3112c2248d88880301340a88c74877b1a7c3ee42e18a6240120a8c2e102a23162176c53122dd0bae2cc84510f650b862d9804d0c6e189c2a781c505d214ec57f424198b20bb4175824104c22e12120c04d0c6e189c62c96230a9e167465782410b320edc2ef80bd009e071418782e10d7e01cc984818f07ea017c5ab8bdd17224cfc228853b04664014387870720ae163c815876f0aa215942df8469077a0f7c32386850f021e9c20046bf976a2e2462c459d809a31645f680c70623071417489ae8483335caea8c58809b3164043804c82a3588c657409d88ee4092043d13f010d013662c815105da0bac04e8c59009a0544654805f00fa1c243db9155181e32320a8cc59010e) (ReplayFast.packedGroup 6 0x39966078eed002a23643e180b925920f04ae08e6523a23894689803122a244528e8cc0f1dda23649648e650782570422591d11ab244543c8879b0f2a3de438287b922b649bc0d893dea3a3303c77688d92592399488a87910f361e547bc87050f7235c4971960b0362546a88acc0f1dda2364964826707825704218842324f60f32732c0f31d7523666078eed11b2030c7328431077e00841e0911523a23be46a68e1b07f600c469051d1a3a2303c77688d90186445473284310042090c135825b1aea333c71f51d1981e3bb446c91150862008412182c1118d445660782611dd93ffe46f834f116d236660788d89ccb108c00a801b085202e4057808f056608e4427884d06a621743c2884a9a43090c1359344981f03cc1df8fff1d2e218469080f3077e3ffc74b83c11d46111c01080970f6a3de46078dff1cca2e246994e6581e60f047ff8ea3088e0efc74b80971cca1ee2607c037181e4efa7ffc0f3053a0ec41ce884f1ffe42160af887c9fff020c737c24d1171399680a8f969a434d2475f4bed8a323ffa430c0f3077e0f0475183f71d2d1bce2eb85d922763fca102cff30d661762079c2051cca02dc1e08d2101e62fb44308e250de63bb471680c129de344a732cd2101e608141e08bed10c2362c05d8cfd0de6374c6e494ef1dd92fb6ae080c11ba60fdc6e44861878203cc7328dc9006e21846f38bed089610bc211842908c24d143da826b0f3a42141f285511faa51ea732cbed0de63bb40798d211cca56b49e04e658de63bb41028bed1a424d240608e6528e235d2732ce651a4208140608bed10c21bcc77695ad1aed39966908431084610a430392310f222f225f6c8610de63bb40798d21040a10c421483c11e42374c7a480c11ac64bac1128f470c0e2fb2430c6f31dda1c4c22886f31dda03cc6908205278240b47bc87b5012e358c0608dd28de703cc10280c51bc103ce6908205078239bc04a80f3018e570498446758012080a079cf431a4239bc0798169222903ce7378079012a08140658eed1a42005400d824f24a21c3c38587510e461e548e883f5023a01b410d823501e6051c0ee867505ea1bcc471882787920822379c205038e051c1e083bf0786007c23b8491222e4e647324675849e10c421183c10cf6132423b86590caa4b9479985d30c0e513479a40f3878201e47378095040a032c790811d0896328464e804f0352500c851863d0cf605a4430888b065619d441386f3022603c40799276a80701e47378095040a032c00a91d107ea006c08e806d046a188417a816910f547461e08f211dda500c737cd21040a0f047378eed23a23894928824f01761c3c38595c11ab21d44959d015044a57840028202a3a3348410291d1017639bc7769209049e305c6b151d19cde3bb46908e2d22af111c1fb8ef09cdf01e46908205077e0f0406380bf2b825b0a690cd211dda0f041df8ef91e0608147378dbd016e030470d8d4d006e0feca7195e09cdf0efc6908eed07823be47818205086210bc21180210852461c9288d4d0e0e02ec7bc8e1b1f0240b41358f17210a090c7378fd50c0139be03c860704d134861e083bf1df23c0c10280c5018e02fc6de8d4d1c360fecb034205877e39bc6908dbd040a3bb48ab8f1504b2098c4235157877e39bc78191571a4236f41e08ef9040a3bb4218801b0852591412e807d1e2e1c1c30590692462386a737c2051dda108c00a92b3040a39bc8ab91d11dda4c246f051d1840a3bb400d84291f21461699291849cdf0814776801b08520f046908dd31cde3e449844f65885e3d92737d13f2b81348610288d99dda108c00a92b2840b06a421183bf002a006c1e082051a42374c781905f011a3cf446c8e6f28c64e1cae04d21840a0efc00d91d11a4236f46a69387823a10549c34d21840a47446908cfd22ae5b2a690d15723a2108c00a905f011a05c4b658d20a783108c1df83c11b92356477c912122e63ca4a318e64a3a3455c1028423002a0f048e893c11b92417c0468f29028e05c4a5d8e64a78347448ab8851088e00c442c87fb28a24d7c2c187b50f7208a442d879d202a4d84abd93c0a3a30efc1e094ef1df1455e1df83c123a2455a102c3bf07825c6cb8e820522af570477c83fb1a990816b8d971d10a2081442c8587044a2112102c42f08460efc1e08d4d1ab2206c6b5852322ae0812b8ed71b077e0f047818f212412358ab8dd1d12d97105442851d1802a006c8e855f1853a2b72690cd211ad6518e0a994baa7c321f447883591225449e01883f9238a1e443cd8f790f3a1c147c092e30a26016402b837d01e2083c0889126a01b0c2480651639ef2458a942cd8f02aa372a87fc43709124f8284bc625212d3ed628b95f09ecb10f435991b4967b4a1485e4b3ba66e1eda1d2c15f07492c263ec916e95f3003c008849b08ea10ac1f644bf8cd212fa56ec2531dd92b2e5678ad30db22b3254dd6cb02852a0e13f94628fb71d5c7b384770a621f6c2774a5b84ae09cc7da4a01852616b4ad249c7880a292a46dd0110faa145c35484e92319236675681711ba51bd634690fe8cf3141c8e542cf866a0b3c7eb4001800256121d2c16902da36621b9c1611b510dbe46d86e111b1037601e80dc86b70e141c180b085730e0c15c83b284270ae410942a595f20cc459e867910521bd458b8b370dca))) (q (ReplayFast.packedGroup 6 0x9249ce85cb115d4e7605090af1ed622bc944c60725114c56334843108460f142148693241a489294fc431078a008421495bf04924a7c33485850b0249bc907869324494a7e21880210492090c45080a1253e41447b592890c0e243a828c911122a4144487529f8862008412180a1253e4bf44b5895f0dae172c4b452fd8dc21b6c4b685cb12cd4a7e21880211faa092293dc0a11226244436993cf122949be21884230b0a16042e951ef873e0e8473e48a1889a10c401088a1066a3eea8e8c431084617642be96d2a39310c421185850b02175a450c44d1142445245ac09f18c922868e4844d01420c1419c88b1076222bc21183bf002a181c2e58fc7114222d473786d9011e079c45551c9814222cc4578607239222c4369945b1169472622683392229458e4578335121d454637086e3128d450643a86e110c9445621880211f77491c7dd83aca1f7006c21490c5815e073c0594fbb87020922183c3071f7542be45986d7116942160f388589db319ac34690a29cdf09641268da2919f248c49286d3124d0dbe1b788ce996f32dc459495992b2256a6b1d3a322c61ed265bc8a50dc222c24acc9590dc22432650c90312461b844924c9d92ce257c36d890e889b0efc63c844c981f0b1c42c4bcdadee3bec28e8e8e979725944af86e1121d2ad6064885890c321844a2444d8c1a10c4211844d2bf9236642e81dd129121864b286df12bd113614e840108991bce4b386db12bd1aee47286dd11dd11362268613886200841318246889b183421183c30d263fcc825435792ce1b5c4b240f380a621da050c3bf0d7603cc6de80a11a9a303c43088091e0503ce3098c0f014203cc1e0844d06ae35d475f911526290d5e22680a107820d5c30695c111b10d5e05083570862108c1e085d70a621bcc38587952b820f32379c44d0de62b7403e46f388620d5c21185d70a62113460786f307ee48ec1e693090f221e740b18e6e8de711346078021156a0fe43794ab58142358a379d61d2611113630983570d7610c4211802107862f2c5e68de50de6303c05086bb19fa0fe43098de501e60d5c30686071bce03446e9844d108e557c09548d981e6303c56e8ab506763ab2309c613181e028407983bf193a3a5c6a69315181e02841df88d9193b184c05083c11939184e35d83bf1b7a14ec1df86bb1b7a303c0508cfd07f2184c1ab8021079a44343ca87b9077e1aec6de8c0f014233f41fc8de727ba374a309c6bb0c26303c77680a119fa0efc9758dbc8c273bb405083570d7603cc12b8612993b57043f6461381a2211a050c6bb01e60f040508dc91d462ad407983c101423a8c35d8dc9077e3be43098f3302ba0d5c12e853b25263cd430588c68c270f0435d80a11b920efc77c80f31d4610a42118c9d078a10c46508cb7241a3ca499587090f6e1c347d581630d3e3c8428c861324a932de1ab95d481431aec6f08ed90d7603cc6d081690d7603cc6d08073196e0efc0508e969db30efc7888cb700e6111c76c4cb78d7603cc6e98ead196e2ad677695f11dda0d5c0798ab4996f1aec6e983570862008405e8e2d196e01f48b18706996f1aec12c8dd2956b0ec455a4c9f866a0ae260bd2ef24fa06c48df4c0f87823cba46ccd4d07f63c0a430c3bf0d7636f4079815d1d2d085610a856486af092c7a180f30d76303c1ab83c110c2389422583bf1df2372403e87071ef251740b18c9b193e2364776801500364ed4b6883f52b8208cc03593d905960ad448788af1fa6235a430c6bb1e86092c4308c171bc121867a18447181e03cc35d824b06ae236477683bf002a006c6de8e1b02c64ed40d6808107ea353438387091ef21edc11992e308c601ac0d993d90596243a1abc6bb01e63684430930506ad303e0798f4304960efc1e08c0f196e3a8c60b8e969cdf03cc1e08ea3086210a405e83671a663b048429516996f3d0c607824b196e0f0460b8f2e996f1aec0798f43181e058c65b83b11dda0e7442780d10496020438487b70e1a1d1c3878767077e005400d842907823be49ce9421055a0fd410d826b00da02cc08492fc996f092c04087070f3a10c41df8429078202f47378cb71df23534b3095171e2e42162a89140996f02043858795078257041e687ed196d39be00d8429056e0b2c0574cb78a62020438487b70e1a3eac2188423078232dc28c90c50c2647bc7994cb781e6017c73794bd172632da737c431078a10a41e08ca11e66483c7944cb788620f142148d75241e35aa607c0f30d763d0c21883bf003610a41e08dbd1b4237241fb8c0f017a598467e8de70062419c16591410aa24724a8b4c0f877e1aec6de8f43078237241fb80f31b423bb41d8839d109e240c20a80d091b31aec079829d073a0ec4066884e8d7703cc46c8ead196e1aec7768c0f01060ec41ce9084981f39bc35dc8d9181e1aec65b95831c5a3d1c1e08f210862008406195c104c2090c1358f812ad21c5265bc423002a023c13088d901e63ab477683b1215e213a35dd1510c1a23648a88267196e32ec2188423078a008421485d70bb2194c87d913b0d7545461328e6f9dda23640798ead07620e7473751159e660fe46ba4e658cba0bda72dd29f1209303e46c83bf1e05236607983bf002a0f046078eed11b21f0c96482670172399477c8e971a9a386c1fd92c1021e396caaa94831e15) (q (ReplayFast.packedGroup 6 0x2514828c6e512bd3eee05088c70b6e1fac379850311ca1b94475494b9f76252c36d89469f771b9436e896a916f259c36e89448b6f16dc3f586f30a06231c17d80a10d771bd435d45b791da23a417d83bf1e1a3eec2db87eb116e23644254fbb918e1bcc3f5838305f602848288fbb20be303c473505f979632dc2be89530dc22542828c3c5077e140c82886c712821b944a85051981e250436e86f512a93eee3f582fb1f76253c42b88d911413eee17d8c0f11d63d8e05088c70dc223b2463c3830fd61bcc46389130a06242446f838305f6028432b83330d72244434686d91229231e17d83bf1e1a1aac05046f38de60e0c4638bd512251bce1df80a105f65afc5ea8f630fd60e0c0508bcb20a21bcc7dd5051814225a436d896d07062f2c2188021203340641215027878a0efc10088ed12a6196c2a75019886200843668699048d236604182cb04d11bce37988d89f8f1bcc4a48bcb1f76077442e4fbb877e47bc7b2c2cb10b93d8e5ea833311d9303e1e283bf181d3b0e2bc8964981f19342a74bd585f61af23f5c87b0fd60ccc44548c785f602841df96be8fd71fac1c1887d05f6028437086db111a223c5ea93548fd70e0c43e80a10fd6231c44586db111e2224335868d038a428c5eac65710f5231e199887a8fd7028421784230a1e223428886e1095e222a1c1c3830fd6421446348cd92be259c369896491931b644af48c7918e0e0c7f188e8918f02841c18861066623a245ac42f0c9e5bc23f5c43100421fac121838307620af442c47eb87620e0c607444d804244321c1c38311720ec21c1c44d07060ce41649114889b10c401088b50706008419c8431248e090a1c1c7eb121a0bec05083bf17aa43ec22682bf0706231c46488bf0db23b0c2f988cc97ab1fac2188021116a2f52761c6d90dbe23347e388ca97ab1fac48682fb01420efc1838bd52a6a17cc4638847119223340f386d9117d2f563f584312a012436211801512191fae16482fb0c1e1fac35e852304960efc7868395086210bc21183c50042007c5ea81db039e142c09f8655204e153c7f195db04922ce41358c3d0b220fd476183bf07823924b2f8e509d87054c43d4bd585920bec3f586bd002a417c13441a590be1a340d247eb85920bec05084310846008400a860f0fd61a2404285f304d202340b890f68fd70efc78681e70d5621720a4c3bf0fd6148c0a448c7a4d6467a45cc2c90862008445ac2bf0485207eb7582428fd743c4b7446898d121fac4a586d312911fae36c86df12d91a264b4896b0daa251a226c01b0852079c34442fb8fd61134218802105f60cb47dd42fb85f6151c45a85c9118e22e440f80a108620f1401083c3048e3f2c12688cb11921b4c46642fb916a11343f5830705f6086c46384310846176c1d881c50042005400d826517aa43ec1248381075a0c2ca8780cb10952f5645a8607078a0f0422687eb060e159445c82fb043616441fa88c70862108c2ed824b0762071440f83bf0706491c14d8309061608945ea8cef1a8652b49154bd5802a006c05d9240918f22d43f582fb0b96171c7f188a0917322d40e28431004222e42e59315048d22e645a8669038a22e433d90a291731fac2268bd4916b16cc1df88b50862108c45c85d30a8e231c3f58669089a428c5eac339086210bc80c8bd50759231e21884231172174c2a387eb089a0f0c7618f63118e3fcc18b83ac9ec716cc1df88b49d871fac226830b0606428c463c0a110c210bc2118015003e0ec480581e703a604fc0468f6521e6222245cc7eb089a108c1df80151172231c1d88e6f121b024c0ed808e91731fac2268431004222e419c8fba917311343f5830705f6086c2e783c508520f042c6890d0aca48a41c188b892bb1954248490d8fd611341c388b9a01e23a23f5c90d0fd622e417d890f014210c4010824712ba0804485495d878a0f0c2bc85c70a8e24444898fcb21f92436486895d06663b0c3f580a120a20e465e583910be61b42761c7eb01422574486833320a22f2c218802104924a247b54c3d878a0f042f78f6292bb1fac8ed490d8fd6237a40fc44d103d228645b820111cd15fe48188a10afe2f2a452c8a1179615fc49048a18af615e465047eb889a1fac40fc3bf1d9103ce07989248fd70e7c05047b18f6225b436e89488f631b8c36b894a8de71b8c37289688b1345444b486e5129114fe3038fe685f7113405090af05f614fc19986691d86192c1df88a30b0a16242ba86f321461a344b3892112ae1b741f08945095224f2379c39f187914fe857929f297e14fc17d90af253e16cc05083c507821bcc3038f630f6222c4b3888ea8f630c9436d895512ba190429393e48de710c421185d725fa257a29fc2fb215e02842e386f3215e173c2a38431078a00841e184ab9f96091a17dd0af253e2284050843108460f0c45291d123920bec335934d0d1a175c31c8ff285f724442d98915121e1b642e385870ae224244858903121a1904293853f0fd61ec43f7881f0c8219dc17d832b285621941f084ab120d474645091db215f4a7c45080a1215e47449378bcb0c0e4e74a649050a73b0284857926f23a24e7497e93b592d61b5c4b4539da53e42bc05088a124de4e745e54ec3877e0f041cf8ec2a15f4a7c45080a1114a42bc457939d8c0e532294fc8a1253e229421880210486) (ReplayFast.packedGroup 6 0x238a17dc91b095e245a150c14907920ccc470422b8792240a046c14901420e5404686c30dae0bec4638357096e12bc2bc820b924a06ee49a83c912a50236046896d014206ec1ca8969064a08ac4a98641041630b4150420b811a25b405081bb0b120e544b483250456254c1058ca1094e24fc3208661279e47a444f88ff06ea0b8c07b876b01422f2c24b8587196d082e4b4814901420f2449a8c81103a20a43f78fc905424f3c44f91e911fe082c250893e8417198407b942f01420f141e0820b0aca25641f0849885432f2c2ef85f30bda0dbc4ac82111fed08ae11580a1072a06ec046839112d908ae0508395037602344b68bcb0ace25644b4832505420c8465b8497194205241b782a30c7a232c323822b0c22177c2e446118eb620a43aa87ef0aa6184433b464787820ff41fc885d05963b3a31ec2a3064a0f0431e822b07fa0fe4813860d1d9d18f6192875b105219dc1e283c30c7a0d3c7e588fe8b9317247b2860e892f2f2c107820d12b230f41b74321814215f45e542a1837602841ca857b179506ee0468ec3011a0524050895303760a847dd41bb811a254c0a481bb12920a8625b8925079212bc49a41bb811a25b42b6895b12a605241e283c30b0a160c4598925079224d425a864f10ee3f2c0dd88ff041e19941b882e3096a21dc1918053094624fc07a8f8715fd0766327921a811b028437188b7011a07643d88fbb0d9a188490d88e483b3023445b8149095e0a840ec84b7187a1f2425485f30d9a4f3c33f86990976161424b883f06ea16dc454892f10d224a419088f48b6f0f24456894d10da24ec47c83218642083c07a83e105c65c4a24bc8a7122e2474433891911e6247c190820f0c8e03d4333846705c60dc47c441d9854205241af81d8854302841ca83c5078616043268569097615e41ab8931115e21cc4ab84a91f960c84332820f127a23ec23380f505c60dc418087cb092e0f84452408d916e02840a4808d0eb212bc2db82a106ae12dc2bc87c885430524218842909523f549e788b50cfe12ec25b82a10ad215e42ff42a18bbe0a8449088a7122e247448c88f30bda191c23382e310871fc448f42a186be17b442183c911aa22b44a6886d12760a8447c484391a222a44978869125223d4150c2a30cca014c07a82a08b6f12dc2c285b712411f264938955079224da3acc0a10dc60f043d88fbb11a65bec49c858501423eec4558321041a0a8c2b685790b06250c4a0891b10ea0f8425a942b10d61fe43ad94cc811b22dc05086e3011a3eec46988970b0a22ac15180a11f761ec41e283c30ada160c4a1891b0cca21d425a864f10d63f2c078805311ee0a861718fd2811b22dc4218585116e12bc421808d0af212dc0a4856d110224b446a8899123a22b44a684a905420c84106893b01ee119c1f0849709761f2443687592999220644083c910fd220610088a690ff08044544843916e02841e283c306ae12bc4988843129e19347e5835311f5210e0a483c903b312dc490408d811a22dc0a48021002a006c00f84b703b221fc2bc8885079212bc44041d9916e12dc00d84290166076444a85851085225645d88fd10a1210e25781491086214c1e4857910ad210e25b814910860b2c424c579095e23041e488bc9087005400d889d019d20fe44c83c9112907660ee884903ba210c45b84b703b207740d48851107e03c42c2884500a60834151832691fb0b2c9f848b78142231c3708fd506a623f245ac3931edd227625d806c90eb05240508fbb125615e435dc3c9128116de0a485810b0a0d7e4a783c9126102361af833301421b841ca81490b1205a404685b7126603948a082f30cb625441e484b9194116de1df83c3036b1974248408d828e02842c488c711b20e545e58149085e108c1e283bf002a0f0c1e085110cba3f2c47e8523096212b443a8ca1036a39147f28127011a22749e781a10c0e560a1afc14701421b8c2db835f070612ec47245b78dc223aa1c1cd8d11c50d7e25788b482930d7c7b188ef014205241c18f630dae23b21c1cf630706237a17dc7b1122a244c36a890882933d8c0a4838305f602842db86bb11bd1bce45b890e8b6f2f5427d81490976192c7b185b707060bec35c8693028e1bcc4fb435f870641441af8913029216dc0a382fb01420efc7ed96bea0a3052480cc64b1db23f1e1868f7c86bf0d7c7e34fdb885e108c28784af0a210d7e1af85b69f8f3d8c4764fbb92ca1b8c4a24f6386660522406c6571db10be64a5880c82930e0c0a480a105f2244c17d83bf0d563c320a4c2fb01420e0c17c8bcb0b6e051c21884230042005446388d90292024c04682cb0c1e17cc87b41498b6e051c05082f90b12231c0a488d9885e007c46c48c7a76a1b8436d896c85f30be43c288c6928f19ac34681c52145231e1c188df01421b6c46348d99faa050a463c5b7028e10bc00f88ef1efe04fc7b586f386a2237217ccbd511d602842db838312221bcc27d893305f21fae07288748de7252c4a3866b0d1a41440e290a30cae23aa2dbc5b7066616dc46386f30fd60e0c17d80a10862008446c86e10db63d8c5e58fc7203225b27b1cf63014123662db88c70de61fac17d80a111b23d8e28186571fb6252a46cc0a105f60efc1c18bcb118e16243f584310042216c0ee88d923de0b0412145b78b6e23ac7dd8f62a0bf)))) (q (q (ReplayFast.packedGroup 6 0x172c1a7c34f1175193e07f89250cd207141e283c30c9618ec34988f305c619fc2bc891d0c1e177c2b6884286ef0ddc09342d185a2161449142d1824e0b4432782b31205193e07f89250142071436d89271db2195c4704611824e071432980a11db2249c36d890306ef0b4c159c1e7076106961598932824f21641bb8611034a214c42c81c5024e195476c8667172a0282308c4af0c210ace49183c912a1069623b81490c9e0ddc35d84bb034a0aca35dc64f06ee1aec25486cd034a11dc33381490142215c3e483c90db6248a366c12707860f0434686ce834b199c050898510b2069409346bb8c9e11dc42c83770c221312327c377096e12e4327469d8ca6195c473464f824e193c3c288ea8c9f199c05086db0d3a028433386db0c9d1a7642c81c5024e218c40688788c9f0ddc09380e510be2104425868d0a061e32174c2e90cae18ea326c68d2449191e37280a086ef191c050437186ee0dc4480454f878a0efc2a746478c8e193c427864d10a91a2682f890e8c9f049c325864f10a919c612a8eb68ccf191c427464f8c8e213c09386dd10b2251c42f464d8dca216a323c1271fc6212a320c8c9128918fe3258ed889f70efc1e184fb12b90c5e2188423078a10a418b920d0301187632a861c8c7b195476c461d877e0f0c28384908a9f171c2a74611829215e425b82b28be7138c20f45c987f20fdc69c4589849a4f1a10ac3c507820852195c32b064624422b1d6db1d8914b629d8ed4811b023407f891281e703fc079896c8a571abc6cc452784be4132194c3292995126633896cc892f0d74571444d8daa2082190c3391fad0b3e21c931e8593114c2b140ff8d3e03fa161c01325e10ae6173861c84f7096451e41d9abca14b20e9c16113dd06fe2249624836b06a40df41ab87724bfa093c85d01ff06d405081d901fe218422682d30042005400d801f10b61b7ca5540ff81fe06d40e980f3024e0ae407f81b503a60ec416782c905a62114423857b0402215a093c3b105a6217a07fc2b9036a074c079801b12ce0e1c25382c30cc224f4226829d11d20c8429588fb1112236417184b910e60cac07a812711364f3c2ef80ff012a419c14582cd11ae22bc106827a824f06ac0938e4486c310c4010857e858707644af42b9889a07641b08497036a074c2118015003610a424c88b1066a0b3415c82c3015e023c1198ab4893307641b0849701e6259c0da84310042086c24c85270aff0b1c121452783b2216a24cc3c507822e6a24bc1b501e60d844b3838703a6023431f8921089a0a741d783c507820cdc8b188731022083410788d70bee255a1b0c361089b06d40e983b086c322e40da42f39142228a159c85710a20f24429422b8d7624aa0ecc1b50672074c079822b03b2259a115c1b5067208ac2c18579038a19a40da81d301e60524218842f0f9223bc32783210d3908ae0da81d303b30e1c1d741b5811a237c04683c3078a03cc48a822b1f960764488863f01421b7c48481b527c108ae04681d9122218fc05086df121206d443e81490cba196c482890b0792328425c8360836b023405080f3122a06d4482822b1942129c48382b30c4222d444980f7011a24440508bcb0b0e5adc65b42b39222328425389070cc22f2c174866b078a0f0c8518fcb0cfe23c4171857f0b0e15bc4858cb712b2149c1948b57290908ae04681b5045624120dac3bf078613f40da422b811a0ba407989150cd605241e283c30792242c32d90a31f9623c411582f310c908ae0508bcb0afa32dc24b808d12220ca433083bf18fa224c93d86072d190766046890f029215e42c181d90456242a0e9c08d0566074c48785791216052424c81d9089908ae11589048933023415988de889b24141e4858312050d860728864864b218c43d80e511c50ace0e980f305660c341c383250ca223ba159c2b303a60ce41d642b381e622e44b383a70da210c422682b32d7603cc45c8fd512cd07961fe8d5083a703cc04681d3122a3f5404681d30142079436f890906c207744274361811a4f820e9c0a103ca1b7c0798021002a006c00f849903a61a2443094ab010a0d8445f41d381421b7c24c8147085e007c0e981e7027e217c1ac8f6b1099126624c81df03ce210224cc021002a006c00f888303b652aa1abc381201d0796079808d122225ac1c388eb065a0eb4046891101420d5c2c4886081e7023405086c301e61a2446681e50da6244424c858983ce216a24cc0a10da60ec41abc2d310b50c861968381075d079605080f30d861a240468913064224d40f284b910ee0d5c0ef839181ca22321abc0a101e61b0c4668689011a244c1c8835720150e4605080f30d861a24190842f0846144429241e5864224d4046891311da0cb405080f30d8623340e286890292233c1e489530cb60c94295836f03ca0eba1b7c88d126a039443b432181e6023448980a10d862334190835785a62172190c6c3014203cc46681c5011a244c476865d064a1a24196832107650c96218842f062e0e0434e432183ce2172150c1e7076503ce19988e90b0615e415089530292005400d83c1124a0f2449a856d0b0a12d4251895b116601b40798325127d0a8615083330af2239a150c58301421b5400a801b07820a8417d8321125612d4251886b0b0a24e42b688ab00da250c029832587c2354a190c333095e) (q (ReplayFast.packedGroup 6 0x3d47f187c512210aee281812703ba1492032c12700ca01b425c84ad064908ae49b89330db62412032c1dd062d006e00a801b0cd61a34174806d0596049c032822b08460aec06d90c1019e5a2c0498171121a4be416842bb824e10c401082ba85a33ffc46e42cb803608ac16882cb08620f1401083c10dea193c2c642d1878a0efc36342cb803618fa150c2d32011006e11581270862008400d934d05960a847b08126857b0f348e296e4803708ac37a822b00da049c00d82bd00ca1a340938431078a00841e086b90ca6163413485f701060a8215ec22b0036036c34681270196020c7df806d024e08ac64680a10cd61a341748689111212b40f18382803708ac03684150d7a028409382c70d1210a415a801b1efe02cc291826101910a8646c90f68457108c115829d0c1a05442bf904a845701b411585870cd61a3417488e8845701b411584150b6618f404f866b0d1a0ba40a88b77044a228a115c06d045612f425c853f024e028434483870be108ae21883c500420f0c11585470b9e12aa115c66b0d1a0ba417985cb08620f14214822b241e0c0c186815101420eb41cf88de845719ac34682e905e60c942e5812701061f4c0c081db0c9a19fa0ddc41500db08ac1e082d10c26069400a801b057a01b42c2858103760ddc0d241bb834a005400d82bd00da161421884290aea17ec09381bb018e02ec32586690542428c3498021078608bc05086f32a6a1b9a15ec11d03750a860dd81a505a2049c1e081510eb202ec08e829d038a0c3c1868431002a006c214806d0aea17ec544422b834a4064046842f0376049c0ed842303ce143c0f081a5077e0f0c07f88ed0ca2124407f836e8377069409380ff037603cc046832105a625920ddc2a1034a049c2188021057a06ec19c881e83770a8415e81a50c9610c4211833d03761a341a785d70d9e141c35b41bb834a028419e822b0b0a15b40dd422b8a9e06920ddc33d05420af416881a50c9606ec33483c50786163c0e2863b0d260d7c72d822b06e2212425485b710fe24b21afc61d05410cf615082bd034a15e419e864b1db218e437a433d81421bcc18bc5030a490af605081a5024e4f6418b82bd0b9e15e435e86f50a061bca18bc0a1095e19e4283868d1fc21bca15ec12727b2069432580a105a2396c15e8ed904565c6434e42bd873e05420ddc1a505a212d40dd82bd062e173c2e5835e862f049c079808d058e0c8215ec4bb0376069419e82a105a210c421182bd05f60f041d783b1062e4b24309d5592ab912ee0dd81a5096a0284046864b097618e476c822b0af21bca0ddc1a5096a18cc0dd86cf0c2506ee0d284b501fe19a416883c507860bec31d8c0f0c9606ea367c1a505a20d3c607835e8c67069425a80ff05a218cc31086131db2303c0dd4613834a12ec25a8c0f0457028416881270f9208ac36e835f27f2396a150c0a1054207140a882fb18360e8c487454f8de60dde257869c854306941bb864b1db2184c0938431078a10a41e082a106720ec4b7582d3059a0ebc3008c0f06265442150c377034a192c76c80a10542153c1bb8613034a19a432583c5078618ec34982a1024e10c401080150036161455782cb191a183c03690b104920a4c9534613834a0ddc15082ff0c2616142e386678b960bca17fc5b3014210bc0a882fb013e306c17f8bfb0746053443e4613814206941bb864b05423b6427d854f8de612ec2578383111113ee334864b078a0f0c31d86930c260ec21bbc1a501e6572c04642bd8bb615e42ec42a1866606920ecc34b02f50696150812701420ddc64e861103ce069416683b0834b0a841bb81a5014218440938c9d03ce10c421483c107620af494389f503b10bee181830d05f50dde0d282a101e6194c2a74215911e222c36d887c834b0a8410a81a506ad08561508127086210a427d81e706ee165410a8c9f0c0113ee150812709f60784320c12701424fe430844fb898e0a8405084fb0c2319044b344fb824e0f0c1e082d3093e0c2418a83ac86af0be405041a5834a13ec15080f2834b0b4434e82a10f92069409383571cb60b4c05086d9056608aa1abc6db014108562ca82150b150a863aa861106ae199c2ca8127011a1b3c1c382cd05411d667e68f748eab0d5c33386468d9f023419a85948d9b1b341fc83f71abd1b366aa83fd1e391aee88285948d3b0d7c168467f8d120282174c3c507860ba2333c61106ae0b447e3863d06bd18463088fc70afd193e2fb824285770aec121464790c20282308c0ff12ca0d5e30880ff0c8e23b4093808505a610c40108357048d191e0938611010a18fe2188021269a090a308c1c5011a3b6431e865711c60b441e4869c8aff194c76c434f838a18fa168c921038a0d3c168857f0c2218fe31f808c8c230b441a789031236191c491457f9206246c49386dd01410d3e1a78fe311c1119e04996e086c30d8409343b3857a15fa1b0c2bd06c2049a168c2d112410d3e07f892485f7054414e83b285a30b4445382fb1246049c05080ff124a184448e8467069e172c30785910bda249c36d971512050d3e453834f1239119e09382cb069f080445d42fb914e049c0e28515078a0f0c334857909520bec07f891d1232192449284670c9618ec34988f306ee240c32782cb069d193e07f89250cd207141e283c30c9618ec34988f30c9e) (ReplayFast.packedGroup 6 0x1e54383901700e634949cf43878afe3a741c38eb11b3a12f422383fb2b2a407a25ec2591b390e1e25f84a70afe3a741fd84bd0bbe0e1c12585d50b9218e431e961b26123a4231ecd9926123a3a31cc44707f6407c9eb8b9d173217c46cc45d5888e0fecb1685512a2e1e7c3d087090f7201f422f8d990a2e36821c3c5df088e0fec027838701921724af185d50a620f346088c0d1d1e17c431c845e8bab1684306803107f617548f392311ff21bec02c821b05b20a247be43878c1a00c422383fb0516115cb1692290aa2545c3cf87a30f421e4c38287b900b2117c10d82d7070e175429883cd0c732f3474b44bd8afe129c74e83fb009e12f406485c904c618341fd95e30c6614c41e68d932a0e1c24b71807a8c6751444cb820113a918766cf93091d2917266bc93091be112f62bf84a71d3a0d846ca8eb3097a3a522bfc5c9256215fa2e4c57f094e3a742e48e9322e237ec308c3fb0c0b111c1dc803100ea17e623085e18f6e1ed43dc8793202a0f34ac583ca8b93129c3068267087e3a7402f85e12c52477c2d086530d6614c42a097051bf23a441fd83cd18fe1e4410d84fb246217e42e445e1894e099c3068e9d088e0fec29f860508c201d4018844707f60ee43db87b50f721e4c7bc879d05ce40547c092e32a2e4d8402c821106fa03dc332822706021dd43e587f90c2217843b7846b0929184674a87e9079918161fd8dfd1be24f7401883fb0f6e1ee4b1d8793202a0ccc1e6805904022ada2c6c075088e0fec1dc87b70f6a3de43ce8f8125c6545c9b0945104ea178413b80f7044e16322f8c0750062111c1fd83b90f6e1ed43dc8f790f3a40547c092e32a2e4d8402c821106fa03dc11386f90eea1cfc3fc85530a52107c268818c8b6f145c74b457f9d3a129c1fd8bd90ff651442a887b70f6a086c10f82270f2615fc30585b70b9a3ac420787570b2612bc62b8b308b9b099c16745b78c160fec2238f79043615442db91c51d26099c220962d2c5237c47c084fb04d61a342e4cfbf05ad16de7478eb10256099c22095048aff0fec22387fb0f6a1e749b080310f72405402b80f51ef21edc5ec8665077215fc8b891f71bf630a47588ebd00ea3e0497185e104ee163620f86f909a257222bfc3fb088e1fec3da879d26c200c43dc901500ae03d47bc87b70f262f6433283b922e215fc2a78587088218348258531025630346f880751f02178413b841f06021334ac84587a38a3a4a2bfce8f1d6204ac22096008a9f471474a4387870e3df229fd171094d13ee0188f790f3a4efcacf9516896b12d40c644bfa3ee129a25ed6090977145c76044b58e7e1f1c24a44b3888e0feca7b44a7894e3a12255c4c10b06130a254c39f0561129ea778e9c88cf0974915443188be10be28b8eec8853111c1fd94f488470bdc4d743c582de44221e1c6a90a2e40fc23143c1802a168422b843d2e06483a1bbc015005254c421d828b08ae0dda1dfc02f08962dfa1d9c44b07230ff40954383abde04aa1bdc265059d0dde21a8371887600a420791a11ece1a5c94342dd85ba11821b7c4c9061e131a1b0c36f22e20d821b7c5df22e209646ca43618bbe36541b3807d0e121edc1b7837106c10dbe03e870b0f2a1c3c815853106de49d474f437186ce0dc4a0d8e8a86e31124b68436f8a6215244e98e8a86c33a6c1afc6371d450d5e05e8d271a610d3e08b8dcc867b169c124432b81765b3a173c2e505ce1ba2192c7232ab50c868008e14862f137485f430f8cb241f217fc4d110310be612282f386964682174d43b082e4e12168c47728690b3676480db1c110b2e2e48ecf07fa34da15dd311037d0ace26c94f284570cbc7e84215860e54d2105c3390c960e042e641bb859a44020d2c01521de59747b7414987f63e4a093c07317f24e3207fc4d9153503ce20393ea81cb545cae7807c8143058c046c25f010102162cc87690b7501b633784be802b00540a4401ba8ea0f9a00ac01500360232032c4472c164c4c1f24021888e58ec22f401b81fe006c00a8fd911d9006e09383610566006c00a80650c8d006e00d8015024e10c401083b301fe24d41c38127064217c40ed839110ed019600d8015024e021407f80650af2160c105406581fe00542188423034a161c2bd85db1166409c465401b81e60056036801b00ca005407280a0802b005409381db06c20ec200fcd1d1ace34bcb448d0e802b06ec00f8065003601b4093842f0846005405086110de64f6425980930a160e9444441bb80da160c0dd801f00ca006c0938423002a028417c93d905a6119a0ddc1bb003e019400d80a10c820be20ddc06d0b06007c032801b0376028417f84fb0de506ee032801b0c22028200fc01f0846005404982650d7a01b4093801f0182108c00a80930496031405b806500360fd421884292d8212cc0508611129615bc2e5860f0c0a09ac1bd83c1261a34f476993931c11007e00f80652d8206ec032801b00da049c25982151fc6028430885870af60b4c33390c0842b019400d8356803f019400d806d024e028400f81e1097a0be200fc065003601b4217801f042a04fc0f68fe321e621ea10ac0a1024e073c072c6f30b060be2032c06d0036019415d82cb097212b47f184b70142085411580e50db61faa072c0e510f10b2e032806d097212b47f18865120a12dc19584a7120e))) (q (q (ReplayFast.packedGroup 6 0x20c42e0463f8eb210ec012805f1d36308475886710c7e0fd47b387570a62152c24291a120fe17043fe88011ef21d347c0820704d6194e0f992608c7f112c23087b7202210447b3853120fe17022dbc6670c7e112c2c38e8b1d3e19c435b45878896161c1fb8e930d8e1abc3db87d5202243b420e85b702da13b22c3c5df089611843db8793202219c42c386518d5e43b420e816d0cfd18fe29f8df31be2111c3aa454f8a9e18fc3288c151d42194c74d46518c7e10ec29f86510ce210ec012805f082642e43ab85310a96150c23b87b10e2a4b8c7c0902d030609ac61a91a1090a5aaa3d8c74b0e4205b4b49475b84a2021231fc43b0a7e37dc6fe8dfb2b120954400902b0e9a1ef49ee83f521721d5c298847702da081c0048bce8a9f14fc31f875b0a9e305475086538ca63a7a2a7c53f0eb61ec41fb854f24211ec674a8c0d0ca63a4a3adcccd1be637f46f88dfb012e4354ac4435f86be1104303824d04ca47642a382f7156d1d6629f8df886bf14fc06791fb0a7e033c01287590c7e1d6c7508e8b24ba051c23e835f0f6e1ed43908f790ed703b40018f988eb71d6c1fb8e95205a3de43da86371d2d153e3db87b50f263de4816854e8eb733349db902d29ea3a5231fcccd0c7e3a6a3accccd0a7e37cc6fb8df10eab0fdc9b5461d8a7e033c30e8e850c8f191c75786f59c8a056c26884131d6e1bce12a86af0fb51876722853f0c3a39fc6f78e831cfa13440ad83f70cf33bb4327c6ad0a2e43649eb461d8c3a14fc32786670cf23a2c367ce9f0a7e37cc22582550d6f14eca098ea28cf3391433c84471c8a1a7453a8e930d5e1adc363c5b708c51ade26887b70faa16dc276467f888e19fc230469d87ee111c2ef8689a4224d7c095964f0f6919fe3db87b50faa4044277964f0b8119e66f883f728c5199e74d8e8f18023ac230ece4500ee14fc067864f0c7a10ec30e8e7f1d123a0c74383b909a21abc2cc938d0ffa20c42dc461d999a14fc30e8c151d423a6c74f8df30ca7562412a87688c3b10ec722807707721944268861d0ca640b438a81ab1d6d194eab58dfa8c3b134475e815b04aa1872328cc1d1bee3acc7588255217214c4042463d8c7a39fc7448e831cfa3a1c1dc957f242118f666680770a7e18f47508e8b1d36310c74f463d80ee0ee431f84d10ca255ac749863d1bf5194674a8c011d79193e29f8647019d1936776864b8c6e1ab428b90d88c8f00940bd925c8c835a3c123463f9d1e37dc759863d972240b229fd1710a7d18ce14a8370826b005490084411f4604d488f461d8d5e10443ed453f8be21874800853f0c3a17c4a81802900be309c952461d8c3a16cc06d8e908c3b14fc072861d00524bc4697803b005210ec20990b900d201ac2be8c37135d18762f88b8913163a4a2f8c0e51a5915fe390874b232914fe07280b51a59129e3eb872301dd0e1e24682f686c30b0c5ff41d98b4e425207ac0150b4211047d1860708ae0f045e885572c825a8cb8740e5870e129c74e844707f603d40ec80e508ce0d8225fc40f22610d862ef829d07f62e745cc83bf1af1039674e84a7070e076422b836104ba03921b0ce9d094e0e1c07a81d908ae12fc02f8361002a10dc5cf919928350d8622b83fb1b320d84ad88da086c30d843da44bf888e0fec233844707f612fa072c63d01c912fea7b8d9286c31e7431f41d981ea0e1c74e83fb009e07641b080c9097e15fc03a803107f60ee4244941b081e14fc4de853127ba4deca2893470f6e07f4a32457f8a7e0fecb2293dd173a2e642c68d988a7f111c1fd84671b3d12fe6fe96451af10d8607a8387094e3a7422383fb08ce36520ecce9d070e129c1fd81d90c3a59143158d9283b30e1c25383611b2a21bc74a40f5894e03d40ec84bf1d39134e35594b10ff512fe3058031077209848d482812d3207cc00995551c8a3dac03b85fd0aa2545c66b879e83b3129c07a83871d3a14fc0ec44b380620ee425f41d9896600a421d83fb04b60984b4c92b903b21abc26944bf8f6a0b9c25f44d380be309c20791a10d262b2225fc7b50be21e74332951683b3017c61081d9234112ce22383fb096653dc6f844b38bbe0fec2598e8f182230342f895b11d2d12f6336953e843f40e400784570172182c5b9808f084e4e6a07ac387094e3a74018844707f60ee425f84e10a7e096c25e956727ba59249bd945117b21edc3da87b903fe087c11386651ef21e7480a936100ae03d42bf8075268a4b8c0d582e70dd209dc23581290d0a134a2bfd2b11be112fe1c384a71d3a14fc12d84bd20fe592225ec29d07f630bc61983bf1bf90e1e1c3857f094e3a7422383fb097e36743198dfb26123a4c25e807d203e4ccc383851502121e749b0840f09121e1a319cd9d0062111c1fd86331d2612f403e901f0e0e1c2c28a879d202a18e69b08057081e4462319c6331d7a115c6ce86390c7f545c31ec5511f6118e63cf91cf0f4518ce6ce83fb06ce581c6fd45d58e124f5225fc387094e3a741fd805f097e17242ea930923ee3a422eac57f1b3517262d0860d08ae58b49cd8557078112fe2bf84a71d3a111c1fd84bf0b9248ac12c85c9809e03246bc82630c1a0fecaf186330a6215241e68d92897f129c306857f1d3a00c41fd83b906c2365412c807d202e1c1c10d879d2a2e154425f819f1d2912fe03e870b202a) (ReplayFast.packedGroup 6 0x568499444b5a422181c22085a107ee1edc3be8793079a14c48ec964104961a7c25a459788820fdc3db879317910d7e07889f106bd11ee126839d27ee25f21cdd33b0f6a1e747bc83f7006e4ebc7c085130b2e4dda1afc35f0ca637541fb844701e211ecac680f1082a0fdc223935f2b4248443da879d1ef2314462a802508820fdc22386491c0e5a1ca2e8f8126ee06241358275281a169c13292f124ba09143e685db0bae1a4c3ba82a10f1a0e6c5754649816a17c629289be88f70fdc223871d012e4d7c09587b70f7a1efc32485370efa1d9c3a4847b0be214745c48e348be32e245f08be50be1194e0788ee70b6e332c66383f72c161edc3de87bf0efa1e4c3b38749079a0f2c29e853708f617c6126839d02be5204a4a90bd06c6070c1b68223041a0df434392d88b6f14747a9435f81e227c41af452b80ee4c1a25ac39d02be0db21afc3f724221ee480a94df1ac90d5e6d48f9719e903c606e8e9c81cb054c72240dd81ba0d5c36785f1046647ec05e84b506be039480080f104ba01f43838f790e1e1e0c2238181074a14ac7c086530f921af483f85b7143d194e3058eb50d564292295cdf70f9237fa078c0dd0d9e17c48fd80bd096a0a740728dfb04b201f438787070e161c343a88f790e463eac97191fb20023ac40b5852b0a6209ec104800903ea039c07883268a5747ec8008eb1082650d423b8fb51d7d12ee4c1878512f512d61af86cf01ca33ac800835723f6367406e860b0a5606041d28a6d0f0a28fa1abc7ef0d9e194c80084b501ba03941ab880d04ba214441084bb2c2920366fe88211bed1fbe3678653200212d48fd84471d62522475f47c98a2e4f3225ac35f0d9e194c8fd8d9d1b3e40046cc87ef23f6096c6ce43e3806e01d422383b927ba18f49a287b70f6a09dc0d58f790f3a133497183e301ee12d2329c0dd01ca0d5c367835f19d6340469880730ca634bc2cc8821267e097469587072c2a415421b848927161454892465381ba47dc36740dd81ba20346f787c901ca348c36791fb1d0e097480086532c29203640687c9049e1b3c22380e500be213c21b9001283612245b385310a96150c86f92512cd61c3c28a8853a05649ca427c80d0f92111cb35884b98ae3aba406c6cf01ca2034800941b0a9234ba406c7c9049e1b3c22380e500fa20344258eb0901b47ec69640dd9d0a1b3c07287c9101a037442784472cd6315c428d0011d5d213e22b844716ce017cb359221086e506c2a58543109b437c41440dd8d9e03943e4880d01ba47ec75b484b8e121edcaca846281bb34bc21c884309961524941941b08ee34ac9109384802b005406e4849802a5bfa423c01520dd040e00a8102820f00540834845802a353a421c0151f45210600a93ca907f005450147cf802a1f3a418c01525d920a600a907a903f0054827468f802a1a3a408c0151f4910d600a843480470054011480d901a207c74480e50d9e1f24408900125223a0a410c59900e6097499f90550e0e1c24a61938a903f039436787c9101a2044800824f1d723abc2cc8073088e59ac40f913c9023348c69884470772204240fd05527de1c1a408c24f24a259ac3878707205649d40938531283634aa406c7c90d9e0394406881123f63a1a408d00123f63af475892510e121edc31b8ebe901b34bc691844724a21c243db928308c6122491047ef9b421fae23f90d50c6d1fa6135919c8f930d7c6cd478b98ae3ad23acc7b724211bd611992dc8d9f3a441af8d9b0cff0fdc311c259067514bea2195d88783005430385a1087a3e8c1e08bd10c46155c9d6852e8ca710bc741463f84661fa22dbc78b06d9153e2d391dc86bf0d7c2a790010be1153e74e85b70c3a3a421afc35f0a9e45f431f46478822465c1c3c387134518fe31f8e7f0a9e17c432387c90cfd18fe2a787590be21f242db863f0ca63a1231fc54f0be23a0c31f86468ca7194c37a45b78f923ada2a7c5b706be17c496f854e8ccf1af44d845b786be17c42a787591d3a00943e185b700be199c6098e931d2a1abc119826129fa4ad40bd86cf07ea1fa67c7806b00de51acb3a46cfa07a1edc808825b2b09199e01287c30b6e0fdca6c463daafe4f722dbce8f1d663ac42c3c3f70c55153e3e4854f1cfe3a2c3678e9a8a9f1f242a78e7d0c3a3a1a2a7c54f0f921d642c386668a9f1f242f8863d1c8a153c2db8e868fa74dfc90847c98be20094978835f81ca0d7c0618d2c8ce318dc699435f86be3a1229fc27326890d7e1af853f019e40043388e9c8f8f0bdc199833109161322338c6711d211f1600a802502ea555426c823d01ba551c3608347002e1ec6882970a8ce30fdc29f835f019e19c43d893491d6d1ec6748843f04ca0fdc22396a902551c76816871d242119c633887b107ee3a423d8ce910eab111c908935f02561ed47bc879d205a579a363c39f157919c629f8dfd1be20fdc36386712ace37ea363cdf107ee099420a83b11bfe09341cf8aba8d6f0fdcadc4597a81a09b44098ff6883f11f41db87d50f26107c277916f0b2e4bea1afc35f1d0918761fb956c8b6f39fc73e83f70c563a221afc61d0a7e033c1af854f0b6e19fe31f87591d6e3a74329c05f0cfe0fd47b387570a62196433886af0b821ff44008f790e9a3e041358543090a309c1038653023519fe225843b08c21edc80886710d5e)) (q (ReplayFast.packedGroup 6 0x2204441c51d1c762e246b8488187ee09942d3843f2c161edc3be8793079a14c41cd85db0d3e21f443f860d1a7921fe6b883a102be09341b6487d84ca10fca5096d508b213dc42243abadbe0eaa43dd2b11a0921e613383fb006221e41b390f9202a1ee473392f71c3521e643c92b11c3121e65b28f0e90d74ac469a4863a5ee3b32340d3e72bc10086010886b10c603c2100c6a9040249c204ec531013906ae2cc8bb9177a00dc03a83b92dae3e641398769010a2f9cac2871528ae14d429c81ff0d0206ac15c800c90ef18dc6f24875a5c63e040c1826b10e73f740a247cda1ce091c149828f0f99067e05e8daa804300840cf8dd490d700840cf8ddc84fb0584a76419f833e03c413e8863888e218612d86af0a3251f43db87d5202245d23e6d2a72ae116de05e8ec8833f09f40cf80f10b6e1f3421d92b51dd1217e3db872101dd1f36209875708ee10ec85c8531088e51f43db87210e9618622dbc5b704f91a9670b80bd1d9516de07889f11e1909f60cf80f10f9a3d2c13e843b256a3b8c21d90b904a214c42238f4f05fa118c3db901126b90b562db846284fb3d2c352802500be18746388ec7018608cc95a8261084e0b541fa8f8f00d601bc121803f04fa4a9a16ac233006e017c9a2826b048a090c16a8381003207e4a8746a59802111c42f86a506e6118a352cc01024a0e746358c6f04a2111c3db87bd0f6a1df43b38f790ffe5204a2e826f04da088c37c877902be0db41b186a50689217e7298a751992061438c874706e642f230cc24d0c31216e1fb8689888e1a223e6c19f10b610ec85c84130eae38bc01280b500761f3242dcf4b0c3a3c123e6d0c300d215ac2be84a513b627041f089ca833f03c40cf885b0a321f344308d6d10be21cc435809501e2111c02f8cdd10c610ec0148b8705f234f2431c02908762e344314873805210ec01b9667088e337468a886d82f64ae242fc0f10a3221ac078885f1a6a352c305826104b61abc35e8ad090c7103c8d0875709ba116486542f98b5a098414082f890c300dcaa847cd81e2216c28c819f26421f34430886310d7509c433c7b72022219612d958690c7219443388631a1921a63578b1a90cf35048b88d1090cb217c07848638876017c22b85ad052a42841b8882890c33414078885f22e234d242fc44719b91f36078885b264235b2319c633105118660af9692892b1fec235c3fb006e01d422383b90f6a1ee47bc879d05ce40547c0945d2852545c9b093970cca084411387750ff21f3424a861908d64e2c2a9485da05a09cc5f1485b81e2507c6b2419f81e227c40cf48519a1e0d9c6b9419f833e03c21add0c7079a0524b2786fa833f48443db88510f2653fc6b3405981b638c46008e06804300841ad805901e227c40cf48598d5a29021f2c0112601067e8fd92c91b6d0166010835b07ca03c442c860d0a32017c02c8b5b19de103c2a4928318ce06040b0848d05ee58f451d40598c1a0fec018948f0f6a1ee43ce90152a2e154402c821b033e36da42cc0f113e20d6a1f2c0f125ee27c49908d4686b70084078835b259218348fd8db507ee02f46c180370466111c20a96430f6e1ed43c9879d079a44cc1f2435b804203c41ad8cf510ae47dc6da485790a2484210fc267043d0d6e078885525ee35141fd946f06b52156306921107ee1edc427c793109d214601883f724d1213e1e6880d8a620e6a3f8c18321c511e60b3970c873711042d38fa086bf155c62f402180420e6c078835f23f611e46db47ef852a090a23cd1fb08f23b223c6cb3b28f911e623c8167049a0e7430386cf8762437223cd1fb1e090dce28e8f0a86bf181c2d0844706be03442cb84791b4633b49418b9707f60dcc23b869f261d11e628c86070b42111c23c9283172e11dc34f8161253a13c223cc47919dd165e6da8cf5081e0fec4e0435fa5ee0d7c28c85971a6a194e08793288b2f4bdc6a38479a91e4c5c0a4439b8042111c078839b23f611e46da851908c61edc3be964d1b460e7425b8dbc88f303c402f84790ca6165a350c6371dd9194e223947c8b2f47ec7848ec70b2e384c324d02d04e61c6c2f8c7672929165e8fd8c71004a105405a803b218601a41179443254e11ee1ce96df134111e68fd87b70f6a11e47648f790efa00948fd8b8908f6595492e81471c361df41d184b7849a1ab41b6447b88f6386225ac3b1049a2aea23dcf8104d6099492e9691028e0e74126834106c511e63da8f791e123b1c8168b891c250e6e010844701e20e6c23c947d01a211e43dc901508f651e4676447b88f60fec67b447b8f72405428c814919de103c2f8447999ea36a41fd8149202a1ee4b21439b81e24bdc1af85190736523ca138d4a873703c497b87b9202a0e6ca3c8d3487371ee480a81491a8d0d7e7638d4507f6052480a87b906b7399c785402181e20d7c010835b13e236a420a83f7074a060423d435b8b2e484214bc457273603e601280b501f100861af80f1096a03442ef83f70c0e192428c933b0f6e1ed43dc87930f3a40541e683cb0a6214f423c829719da2e8401880212a2e016433e855104361fc4776858f0d4212dc4d48fe913a10a5e1fb933b0f6e1e4c1e583cd0f72405430380d10bbe3e5c1cd8b5b19d2115c14b8cfd074626e41ad900d12ea26ba324ccf529de36a225ac0f1096a27c469d85d7821e) (ReplayFast.packedGroup 6 0xf7c04780209113009405a844121ad1f4e5c08d69223a342a047c61d011d1cfe9718f810a264ddc1be821101ee0634998873e811f023c3e9888d111218148b88dec911b1f4c047888929de3932444c889011d222e2d382652129213e4278f96911301dc01883b90bc24842047c08f1a36481473a46b781824bc2047c6b7011e1104444408f8182009404782651113518c7a546b79aca502435b4883aac2089437e874b041122061ef887f80f20082326c07907be008438981170fa621fc018888111063924268815b0c99220e9ee87b9202a5782440d4cf1e1d21fe08b8d1702da1344a678d4b0c963532427c84f0df921f613285a705864ef243dc2650b4e0b0c84a47138e261f4c68294ef1c011c4e0d487d31a8e21ec0d48713187e30ec2c693dc90f701d422384b308c121e6332858c90d70a04b4c8f6b0bf90d6e8a9835a870b2fac04f851503e207ac1c28415022921a670581491a1d215e23185171a992156ad88eec9027300468246898bbe1a223f2cc0129de35123e2d0112362464c46d44e98d5e13a487646cf8c563802352c51522711a261fd86888b0f0fec9ee87b51ef245ec2c38ec68d030fec9ee87b51ef240b470b84291c61194e1d885d7136518961fb83fb1a0913ee3fd8d348207040c2ce882a892b37748fd8cf6843f378c10f8cfa82071abca72886880cb115c414402181e2008408182dd00ca36dc8008cf72a76194a07ec625091603f21e0c4570781019630e953b00be0fdc2ef960b00ca194c3db877d0f260f34298846b092a361c21e85a10c0e10542e98d8b0d3e0e8427d82330b2a0ccc0af93e3151913ee0668812892b115c4c583c18b42181c9cd83c088d733e46748b5b07810b76081802101e20b7430e846b092a36dc8008cf688d71874235805f1b6e13ec28a851d0c9310dc2cc84892002103ca0d806d0a62150c2a590df0a121a7c2dc902b0f7a1fec67e44fba002506c298967d04a213ec1b3941f19d113eea0f8cec88d736ec800941f19f50b760818ddd0042040c340846b05ba03c402f864909f6536c5d5860d087a025422c904b0d3b4ecc408446b88d6378a340c2dd020600846ee843d1bbe1c745b896011b550b7616e81031bba008408194db1b6d13eea6d8da288d7536c6dd42dd8206361416e81031bbe0d9c6d542dd82060b745b883f7088e025c3de8767082a14c414e80f10762175ca40821b15d60ccc17882f72c72164216ec447012e1ee480a8f9719ed087e8fd8dba8207008407a82dc81f31a946a440f580be03c407a861d01f24ac410f810307f611ac340410389b205d4958809518f2351c01294870f8a08f4081940a843f4ac4078843f09f6087c95a8d4689f7096c2238e551d9233240c291b7073a1c54a4f81f328ce09ac83640f981e203d402f861d256213ec63c8e1501f2351a27dd4ef1d92385410f84b9aaae40e210fc0311caa51dc86887e681eb03c407a869d097213ec30392b11a8e4b2410f8ec889f7181c95883fb006e111c960810f28ee395499186fb030613ec7ea9546843f09341ce815f0d9d03d607a821f09734ac4786421f80be4ac425a8e1481f3105407c40f581e2017c42b80f5087e087c87492b51a1d087e10f92c91a1903d607a829781b638da07ac05f0b42181c25c851d01ea105414b8e3a81eb2e1c07a8d0c8973181c2d083f7087e582c3db879307960f3423b85310ba61ad41d885d705ee12e420a8aea89731f944da89b30a0612e44fb47e580be323406784b58b42181c07a8457273511ee1fa92f285bb12d401087e5256203c416e8855092a10fc6a392b510ba3b2216ec0f110aa279416e92b1087e11ec43592b51c0121ae1b38ec888f721ac1b38d0485bb2154223825108f600a4a68848927b60fd429882dc88f703c442a89e500be38546a380250076105405a806b00d2510c08c8c7908f6441242ad2b11e1d1f9630e84b5804203c425a87e510aa220421f887910fe192495a86fe90f300dc1fd92c121f240543dc846510c605d428a84d9100a3c32431d2b11cad2156078843f10aa4ad442b8d6c90ab03c425a88550e3a3ba242ac0650a3a3d6a3f2c7e50041204e1d889b28fcb12d443c87e51026017c9648267012a10fc958860d16de169c1cd85d90a821164906481381e2204c958826510aa0094b6a9555028e175c3248eed1c921474664818527f52156324886a90274ac46a592c925620094431826524ba55540a38e591e2e33240c2851d16791f9642a80f1087e1f9438e85a704ca2dc429885db10fa34f23f2cfbd00cb0fdc01b96872c1601940c387b70f6a1e4c7bc879d07960f347c093770a6e08443f288130aa521e625a80f110ae4bdc1fd803721f240543dc86819cce3c4225ac4b501e221e443d888106ce1a0443f90011e191a0637f83fb00621a0237fd2b11d951a06af086ff0d0122069588f1290ff4ac46a4487ba562385a43cd0e91c6d1a0611294808baf0e741d08eec896b03c42eb888301e222042eb82650b4e10fc02f84b507ea534434094a110fa11645eb85db27662112340c3f529a2175c4408d46896b099421f86812592400420a94a11c02386c1d084b48d031a048b8887a8d0309942d3843f10d611943db877d073a0ec443f869f0bb2176c2a3857b05ee2baa2ebc88101e20fec01888790bae1a0428e8885a5623c42440c0f110ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300444b413d82e203147e040eb81a601e41ef802101d6023c0dc8171022e00a409e925d1a1d04f604780d300f20f7c01080eb02e23f04062811700524974a778e0a81d7023c0b89029049606e408b80290876111c07584610f6e1f1468940eb811e05c47e080c529de16cc0b6838681a701e41ef802101a6023c01b8171018a09849a0808b084e004c69040d383ee06a4047812501a603ac13c813d0646161c773432387c63b348e2835b0f2104f6191813c84f303ac06981f7011e05c4814824b06fa1cb40d4803700ea0ee413c93dd0f6a2f64173887886fb03ac06985df0646315462883be8647177c13cc1a900ea0846259885483ff0d2c43a40eb87ba034e0fb808f02e2034c07581b9205234ec12581ff1a82219c9ee41ff888e177c217845f0f6e1ed47bc879d1f024b8c289837d042209e43af87f30d5e05b47fb8cb281d707dc075813d8c3a3b1a075c08f02e21abc30e816d1a6a030425d40d3811e05c41919029049606e4014843b088e07dc23087b51ef24b8c0c1813d0f3a4ddc07b85130f7a1d9c3db874b0e421efc01b934504de09b429f8075077207fc5c080d301d507fe04781712052092c0ff40d381a6488c8d04323888e07dc23087b51ef24b8c0c1808f08521f9401280c106464272214c1f704a207fe22384610f6e404401b853f0ca107de047817103fe07dc1ee92651dd10f760d4808f024a00dc29f81490df60d6e7bc879d0e7d07de0ff844703ee0d6c76594f51dc90d6e34486051d8d07de0ff81f7012a0f74340835b1e250f760ff808f02e21bfa0ffc1f7011e05c40ff802903720f7401b92650a7e35ca0ffc08f085207fc8c78ee8885307dc01b84290a7e3d52214c037012a023c8c7853f0e2635a20fbc08f02e207dc21480292052092c92e8ee925ea220a214c1f70bbe023c0b884290dfe1fdc1ad8f068fef3c343aad15323891bfe92e801317fe09ac7c095810e2d10a60fb86ff1d9610a477246ff83ee3b8c344c04f0c990f7692e8d3e83ef023c0fb81b9005205c492e8d6c83ef07dc21284411ada023c0b8844708c21ed47bc92e3030604fc191c017270d07de047817122e607dc6b6860724ba0e6c009853117fe0f34135900283ff34ec3268d3e83ef35243268d44811f0f7c43f81f7225e023a0fbc1f71c9e1bc4047843f07be03c40bb8c05011e4ac40ff83dd0b6607dc16641ff864600dc06b83dd00ee07dc22383b90dfe1a243aa8ecd08c251443db81fd801a07f40ff937a8eab18741ee46898dfe07dc3448ec88dff023c1ef80f1224207dc1ee861d1a690f761ee86f1835222021eec3df01e2023c1ee8fc3078e07dc37f911b1f864484b36464f8bc24f721eec3df07ba03c231ed6d91c1515fe05b93d087bb023c0bb843f180a07dc774808f02ee07dc31e8ec886474ac404741f787be21fc04792b10afd03ae33286e90de207dc2a987f90eea088c10482b10a620c8c07583dc8aff53bc2bf85b3011e448414e864f1026036c6a3464f8eaa351a2bfc08f0afe193c1e38863011e1fdc327457f811e193c014843f0fee035c0a9857f224235b23fbd11b22420a74b3647cb82a62602327c64f011e4484a778d6c8c9f023ca7c808f02ee448432788970c7b023c90890210c79193e047826502ee497400985a71ac518f692e801304ca169cb019604811f01e41ef8021011e224c04791830c7a193c72694ef1a31193e327808e8e5b103c77396471ecd193e06b844702a611843db87212c2203b22bfc225029209342bf408f811e18f47824647818200949788f068a9f1f0c00982670a9d18f603c83df004218f48c186468c7b01e41ef8021011e3954323872d011e44fc0aa80d709a20ee43fb803104c245c43e5864f1c3218f470b464f818a0554268864f04b61abc447c98f0f0a26623fbc15501ae134414e8401077235245b7863d1a964474682803704c21f2e14085ad23111cd61a096908e5b191c133844100f20f7c01080c528451a2e28c80f08cf305b41268675049a4652323c08f00f20f7c01086470d163b24727867902aa0e1e2078757091a0bdc1c38a37016e020c705825b156519e60aa84d10cf11a2e323807907be0084047888f23f6111c724868b2b6e3802345c3b9006e1fda323c07907be0084047868b0e6a1cb406086470f951cb644a872d29de33fa3e5d5b71bd11cd6345807907be008404787cb0e6a224c44c872d816e0e1a32dc2f7091a196c3964387881e0e1c3ab4899a9de343239ac4470e6a56dc0aa84d11c2e118435787b70faa13b428b8e1a8e6b111c230889707721edc3dc8735202a46fc5b4814903060d046a4882d0c7a352a44bd4ef1a0915fe2bf86fc8d1701e41ef80210d16111c23087b50f3a3de401b853f03521cfa44ad4ef1a2d1f2e03c83df00424814447468b80f20f7c01087cb0d16224e06086468d17224c2cd868b0dfa2252345c59b006e14fc22383b90e6a14ac5b4868b0b3e1bec44ad5611ad9166e0aa84d1006e14fc22383b90b35224e01b844707721fde2d382652155167e7bc879d1f02144c13685290aa61fcc2cf47cb80f20f7c010808f0fee009406092f10f95193e3278f148fef19343e5c15509a200dc29f844707723c342cdc461268a1edc3da826d0faa1cd4295879d237e166c28993770aa61fdc3e5940d26e9223e97b864c911b10ecb40408f80f2) (q (ReplayFast.packedGroup 6 0x26ac7bc802723f601d402c83b90b5a56fc5c786051cf207fc8d0811b21121084b2994348c0b134492780d706825a6a0ffc4dd03fd167e2098027286a0f5c26485692d61166e0f9833c8b2f093cb0a40f580b236ac02c80f51ba912561cf836c81eb023c07a80591b6e10c6027849481eb023c07a83f500b2111c2188db704a214ae28b84630f6e504c46d82d18a620b42218c0591bc110a6134899681eb111c23087b51ef21e741ef80210352177c2cd873e811f03d40478d64879f1a4c373435b8b4210e42a48b9707aa1a7c23b816b09e10b7621c8549172e434c1ea408f81ea023ca2384470851023e07a808f00b202540658cef19f210e42a4860705ba0fd41ea848d08450b7602c8cef0c0e02540658af0853f046c94140f581ea0a7c0a38808853f03d41fd808f00b2025406585df088e0f7c14f82111dca3b1c167824b05b90a7e1fd8447042210c42398075096508461fd844728a21fec91587b5053e4e4207ac08f00b2025406580f51bae181c2cb418b87f600dc22383b92ac2089437e86fb27923de43ce835b0136505c9b0818b0a5609b4294859f0aa61854acb40f587be00840d480750bbe12cc3fd408f888e023c0a380f504220f3c04780f50422051c22382570102161e38487b7085357fc23140f5828e20241fd80750bbe01641ef8021035203d216ec07d2ba6407c38486a501e1023e02c80950196023c16e43cf870a34ea16ec059088e084416e8d3b2de60e163e48eec85bb016404a80cb1aca095c2d9816b04d225e2108c05919ed050608d83d4811f0f7c1fd808f0352008412e95d2811f0fec22383df01e2023c1fd80750bbe016407ad4ef01e9023e12e808f267d03d61088da881a7095c915408fa03e1c24352405980f20f7c02c808e81335a8495c405980b201e41ef81770041023e010808f225a0162047c05900f20f7c04791210041023e04783f707f6351c1fa94d100b1023e02c807907be0504047912105b9023e0a0808f00f20f7c2148059011e02640a08604813303d404c80d30c7a050407a8099011e0f7c37880f1022e1b3c70640d380b2034c88d88808283023c02c814107be4484078815f02ea0094a43824b288a175c1c2414182820f7c43f809901ea0164047817509b210fc22381171c02148c28581f788ee4d7a07ac05903ee448407a807907be0b720fbc0f5011e01e41ef81f705ba01641ef81170b0d07de1e780f5011e01e41ef81f70853045c16e43cf81ea0f7c03c8059079e446c16e43cf81a6400402c4385a24205d420a93f681eb01641ef8385224203d21c2c059011e0f7c1c2811701e90e161c281f70132016421f808f09b205d403c83df0042148c285850f08ee120c02c86b3011e136421f85a1086a50140ba844704ca4974009935f29aa2f5c2fa83cb9fe645da0fbc09900b2023c0ba84d9087e01e41ef81f708ee142c291802083ef07dc70b91d710d10e1602c90010283016404781751f82136421f814100ca033a0a0c0590852023a04cc3df00b2023c04a81410b0e01640478175028257dc03c83df00420e1402c808f09b210fc0a085a1086a0f3c01b940502ea111c132925d27a240dc00986c129aa060c0e885f50132142c1cd871508ee1e4c1e58c4124150f3e1e7814100b2023c04a860587be161e26c845910890f3e02c808f02ea0504afb85870282023c02c8037088e02540ba843f04ca0f3c06780908b0f0504047805902ea49921e7c17509b2448421f85a1086a099492e93d1206e004c36094d5030607442fa80990a164aa438a871708ee14c43c99015079e57846a340d380b2023c0ba84d901a510a60ba914e82830164047817509b2111c01b84610f6a3de404c818302820f7c03c8021087e148c85d850a870b0164047817509b20254069cfc1229a033a02cc07907be01641fd83f70042034c1c28d450c8e034c1c2805907ee0f7c03c802107f6351406096b31e1616cca2196bf0ccd0e161ef805907ea01e40108f6708521d5c32c82f701820e14b59442981a601641fd8d6481a701e41ef805900420fdc1fd80d323060f7489f80c5267a35221eec0c504b61abc130888e81a701e41ef80590042034c21483dd018200941fb92f11e1910a61ee807907be008406096b3288616cc357866687bb034c1ee805887c70fdc1fd844707c31edc42b43dd87f60fdc6a343858afa26ba069c05907ea01e41ef802101a61d5c7b3865905ee0fd47b380c10eae12148b293870ad600f41ef849f134e0f844d642798a92343a069c05907ea3d9c1fd80d30a9235b2075c5491a7d034e02c83fb1a7a034c02c83f507f652dc0b686f281a701641fa807907be00847b3875702e216cc32c82f702da1abc35e8a4080b303ac069808f00f20f7c010811702e2016409e92591c2638c431591af1c650166047807907be008408b80eb01a609e468581b9231e0164709427981a6023c03c83df0042045c07594ef1c0d03ae13c80eb01a601e41ef8021011e05c492c8117070a385c8e287950f72582c1c3c5171c750e16047837d818a05c412d816d28c109e607580d3011e01e41ef8021022e05c413c8025231e03041be8e17238a1e543dc811d070a582a1bec08f00f20f7c01081710182463c35790ac86471af44c14279811e01e41ef8021022e03ac06982790c9a385c965886884f307dc30e8e0083ef) (ReplayFast.packedGroup 6 0x4a2c13c80f0842303ac29c82b90c2a0844a2393dc8423185402c83fb2de6084403d46158d4a34ea217c3fb088e10bc80e42b989f614e407591fb0c2a0ae4772461590423b8a29cc53909f603ac1ef861501e2506ca6d85310c9258d469f464984ba4a5230ac4fb01d609e42c3d4db1dd114e680084fb81d63b2215cd36304231c243db86a081d713ec07592510e121edc15c94270a2a093c223922b07ea1c1c7bc902d04220f7c2c3853901e206fc7884539823a26ac63a832101765acc10d8235045e3edc81885388b0f494438487b71e0a14fe31b8f108a7309ac19544fb81d6084433342b98422023c787421f9e1254bc78b421181d6023c108821f2002087c928824f0e1e40ac8c3962f29b635b210fd2510e121edc127844724560fd43838f79205a0f7c27d91fb043e0ae4718860301e206fc7a842b98c6e542c07891fb004e3fc471f421f849e111c91583f524a21c3c81592750a6250d423b85390a6a56141dc870700e64e34342880f0b32478441091fb004e1c243db94271ef240b438587230ece0f7c10f80f102ba0ae4076421f849e3fc410f8e3489f7461c928848f8e121edc1f0d5ff284d087e30786e30daa0ac489a85e2842303ac04792510e1e40ac12791870422400410f94db1ae5087e5c68b8b086e111cb3585150912506c298854b0a861a02108cf4d088e494438487b72a5e3d620d5c53116f90526357889120a503ae30a80eb07be0084047814903560164a6d8ddc83574004a778251086e01645ac8b5b0912506c29185310a96150c93a90df100620142849091028e1a7c24a864882930164a77900119f503ae30a814907be008402c94ef01d5062e14881990655052604780590356062c6ec8dd71b0640b48fd871719ea40540a4418b87be00840d4808f00b2062c02786cf23f6087c8168f790f6a21da0c5c059031653bc674418b80b200dc0c5902d0a7e3de41fd87b50c6e33f20c5c0590316087a0d5c0590b6608441f08dd90356360a1f0c4470826094429580591b16111c20982510a560ee403a803707c216647cc87151ef240443da85bd0be6509a1f0c0591bcd0846a77825100b233ec67a87eb19f9034e0138413214210dc22b83d707b2123c2a18ad4811f034c108808f088e0f7c1f0858718b238041e08ecb267e1c243db84fb188e03c227dc5871c0231641e08ecb267e1c243db8c410df613ea2c3c44707be161c32880f12c424942328d2430ccd161e190858687c3084406986511d8e0f7c62c808f1c020f8462086fb0ebd1946047821101a60f8422383df0ca23c1437f872da6ce03c237fcc7518f21bea328ce1324a21c243db952f1c350f867648447230e49446a2870907c1161e8c38d0481a7084404783df0b0e536c80080d30dfe34fc328963501e11bfe207843709120f5c007900100b20f7c13c80f101a24104b1a8d0284f3316420784370912506c2a1854b0a62148c03690df100a14240a3869f00f60964abc40d3881e10dc24483d7001e506c2a1854b0a62400402c80d30ca20344820918704f1194604f840f086e1224a0d85430a964004a6d852300da437c4028509028e01ec385901510d2115c34786b881a7111c89e966b04ae034c3878515205601b42e0869f0a122fc486f45878422023c3288587013e103c77485a10c0e4a0c21c8549172e0f64009835f1c12316c22b868f0235161e04782110ca2161c8fd8f4b07be111c32892510e121edc37f80f1049e542a37fd1fb0c0638c4a978e3e8b0f084422391870b0e4942328c6ff1dc6111c396865107be1d7eb3f80f08ca3180c3288e068e7f05749e6472d888e1cb469d825d07f648aa396d33f04ba1c243db83c31dd91bfe22383df0dfe59ac39682fd01e11cb63018e2f081e095c223852b0c0638ea389cb8f02351bfe223966b2bfe034e22383fb01a5167e22b884c84230f7c010808f00b208446be8ba91b462eac2cf86fb8176491411a96b284230844378c0591b551b3e8fd86031b0d08461ef802100b253bc6c280eb8c0633da047c0eb011e40041088ec920020f7c36780f1049e193478846cf882a400401b807500b2111c1dc811d1cde494438787070ece1e0c7bc809b25c63c441358183073e0ac410d816907ca0d8c88b83411caa41ac06b960c8d131f1c55b4211811e0844075461580b236da108c059200236da075c08f0c2a08440758d3507f630fc61d85df077d03aea0d840f0a62152c2a1868901d61a961fd86228d1331641ef933f04ba1c3c815868901e2300c69e4689891210dc291806d0d03437c9394667a30e351a108c6670422351a333c4370912536ca0d840f0a62152c2a18667230e35b2333c037088e095cb35913d0a2a1c3c383806d20563de42e0809b0d3e2a44a0a461580b2177c07a8ced17422e941fd83be8b3f53bc67740f580b253bc67b408f8c2a03d40478f051dc647ec2cf8f4a8c9b1474b0a459f888e59ac28a803724a21c1c7bc809b04d61c2c391802707be330c65f9531171e0bf4078811d0b3e11dc08d81ff1ce205a49cc459f882650d4b52859e8c2b185432680f48cb3111c328d33f0e121edca978eec8c9b111ca448eec8c2b023c07a86150c8e3c4230ac61523f63d5c323c24f0c3b145cb0a46158c2a09ac7c087150e124cfa30ac41307be111c12b950b01e214acb35851524a21c1c01b8413023a))) (q (ReplayFast.packedGroup 6 0x1f246b841b787be03c489f8d64825f1a9409741ab88c20fec01b8073088e0ee43da84b30f3a0b9ca0e858c825f023c07c80971e0a04bc0db824b053a100422381ab291235320d5c60d07be08cc89f84152bca03c499587071ef23e0413592132d220b5c00c801303f206aa0dbc09500b2111c1ef807d0e0e1c247bc87b71f0209ac15e80f124f24c641fa860d053a100413192132d22006400981f9036e032468b82db05b20d1c19a83ae836f08ccaf282d703570e04a87412f825e3c1422383df1a9244fc396412f9e0a111c1ef933f0e121edc097961f01e104be99f87090b6644fc233913f07c503e635280f9081e023c14e804d012e04bc0d481ab017a0d9c0db860d250611dc0ae807b0e1a3eac239851909e20d6c34f8b8d245a2e5a239c40f0a9210e41ec80132506183405e829d009a2e046b4922d08ae0a2c421835f18c106de047812f2cfe023c05e84471ace4cfc38487b72c4a35aa0d5c08f012e03e4097829d009a06ac30691fb0a924a0c21c8d0b16be11dc91685d302ba4cac28c869f1f5906ae047809701f204bcb3f8e31267e111c38487b72c4a38d2097c3df01e247dc89f829d009a04bc0d5829d009a44fc0db8d6f06e7428488e41b790424f5438487b70c6e35d20d5cd670fa6123c99f412fa27e342c687933f0e121edc89f84472bf6118a07cc097011e111c0d581a901f204bc1fd803108e6384c1b38f092c5a1544a0b879f0f461e8438487050f7201ec02b81b708bd04be07c829d08020dcc28980bd1a8a352c0b2932b0a321c1c3868f770e8e58b42ae828b017a2dbc30682630c2e57441a08183025e070468b8395220e08c416b451386e603e414e840117ae341470c84fb84661834131828124265a6416b801900260e04b85437383520d9c70981650576386a07cc44701f20fec2398f0704ba0dcc80f40f9853a03e499f87090f6e111cb1284fb017a353227dc4472c4a386a0d5c097011e0f7c07881ab057a13ec12583fb0c1a111c2898539817e185cb0e827f003202bc05581310326492a289ce131c36145c80e44fb87be03c4a7482bc835749ac89f94e9053a10046a28d051a922dbc41081aa812f096404b43218d3a4aa204bc07d0e0e3de404b83df01e2023c27d94db064206b493c92e30306351ca6d8233082a01f438687471e22395428e84d902c60e840e1810922f212a61f2962a864313eca6d809700be0f7c078808f088e0c84289901f0a3a12a41e08e1a8953536c2548e1a8a27017c1fd862506ce17246a54321817a0c8227dc07d0e121edc04b83df01e2023c22384fb2002144c0d695408a27103c21b84892836150c2a58531200201f4387902b00be111c29c901f0a2a01b486f85090d3e154c2898d0d1ada115c5b685be8aa71c2c80a87070f3a00c431c453987f610dc03e941b0a62150c2a590010e121edc02f83df01e2111c28996251a262e4c2cf451380fa1c243db870f20560f7c078844710a2589493a8d7689f701f404b83df01e21c243db84472c3d12a61b38f1685eb042421740978c460964047809707ea148c306827984c61a2204bc097011e0bd413c442f82d203ba17ac40f085d09e6047809705ea09e2233c44708ce352217ac3f5085e0bd2235c60b053a100411980272bca44da217c437053a1004291941b0912152c2a1806d07ae437c009914d0a12051c03d87071ef23e04135806d053a100484b83cf0d710bd61fd82bda27e351a04bc0970c450ae612c922a84f3111c935922a835744746a54097811e0fec04b81ab017a536c6a341aba27e536c682409787f6023c04b80bd053a10040d58b87223906ae05e81ab1add08460b493cc835702f46a38d6d01eb506c075c25d0355025e14e8401227e148c6828d0f16be10dca0d848904ba4cfc298854b0a861c3c86f8852811f025c378867f011d025e04b808f07ee4d240758059088e53bc908935f0f72405407a821100b233ec047809f10b611aa07ac08f16e20bd412582bd04f248443da879d1ef2111c1fb935f0a6e14c404b83df01d6008402c82b901ea3e04971851326ee09b4aef855285730fdc15c42f5811e48443da879d1ef21ef43b383f716e214dc04b83b905ea0af413c808f07be03ac01092110f7a1d9c22383f726be016425480bb0a7210ba254c44707ee4d7c02c80f48733086c25442bd84f2023c90887b70f260fdc07583c700b20af213cc24d04f10d5e02c8ddc84f3023c90887b50f3a3de43de876707ee2dc429b8097077209e417ac075006e3e04971851326ee0b9c136826f0cca154c07b87f90eea088c1cc82b084f3023c1ef80eb04f2008204bc24d012d0ae605d84152d66268c11a822f05ea3fa430f93c3260641c207ac47d1b05025e075809701e9084623e8356812f016404780eb07ee4d2438e821107be008415c8447012e1ef43b383f726be1c7402c842f09f602ec29cc4152d6627044c9821b0b0a172c15889c30dc2271227dd4311b0510be23e8dda8573023c07583df00421c7413cc44707ee4d7c04b82790f7a1d9c1cf82b1043611dc291811d082a5acc26483332c46076c575427988ee0fdc02c8d8b0176148c08e84152d665c1c4e0421181b6361a075d157011f03ac37884fb01d6023c10882791dce0ae42178d40857347ec77786591dcd09e6075808f042213ec1ef90011a820fec01894db1dde) (q (ReplayFast.packedGroup 6 0x3fb2247c0e1004607cc10142e1887a174c170850888cf181c21e85a1105217fc9d992aa859f181c291843d0b422f7412792511c5a1c3c1cf81690f060db434f85d30a624ecc8099004829300c492180e2826b0e7414c40e388e649443838f79049e00340108ea719520f047148f4308ce0e8c26c887502d20d048bc4031804204d469c803100e60ee40a48ec507f209649ea8f95273e1c1c385901501c61bba0a4d4db001904d601081352412357209ac00d0042536c77e41298e6e1bf2089c22305461be41b1836d0ef21a1c1a2400d8042003479b4101a20a543a006c0211dba0404006811326c61c1c7bc8f8104d605ac01b809500f201cc30385a100420ee409480cb026a093c3028e51172e1a7c0bf84ba826b0404006811326c61c1c3038f790b4207fc09a8b9723964a0a09ac0211df904a60108129022711cc0108101001a4d8c3868fab0e161c8c227816b24aa415c23e803900e616cc2ef83b9022614dc29e80ed01b2035c5fe86b1059e1eca089c101001a4d8c3838f791f0209bc38587230e1e1e0c3a8816b10360fe423e8125026a06a412780ed00120354217820304460a8c089836d06c61cac3438777068904d6080800d02d6025403c8607019a06044c0410180423b7400693630e1a3eac0b586070b4200840a48101026a38446f58b9709a20d3e34f834e826b00349b1870d1f561c1c7bb816b0c0e16840108457091e04d2080c1490202008471486070922064c3e8882d06960d1c7b7449188ae00349b1870d1f561c2c80a86070b4200842488d431d1a00c4a39449182d6123e5cb92270d3e132c1a7d4eb09dd0526080800d10360fe4096c0211ab90406080812c826b20bc728412d804204a68fd8efc820300349b1870b0e46181c2d08021049e0404094814908ae04d483886b1025a2fea0a4c47d02d64e646f5413588ae4e6c37d412982024d8c3868fab0e161c8c3838f77004204a423e8148825300849b187071eee1c2c391870d1f56093c35881291c8a1fc4832412988fa305c7344101a4aa14c440d8021026a04040948e28859f1a0c2774135984a2f72080c3f500f2181c2d08e29052a115c9cd8c0b0bfe066c0ce855d2b4e1aea006c00d00423cda006c00d02020cb409a802104ca0b3c77e41358bbe008409a8c4d1892449c69c4135804212446ae4101801a0cb401286b7004204040b691fb006e113c09a8e5123723a3209ac02108821ac4132847d0c0e4d0c8ec869f0a622c22080d1fb00423bf40108edd0042463c303847d073614c48b787990f2e1d4439286191d4d00363038021001a3b6c6e58e2725ee3bec0808d5b07f2213a080c135240a2222006c0210202123c249834f0966110401083b925ee350c7288ec5006201dc06b8225001a1bf402a810f2d023a32006c5a1001a07cc13287ee869f00841a78e05092234221a7c4412d020d3a249c48f0202181c2d080211b022edc6d38bb519e6115c2488db308722e5c913868f250618d408d448f8202008424780250d6e2224714448f804204046c08bb7176a363c94286fb23f600846d9847d01ae365c6e9851b25de433c3eb41018042123c0808493022e381468492f709223842249c021092637d468492cd09674bdc70844938882181c2d0802108ae210c9cd84db09ba0d3c97b8c651fe60e6a1a7c021069e3a042488d28869f00849668d5c820300846c0834f020112461fc8a148203008467980311b4e08946cb8161021e015438087470202374a247c0211c5200846e68135816a04d223fc185279111ce0108edc88cf00846648e688837110492c80c502e2153a196c0211b9907b619681ec87f70594a4d870f0e1a0f8e3b38747075f0e8c85a435b932628940ed8aba86af18c4310849086774b0c21a43358bae1d0474041499bea305c6f540f981421c243db870d1f56097c28c931907ea03e204ec25701021c347d5870f205602740a443018d56106a173c45910210b462f585f508690a661d889b8844f54bc6f0409d813a570a100c4d12b5d07f641281a50bf506ae2a283d4831b0e546ab412983264dba04bc2812d3a5a6202bc393053100860d580570c220082047c5171bc1016631b8de08043008402b81ab011e0a7403a803107f60ee45ec87fb0cca1ed417383be8043025c04780590402015c03a81ab00620fec1ef8097004206a402c8447077237745df8bc32a664f749a294530f6e1ed413b8275044e3de43ce92e326c203dc1808733031a04a40fe405783560f7c04b8021011e016402b833505a20af41fd862b06ad015e04b808f00b2015c100d1f71b6d015e04b80591bba06ac1fd808f053a0f7c04b80210802016402b8201066a02fc4e0840f175644746dd42d1853a1004168433580b23612168cbc5223a377a100c0590c16377a02bc1ab012e015c1fd93dd0f6e4044a2880591baa3784100847e80af025c1ef8021035600c41fd93dd0f72405402b8109088e1ed43ce93610926166402c8523097e36f412d84d2857b18340dbc2630a7106b614091fc8357023c1ef809700420164097d13f19ed025e9ea80970e121d6207cc1650d5e20ac1688cc4812f023c09780f9012e111c0db83fb035a0cec12e81ab23ee3d2a0dbc259012e06dc15e84472a150b66b128f58857b01f438487b7088e58947a741b7811e025c0db808f07be03c489f844702de) (ReplayFast.packedGroup 6 0x114c2ad970f07e61a5c86d43bd9f7240a40b880ce8427181c109432fa86604ac28b844b1c750a66a67809a8427026c220921d09ba114c2d0939b0b66027c26d8ff30736026a07dc5191a59026e04d800d1e36026c0d68299176a48fc6d3860708a616842ad88252e1e4e6c8ae92d108124a04525867d093626742c58ff304260cbc34b868d0d32452c2e880fa85330a6404d860708a616842ad8825273645749c481ad247e3b7483c821b044a2ddc6ad8d4302de497c298923b07ea47fca36859286bf287c3718a1886772a8436b8aa2813706b404d833b06bd04a626b84d50251026e006809b0676370a04dc00d01360cec1de94db1de90ef62d9809f07820ff4a08825900fa1c2c80a8e1f2ac23b4a19dc09b0533114c2d086070ab65c3c41288308253151487f409b835a026c6b2847f01360a64094802f012a4e2478283fd2822485c77141298532026c9678e2e813704a4247847f053206b41de8d0d089645741358d3d24a21c1c7bc833b013504a623f848f05320ef48ae938904d6134c1fe81291746333c91c44d39c2a51245d1412989a604a470444d39c12578419dc02d25a1050621c833b09ba050223fc47f091f30ac14c447f85320ef423f8d85005e4e248ae826b1b6e4efc1fe8717202a57846d5447f835a33da1ded23f05310d3e9688049250208b433e899c85330a640068f22853306b4247835f298206b414c848f077a115c00685a108fe145c77692510e1a3eac3038ef9244e132c0b5834e88ff115c00685a10c0e3b4c928870d1f5611fc1fa8ef505bb489c26582dc88ff4fcc92843bd8b66027c2d0860906be0ef41fe847f01e2146499581650e1a1c2491d8fab0f6e098c26943bd8b42115c30485b3013e003423f80f10a32059477a9227172e132c1de435f801a354a14cc00d0532370c79192510e121edc3859015035a003427d835f07fa5584ad88e2486bf00340d684fb1c3e49443868fab0e0e3de42d9809f0896191c8ad9113030609ac30384bd1df2181c2d08b9725061a7c1af8e5f08ee05a4b0744fb9a0e191c6ac4299835a003427d8298869f3bd41a78b9689f7003427d85391da20b2c40d4539801a14e4984825907fa003403e87090f6e1c347d58d5902d657e492a4539a822354227dc00d1da600348fb8ef4853335fc6d28dc119e247dc6d8802f089601d41fe83b71b92145c2f093de835b4d6c11e81ad17124d6c14c40ad991202b21fdc51907f50a660d6853901e2123c2d9809f001a0a6427d83c11e4513ee928870d0e8e438c0c184fa85330a640d64539a48606b2289d0b7216513ee28c9440891f00346e14299801a02f476941ada6b608f414c81ad0c0e0e6c2a392c9001a03c47698265049a0e7417b83b115610a660d685b3013e003427d848f019a0a6227dc1ad001a13ec07882590c9a3cba27dc00d0b66027c5d984fb019a003430380f1026a369214cce0301e2181c71283a3053113be1ce94a689a714c49d241ada40a4d6c0d6434388fa2c220d6c1ad047b003478d41ad89a600340d691fb0352013c2d9809f1b863bd401c8415023a148c4d5823d04b201f438787070e161d9c7bc8f770e463b4c70f8c8f1e5e397c1cf816901ae0ac48bc80e7044608741a194b32491134e0068f1b001a06b46e18f2309a6380c71292510a2e1c243db904908c512460b4849089a73b4c3238f2e835b031c0d642db85120e9c16d44bf873e12da192d3d504f60c9438544bb82e61364259c0e3147d124e23e84918cea03b2239c44104ca11cc0b8809088e7110443d412da6da12da04bc34b1fe5003604b800d0b9a008423984911dfa00840968f37259a3a9a096c00d012e4b240964491812e003492c8171006111ce04b8441001a099c56b860923be524c239448f8c1208cc20a95e509f5025e04b8491091d0d7e2a484392506103c1ec801100260d7c32a811b0d264b9a248c00d04c65a641a58609092210847ea90868923098c304904b243e2b5a04bc0211b9a123c04b94db087a1364421802117be003414e84011c224c241fc84fb1a11025e0b48259091e0034040870f0e0e1e0c7bc8f8104d6136421e860904c64aa443a8ad706821a7c04b83690ad64a5a247c031001911fe22b939b223900c6304828104c621acb4c8f6b210e31b401891e688e75a6404b828100634d4c9d5400d80620032233c67b0989038e21e82f70cba1ad428840318062038c2338021299e38a2233c0211b022ed41e040e38042038c76e432d8106261a071c43d01c60254233832d02ea11cc067925a88e7181c010852302ea5014132839b241619a43358cbb049a2b2a196c0310659119e07180310042373401296a6847b136421e852302e64cbc905850f0906122c8ec86b30c7608f41af40e38062038ca6d8607089e00842338d5d1cd23bf475383f9044a11fa233c02107cf3734167c177029310f4132925d00260762071c24d0062038c01080951d4e39a40c281a1066a0ec44c38a79019a020c50880e582be0392071c02100bb44846e640318062038c0069001029211cc01082531dfa0084291811d082a26ac16786070b4201f4926870f0e0e09ac54887511ef21e74971818308ce10ac17086b307ce17f47ea8fbf21ce07bc2e7858f10ea01721f3c037089e26ac2a8855707ce3fb43c3405d9356086c030805d091e131c26085750c36)))) (q (q (ReplayFast.packedGroup 6 0x94c01080810e1e1c243b387b7055a09ac35b865108b618dca1383fd1e4657fc05d934e8d6f50dca978f048d4b1a3434c81b71dc51a860db8e4e8d331124a4446519e9a145c328952e8d1b06dc77544719fce0c142388fd10ba519ce3398a6f165207240ed88368d1302ec29196b3023a08d4a8483ad03dd19ce36894c9033242ca1d6d6df075912ee1fe94f4865f595c41b4215836e04aa097c0b708e504ae006812f02563d047148edd04e60e7c12682ed1b9a085489091f31ab9085676e824d073e00341328369042a2afa193c3c9000a081a176c253097504ae097800d064e0bb40bb9121065e04ac1cf86731c2a3434341c24d07fa08945f482b08ce716cc04f82730ce62f1c5c394550ece1ef4a13851524160e6a339cd47098309348f9412b88923b240958d3c865f3c3c7758e392b5a35ba176c32705da38bc70a80211c3e5abc68683fd101a0cba176c683001a04bc19384c10ce6481422482ed2a5e4f74343c3fd1ac90bb63db87b50f263de48bd82ed1ac919ce13984491e0a19cca974683801a04bc19384c10a9e3b2470484490042118c76987b92d5e102469e83fd2832099456344c19e1e3bac7a68e390a2e112c01084631e5a1ee4b5790151ade0ff4ab0438383a2445a176c2ed073504ae1fe880d02550da622082650b4e0e6c2ec96910d263f7a193c5b3013e04bc0068369087a1a0c1938383178a361413980211b860e7c12694550ec61d843b3874b1ef21ef47cc93dd000a0fd42d38207040614c410d85d30b2a1acc35a833309822bca1c1c12f06d2003434183270892008433f8e151c3e093c92896d10e1e0e0c68644bba1d601f2193c44903523b247048dab04b25b44982816903ea12ec72741f582d24f5438587230e0e3ddc7bc870f0ea2035c07380ed29660f24104827b03ea0c9a342c6dd0daa0db2341cf0f1dd6377c71c824f24a2112cb1396d10e1e3cb46b783838ece04741cf945502d245e4158826b0682086c19e8013240d0da6097800d06d211241c18e091b0a38bc28b936887070e0c139867f1baa18dc339c6730f7919fe1398675a4a21c3c339c76728a90e0e2a78dab04b258521b4ceeb1bbe3d343238e3884f33b346dd8e190c8e3c22097c12f018a11ca097c2791b9a09e40068369087a58646db812f07fa0e0a13cc36904f210f414e8401195a148c13185a725521764298920b0d6609ec0b981f323990c86131832084f30da4339930904b20fd429182788ce700341b4843d1c2a0964b0a851504c61afc8b38aca86d344fc33986751b9a00341ca93d504b21c3c3838f410f063de46ae8e291e6e114488986ad02de09ac1b482630e6919d633a86731b9a4f5438787070e161d443918d5d001a09647a08f791c523cdc228911302de09ac13182d70436124a33acefd0ce7003433986750d0633dc131867e8d071124a088681abfe084233ac6751bbd19fe01083fd27ba1ee46c28dc3283210245634675a82235ba339c00d207650dc1088db686ab2adc51f835515cd06b60d686730dca1b745a84673835a2ca436c8b248983148caa284090c763fb4907849b098245221d9c409076614e2260c1d709810fae24d83ea8ccf1f7420b87c88cb329ac36c8a6e8ca3105ca5a96952c3119061cf89b68c735b1c535463588424d92312d5292301188e21593808603095418046058c621812235c41308d50c3e337830e8c3f10cc320461587fa31fa223c447209103761ef80dc8c2310f4906460984a65c22303c6430ce5181631492608bff101459142eb80ea0baa2fdc16f2d7117d68248f1a83cb3c640f28ef28bd73f541c485fc8bc3094c37745d18a2e3c8a2e7c0f11d310d665938a4d06b22c12238c39f15e511be33586970c7611c423784c48b9b3ca46e492551df10a9615285cd245e2c4a2e6cb37166a1b4c5994107820e127a2e4c179274d1686020840b1f9d155e2ab855312fe3a9a2c6ce151d22061472a44fb968613ec5a24575954e1b5436f8aa88ac326dc4eb86db13b1155e0188f428aa71474425454f9dc6145c76e4547aae63a122a2cb47168a1b5c58e4539a5024b8418e434386863bf227dc6d3168d13764dc89dd0db6278226dc9df13ba1b844dc44d394a629443698a4e83e3293450d82a3145507ae0f5968503e112d655396bd153d125e1c981a4891f299c5398a6914e111fe56c922f16921b5c58f43b38cde20ca14ccafd15ca0d4c577423d934226c41a9899e842728d45208353146506b65a38b430db62c7204dc09b278a125c57a409b872a2ba49e2403185fa1e2a006c213047a06b414c800d1aa6003414c8031013611fc1d98031013616cc04f84b5035a59b21d9c47f0b66027c25a83b288ff16cc04f84b5264e524c07890cd08fe397c6418e1e8533168404d85b3013e00c42478299035a110490e925309ae1104132864119ca004c067817724b9123e220921d08a61684304826715ae4e6c906856127010f0623b84030ead0dee0878eae8427026c220921d08a61684303855b270100c61098031001a06b46a940318532084c018809b06f600341d9ce1f1da656b477a4031801a084c14c809b0882099c8ef8531006238742e683b31de500c61e0803088ff387c72f931b1de90f0604d800d042617341e08a8b01e10f063948ef486770cec54942138c0e084c04d8441243a0f0400c888a8783) (q (ReplayFast.packedGroup 6 0x44c342810b038507067538edd074637341d8816307cd06f608f80df037a008433981c109b208141d885d7025a26e46e1928d0199081608f81bd0a3a037c0068eeb1bbe0e8c1d8816304a626e403d93cd019a0344387870d088a00ec1f141c1823e06f433980210a3a037c00681c10762175c0fb89b9019a04b46c88dc3029a115452684f310210706010851d1dd6377c73b8f2d02964fb49e6870f0e1a111422587670e8e38e4023824f075d06f606f805f023e00346cd8eb91d0a309c078824f08924da428a8557087a0ec41cf89b9157e11c406686c30daa11547b881ad164e15642b485c5241d047e06f837b087a047c13381c11d4e0e840af81bd09b205d404890370d82038c05c8ac316ba28d20decea702be4b246ae810f001a3d047348205037a3a9c0c181851c520d9c05c88371e3508163a287210fcd070608f837b04ce10f406f800d040a0cac0e084d902ea024481b86c101722b0caf48fd116ba0e8457941c18a3a4b241d0815f0416147401081bf0f7e1d240e181c10306043c68d8d53030a343405c88368417099c96486a1017200843e18f2d001e082a195c2050a3a047c1bd92c91a8e043c1d0815f03861d1439087e71caa13640ba84b2840b047c1bd8267259210f406f800d1d723a446968449076e0ff41958df900ea00bc2fc411f86f6037c08f8efd1d4e37341d082050952145426c800d195a10f414e84010796058c21e829d080252f478d9339209632b421e853123aa11dc35296c8895313640b1807b0e1a1d1c0068cad087a0a7420081c3021e0f2e6ae80bd0b4e098c95488110bb2116435993391fe5081608f8dcd01be3a9c0b1807b0e1a1d1c1d0800d1e820dec7348205038214541e5448388a24afa1e5c00d1e82373473482051d4e32b421e829d080205e440c84cb0a1e142c359848304c60f2a102cea70306061471483672b9a3c6a08fc11f02be047c006837b0d1a14741d084a905762f1421e829d080200846e193390b4e098c10292a88d4b1acc7f944a989b2377c0b1802100f63cb43868747294e070c0c18109021e35bc205825922f208cc254411f8d1a0dec14e840101be00346cd8eb91d2205a422480f1184e136403d93cd0e1214543db93dd26720fd41fe8d2d0466047c41f8ff304b210b435982e08d1b037c006868d0a3a0e8435286b702c605346c846bb8a3a061460f81be8d6f0aec6c883a102f2293435b8aed017a284c0c28d848d6f0e845268ff5057627ac0878cf68d4b377c73b93ed00421c347968747294e060c0c295cd1c711a3614e8d9b1d723a44722815700f61c243db93dd07fa34b405e8df904b207d21bdc0df0aae149432c92c90d1a4b241d08b1d1fea28143528b450d5a0dec6b246a59fc62bea350ce771ade4c6c71c468d81be14942ab8ea71d2234b407883fd08122cc232cc6590ce63bf479b8dcd26561c347d5868388fa11e2339c65901be14942ab800d0ce6112439f8dd502ce060453146739e1e377c7a6816526561c347d5847d1f69196606f8557001a366c75c8ea71d5e1946224943a8c6b09942bbc17509b210f4b6a8091206e033c36080a5108911c659486d12d2e11c21f3c17914990cae1b380b90b9e0244023817504150c1ea948c9885bf05d40af8a4c859f5a5c36586970869085628185d88417115441b80ad15da04147af82df0aee4faa0fbc3b10bae2c720e6d2e7003a1812097c0b9139904b60ae82ba82570f940a2411f8b1e16542ac867b0f9e18ec359863481bf04ac09680df195a085476e811f02e6136408b91a5032237341cf8169149a0c1c1c08975147d047e1f38e691dba32b4654839f04a6055c040870f0ece52343448d5c81bf04b421e812b001a04bc08b80df2c3236dc08f852303ee4cba06fc12b025a04bc00691a52b3a037c0db84d90b66027c0e682530042082c224881108aa3bd464896d10d12354a105d28d1e5907368f481730b66027c21e8c5b02d229bc291932f17e6298c24586b30dba196431d8a4d0a82082c954412f8b66027c096812b001a0734328829d073e0cac09782cf178a1a243418cf6825f04bc6db432b9bbe0cac73b4651825604b40e682151b56393c195c0b702ee1f2a0e6c12d02560034328839f04a60084339807d0e1e1d9c15882ad043609ac346844908b65b441fa86a101760cac4dc81cd00dd1a861fa85b3013e184c5c385a708aa4fac4b9849b107e57d2346ce771e5a055c0238455218a47ac52646738042094c1cf94371caa3bd40ab867301021c3c9b487830d0919462d9809f0d4a1a3432886a1017a316c34446a1836e34f2328c3fd27ba1edc350870902ae01ea096c12b025a045c3288f371b9a05bc0db8edd073e094c040870f0f0612da328c12b025a045c00686510d6e37546ef9431023f064c08b83f707fa370c08f8cf68d6f0034095812d0ca2064c35b94b5036e3b8c12980212da23c8c08f8d648d6f145c356816f0ccd194608b8db71e0a05ac3288ec92922406c35b4651822e36dc05e965b1a8e202477a412d825604b477e8f371cd21ac4328812f1b99194679b815b0d5a06dc76e82530e220202096c12b001a194435d812d025e3752096c651025a04bc87986bf1b2104b61cf8f4d1cee145c356815b09a204b427646bf89a2192a35dc00d0256194409781b71b551a960db8ec88ca301e487986a5073e) (ReplayFast.packedGroup 6 0x16cc7a1809f15ba1a2403e870f0e0e1c243b387b71eb2509c7888f7909c206a401c8cdf1c76147c1398f9925b61f8c1769499006a00cc2da460787963bb40008de1001a16cc7a1809f0be60cbea94832e8be73c442f3cf591e9e38ec928816b08fa1c1c3858f790e461daa2e2d5151c750cbe05d832e8b6b0dd437c45298bd2179c3b685290fea15522d1c0211b490cae8e08041080e0caa2cec66d07e1163e3a1807c87e7115c023855b21660fcc2fe83932ac908163b3880f1ef208122c5d52918c510a62c484288ad70a8c58e43e5823a148c0b99117235a3fbc84f83e48a1f09a412889968a171af44ef41078992131c236810689e705ac92a847d0b6913a60108f2487db570c2ce84e886570cacb3784a507da548a211c021200237021f6c42107d90f160b7943d07890f9eb6f8f8a86574af42108027080e339c1ed4007880a3d9c2a58029016e3f0417b8006864b05a419242df940244aa04ec16f01390b260c289f2847f08fc11c8a0b086900060008eec853f10242ad899d0b16086c2988614826b00847698127a6b655f477540019eae3d0c1648001026a049c8908f1105ca4d22093cf4300420b24093829f01960cac6e184471aa63bd412b96d0853f0a7c1bf4127824e0b267ab800125623d0c01083c70002138409a81a920020b2406585232836122420789cd1392270428f86070fc627743d4858109e60ffa164cf43026a000421b85232836122420783d706fe3d749f5897315f212742b483e91eb211242cc826904a2230c4cb88c503aa4cd2000c0011ead08ee21d80c105bd0006164823b000204d47a183e7084635c471d8f11178e3d62211c3e708464b440168e3b05ca45849a244238042354c77a86131f390f9e01096af1e5d0b26093823b800204d47a1823b07ce10ec1bf84051ece1d5c298854b046e0b2421184a984a20894ae1875304110c0e391874d0cf10b265c18d0d0eb635ba11bc485080a156c22989c7059256cc251899d046e0c0c85f96f90c45108e65e8e2f0eb63d321f3c0c1082614bc4d7423b816e103c7b3854b0845001e22a80472a520bbc9a788371ee20e3c1469031039215ac8c240019eae3d0c00083cb000e08ec065832b88122704172d5bb1e2108ee003812781b63c42003c3cb1e86000409a8de1000e10140938f59047638ea093c5ad22be09ac7db82251ae1001e6f08f5d080a25cc7ac8551008e115422493691e9e095c2cc92510e1e1c1c82a902b101e139c093907304d647ac44340019eae3d0c09a83cb0002001c000829fa6b6103471d8f5904762efc2598db68477296c10d827304ae201c298858f0aa241cc822880a800f103406d80bb269e20dca948c7505220a34ada40019046009c9ad8e3b0b42086c225807504a23d642cc82730476296c84582ab177e375400387630be6000211dc2510896165c2318bbf042b1ef414f87b4841f36dc06d8d84826b3bb47ab83cb041e0cac11d8f43026a37e417280cf25620852172cc23081a4d6c12a8eb9010a14c47b3853b1d2104d67a183cb041e0cac11d82e5019e04d20fec55b08a616b40fe42e5a562095471d83e71e2214ec25992ad05ca58ca1f3d35b1eb10f2e1bf8f42841f3d5c1e58f4306560f9c25480cf041e085610a9400841f10244e0820f0a3214944e644a989523aea259c2510a760212254cf4306560f9c9ad83cb04a212a42598519197a3c145f78e2e89670944a13967d0f6e1ef43da853b20221d9c4078e1518e6314cac244a99c723d34238c44b19b90f2e7a1823b06560f9c7ab84051ece14c43ab8471019e3ee412583cb184637e404284a91d710f2e23880cf080a3d9c298875709520f2c25984f3844a2632259d443135d12a6202855b08a6539c01889cc88e310147b3853126b611c46118df90eb63ae2238c43b05be4d6c20287571ece00a425482550a6211c428c8cbd1c5e02147a644a98082128425883f10ad6481a238c531159a59f40418f4d02c2298a1f3c0f1088e00847918cdd1e550cae11d80db110a036c7a1832b1e1a3c1474880211dea4b3ca1b8cdc87c7009496b432b9e8608ec195837f08aa011c20283ef1ece15ac01885251ae2089454e43cb9aca35bc28c837a86ff0084797437b84a259f2195c029082600ec05a96b50eae01a407884b100423c8c28c89cc84773bb47a18f572dce378466d8cdf1d760084797823b019a38ec225950b1e9e0cac788807d2da21c3c3838d710ece203c7bc935b040a3d62195c0211e5e10dc16f8d7124a20894087802f295d08ee7a180211e5e3aec6708de12dce017c06d8455008e3c443c78f590892542c7a790010bfe03449ab934f0476265a16fd0b92cde4af214fc0010ece203c62942159d220ff4696420f8d0e3c12105d0c926ad081612b859904e611444038a5b1f323ff481692db29321794107942d00660dfc8f241f78b46169414f41bd8cda19a42c541498bfe535c22a8f82824b2b443698ace823f037c08f810b024a3a9c76e83a307620522092c1bd023e037c08582050bae0ec428e81f705be0492102c1bd0a3a047c06f81c18a4a07da0dec10b023e037c74283b1073e0526132824d157d049622085a704ca08540a4410b823e037c00681bd19563d046538ea71b9a3b741d18659087a094c1d8807d02c61824387870d08e21d9c3c187470d8a0ab410e81c1024a))) (q (q (ReplayFast.packedGroup 6 0x714b598415046a16144d595710f9a07ac2648a012b4a486428282d080c34d6c006806100423cac08a912100c200846e18061022a09340318147049a01f4387878306fe1aac24a40638a464484010858f1b8501869ad811522420034134824d00c2018c1db85ad001a373c7158e6b1e3a01cc03e80d7249a00dc38591110dd9018e6e6853b21c21bda030c0df022a003489082690b5a071426c81730322047429181430022004c0318061222e280412189ab039e0a3c9dd85230cfa461407e82f68287045406f8523023a05cc26c8191038a10541f289ab032a4414b85938f003219f40834115844e030401292f101be045401d8227018241043074115844e5abc11380c1004a4bc40a1811501be089c0108f0d018209e420a852e84f3094477996511fc2263a08ac227018200949788143044e09e432c80c1004a037c0e2844b0042322c79293872d66105400b8019005a183c794821b0b0a15f408a853b04a2467413585ad2752576c124909d1ed6158213cc14304f200843528e2084f3050c22594f50286089c06083f50a5e008435e89b10d5e1ab47994227844e037c0e2832f04f2143c0a14279844e0f2c11380db001a050c13c94b51baa10960108f290ba24da213cc2270796089c06d814304f200346ef8de103ae370a13cc2270796050c11380db001a1eb401090612875089e0a1822704f236d47098f0b2076165a13cc2271b6e050c11384250be61a6413c4425844e050c1cbc02126b63bd2113c2271baa089c717814309e6109411384db00723d3412782730896008403e96150e1e1c1c3b3880f1ef233047db82ad29323e6410e83970dba00cc29445cd80423c8a279c343084b050c0108227001a4d6c70e8f251e52112c2e8966a844f10940a184f3001a361423482270f7a1d9c6ef827328aa3782279c0df0c1e10940a1935b004235fc6e2847d08963724a9787b7211a236a212c4250286136c28b82e988fa0ba226dc00d0bcd109606f82a9084a050c0108e2123a63892212c14301be0aa4010948b0b9a14ec79943438c1e037a154d35b0c1d062e26d8f328287062c060802525e2050c77f8efb18d2062c060802501be071408e8415022a55c4781860f0d521af4297839f0d19050e06f82a90c1e062c0608025038a047420a96b3270e55c42be803d02863ce465296ad0a76576c320414381be062c154860f02861af41cf86ad0d41050e15480df0316183c06f80c12d6615c408e84152356050c0a381710685050e0608025223e1084212814302da0d0e358853b0685050e04585ad02863f5482c42a99e7a0bb47a3422f838a1bec307418b9dfa3d0c27980db1b9a02ec08e84152d6655c410d822f046a062c05d90e5073e094c040870f0ece0aa413596cf067a065c0c9872e89e737341278e291e8613cc006807d0e1e1d9c7a0827328a913ce79b8f431e7e093c354807d20aa1c3420e8fab09e5081638782050e0d14ae0068f468797037c0e2832e84771edc31b413584a61cea06fc13523f604d406f83ca83af0fdca184135826a075c7744135826a40041e58685026a14ac0eb823b1046168c9ad8ddd0b2e4da42248e3c8b47145c7a5452b826a40041e5866d03ae1adc1e5866d03ae04d430180211b8a3884a458f2489b700846e28e210c8e3c92263c0211b4a3b44a458e0287031eacb8841d7879604d429580c122421af4649823b082245947b3858103ae402c26d41d788223d9c06091650b0204744d584c703ae3f14b7d81ee83af324c0eb80c11f72465c2089165091a1214ab891e316720c341c086e68a5704d480081350b46208c1e586790a56153c6d5825d2c2a38222d1c6790a56168c09a8603079619e4295825d0042380c30e8ed08cf314ac76e4669804e00846e08baf17661fac36190471b8d14ae33c813520021044301866907960944362852b1ba91b162258d848d870084295844b1afd19e609a866907964004301811d23a619e4b31821b1c5e296c9ad8f4c8cf300848008f228c471c3c20e902b0c463eba09ac6790d0a0f2c09a96af22421ade06080211e4a1af435689de8cf319e409a46a59c3a0bb629d8614826b0bb409a8ee886ab0084769413585da3b241768dab0d0a04d4176c3551e1a0d546ee835513161a141e5867326b638dc1cf82ed04e63d52339c0211e55143e0108ef486ab1a141e58355292e143c5d38ba9004236c49ad832f1b7635f43b48b7a8a1f0f2c1cf8355292e09a42878abf201205a4513435584a21a1435286b707960e7c35586bf0ce609a42878ad1157e3f8c9a9900906a91afe0108dc28d6f0f2c355853b0ded0e661cc85a08d4b0f2c35e86ab04d22b42343c16b0d5245a464b870d083a55ba342cedd0cdb19b489086851e720f2c35686868d4332c465780c1004a4e1c20a80190a5e0454346d5db15e91a1e89086bd0182277a342c66d0cf303041e591210d7a513a2c7c53b0b1d19ce291840b023a05cc33981eb21ea01ba339c40b07ca073c1348abe8cdb3cfc334c3cb1b9a0e7c89e952d05da05a43878f4104d61e0c180d08906820c021a1c6a9068519660108e1c864b11dc192462388ee139489490248c2b11f4a9c916e879700041e580c108e518262688e5e8c0f008479345b58896547a28fc21b240d0c962988324879700048fd83cb0816181c6f0811d0a4626ac0008eed001a) (ReplayFast.packedGroup 6 0x3cba193c09905bf100401082d11b8508760eb809900420b7c10e923f1c710b7e16f8d8902d60b9c72042f984be0f1216fc2df05b605ac0108e2505cf145c354866685bf008420082d11afd063601787b50f721efc7bc90150e924efc02a81c304d6063216dc40105a3114c20195b30c16156cb7c8825069d02668c1809908020b6cb328eb92cca0b4407842db85b637f40108e230a32043c201875708ee54f4950927c85b70b6c07893211c3d0b6e20082d188a600a4202860b0ab656cc1a7953110490266200809905a2008401482db045e398a16dc2db151e39ea16dc00d1ce90b4616880f1264208bc97b8f3085a300a411d8a8f1ea908be0068f2a843b388c0068e20826f37ec0068dfc81330264014843b09c221b204cc43b043a03c475c82610b5a5a6404c81372295087620085192642043c10e822f005210ec7118bdb05f108760878519043908be9fe83f50eae11dc0f4421d878207a60b084a71055075e6a3822f03ae08740f442b38c1a4cda10ec0c5043a0f74159815b018a087415984d1284a192c78a42b3a84a395a10ec17124b20df478640ad88aa011c24e80ac83d3075c117917103d20874749860d023e3a5a10ec21d005e07a4224947d0f6a1efc7bc8749277e09ac28c84e1056618341b442b382be043c0e183a11e29087610e810f02ce14643df874903860e8470d41e98892553412d81e8845f3c3c006822f004248fc77b422f83ae08bc062860b046a1abc12d82612d320b6c97c89988477114c14484092b6508be11d82b3045e3c4a159c00d1e1908ee787823b055748fc07842898c16156c22992d1069e005c14485eb104a17f421994068477075c8b8823b0553112c430423b804248fc707423582e246ba0ebc1d71b6d07d6010923f1b61075e0fa81d727a907d60fa8f0d04ba4cfc38487b707863c42117c60d023e3c5a10ec6371c3507d60068f0e83d31fac74b41d78e121edc29f418b87621af44dd411d8882169c132839b0bb214c434f937907a1019e01d83ab07ce019a083c7d925c903f61a592e681bf17042de8531083a424c1ed40c1884a4da4010906080bb0174301803280c300846e0405d80ba00cc01380df013a168202ec05d0066037c8fd860e80bb00cc80080df0066018402e800d1dda131c15480331db63b7c6d3852704be01f43118686813b15c42be905b0842548a02ec033004e037c208805d0b4215c42be905b0842456202ec05d01be00cc03091fb2002104404e824d004237243348dc4813b00cc80091fb01be1af403084111b96373c6e990e504aa1abc1cf8269220614bc55c4061882203047b3857d22c90176019900123f60174010807900fe062c04e842480bb00cc8fd80df0c1e00cc800807901be439412980810e161c8c387875100ba459410d857d204a11dc248405d8066400403c90e523f6094c040870f0f06017479c8f3d0cea09ac07e405d8066400403c80df21ca47ec12980810e1e1d9c35e82690822047401381c500c207740ed89ab00ba54c410d85710afa510c1559159013609ac21091a680c317ec51486ad0a550176019811d2e2e006406f91fb00f2104401381c51356041c33e82de806707d411780610176480c11d821d045e003403080331dda07a46d78da503ae01746d441e98066037c77680612aea02ec0e2811d082a5acc02e82350b0a153c1d68ed307ee11743db87090f264c7423b84c50cde54240f4814700f508be01980611316310411780de84770f2c030c06103eb00cc764406180c2030401292f101be018406096b30afa00cc77684152d5e07d4890852f0d7a0aa420a823a85531aac3568ee484772bdc58083f70a5907d603080c1004a4bc4019806122423b6c76f85630c29065612e858e80c300cc6d5821d03ea00cc030800d04b206520fac0331b560874019806104760fd408e85231356037c0e2804f0552382412c81a903ea050c72742a987ee3b4a11dceed001a153c12c93d52c2a3bac384823b1c0d09e626c82e680c309e410e803300c236b46bd828f889653da030c03304b24c140304279843a0fdc06f803304f20aa46d24279843a00cc1fb80df04b201f4387902b1dda183c9ad93b91da9089e30e8eec843b00cc76e4195a60a48ac08ac4491c1901863f6863c806700cc08a805d81be071408e85230d1210544d54033822a44840198db700c200cc08a91211cde01720c8c16901cd017603e8f0f0e1e1d9c70a8273055a0e7c788403380ba018408a80df00660d0c0c88195224236120cac1c5081a4484234811d0a4626ac0a18ddf1bc2093413994550ec61d843b38d910e421d2c7bc87bd02a6035c7cc8461064e03b20c8c11500ba00cc89086be8067065408a822700ba018412792510e1e1d9c3c1803302d238ec1cc839f28aa004c0c84033a4a21c1c7bc870f0ece093c01c84e10352585413c82732a2a3e6496d82ad293219d410e803306ea337ca784279a4a21c3c3c18767049e3d641cc839f28aa004c0b4819186c609ac0c8422780ba01840108e1f004207ac13986751e5d07ae0108f2c832b01841a1405d822a0174030825300fa1c3c3b38f411e8651541398e2883230d0419e4143887a148c031c17305664ce45f9920b091648da030c061072e018a07ec00d21121aac1cf834106c9018e77e806180c2003408a80df224209a4291811d0b5a)) (q (ReplayFast.packedGroup 6 0x10149f5818da1fe126c2a590c882071004081952908aa011c20293eb1e9607ac0c6849d03560b148a341eb8462063630681ea8207063410e94b5267e1c243db9155020508760c69155267e1c243db8557284d06366ec81b522aa3662081c2d51d6503f600580fd0b9a1afc081802101ea3cb207ec00b080203f4200821d031a43fc10880eb1c7108462da822704223ae413bd33f0e121edc16c421184ba01f43838f79174609ac108422781d643fa0c6c401043a361420191bd001e086487f853109122be400984370b6a00bc6ef8599169a17fc2a582270a12144428a8523028e118cb3e80c91b36092c087818c844f1a7c34985b90dce30e43fe421d9baa097403e870f20563d345bd8f4e843319bc2ce4211a37a43fc2a5840309122be400984370a4601b48a285ff079e14220d5c5490806479cad98c6681fb03f42da821923ee3d2c21b82110a2a101424491bd21fe01b40098af9228a152c2ff90c905ee1424b01869304920ad411340fd8b6a03f406482190356145410e8f4b02d201ec38487b708c20fd424491bd2672506c0368013228a152c3e385b1069618141238227856e26ba10ec5150872098c0eb8259132e122487f85c72d91075e2a98030835716d410840fd81fa47dca7085a31ea103f68fb94e1296a08446eb400b801603f469e4115881e45141ea40fd80160d5407e800b1d9103f600580fd1eba1154a9484e1080210144b993eb03ae151c08a81ab087600a47b38757234215a42b384a10d1e000416784fa822b10149f5849b12e6156422a95292bae535c08a80d1091a489c60480ac83af001c0d5ceed035618dc77541ab8f6e1c249b18daa82b7059c0ad8e44822b10e42d2922d035503f600581151c12114c07e80290876138420081d7019e10144e387572b66128425195312342151c8a5868f0d2e273c77641d7805e114c00680fd005210ec20081d7043a092c2028f670eae56cca98853108ee452c1b8826b1dda4efc7278ee90a2e1c540aa94ec843b114c014843b08023ee481481db080a3d9cad995312342152c8a5868f05ee1a6c04d41d788a603f421d8401080a271c7b395b30936152cb414115801604540eb80fd019e3ee412584e10a8e10147b385311dd259f477541d781fa033ca6e4115801604547044159a34659f208ac00b01fa056408a84051ece1d5c29884771dd6393c774815501ae2f3a08ac00b02b200bc08a80fd005210ec20083bd02e2092c2028f670a623ba47758c5b24ea08743fe8c3905cd0566aeb80fd81fa36ac704844b1c9e05641c240fd81fa36ac704800d1dd2097c11340fd81fa36ac77492911dd50456225811481fb10046d58c5b1c1216d40178a8f29ae1524008954502d649dc08d848d030603f2005c00b03ae08060108d5283af002c0eb820122e2075c00582771eba080213bc1d7001608046b7915504ee06d49488cea85b729944f48a550702298213bc4552b9a09dc6b64201880208041688d6e84030b6caeb8323230603ec22484e108c61edc3ea832f02ce390c1008e44865f03eca5b84e109d613b423b875707ea1abc00f4323827a1124202875708ee0b7607d84630f6e1f540b684f10d5e35b216dccf709c257fc32840998d5e0c8a02cc5a72bf9002e0eb809900b245c40eb809900b2002c27082db036a45541d282dd284e4a44b0d42dd8f6e1c2403d8d9a85b711242709155074a573416d82dd18ae118a173c54b228a59cc864834b15350b763db870900f6377216dc45504ef185c09d963e83d71014a6b85490946165202cc00b00b209dc8c18449005210ec95c814708061d5c23b8df903d651f213bc0590016100413b9183080a3d9c298859908920b6c357947d21aa16e216dc25b0fd63aea13bd183080a1d5c23b95d7087600a427082612572051c0bd8277048b00bc014843b19a64684b7a810f069603bc1228b6b0e3d09deaeb8eb683d7043c42f405983d64a44432902b0f7a01620f5c1eb04310876201935883d711248fb94891ead0446270943b0a2e00c2005c00b22e209dc005907506ce0ee4200821d02222f1413f81eb1b22553c4324277801604448b88dc2843b04448b88219a3ee37720f5c193015602c400b800f084210ac179814482234a44081d1f70ce5002e0f5800b08920444078947d0f6e40443ea80210d16040c6e14111a306008412d87eb1b91002e0f5800b04ba00843f58e248017008403985990892097499f87eb2c2a4c2c82a870f0e0e1c2c32285350d46138c27284e7101e3de49c6872323c2444c00583bb19361e0413a827701d2043408886ea83d710040f5821901e247dc010840f1c4232546e2802f087600a43ab91a108ee043c0b08c831cc203bc38f82612dea0d2c7bc8bd30489086601091f7230637120f5c0210ca2145c8fb8f328133075c04c82db03d6086410e82dd1d7205941a142dd85ba45c419742dd9d724cac3868fab0a321154a94840105ba3d520f5c2db03d50b76306840f03ee0b7216dc1d701323d740eb809905b61004010828b0c1612f41bb8dc285b7075c04c821d05b603c40b282e706fd0b6e7ae822f804208ba10ec21d05b50c9e13f961d003202aa16dd15503d5087620083728133075c04c821d05b6377c193816b06870b9c7ac432fa3ee378a193d1f71ea90b6e193800d00420b6c7954327864e0b6c010825d0c3a) (ReplayFast.packedGroup 6 0x34acd83c71dda047c9af8477035606dc1c88531087a115411385c3109210d426c828f0b96338ca43428f84ca544a113c1ab087a00340db8455059e025c00583c71dda047c8fc952907fa566c9af8477044e0ec423087bf0e9210047b88409093615b42ac87cf0d6a0a9428a8e85048b043c07a422782ee02dc9e885cb0a4614320dbc097001a3bac04b800b07fa4f743db85d51b5506ae0d580971dc5065e05b81968357025c00583fd078e06ac05794f48357025c005800d2b3612ea0cbc455108220da057c44b0599025e0d591710356025c0058401032e00340578021044e1f7c86693df0f6e49b401083c71b92183408540af844e03c41e381b7017e09fc13185a71506090c30b8327003207ec057842b0a46492c21e85db0a12122cb77423588923d62113c4552a520b120cbc00b0042065c795802110de370a0cbc401001606ac0cb82271bba057496782319eaa0aec7ab4227836a21bc02392d11bbd065e1138673044e03c41b983fd10de065a113c22722aa3ada113c86f07fa08c402382271b3602fc9a7826b1696301a113c2271bbd08c6b2d8d9a844f0a2c834860b07e506ae00581ab044e0f1c306811f1c75089e0058097044e06ac11883fd1f3e38da118c261046237e20d5c00b005e112c0d54231887e05dc9a0422780160ff49848d850016089c11842178c1a085a118c02100160ff4118823517622eb41df4235801610041478dde8463592c6ee40fd9e9a00347a54097812e45c411880fd004248fc70f4231848a03f404b800b07fa10041188235051e084211ac021080200341fe8235051e518c73042318462002a147c55b08a6182c204829f2b660fac33d95a9069d091607e800b048a008491f8e1c848b112c1fe800d29ee3d2a07ec0fd001609140f583fd238a1e543dc95b11c810916005951901f908c61fe828e81fb38bc00580fd005e06ae03a83fd076e17e207ec44b089238ca04bc097001603f4a60800d10de3d2a07ec0fd0042025c00583fd247e372428b94a881fb025c91f8060812f06ac07e800b08020914a608f4b012e183401083c702163ca204bc2bd0c1a115401090a92b9a185c13194d30716102429c867d27d60c2411885950936025c0d1424581fa002c6ee82278c1a0f1c10bc10b1bc106ae00583fd261206ac0058dd908d212ea108c1d301e106ae00583fd2612002c0f581aa841718340858d8a83d7112425d41ab9b0600bc03a83fd076e193a0cbc0210c56371a07ec00b10de0ff43158dde801703f40058d3c82b3148c0bb8837032e011c22a838f269e10fc7b884090abe156410b9325274e19f442384c881eb051c2eb81c28017002c07e8ec88017082c00580fd03563d741aa400b801606ac07e80f503d600840ac41ebaa5203d420081491dd103d601081eb1b4a03d476b418d831a4d5a0fac40508aa10dc1ec83d70a96121c0fa41ab8356082e958800a83eb1014ad985ff041506ae07e800b03562eec1aa41ab801603f40d58d7b1c1a07d4a6d8e0a83eb00841138e028357002c07e858700423b4c6d5840104210566a6d8ed4801703f40058ee281fb03f46a380fd040203f40058401035600a48de82d123060564aeb8d6682b335a469595ed04b605620d5c40105a2100400580fd1aca07d40d58d0c83eb03f40fa91f71ad907d620080fd0016359467b8d6f080a07d428a848921fe01b429885ff04ba20ec40241f584ba585207ec00b01fa07d4122850f05e600848b88e1e85e710049588021191600a421d82612d322d840788c8305e63972122d23f03eb03f48b880fd001607d428792b10cb20084793824525ee3c92122d18301e2043c9a383f51ece1d5c0af853108ee0d0a0fac0fd001610040fa82451e1a183408f8f1086d3183408f424583ea3c1470a8f0f225e10fc12281751d22098495c801102be096c3608a2315860bc2122d12f089616348ad8f790f6a4f74748962505c907d601491bd03ea0914aeb8e30848b00a48de918306ea0da4201843b00520f5c23b95d702be09841224375805246f41ba8c832bae39ca1bac029237a0da6aeb8eb08687096c93a832fa2fe03ba0fac029237a460c7a68029237a100c7b3853104b6155cb3e40fd81fa07d419792cf0a1d0cbe200800b01fa07d47ae85cd086e0a2c305941b097a0cba16fc343267d07d607e81f5247e143a0fac1f501fa002c20082df05a203c41b4802101e240cc38487b7088e5894712436980420034795844b00420974240807c86871c243db96251e510b7e16f82810a46122421b800d0c16506c20784bd0a86152c1eb90df0026142484b86b90b52429a16fc2d10b9907d607e82df03e90cbe2a1854b0b3d0c8e21b832189b20192162c60d064103f607e8f0f058a18340858f1085ab096455b42c59b6e3c3415ac59904be41543558f10820709ac19e40fd801603f408185cd056a0b14a6d80f10042506c29882d51e623cd416cc25d02ba147440b841927990b560da812d1e650b16a7084890a4610dc20782c507ad0ad62e694db056a03c40108dc5036a371a162c27f017e003c00994c71f2210ac2168ac50a110ad62e6840105690ade0108dc4856b02fc21b827f0a461224a0d840f0a86152c03683d721be003c009914d0a123e44055934b2b8d040e07e800b020508762248f548207040c0f5c40103571154a9485ff26ae))))) (q (q (q (ReplayFast.packedGroup 6 0x340578d6f015e33dc00f802b015e343433f8d708057007c9e983f512e64fac2d9809f078e54a407e804708aa169c40884d909ae148c070802b004615649d993ad0c223fb433d817d8f8e197a0a7c5a70032012c123926729a903f60578cf708921a04057c0af01fa00840068f2c815f053c07e8097015e05f40d1844907220ff49ee87bf0e9214c4078843d00420a742d38265036e15dcb0190cd00260914a4341a3835600340108f2d07fa11240d193dc83570ff400680211b8e4f743de8767044a0934ad582b082fb03f404b817d00420ff400681ab04223c9a0d5c3fd27ba1ee480a940f01e105f60be80fd0356079407e802107fa003471187551e4d079604b80fd02fa06ac01083fd08922f1c9af847d1c3906ae01083fd001a045c05b81ab1e4e518c73141ab88920e4429881a7888221f20bec0fd015e00841fe800d1b8e563c6e040fd829e05f406280fd012e0a741fe81a7019e06ac1e68531087a169c13282c3036e15dcb0141b78b4e57720d5c00d22a638e20d3c00d02fa16d40a780fd07fa11840d1d35f0f6e11dc3c98177087a169c132925d27a20a7cb02417d829e1154a9480fd02af16cc04f869d0259053e05780c5027700346ef40c5812e09341fe80c4825b1154a94843d0b4e09942ed95450c2103f604b824d01fa025c006812d027656b4719413b801a12ec2258e38825b03f40578097053a0ff42248bc707224d7c29881eb1b0611042d382650bb6102409680cf132504b620489931c6a0e7c1ad8abb028e07847f189f881fb03f404b800d025a04ec75994b5073a0ff423087bd029b1d9c41e413b812e04b407e83fd001a3ae481785190f7a1efc3b38749073a558a096c0fd015e04b40cb800d2c3212ea096c0af001a065c6ec410588aa4d3c85980d104ca211409d969081fb0ff404b80c5a7ba1edc3a592b30f7102be04b8253015e00343ef96d0815f025c0578253001a16d4b6840af812e094c05780c5012e0ff4006807d0e121edc07e906308c903f600683fd273e11dc3778531008e115421e8523265e5b4473b8157046a0e7c09a826b081247ac8628a46815f02bc04b40e38cc619942f440c5812e0ff4057800d0b6603f4a4885e102de1c343848fab0f6e57e47ac40af87fa4f4a045c44b1a19007e00f808b015e025c005812d09b203140ba810501e200840af80e31aaa14ec0a640e381c6183451f4105880202bc045801f025a03148b8843f02ea136413092b90022003c009813f244651ac56181a716ea0c6c082933908120fc42ac8fed08ce18ea0a6c96f1ab104b6057809702fa025c057808b018a346c8b88d2d1ade34346b8811d829a06aa062c021015e025c0a7808b012e33dc6968d6f025a35c200fc0971aca007c057809708020314010823b1aa50316062808b015e025c0059171023a16d423e82dc823b002c04b80af01160314696816d0a32183423e811c818b007c04580af012e100406280211aa208ec67a8d2b1ad204b46b540c5803e022c057809700161004062817d8042053e91f8d52818b03140a78cf702b716d49b3414f99d634c40b7807b0e121edc33840c580420f1c6968519018a003422b84431052132c91f8cf105f23552062cd2d054a571469681670042354c13f961d03f6185c1a3834b04c6534c69695292b9a18940cd80c507ea183411682d727d20ce4292836f0b29031628c845f044e1eda00fc097011602bc005814f1aca05f48b88021003e0aacade8bed1a35007e062815b003e359407d94b70d5e13b47d587bb27ae34320a7c17d04c245c40ad83b7001a06dc00685b5088203eca5b8d2d034633fc03a82b3029d068e22080fb1a5a52dc3068077001a16d43c6417d82b605f40d180c9034225dc6968d1b030a34320d1c3c702b6068c2218021051e0fd4162806509960b34172943f03c90b961fa802101f650fc17c8cf0859b0fd4a1f86cc858b34b4152cd6f036a35b2147ccf70fda35b20d1c00d0c2e0a3c1fa86132b9a4fac1c5849d03450a3e11387b71aca03ecae2845e844f1c2403d8cf6818b056c0db828f018a347c6888bed1a61031607d80c50b321edc3ea90110d5e089c278428f9a3a34bc6b98d0f035635d20adc15b1a56053468c41d9a4260b040ec41b79a5634646b48d0b1ad606ae1d086ba818b03eca13408b811602bc89780af012e002c062818f19ed041e12d862c818b002c04b80af018a35b400580af078e183408582e4818b03141478cf8818b4c2415e8d6c811706dc0d580af012e002c0838171054a359c12d853b018a0f1c13091af011602446b4800f00261084213956724ea090c1fa83f703ca1ff413583ef0f5e53ea152c1711ada46bc6b7859904b6470a083cd651ada05b468d86af08fa13440834227879216e20dbc09719ee06ac04b800b015e063c6b641ab815e106c057809700160f1c113800b012e02bc1e382a50016025c057800d02de35bc0db82bd03550a96306810b1ad50a3e1e382278c1a042c67e41b780f61c243db86372b7506ae9848cf6815f34f404bc00b078e025c0d580af1dd214ec1c841ab835606dc113809700160a3c06783fd00420a942048ed2854b194c742428f87fa0034acd83c71dda047c9af8477072214c421e81770b860a3c2e593d1290e0a7e81b80132c060e0c997428f82ee0a3a113c09700423b4c00583fd012e) (q (ReplayFast.packedGroup 6 0x3ae2094c105003e002c015913d0e121edca13870f20564dc43b38225291a1b8c2e240c1844a52341ca80c0820b04a404b802b003e002c89e870f0ece0a748f6948d04d64d3c06890b3072a10144b9804708aa3d742d9829d2872066430786d1000206b48e9856921fe3d3204bc01f0a1e007c6db802b003e002c89e87090f6e1c1c7bc809702860fd4082801f001600ac0a08f0e82874e8c70a4141a27a1c1c7bc917b1c29025e0a0801f012e4b3c6dd40978056007c00582570282050c04b922a82874b3ca1b41418056007c00580950b660a7410781298056166422485df003e002c2d9829d227a095c22d966b20aa1c3c1fa880f12e615442f186d5015904160a18e148183112c017915b22d6585204bc3f5287e3c3a03bd2cf1e1d00ae015867300ee536c00f802b0a1d01de00f807700564bdc28740778056007c00580211b8600343ef80c0805704a4015809729b601da04bc1050056025c00f800b0282342c67a95ff0b2d05060158097001a16d4aff943b19ed025e04b8129805635b204bc097020b575c0158076812f00ac04f8d6d00ee1154a94963f025201dc20193eb12e61154b1f85a7008e54a41ef801f0a92535c2ac8c5d094a12840a095ff21e605fc16d4077803e351a015c02b020a00a421d840507ae3d9c2a58543012e01dc00f800b013e0a740a484530ab616b43c789c71f0a20a4ad99395005a0c3c25284a3046e0dc434d857d04d64eec123824b246638dc19f93bf072a52720a4c01f001638dc112824d23363d52082c01f00ee3c3207ec455047d025e03b802b013e007c005809708aa54a404f829d1e1a1014003843b00523d9c4b993eb07ae150c2a585670ad20c3c86584a1094a1a3c000846f0aae13ea04bcf0d005207d203bc02b00ee007c005800d2bae025a062c01f1c29025e70a84c11e1d01de015809f2a52115442280770056575c0cb800d018a03f43b387bd012d03f600f800b053a041413582af23de0e7474b40c5803e0894005402b803e002c01580c51bba094c03e87071ef245ec5d1826b053a3d54229855b0b5a469c84440c5818a03f400684c11bbd03f6a6d800d089602bc7a6951d287503166db800d1e1e02be0178f990e6e1c5204bc01f286e02ba015c01f005600347868f5d1c6d00ae00f800b053a025c062821d00560fd407e80cb0c1e10a207ed3eb08aa54a400f809f1e1a03ee2ff818c80570a740158ef1080a361c2c4826912e62b1c1128571150d031604b809f003e002c06280fb003e536c70a40fb87ea169c00f800b013e0a74a948455029225cc40894370ab2135c9d990df1cde1844907856d1b6e0fd403e87090f6e118c28a8fed02f9031606285b505723612062c29d2a520524a1b8e6f245636da04bc097003e002c6ee821d053a094c03e87090f6e118c2d180ad8c1e000204bc01f0016027c04b83f501f602b46c294d708ee096403e870f0e161d443918225092102b6547800f04321524aa280130872535c2d3809f003e002c22a80ad244e176c12580c51bbe01f438787670f0603f47a9812d873e523207ec09f02823d6487984be818b169c22a9227013e02b423b801f001603f46ea84cb08aa023ca1387b70faa031427540fd8b4e489c04f807d0e1e1d9c08d848d02821a6c17b817f21e6092484d821281f7007c6db93d5003e50dc38487b7015f087ca13801f2076007c78840978b4e025c2a49545003e002c0578d852c321014547800f0432535c23b8455244e37542658455011e30c4062c14121e502be127807d0e121edc2308465046a145ca5a40ad8caa10e422a93eb244e1a3c2368c0909bd025e00f800b1b6e094ca1b922a8057525c789845b1b71007e01080971aa603142048f8508a602bc00f843f015a025c2d688290286494c26b8715239a40441258d71277200aa00fc021012e354c01580c5003e02b42048142803f007c04b80fd0e2902be05780971ac902be05780c5025a02b407d844b08c61ed47bc83f50287114c2d692d10ab63e1401693bf027f09aca3f40c5812e03146b7412da9b202b207ec709227a33da07dc0972bfd00ae01580971ad902b60158097015a007a057c201012f025cad680ae81c337e428e8e3a815f025c5fa802b015e025a062c0fb003e03840628b83096503ee015801f053a036c0628d0c81c300ac0628d6c815f0a7414b40ad853a036c686402b815e00846a9802b001a02bc6b74077a76604b2015c077005602b400f829d01c2033c2d38265058615dc8e6862105ee09344c740e188aa54a403b8157005502b6070802b00ee05dc00f829d088216cc04f800d0b4e099492e8013048e2ffc1c4829b24320c640a19603236901de0578d65003e00ac05780fd00ee03eca1387bd0ece0a7406780af05862ffc13594951a5901de015801f01fa563c1fa829d015e00342d38265015a01dc0b8925d206e004c1238bff068e528c1f7842b027e060c0a787b51ef24b6c686407784ca112422080af029e1edca5b8d1b02da01dc20f414f815e0f8207ec0af01c203eca1387b70faa02bc0b680fb08aa00ac42284cb2a9503860cb802a815b09940a7402b801a02bc6b780af19ee007c01580af015a03840b1839d026a09cc68640e1815e34b2056c0e1003e0a7401580d108aa4f4c1fa93eb1022136405640e1815e33dc224802b015e35949b38d2c8057) (ReplayFast.packedGroup 6 0x8404e8021003e097c2cc90550d563ca2015c01f005a00ac010800700ba4adc6e0402b803e00b400380f1004200ac6e08085013b47ec792408580420284387902b0f823ca2015c02d003e03c4010800700563b441ce91fb004200ac7688273190e3c9412a808508f64c3204bd1fb000d00b600391fb005a001c00f80f1011744fc02e402d8116007c010802d1dae388c2388f30805b00840458519003e001c04b8ed51c42509c13987b70f7a1ed438487210ece3de496d8f99005a000c9958dc502c210448cb847701d204240d7905d04360aba04bc0970a3210ec00390b90a62096cb3e409788920084045801f012e380ca868d7e812f022c00f8519284e1edc384933f004236945d682510fd60852045c08b003e001c0108e232c6e4adc6e3408b803e00ac01084490a3250ec6e140778042387a015d2b7000d007e00391fb0182001c8fd8097000e47ec28c80770056007c10e943a80ef001c03b91fb012d01de00391fb0056007c00380772d6a377203bc02b0a32022c04e80cd00ee0702045c00723f6022c060c02b003e3d2a045c00723f6022c04bc02b003e3ada045c007011602f40ad408b800e0304015801f086100ae00380412cb2017200fc01f0b6a00ac045854708c61edc808809d019a3b8c04b8eea813b0cac00340978b66001c2038f6700ee14c4b1880008117025c7a6809d000e101c020823320ba03ac045409d812e001c0608dd4812f025c04e8eb9018b09740054097a522025a060c40701863d9cb378756813b001c19580c31bbd025e04b80070656030c6cd4097803e16d4a3e87b72022001c0208407065608cc061905d011614c4b188de081170104203918a8017526c38487b70a32118c20b84190015007e0158007017a5ad4acd801f1b563bac00380bd0a8e118c3db85b3000240443e0402b800e0a740158097053a022c2d98007080e3d9c03b85310002154c1bd408b80560a74003808b012f0334195408b805616d414e85b3000e101c7b387570a6211dc03b80010aa63d34a0986a92a5e092c3db90290faa4df203bc007080e1d5c7b38041013a159c82e84a52aa500ae14e85b3000e010422a96b5003e000401584492c3252d475c825707f500ae2d9829d003e00042a984630f6e1c2489e80072d6a00ac6ea401f800e101c4b980f3008215c400f402b84aa001cb5a961b053a101c4b980f30b66010401587eb2cfa000429885712a4d00ae00396b51bbd007e2b395268017001c013949b02ca4e0a003c01f00ee351c003807727fe002a003c00b000e01dc967808a8017008403b8d53000e2eec03b95ff0181001e04b800702d200ac07d80c5003e002c003825700ee4a4c29890ff2bfd03ee03b8d6e818b01dcae280c1803e002c015966b000f001c04bc0770401001e003809700ee33da04bc029237a01dcaff8077011604146b2400780ee001c67b408f84aa04a203bc0c100ee00846e1808f00ee025c20784532b663e140478077012e1e3c01684530ab60304062801f001600ac5e08d852df20944112813f1889031601080c100ee023c04b8f5d1b85023e03b808f0182586400f800b005636146ef802f04e60944112919c811f023c01080c100ee370a047c077012e023c060840527d654a422a8bc101f5023e06280770182023c6ea40c580ee0304b0c84630f6e404403b80c1003e002c0158ddf1baa1664128918d1bc101de00f802102823bd4204814100ee050c2ad845325a23e1401680c5003e002c0158251044a311413595a28287050403b802b003e002c70a8f0f005e09cc0a4414180ee050422392b1081e3d9c2988021003e002c0158f2304a2504c7974141a56210143ab8f670a96150c21d802900ee007c005829d0282156c229878f138e539c1f595b3005a128c11b81c50afa42fc18795310d221a5c1b8826b0056007c0058143029238ba0a1c02b003e002c0a18387029309446254143803e002c0158251044a311425a8e3a8283101403b8f670a6210ec014801f001600ac0a08251044a49d48cd8801060638ba0a0c4a91e9901de00f802102823bd4967801f004205042c5802b0b6601dc0a180b7062205620a1c01f286e3a44b0f801f0016089401582510f7a1d9c15883a31e2101de967801f00160504015829d0b66050c05b934f04d605243de8077284e40ec05641498ece007c005969f0055050e00f9437001600ac7828cdd1d21050601092b1081e001c0a0888d00be115c2078757090a3d9c2a5843b192216a431941419ece14c40108141016e045c7e081471e46007c005802b0c121bca0a0c02102821a2c79141418042007c005802b06f63cb2003c40f1ece152c2a18757256210ec014802b003e002c14e85b3008e1154a9480071ee20bbc9f58c5d2342159c25284a10d1e432c000846f0aa613ea094ccdd02ce2052082c02b003e002c23187b70faa40441f640c180f2025c060840f003e002c015825700fa1c243db870f205601e4010829d0b660414a0d85310b8216ec34f841908c63e6c21b848907ae004ca7085230a1209a430f410580420dfc00f800b0056474c79140c18056007c0058097053a04140658129227a1c2c80a87071ef21c3c3b3825702821e3c00791bd0286585406081d6828738bc8e98e3a828344f438590150e0e3de4387876704ae16d4b35948d0b6a38e48ad80c10366))) (q (ReplayFast.packedGroup 6 0x15dc727811d1dd90186139844b08c617c43de40338b2e4944127870f0e0e1d9c7bc80968063001c01692c90012112c00580610066183408581a900621cfa037d61b1ba901860428033805a001c964800b042d007e00592a28013007c019802d001a018404e80091d12418c2cb40098012086ca8a8e84801303c4003840d2c0e025403c80cd00de0424050807d0e161c8c00440a1849e3a1204ec033003e112c04e802d0c1a01e4005810b02223ad204ec033010b00b43068263255248cc16a4061803e01c2004c169001100ce00f803300be018401682651d0a09342ab85251d760ec4363407180163a42030c02d001a3a1475c82731d0a00b40038025049a03c4205800d04ca497475d83b1073e2ac455687c7066653242818ac080bf007c6cd4033803e001c01692c9001618340858da0805b017c0038033131600b471b405f80e20184225802d000e017c126935b1eaa09cc0428f56811f1ab40c54085a086017a030c00700be0a7402e802d1d6d017e02f8061000e01c49ad815d005a08c2038c02d0ce5017e0168ee900c2017c019847d0a32001c0e983f500e2030c29780070dea26a425889a480bf00b40038071004a030c02f862709d101c60168ddc80c300b40308eb6801303bc07383c9001209ea030c007227e00b4003805d1d0d00ce0058f0d005b0214003935b00c2262c016803300e2023c29d82d91c81023e016957d00c10216016803300420184003898b00e214ec16c8e248067001c0168061131601c401980f1000e0104968957d1bf900ce0058007031e00ca030c0a1000e00b4038808f010a00ec03092d11ee21544005809d1e1d0286005808f000e0a7402e8e90813b1664224802104ae001c027903302ba116c82a870f0576203c1ff90730bc61e941388834811f01c400580070b6e02160058e1480e3001c04e935b005a01c489e87071ef21c3c3b3844b2cd6095c042864d012e3d62042c007013a4d6c038808f053a021204ec02d00e2001c14e805d01e2025403c80cd04ae0a7403c839d04d2334204bc27325b606cc156408f80e200b40058007227a023c9ad8c7718e60814787408f80e200b4003829d00ba095c010800b01e2193477c407180e200b4003808f024e01a4047c00700e200b4225808f26b6025cabe8276812f001c038802d011e4d6c0c7957d1d71023e016844b011e4cfc38487b72c4a002c788408f8016001c89f8e9080e30084769802d00c2063c0788021219a03c4225873e80d71dc4796406980163b2201fc05d1d0900b601f800700d20084016806b131657aa016c00700d200b402e803f00d6262c12d853b01c259f2035c0210016001c70a83e31de900fe016800700d601c49ad8085011e025c775803f1e99025e225800700ba025ca13947d0a8e32f4259408f805a01a4035800700e24d6c04780850896001c01284630f6e1efc8088749013a5554125809727723d6204bc7b72022025a04ec0971dd60b2473b40978b32041a047c02d00d6001c038935b010a14740564085800e01747428c2309663ae2038c02d00d6112c003805d01e200847698251219a3cbc23190d5277101ae003800b18e63b2412d80211dea4d6c787876916f63c42016c069005a001c06180250c4e08cc01092c51e5900b60358007053a090406180250c4e08cc0168021192218ac1fa8f8f2cee4ad413094fd087e51ac0bd406b800e030c012862700c101a6005806b041e01ac0348021000e2efc6d58dc326b612cc6ef406b80d601a429d896f1bc101ae003913f1b3501a60058db680c3002c287405fa38e001a01fc519011d00b689f8006803f001c0058033018e007a015c25b2771007e003800b00e200ca005c085003e00343398085000e00ac01f805d00be007c016802101e20184005825701a6115c01d92510e1e1c343b3874702ba1dcc1d78f28805700b4003803f00ba03c4030800b004200ac8008e1c80c300fc016800700ba03c4062803f004201ac003402d800e007c35f85dd0042387c015c085005608bc00f402b810a00b40308021089601a401582de80d303e4003402d810a0084016843b00c2112c0038027012e1464034915907ae14c423b84630f6e096c13e4097804200ac791406ba0023b42016c44b007e007c0068007005a108a034c413000d0186003803f00ba0214078403f800e007c0068061017a00fc71b4061800e01ac030844b012e01a43964097803e001c9ad8021000e007c01f800d20023c9201fc03f010b001c035d35b003d00fe01f8061000e007c0b7807b08d61c34078868b1f56442c07c403f80c2008400380bd004e00fc70e8437082642e419283d6807f018403480f10042001c225900105bd00f620880270466182c7c686f50a86579401f803d02424a9c31d9531050a1b241a486bd24690186034802b000e021c05e801f001a4adc16880f100c20adc01082a91afd01a600f846b000d00ae8008006803f001c80080210056007c791402b800e47ec010806b003e001c01580bd00ba1a2c0788ed71e62002c0348dc68017095c005406b8042025c00f8007005602f4224805d01e201ac016950b211a097c76a406b8056001c05e805d003e1a2c034c0b5087600ec0138413217201ac0348757096215f44e6402d800e01740788da519ba3712015c01f005a181c00f802d0cb200b400f80070056) (q (ReplayFast.packedGroup 6 0x5a41804227a0661c3c38387831ef2017c0ae8f8104d601e404e830101d5081e0908015040e44fc0744207a0661c3c3c1815d01d60974ac94015846203c400a82070241023e0888113073a03ec047811c840f017410382ed00ed081e02e82ed02be0414113839d01cb1af41d8821d137500ae02e80e8802b0484078825b046614ec012805d012a067c04286ab00562004401874d2122081c1b6836503e603941a080152816551a119c05d0762175c119815f00ba025410581a114f20cb4508423382be05d40d18a34846308c4119823501f611f4061913f0dea044c0848161023a129c23c4235818644fc35e821d0a4a155c4e8423382b203f429d916f0f2e3eac23e913f0286058496981408463471c078422fa6b6039a113c2510209087e10580e8843b1aac35780f4843311ac02e421780ba039a10ac4d90869084e04a820b034225c2108c0e7190601aa107c59904e611441ce825510ba1ffca4f87630ec206248088f790f5e16f45bd92751f324a647fe8533006a53148408554841706140354205865e16fa100c60d023e03aa0fac5a704ca0b0c8e641eb82da124a0ecc26303b1079612c849083830e7c0e041bf8c6206fa0ebc5412cf506de22081b683a7182c1a741c182da12da0dfc629062d06be12c93d50e1e1c2c3a88723035710bc93f90830321068e21f82f70cae1974aa14007800e43920cfc0070669066600386b0831b001c7a2418b800e32c20bec007194905be0038bb482b7001c6e84159800e373a0abc0071951053e0038eaa8293001c65c4143800e365a0a0c0071ba504fe0038cb48277001c6564137800e1482094c0071abd049e0038f1c8243001c79f411d800e3d1a089c0071d5104460038ede8217001c7624107800e3b82082c0071db5040e0038c4e81fb001c6e540fb800e3ce207cc007194503d60038f3c81e7001c79b40f1800e3732075c0071e8503a60038ea681cf001c6ae40e1800e3bfa06ec0071df5034e0038efc819b001c74640c7800e31a2062c0071e0103060038f40815b001c6b040a1800e3cea04fc0071e9102760038edc812f001c7404085800e3ab203bc0071d4901c60038e6a80df001c736406b800e39a2034c0071c9501860038f1e80bf001c78d4041800e36fa019c007190900c60038f20805b001c6ad4021800e34a200fc0071b4d002e0038bb6801338a4003c0330082002c003851905d1001e003801f0109001e01685b3013e002402f8455003e0034018803300420c1c003841512e615649f5849b0f9e122c35a883f0cf6197c020843d0b4e176c125807d1f66028202fc041003e00b400680331f7a1eb439f400b803e00b4006800b1e1d01060188007053a017400f802d001a3ae2019c007005a007c006800900660f8c6ef4033801200b4006801f004201a2004c01f001200b40068e388063007c016800d000e01040188033017a566c7de873e8063007c004802d0b66001c01880bd227e04da020c01f005a00340038041017a0182020c01f001200b400680071b124b24706401f808201ac003801f00be02f402e84490aae4da2035c00700be02f40358f6d008101ae003805f017a00fa00fc02d0b66027c02f806b08aa001c20a803b043225cc2ac93eb09361f3c245883f003e010403780bd00ba01e440883b10bae13640b18179148d01ae016800d008201bc010806a80df001c02f80bd00ba03c420689730ab2115406e800918320104016843d00f211242d9809f1d0a4da428a85a71022184426c85c8803f002c02f804100de001c05e84491d92007c9b4406f800e017c05e805d00e1017e02084490012017c0d4803301c24da2019c009005a002c0198e0880bf0024003805f00ba37e202fc02d001600ce306811f00650106037800700be01041f18009005a4b2402e80e1004a37e471d81bf0f7a1efc3b3874924ba03d4a4081090a3d01be003805f00820f8c004802d2592382202fc007005a01045c4800900ed010604b8007082a1afc2248041053a02744b9855100ba01bc00584630f7a203c3df87490f6e1e4c3ea805f1b6e2f0c6ea8bbf02c211f48b7954b09e214f429b841d099e13343c085e30bca20e41358bf70a2501060038415005a16cc04f8097053a017435f80410432027422a897327d6156424d87cf107e19ec24586b50cbe584ca1387bd0ece017c050c29d005a10f400385a70bb60cc4a2185d7049603f490382ad0026040a04ec0091b09025e003819f005a0024005820b1af501a60038b891b8d01865c48dae8067001c05e80091c7500c6016800d000e01747444009801200cc0188061089601a423187b70f7a1ed43be87671ef251740428bed005a003466a8cd9049a5254a40816704da09bc0894085805a00347a64061805a003428c8f4c806300cc0188009005a003404280611f7a165a042c033006200242258069010a025c23187bf0e9200b40d4800d059218d473b4097805a00347de4085806604ec0164069806600c4030c02d001a3baa019c03300120184139844b292a1d9c3de82fd08c5018600480310066018422581a90a8e118c3db87d51dc61a0c7764061806600c4004800b00d23c1428c8060806700c4004808500663db2042c00908960214139839d049a5254a4f87630ec21d9c3908f790f7a3e64231800303623dca042c031001236ac01681a904ca) (ReplayFast.packedGroup 6 0x4b245c281210236034a01ac0e9006a01d4057c2ed01a501d601780af00ea039a057c29d08024b240c580ae80eb00bc0b380d302421104306810f209614c4acc4035805e47dc090802f256e03a40b381430b321abc20787571ece039c23b8531021e030a017c09d005e03a40a18273006a1d343b29494806b0e740b3824d028609cc2289495293e1d8c3b081850312061c3be8f790f5e0db41b18f9901c61a9c1718345000a00d43bc820304461be2017c0c9024201d4017821681971e1491985da80eb027413280cb08824bdc03a40cb813a050c7cc87150e961c8402e809504ca0ef410b80d3049a08940f540c9813a050cac487fd1ef245ec10b40758332050c2288075042e01ac069917b02aa107c38a40c384b60812057c415004a0984061863e8133099422090352daa024400981d9019d018e031814304e619d40754063802a030404c806302990266090952d01d5018e031809923f6039a056d00101cd018e0318099015a02bc087802f019102be00a814f015e025a064c43925160fd40d740ada3ee0266090814325220264079801500c64004a0d8531019202b432480208193103c0318079012a4004064825d267e1c3c3a880de8133018c08980fb200204a40878437081e06ba031c0d500c6103c045804f00f2025407a93d50e1e1c2c3a887230292032c08892830872096423b848d0356079417b80988293018c06a91f7024103d60a180af0115035603181430b3206a4045802f1ef6100499f870f2056097c08684510e0e3de4889952d04ea1e0c07a912302920352086c40f086e148ca0d84890a62150c2a5806d0a9a16fa06ac25d26c61c2c39190150e1e1e0c0b586af06da056406a810d032105661da935122d9018e0318143011600bc0ac81211ef602720acc0d3031e0484031c06301164d8c0a187071ef245ec0a6c2010139018e0a680d302b203cc21e852302ae04ec03183b702861144045802f00ea05a4035807b01ae1c1c7bc86e922f6444c0f9921501390566045804f0c250536069814308a2022c04a9309204609cc04e4143802a030209ed6790679049e310862f0696073208dc3b705d5022e04580e681f306341b38126811b050c0ac81b502b5016e05e82a4809b053c1b385ce807b03a4060966100bd00de126822500b60534381402d854e080c135859a802b0034090801501f201e4016800d007a43cc0bf825f009a01f4383870d1eee3eac07986af2a5646fc28a81830d7a00da026c02d00d5005600a8489007a148c21b80f900f20034207941b07ae01b42a58543002601340ab90df0a12443c13485ab2275013600a84370912103c1eb80132836150c2a580f9007a148c036829d009a437c8a68509028e1a7c12f808d0e1e1e0c14092c720d503e60788015005a103c958825b043a03cc0cc816d0fb500b60068121002a00f401680f9012a01e402e94e1001a032c12f86bd04d208744cc40f9802a103c07c800d024103e600a829d009a0b4400a803d29c200b410c80e7032a0a7402680790c160a045c78007097a097c10e808d23761c3c38381830f063de402f81ff02360dac1a0906b003a004c973854b07b500de52082f1066207b2016c02d01e2005401b840300bd00de00a843b0eae3d9c242848d00be114cad99683038a07f2016c015007a5384006802d02b203ec0b8865b02da03ec08e86bd10b100b601e8037005a0054078840f1ece14c410b84a9013900de01e8015027a03c2016c015007a538407e8015007a53840dc813d02e2103c04a83bd049604140168757090a3d9c07c817d006e113c11287e905cd057634b91a0807b00f407440df891210dc1ea92330a6206bc104809980a6268a01ec03d00f2025406f80c9001a0054073812102ba00bc087928b07ea05cc0798181013105ce21b81ae81bf03a40b9803d002a05749b1870d1f561c3c815800d02421044013825f0d5e037a0b9c015010f4004079403d83a600f407880e9002a013c1088015010e100c3ab848d0876003407981670242055c35781bf0cb61e2412d8172810f021c0744173957226c43d38a40810f03cc00681210d5e043c02f8167002a00a421d808708ee096c0f480ef0e4e1c7c3c18f7906da06cc9714087a55e005201ec0e703a603c401e800d024214942ab800d0d7a05ca01ec015232e123424284111ece00340438b85018600f20e9c015256203c20cac095089e17d20b9c19f076208745904015801a034c00a81208127095c3434015802a0bb4079404b84aa2a0200ac0150126074c904913d0e0e3ddc7bc870f0ece01e4027829d2182095c01782070276055c291805f08a6156c9688019009605cc0b4806b200e060cad1826b05260ab499291f082e7148c0b98194840f005404981d3227a1c3c3b38257005e013c07480eb251654dc1fa861304d63e14229855b2b45074e0a8820703a6063c04e41d380f2025402780c900be027409d80e908a6156c204828903a6043c9ca83050246084a103c09507f24c2404e4093802a081c14e804f25d603c421f805f25a203ac007822702ee024c125853b044a0e7c3559548844f0254067809525aa087c0d083b1033e261a103c207013a48fc02f4207802a03c404e83f9040e44bc0744207a5d2516200ac0e701a60054117820702420174113803f0b9e44f412b870f249a1e0c1358079010a)))) (q (q (ReplayFast.packedGroup 6 0x26400281a9013a0e7400983b11341004e1ce8001044a09340d4808303762a12002c2650012534c8b88a7f1712001497b8441003e02dc2bf8473032e02441b081a703ea039c0a382910afa18a43189325236615e42bd84c90a2a0084085801308fa0412010c225049a262200fc099001245c413285a71712110404b80210066093403a9101033e2ac2002c009022e03a497b8039003e00040118105073a4bdc004811701a600b40128027000a09344134025806600e40124033844a025a016c023003e002408b8077020a043c01b4025844a0412011d1710011007e00491710012045c31a401d95321b5454b401b93d6295c0298a1a802701a41658b6302090046a94803280071224069400181ce00040d48009004600ec8008e6501a6262c00181c502a2207c17d839d02be009451a816f09ea13f4283801d1021000e00480012002034c4c58b8902be00240d480012002034c4c5801302f200442d38013035205e4004900101a6262c21e8215014a029c00481a92002034c4c5843d002605e410a8455088a008c28384fd09ea02f40258477027a0d041a5802d06c61dec3bf87830f3a1c8c3a6870f00f6002c00f804101de03b430c8fed0212000c29885d30c3615442b7856d003500b600481a9017a067a009c0090352008c73280bd00a90006079816701ce008c00480bd0352000405a804b0302399400980d323f609a45114013805a03c2000c0e70352000400980f08003002401d80bd004606a4012803f00ae016406984112a4246447dc90c30b0247ec2be84b100ce00042ee92570da206b202cc3c70071015e0049669223e034c220898a807f0024444817b131659a4069401381ce03cc011847726c61c2c3918009017a012c0098181007e034c7fd83f50a5e25ea01fc02308ee002401d82f52321004e0b1816701f900460af80e700124004069898b001a4004069803f0046122c17b80bd00960154009801080970964126801e8023008c26c80550a0e00ec055898f0472051411e801100cd004e011850709b2204405481332d220cf4009804a80ab067c061403f80b6036a01cc00901a600e401f90e901a611f40738005029900e607880d3005b058403d870d1f5611f423c80ea805702bc090400582be0934112810f004e03bc1018725000a1c0402a4027821e1d3c3a887250e063dcc00180548047008c0138009001a262c069402780ae009c00480bd00ba060401c8009004600ac4c580e1056a0312015c415087a009c0a380590056094c040870d0e8e1c3c3c187510ece0e7402b8009017a01740bc84d906c6018c1a096c9005a145410d84ef0386060c084812a8073015c078402780ae03c402c8253004e00240b480810e161e54391870f0f061d444c5803900de03cc0e081eb08fa45bc0768a390a7a14dc06c87850666297c52e86a70cc255dc194406f80b20024129816901021c3c3c1870d0e8e1d9c01d80631c8e143428a802b217a060c059826b292900ae00480bd0055018e00480bd00ba1a7c0cf836c80b3002405e809c80af0024013803f9712262a013c0d30047465c0438059004e104c1eb83db0842109c078853123f6002491e8027017a00ec0118103007e0444995825d0e1e40ac0318295250e015c3d84063801202f48fd811124ea041a011c531001202f402e9251049e1c3c81580630046053c93a8112804714c4004803b00e249d409f80c90166060c065810103f257cc011813900dd032e0c18009033a01be17f806e80e3002401d818b019202cc0c180cb033a01c2065c1830012062c064803b020207e4af98023027201c617f8070819300ec148828d0201018e004803b052a438c850928707261ec202cd001001202f402e803b204a104408c97170b0221c2025c067047900be0da8060802b03a40da80c080130054004401d885a10ac098824b05c1005601780f3002a030402c804b053a007410b80e701d2400410780d28097016400e814304e645ec38d8767009603aa02cc09d00c60164065912f04c2016403180e9003a03240af825b02ea068c51140c9828603a407380c900d5032e02c91c700c503260a980d709061c543909524812b1b8c59b408382be28d40418ab080eb032c542401d80c6048400e8059805e03ca00ec441002a025400e805904ca169c53f925d012240dcb6a8013019e090c931829b0632148c03a9223265e09e40eb8fec80eb148c2d3826524ba004c53f844100ea580c9d340c3876228d202cc09904ca01640ba8177003a02540648069043e030a064c09900b205d40bb801d030a03241d8819f14f5032604a81a0818709341ce8a771fd62ac204cd2330f0a06da02cc17701d1007699380e9012a026497b817504ce110400a8095284a076400e81fb018606dc02c92332dde0a84310809b069a082c53e8a7706ba29ea061c29d08024c9c96486b50d6613dc2818507108a030c31d831b0616048c9d840c388ea126c22c409982be099c99384412742024400980990346484c1608a3e80eb18bc2d791cc80930c2418a8049076500be017806380c603c201ad1f706d100be03a802f083600d203ac121005e0f7401ac035043e06640a1845100ea39148df87390e7a1c64061915b0041030e01a802f028613849648b850226046c0664075806a087c0cc802f0286138403591bf0e721cf438c848301ce) (q (ReplayFast.packedGroup 6 0x44135813501e100460018009002206040bf8039028e092c025803b085604f41a0944b0f061c3c04080f08023000c0048011002605fc0c08039009200ea008c6ad0006013428540098006051c125804b000a022400486bd009a0e7c0088061003e009c356896312c22c9c02a805d00e20484ab580c0804f000c00286bd00ce037407d865b043a2c0a008c003000a0042001c051000610dc03d400380a201ec9588051004e000c0268523010e013c023806b1371000e025802701d601440268099000602743ab806d00e6010c1cf8abf008e076c4cb400380a2019c001409980a2019c20780d280db01b4402815709aa026204ec05100f501b60288067018e1224207806c812f025c2a286e30dba2d4a04cc4892292212408a40978a8a2ca436a8b2680d31b54588402780a2019c069843700d200949fa80268123095cb80408f892e02367ea8058810f014403380ad01a50146a6d800501e2020c069804b04a60142000c00101d102160ed802280a305a4040870b0e4640543878751044a014410481e507925782041c001011603a203fca950dc62a9202ac1c9008d013e0278054807f00fc07340338066039a008c06b002100b6335802c80f7019c06940778c52049a03ac013250d01ce126804a808b0114858407180fe012a018c013006101be9e794c9007500460378010803b007419d40118022023a037c01101c901ae008819e80134cb40044069984a0022033c0090022036a032d0410011018e859800880c3045c004405fa872002202ec8370011016e3e8800880b320b400440578022402202ac01101a101160228008809b0044307404b80220272024c2950011011e00883b080870044134403f8176002201ec0b7001100ee05880088073064c00440378146002201ac0a5001100ce05a8008806341dc004402f806600bc50686e313fd00be36a86dd13f900ae84780088043288450c89e3143e283c0d88020804711fc01186df0db21b94597402380461b743718b5480472cac36a8b2c802300240158b79001200ac8aa8010803f0664079401180561f7c14e8401004601cc008806b0182017c1dc802f003e0484069859904ba01f4387870720561dbc08684d101e500be00482bd005703a4015801100d500b6004815d00c900ae00480bd01ce008c0a5807b0e161c8c3f34025a1420022011c02301e1005e00280f0802b0024256937280230024012801500220a742008193017e0a0c09d9325298e005c00c8f68804b0024008811701e100560758009053a10040088373002a064c05f813b004a07bc01580a12a5a03ec306811f250607dc5cb84af091a1cc426e402b8012004409d829d0802064c05f803504fe049c05880ab0842003c8d0802a804b0024008813b053a10040c980bf05060ea41d3831d0086517a00ac0091506004600480150062004402680250c1a00ba012c00900620044012804d002a00b4017c039005e018401b80d3086e4aec207808d00ae06ba01bc009017a3ea4073402f801200c40088039004a013400a8367005e4ac4069853b12dd00b6a6d811e804b002401e809e802300240188011002a0a74200845526723dc4204855f00b20124016934f0172009401f860d107e00da012c009005a4d3c05c803b053a10047b8855f008e115402c83b30cfa00c4368804908124fac2ac8015267200440258037107e01540468337058e09641f48025024a2b4a025c02d0062183402540559f8a06b4012c4ff004900fe004808500aa027a01dc009053a10047b8855f008e115402c83b30cfa00c40088049045a10249f584a5002a4ce423b84890916008c2ac87cf007600fc732833e807f002415f82d3269d00ee00480d3011a0a7420080370a620f443cd905727a900c600492cf0012182c145801509b200c43e88fd51efe21ca018c009053a1004145860b097a115c01f801509b200c401d805b084e18048a18fd50aba15a42b98873033a00da02dc00906420052018c009002a12e400680310646034a01dc009002a1364032800900b60a2c30584bd08ae005426c84270c023f547df887300765bec19b805d01fe1414261405d8012109c14584d90a022a6a02dc009053a1004145860b097a115c01f85df002a13640208fc51faa21cc0ce88b5092e08b401d850109f20c7c02d805d15b62c645958a97160e190c031405d863e01745a08b0d154a2b84031c67706f208343ae881c80bb2c3c1a88a7080b70d64370835316150106b7e80410dc61b7c5924041964e1b945a7401180220022018c031023a01040a0403d86ce00c200ac00922e200f4305860d002900f62ab852501e603a4075805b01e24cac0b2870d1f5600f400681210d52426420e825f20a900f600480eb053a100401e80151ee210249f5849d023e157c2a48059006d016e097800880b3002414e8401060a0a1c312403b80121a5414e840108ae450c364855d0075015e00480bd01ce043c0264055836a0472025c009007a51a400a402f801200bc01c4015801200540904041801202f4b6e80e6807f0024184831503364a3a01dc009220e4a3a008c01106ce04fa01cc0f9001100de0de929a8067282450386d713f500b613f8008804f019400440258d1e3e9a010c6d5089a1f8409b401d803a1b8c36e8aaa803f0024090818f01b5004e22b8008800b00245c4826522e2) (ReplayFast.packedGroup 5 0x18c189862f0aca103c2a485908043000c004801d003201ec0068021004e0044a64945b279e1b443658063062a18c41ab849f0056287450f86e1142d009e0018009007a001a008c01d0012006400881dd2dda2872010c0030012007401e8007003e007400c8009004e00b40ed8020805b007400c800909a6079c24740278006007c01386610012007401f804b044208a403d800d003247a4a64945b279e1b443658063062a18c41ab849f0056290c5248a11093203dc63d402b83aa077426140278006002400e802f00f6003400c80272992516c9e786d10d96018c52783150c620d5c0ea81dd093e12aa013c01d0032002401381e703b6123a013c01d00320024527802183ba008a00fc39f00950076004801f0032011c0108009003a01040e2804f000a01ec0268029087600b2010c0030a4a008a00fc0330001007600185248033002400e8019039e00ea00cc0030012007401b804b003200fc0e5803d03a2071c01c90f303e2160c00f802100a60d7c50b402193da279c37189e8803f296452286e314a9006600c8009003a00d403d8001087600ac010804280330034028801d001200fc0e581d1279e006200ec0030012007402a803d003e003436886cb2992516c186802700ee05fa00fc01d1faa01640048055007e0074025804d28b6009c0ee8225003d0156001801d1faa012c29285572b96014402c94c9009a2b7c2b5801e80030024027800080a30024002804f010500be08f807a8003002401f8000803b0074010c05b0ada00c200ec00901060084021802703aa077400cc097003a00bc2c18018804f002401e802700960ccc1cf8a348087000c0418009009e1494002804d012d0086021804b0012011c02b81e703c20894010404380060024003803d008d00ee19c94b88033014c00c402b811e0b3a00fc07f1539006600c8b1500d22c5a00cc019166a1b7459f40198dae0252008c5750969002602580090032007c045802b007601f438787670086266c00886dd29190046004802b003e00ec008816b12f2012c4ca81df073e2642021c00d28b63f5403786d11fce0c149e18fd1013500ee00b801880570064002804b04a603c200fc00300220064002804b003e585c28d83a30a4a011c4da401f8012000c292855713290066001802b01f6012c00f80fd04ae00244cb8019009900ae090801f0d520024025801901e20244060401980560064032401f80123ee403d40098012007c0028fc100f5007e00f8042804f000c003401f8006001c00880090d5a260c2e589808023000c079400980060044041800901fa092c0a380810e1e1d9c096804a802300240a3804b073e))) (q (q (ReplayFast.packedGroup 3 0x6e00e801900120214247401180120074026804b003207740e8808d002200b4151801b0b2217bc5168a31145d006e2b38030802b00842078009003a012c00c85930b2a00942a181dd03ce005431c85f703e1003e00e8021001a009c2078009007e003c01281dd03c6006a012c01d0032002402081db2d89003e010840f0012007400c81c5009a0114012800f0992075499281cb091e0e3402c400f8b5a0124009800903a2017c02c800f1faa01d41ed400b8006103c23b848500560134389818b02fa024c005402babca45142ca400d803a009c004801d007e012c0068225002100360068021003253249e786d10d96) (ReplayFast.packedGroup 2 0x94ca5240018006003c00580111faa0004002855700f60a64014843b045647d2008c00b0046161404b400f80060036004803d000e012c0068253001a012c1cf800b04365292006c009007a03c2005c00d0042002400e804b007a00642078027001e00540e2804d0016004c008801b0bda1b242c883d30349)) (q (ReplayFast.packedGroup 1 0x94c03c8007001200fc040870f0ece5232002c0030002005c35e40018006003402380030002002c10d8009009614941cf803d03ba001c52886ad01fa) (ReplayFast.packedGroup 0 0x1d6007c00180010d7a014400180050096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42200 : (runProg 6 (evenMask 217) (s42200,get4 s42200 0) p42200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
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
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h30 h38 h47 h56 h74 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u26 := (R u30 (R u18 (R u10 Z1324 10) 18) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42200 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z896 18),Z5020,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6274 u47 47) u111 111),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2856,Z7108,Z2856,Z2856⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z4156,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1178 85),Z5266,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2138 u44 44),(R Z6569 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z3106 57),(R Z7426 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4512,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z5641 u26 26),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2370,Z6733,Z2370,Z2370⟩,⟨Z3355,(R Z7746 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4764 u8 8) u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1580 91),Z6008,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R Z6893 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,Z5087,Z995,Z995⟩,⟨(R u101 Z1889 101),Z6328,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2931 121),Z7142,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z332,Z4256,Z332,Z332⟩,⟨Z1203,Z5401,Z1203,Z1203⟩,⟨(R u108 Z2250 108),(R Z6600 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3161,Z7459,Z3161,Z3161⟩⟩,⟨⟨(R u108 Z611 108),(R Z4576 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1399 27),Z5736,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6778 u128 128),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3413,(R (R Z7775 u104 104) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4827 u8 8) u26 26),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u30 Z1622 30),Z6053,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2729 101),(R Z6945 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5125 u26 26),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z6456,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2948 57),(R Z7172 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z390,Z4348,Z390,Z390⟩,⟨Z1237,Z5461,Z1237,Z1237⟩,⟨(R u108 Z2271 108),(R (R Z6655 u47 47) u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7488 u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4652,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,(R Z5812 u56 56),Z1447,Z1447⟩,⟨(R u116 Z2568 116),Z6827,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3465,(R (R (R Z7810 u47 47) u104 104) u111 111),Z3465,Z3465⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4864 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6082 u47 47) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7003,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3708⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,⟨(R u85 Z1124 85),Z5172,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6534,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7367,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4432 u26 26),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1254,(R Z5582 u56 56),Z1254,Z1254⟩,⟨Z2329,(R (R (R Z6688 u47 47) u111 111) u128 128),Z2329,Z2329⟩,⟨Z3277,(R Z7665 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u10 Z684 10),(R Z4713 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u30 Z1520 30),Z5965,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2632,(R Z6861 u104 104),Z2632,Z2632⟩,Z3545⟩,⟨⟨Z820,(R (R Z4900 u8 8) u56 56),Z820,Z820⟩,⟨Z1773,Z6145,Z1773,Z1773⟩,⟨Z2819,(R (R (R Z7030 u47 47) u111 111) u128 128),Z2819,Z2819⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u26 26),Z5041,(R (R u18 (R Z909 u2 2) 18) u26 26),(R (R u18 (R Z909 u2 2) 18) u26 26)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6289 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2889,(R (R Z7113 u47 47) u111 111),Z2889,Z2889⟩⟩,⟨⟨Z293,(R Z4176 u56 56),Z293,Z293⟩,⟨Z1183,(R Z5340 u26 26),Z1183,Z1183⟩,⟨(R u108 Z2154 108),Z6578,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3117 57),Z7432,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨(R u91 Z1381 91),Z5671,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R Z6740 u104 104),Z2376,Z2376⟩,⟨Z3373,Z7757,Z3373,Z3373⟩⟩,⟨⟨Z732,(R Z4784 u8 8),Z732,Z732⟩,⟨(R u91 Z1590 91),Z6018,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2693 116),Z6899,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z5100,Z1006,Z1006⟩,⟨(R u101 Z1894 101),Z6337,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7147 u47 47) u104 104) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z346,Z4280,Z346,Z346⟩,⟨(R Z1223 u56 56),Z5416,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2255 108),(R (R (R Z6610 u47 47) u104 104) u111 111),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3172,(R Z7465 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z631,Z4592,Z631,Z631⟩,⟨(R u27 Z1403 27),(R Z5749 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2499 57),(R Z6785 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3420,(R Z7786 u128 128),Z3420,Z3420⟩⟩,⟨⟨Z777,(R (R Z4831 u8 8) u26 26),Z777,Z777⟩,⟨Z1649,Z6062,Z1649,Z1649⟩,⟨(R u101 Z2738 101),Z6976,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5140,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R Z6461 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2954 57),Z7333,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z401 u104 104),Z4360,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1242,Z5471,Z1242,Z1242⟩,⟨(R u108 Z2275 108),Z6666,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3252,(R (R Z7647 u47 47) u111 111),Z3252,Z3252⟩⟩,⟨⟨(R u10 Z672 10),Z4668,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1489,Z5850,Z1489,Z1489⟩,⟨(R u116 Z2579 116),Z6845,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3475,(R (R Z7817 u104 104) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z806,(R (R Z4872 u8 8) u56 56),Z806,Z806⟩,⟨Z1726,Z6094,Z1726,Z1726⟩,⟨Z2792,(R Z7008 u128 128),Z2792,Z2792⟩,Z3721⟩⟩,⟨⟨⟨Z189,Z4088,Z189,Z189⟩,⟨(R (R Z1147 u82 82) u94 94),Z5177,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u57 Z2070 57),(R Z6540 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7372 u47 47) u104 104) u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R (R Z4456 u26 26) u56 56),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5596 u26 26),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),Z6713,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3317,(R (R Z7679 u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u30 (R u10 Z688 10) 30),Z4724,(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,⟨(R u30 Z1524 30),Z5981,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u116 Z2675 116),Z6872,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3551⟩,⟨⟨Z824,Z4914,Z824,Z824⟩,⟨Z1799,Z6158,Z1799,Z1799⟩,⟨(R Z2831 u56 56),Z7058,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z5062,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1859 108),Z6311,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2916 57),(R Z7129 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4196,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1188 85),(R Z5350 u26 26),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2168 u74 74),(R (R Z6584 u47 47) u111 111),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z3137 121),(R (R Z7448 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4544,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1385 91),Z5710,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,Z6746,Z2380,Z2380⟩,⟨Z3380,(R (R (R Z7762 u47 47) u111 111) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z751,(R Z4802 u8 8),Z751,Z751⟩,⟨(R u91 Z1597 91),(R Z6026 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2697 116),(R (R Z6927 u47 47) u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1033 116),Z5114,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1899 101),Z6342,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),Z7160,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4304,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5432 u26 26),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z6620 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3179,Z7476,Z3179,Z3179⟩⟩,⟨⟨Z643,(R Z4608 u56 56),Z643,Z643⟩,⟨(R u91 Z1423 91),(R Z5770 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2541,Z6791,Z2541,Z2541⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩,⟨⟨Z784,(R (R Z4836 u8 8) u26 26),Z784,Z784⟩,⟨(R (R Z1656 u94 94) u128 128),Z6067,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6992,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3668⟩⟩,⟨⟨⟨Z149,(R Z4012 u8 8),Z149,Z149⟩,⟨(R u18 Z1108 18),Z5146,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1974 37),Z6469,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),(R Z7354 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4388,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1246,(R Z5504 u56 56),Z1246,Z1246⟩,⟨(R u37 Z2285 37),(R (R Z6678 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7654,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u10 Z676 10),Z4684,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u30 Z1503 30),(R Z5870 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3495,(R Z7841 u128 128),Z3495,Z3495⟩⟩,⟨⟨Z812,(R Z4887 u8 8),Z812,Z812⟩,⟨(R (R Z1737 u2 2) u38 38),Z6112,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2798,(R Z7014 u104 104),Z2798,Z2798⟩,Z3741⟩⟩,⟨⟨⟨Z193,(R Z4107 u56 56),Z193,Z193⟩,⟨Z1157,Z5190,Z1157,Z1157⟩,⟨(R u121 Z2102 121),Z6548,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3052,(R (R Z7383 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z518 27),Z4472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R Z5602 u26 26),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R Z2355 u38 38),Z6722,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3327,(R Z7686 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z699,(R Z4734 u8 8),Z699,Z699⟩,⟨(R u27 Z1554 27),Z5993,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2680 116),(R (R (R Z6877 u47 47) u111 111) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3577⟩,⟨⟨Z829,Z4937,Z829,Z829⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨Z2840,Z7072,Z2840,Z2840⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z5081,Z985,Z985⟩,⟨(R u37 Z1880 37),Z6316,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2926 57),Z7135,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4232,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1194,Z5372,Z1194,Z1194⟩,⟨(R (R Z2195 u44 44) u47 47),Z6596,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R u121 Z3144 121),(R Z7453 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4560,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1391 91),Z5723,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2450,Z6773,Z2450,Z2450⟩,⟨Z3386,(R Z7770 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4811 u8 8),Z758,Z758⟩,⟨(R u30 Z1617 30),Z6041,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u37 Z2703 37),Z6940,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3639⟩⟩,⟨⟨⟨Z113,Z3882,Z113,Z113⟩,⟨(R u85 Z1070 85),(R Z5118 u26 26),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1937 101),(R Z6346 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2944 121),(R (R Z7165 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z382,Z4328,Z382,Z382⟩,⟨Z1232,(R Z5441 u26 26),Z1232,Z1232⟩,⟨(R u108 Z2267 108),(R (R Z6627 u104 104) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7481 u47 47) u111 111),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z656,Z4624,Z656,Z656⟩,⟨(R u91 Z1427 91),Z5778,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u18 Z2559 18),(R Z6821 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3446,(R Z7805 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z793,(R (R Z4855 u8 8) u56 56),Z793,Z793⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6077,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6998,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R (R Z4036 u8 8) u56 56),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u30 (R u18 Z1112 18) 30),Z5155,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨(R (R Z2009 u104 104) u111 111),(R (R Z6474 u47 47) u111 111),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z2980 121),Z7360,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4412,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1250,Z5508,Z1250,Z1250⟩,⟨(R u101 Z2311 101),(R (R Z6683 u47 47) u111 111),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3270,(R Z7659 u128 128),Z3270,Z3270⟩⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨(R u30 Z1510 30),Z5954,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u116 Z2623 116),(R Z6855 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3512,(R (R (R Z7848 u47 47) u111 111) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z816,(R Z4893 u8 8),Z816,Z816⟩,⟨Z1761,Z6134,Z1761,Z1761⟩,⟨Z2803,Z7025,Z2803,Z2803⟩,Z3746⟩⟩,⟨⟨⟨Z247,Z4120,Z247,Z247⟩,⟨(R Z1170 u21 21),Z5211,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2122,(R (R Z6552 u47 47) u111 111),Z2122,Z2122⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7391 u47 47) u111 111) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4492,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1362 27),(R Z5616 u26 26),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2366,Z6728,Z2366,Z2366⟩,⟨Z3343,(R Z7740 u128 128),Z3343,Z3343⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4753 u8 8),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1564 27),(R Z5999 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2684 116),Z6886,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3593⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4981 u26 26),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1822,Z6258,Z1822,Z1822⟩,⟨Z2852,(R (R Z7077 u47 47) u111 111),Z2852,Z2852⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z904 u2 2) 18) u26 26),(R Z5025 u56 56),(R (R u18 (R Z904 u2 2) 18) u26 26),(R (R u18 (R Z904 u2 2) 18) u26 26)⟩,⟨(R u108 Z1846 108),Z6282,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2857,Z7109,Z2857,Z2857⟩⟩,⟨⟨Z287,Z4164,Z287,Z287⟩,⟨Z1180,Z5276,Z1180,Z1180⟩,⟨(R u108 Z2144 108),(R Z6570 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3110 57),Z7428,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4516,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),(R (R Z5648 u26 26) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,Z6736,Z2371,Z2371⟩,⟨Z3357,(R (R Z7747 u104 104) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z724,(R Z4766 u8 8),Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z6009 u47 47) u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2690 116),Z6895,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3603⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z1000 18),(R Z5089 u26 26),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1890 101),(R (R Z6329 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2932 121),Z7143,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R Z4264 u26 26),Z334,Z334⟩,⟨Z1206,Z5402,Z1206,Z1206⟩,⟨(R u108 Z2252 108),(R Z6606 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3166,(R Z7460 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R Z612 u74 74),Z4580,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1400 27),Z5737,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2474 108),Z6781,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3415,(R (R Z7782 u47 47) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4828 u8 8) u26 26),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1626,Z6054,Z1626,Z1626⟩,⟨(R u101 Z2732 101),Z6972,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3984 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5127,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1957 u104 104),Z6457,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2949 57),Z7297,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z391,(R Z4353 u56 56),Z391,Z391⟩,⟨Z1238,Z5462,Z1238,Z1238⟩,⟨(R u108 Z2272 108),(R (R Z6656 u47 47) u111 111),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨(R Z669 u69 69),Z4656,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1450 30),(R Z5847 u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u116 Z2570 116),(R Z6840 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3467,(R (R (R (R Z7811 u47 47) u104 104) u111 111) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R Z803 u8 8),(R Z4865 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6083 u47 47) u111 111),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2781,(R (R Z7004 u47 47) u111 111),Z2781,Z2781⟩,Z3715⟩⟩,⟨⟨⟨Z180,(R Z4072 u26 26),Z180,Z180⟩,⟨(R u85 Z1125 85),(R Z5174 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6536,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7368,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4436 u26 26),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5587 u26 26),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,Z6702,Z2332,Z2332⟩,⟨Z3280,(R (R Z7673 u47 47) u111 111),Z3280,Z3280⟩⟩,⟨⟨(R u30 Z685 30),(R Z4715 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 (R Z1521 u26 26) 30),Z5966,(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2639,(R (R Z6862 u104 104) u128 128),Z2639,Z2639⟩,Z3546⟩,⟨⟨Z821,Z4905,Z821,Z821⟩,⟨Z1787,Z6146,Z1787,Z1787⟩,⟨(R Z2827 u56 56),Z7034,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,(R Z5051 u56 56),Z936,Z936⟩,⟨(R u108 Z1853 108),(R Z6290 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2892 116),Z7115,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z294 u69 69),Z4180,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1184,(R Z5341 u26 26),Z1184,Z1184⟩,⟨(R u108 Z2155 108),Z6580,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3123 57),Z7444,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4532,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1382 91),(R Z5702 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,Z6742,Z2377,Z2377⟩,⟨Z3375,(R Z7758 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z735,(R (R Z4786 u8 8) u26 26),Z735,Z735⟩,⟨(R u91 Z1591 91),Z6022,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2694 116),(R Z6900 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3866,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1014 u52 52),(R Z5111 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1895 101),Z6338,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2936 121),(R Z7149 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4288,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5417,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),(R (R (R Z6611 u47 47) u104 104) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u30 Z3173 30),(R Z7466 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z639,Z4596,Z639,Z639⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2511,Z6787,Z2511,Z2511⟩,⟨Z3432,(R (R Z7788 u47 47) u111 111),Z3432,Z3432⟩⟩,⟨⟨Z778,(R (R Z4832 u8 8) u26 26),Z778,Z778⟩,⟨(R Z1653 u94 94),Z6064,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2740 101),(R (R Z6977 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4000 u8 8) u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5142,Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R Z6462 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2973 121),(R Z7335 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4364,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1243,Z5472,Z1243,Z1243⟩,⟨Z2276,Z6667,Z2276,Z2276⟩,⟨(R (R Z3258 u111 111) u128 128),Z7649,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z673,Z4672,Z673,Z673⟩,⟨(R u85 Z1493 85),Z5851,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2581 116),Z6846,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3489,(R (R Z7834 u47 47) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z808,(R (R Z4879 u8 8) u56 56),Z808,Z808⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z6098 u128 128),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2794,(R Z7010 u104 104),Z2794,Z2794⟩,Z3722⟩⟩,⟨⟨⟨Z190,Z4096,Z190,Z190⟩,⟨Z1148,(R Z5187 u56 56),Z1148,Z1148⟩,⟨(R u57 Z2076 57),Z6545,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7374 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u26 26),(R Z4460 u26 26),(R (R u10 (R Z483 u2 2) 10) u26 26),(R (R u10 (R Z483 u2 2) 10) u26 26)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5598 u26 26),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),Z6716,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3319,(R (R Z7680 u47 47) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u10 Z689 10),Z4728,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z5982,(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨(R u116 Z2677 116),(R Z6873 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3572⟩,⟨⟨Z825,(R Z4917 u56 56),Z825,Z825⟩,⟨Z1812,Z6160,Z1812,Z1812⟩,⟨Z2836,(R Z7060 u104 104),Z2836,Z2836⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R Z5069 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 Z1860 116),Z6312,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2918 57),Z7131,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4212,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1189 85),Z5366,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2170,Z6590,Z2170,Z2170⟩,⟨(R u121 Z3138 121),Z7450,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4548,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1387 91),Z5714,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,(R Z6747 u128 128),Z2381,Z2381⟩,⟨Z3382,Z7766,Z3382,Z3382⟩⟩,⟨⟨Z752,(R Z4803 u8 8),Z752,Z752⟩,⟨(R u91 Z1598 91),(R Z6028 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2698 116),Z6936,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1034 116),(R Z5115 u26 26),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1901 101),Z6343,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),Z7161,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4308,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1229,(R Z5433 u26 26),Z1229,Z1229⟩,⟨(R u108 Z2263 108),(R Z6622 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3192,Z7477,Z3192,Z3192⟩⟩,⟨⟨Z647,Z4612,Z647,Z647⟩,⟨(R u91 Z1424 91),Z5771,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2547,(R Z6792 u128 128),Z2547,Z2547⟩,⟨Z3441,(R Z7795 u128 128),Z3441,Z3441⟩⟩,⟨⟨Z787,(R Z4849 u8 8),Z787,Z787⟩,⟨(R Z1657 u128 128),Z6068,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2753,(R Z6993 u104 104),Z2753,Z2753⟩,Z3670⟩⟩,⟨⟨⟨Z161,(R Z4016 u8 8),Z161,Z161⟩,⟨(R u30 Z1109 30),Z5147,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1996 101),Z6470,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2977 121),Z7356,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z406,Z4396,Z406,Z406⟩,⟨Z1247,(R Z5505 u56 56),Z1247,Z1247⟩,⟨(R Z2299 u47 47),(R (R Z6680 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3265,(R (R Z7655 u47 47) u111 111),Z3265,Z3265⟩⟩,⟨⟨(R u30 (R u10 Z677 10) 30),Z4688,(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,⟨(R u30 Z1504 30),(R Z5871 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2616 u52 52),(R (R Z6851 u47 47) u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3496,(R Z7842 u128 128),Z3496,Z3496⟩⟩,⟨⟨Z813,(R Z4888 u8 8),Z813,Z813⟩,⟨Z1755,Z6122,Z1755,Z1755⟩,⟨Z2800,(R (R Z7015 u104 104) u128 128),Z2800,Z2800⟩,Z3742⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4108 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z5191,Z1158,Z1158⟩,⟨(R u121 Z2106 121),(R (R Z6549 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7385,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z520 27),Z4476,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R Z5604 u26 26) u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2359,(R Z6723 u104 104),Z2359,Z2359⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩,⟨⟨Z701,(R Z4735 u8 8),Z701,Z701⟩,⟨(R u27 Z1558 27),Z5994,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2681 116),Z6881,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3578⟩,⟨⟨Z830,Z4946,Z830,Z830⟩,⟨Z1817,Z6245,Z1817,Z1817⟩,⟨Z2841,Z7073,Z2841,Z2841⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5084 u56 56),Z989,Z989⟩,⟨(R u37 Z1881 37),(R Z6318 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2927 57),(R Z7136 u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4240 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1199,Z5381,Z1199,Z1199⟩,⟨(R u108 Z2198 108),(R Z6597 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3150 121),Z7455,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z608,Z4564,Z608,Z608⟩,⟨(R u91 Z1392 91),Z5730,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R (R Z6774 u47 47) u111 111),Z2451,Z2451⟩,⟨Z3388,(R (R (R Z7771 u47 47) u104 104) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z761,(R Z4812 u8 8),Z761,Z761⟩,⟨(R u30 Z1618 30),Z6042,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u37 Z2706 37),(R (R Z6941 u47 47) u111 111),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1072 85),(R Z5120 u26 26),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1938 101),Z6453,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2945 121),(R (R (R Z7166 u47 47) u111 111) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z384,Z4332,Z384,Z384⟩,⟨Z1233,Z5454,Z1233,Z1233⟩,⟨(R u108 Z2268 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7482 u47 47) u111 111) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z660,Z4628,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5785 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u18 Z2560 18),Z6823,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3447,(R Z7806 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z796,(R Z4857 u8 8),Z796,Z796⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6078,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6999,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z4040 u8 8),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u30 (R u18 Z1113 18) 30),Z5156,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨Z2016,(R (R Z6476 u47 47) u111 111),Z2016,Z2016⟩,⟨(R u121 Z2981 121),(R Z7361 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4416,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1251,Z5540,Z1251,Z1251⟩,⟨(R u101 Z2320 101),(R (R (R Z6685 u47 47) u111 111) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,(R Z7661 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u30 Z681 30),Z4704,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1514 30),Z5956,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u116 Z2626 116),(R Z6857 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3515,(R Z7852 u128 128),Z3515,Z3515⟩⟩,⟨⟨Z817,(R (R Z4894 u8 8) u56 56),Z817,Z817⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,⟨Z2804,(R Z7026 u128 128),Z2804,Z2804⟩,Z3747⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z4140 u26 26),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1173,(R Z5236 u26 26),Z1173,Z1173⟩,⟨(R u10 Z2126 10),Z6558,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7395,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4500 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),(R (R Z5634 u26 26) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z6729,Z2367,Z2367⟩,⟨Z3351,(R Z7742 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4755 u8 8) u26 26),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1565 27),(R Z6000 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2685 116),Z6889,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3598⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5005,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1825,(R Z6262 u104 104),Z1825,Z1825⟩,⟨Z2853,Z7079,Z2853,Z2853⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 (R Z906 u2 2) 18),(R Z5038 u56 56),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u116 Z1847 116),Z6286,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2858,(R Z7110 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z289,Z4168,Z289,Z289⟩,⟨Z1181,(R Z5314 u26 26),Z1181,Z1181⟩,⟨(R u108 Z2145 108),(R Z6572 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3111 57),(R (R Z7429 u47 47) u111 111),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4520,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R Z5659 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2373,Z6738,Z2373,Z2373⟩,⟨Z3359,(R (R Z7754 u47 47) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z726,(R (R Z4771 u8 8) u26 26),Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R Z6010 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2691 116),(R (R Z6896 u47 47) u111 111),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1001 18),Z5092,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1891 101),(R (R Z6330 u47 47) u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2933 121),(R Z7144 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z335,Z4272,Z335,Z335⟩,⟨Z1212,(R Z5413 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2253 108),(R Z6608 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u30 Z3167 30),(R Z7462 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u27 Z1401 27),(R Z5747 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),Z6783,(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3417,Z7784,Z3417,Z3417⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4829 u8 8) u26 26),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1631,Z6055,Z1631,Z1631⟩,⟨(R u101 Z2734 101),Z6973,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5138,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1958,Z6458,Z1958,Z1958⟩,⟨(R u57 Z2951 57),(R (R Z7302 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z393,(R Z4355 u56 56),Z393,Z393⟩,⟨Z1239,Z5463,Z1239,Z1239⟩,⟨(R u108 Z2273 108),Z6662,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3220,(R Z7644 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z670 u69 69),(R Z4660 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1473 u21 21),(R Z5848 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2573,Z6842,Z2573,Z2573⟩,⟨Z3470,(R Z7815 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z804,(R Z4866 u8 8),Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6084 u47 47) u111 111),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2788,Z7006,Z2788,Z2788⟩,Z3716⟩⟩,⟨⟨⟨Z186,Z4080,Z186,Z186⟩,⟨(R u85 Z1131 85),Z5175,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6538 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7369 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4444 u26 26),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5591 u26 26),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,Z6704,Z2341,Z2341⟩,⟨Z3283,Z7675,Z3283,Z3283⟩⟩,⟨⟨Z686,(R Z4716 u56 56),Z686,Z686⟩,⟨(R u30 (R Z1522 u26 26) 30),Z5970,(R u30 (R Z1522 u26 26) 30),(R u30 (R Z1522 u26 26) 30)⟩,⟨Z2646,(R (R Z6869 u47 47) u111 111),Z2646,Z2646⟩,Z3547⟩,⟨⟨Z822,Z4906,Z822,Z822⟩,⟨Z1788,Z6147,Z1788,Z1788⟩,⟨(R Z2829 u56 56),(R Z7035 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3823,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z941 27),Z5056,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1854 116),Z6309,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2898 116),Z7116,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z295 u69 69),Z4184,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1186 85),(R Z5342 u26 26),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2157 108),(R (R Z6582 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3132 121),(R Z7445 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4536,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1383 91),(R Z5703 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,(R (R Z6743 u47 47) u111 111),Z2378,Z2378⟩,⟨Z3376,(R (R Z7760 u47 47) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4795 u8 8) u56 56),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1592 91),Z6024,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2695 116),Z6922,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u116 Z1022 116),Z5112,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1896 101),Z6340,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2937 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4292,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5420,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R (R (R Z6612 u47 47) u104 104) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u30 Z3174 30),(R (R Z7467 u104 104) u128 128),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z640,Z4600,Z640,Z640⟩,⟨(R u91 Z1421 91),Z5751,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),(R (R Z6788 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,(R (R Z7789 u47 47) u111 111),Z3433,Z3433⟩⟩,⟨⟨Z781,(R (R Z4833 u8 8) u26 26),Z781,Z781⟩,⟨(R (R Z1654 u94 94) u128 128),Z6065,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6979,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨Z139,(R Z4004 u8 8),Z139,Z139⟩,⟨(R u30 (R u18 Z1106 18) 30),(R Z5144 u56 56),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨(R u37 Z1970 37),(R Z6463 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2974 121),Z7337,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4368,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1244,(R Z5490 u56 56),Z1244,Z1244⟩,⟨(R u37 Z2281 37),(R Z6669 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3259 u128 128),Z7650,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u30 Z674 30),Z4676,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R Z1496 u94 94),Z5852,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2584,(R Z6847 u128 128),Z2584,Z2584⟩,⟨Z3491,(R (R Z7835 u47 47) u111 111),Z3491,Z3491⟩⟩,⟨⟨Z809,(R (R Z4885 u8 8) u56 56),Z809,Z809⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z6100 u128 128),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2795,(R (R (R Z7011 u47 47) u104 104) u111 111),Z2795,Z2795⟩,Z3724⟩⟩,⟨⟨⟨Z191,Z4100,Z191,Z191⟩,⟨Z1154,(R Z5188 u56 56),Z1154,Z1154⟩,⟨(R u121 Z2093 121),Z6546,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7375 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u26 26),(R Z4464 u26 26),(R (R u10 (R Z484 u2 2) 10) u26 26),(R (R u10 (R Z484 u2 2) 10) u26 26)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5599 u26 26),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),Z6719,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3321,(R (R (R Z7681 u47 47) u111 111) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u30 (R u10 Z690 10) 30),Z4732,(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,⟨(R u30 (R Z1526 u26 26) 30),Z5990,(R u30 (R Z1526 u26 26) 30),(R u30 (R Z1526 u26 26) 30)⟩,⟨(R u116 Z2678 116),(R (R Z6875 u47 47) u111 111),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3574⟩,⟨⟨Z826,Z4919,Z826,Z826⟩,⟨Z1813,Z6162,Z1813,Z1813⟩,⟨Z2837,Z7062,Z2837,Z2837⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z5075 u26 26),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6313,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2924 57),(R (R Z7132 u47 47) u111 111),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨(R u85 Z1190 85),(R Z5369 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6592,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z3142 121),Z7451,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z596,Z4552,Z596,Z596⟩,⟨(R u91 Z1388 91),Z5715,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6767,Z2435,Z2435⟩,⟨Z3384,(R Z7767 u128 128),Z3384,Z3384⟩⟩,⟨⟨Z753,(R Z4806 u8 8),Z753,Z753⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u116 Z2699 116),Z6937,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1035 116),(R Z5116 u26 26),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6344,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2942 121),(R Z7162 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z380,Z4312,Z380,Z380⟩,⟨Z1230,(R Z5437 u26 26),Z1230,Z1230⟩,⟨(R u108 Z2265 108),(R Z6624 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3201,(R Z7478 u128 128),Z3201,Z3201⟩⟩,⟨⟨Z648,Z4616,Z648,Z648⟩,⟨(R u91 Z1425 91),Z5772,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u18 Z2548 18),Z6819,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3443,(R Z7796 u128 128),Z3443,Z3443⟩⟩,⟨⟨Z789,(R Z4852 u8 8),Z789,Z789⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6070 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2758,Z6995,Z2758,Z2758⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4024 u8 8),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u30 Z1110 30),Z5150,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1997 101),Z6471,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2978 121),(R (R Z7357 u47 47) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4400,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1248,Z5506,Z1248,Z1248⟩,⟨(R u101 Z2307 101),(R (R Z6681 u47 47) u111 111),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3267,Z7657,Z3267,Z3267⟩⟩,⟨⟨(R u10 Z678 10),Z4692,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u30 Z1508 30),Z5872,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2618 u52 52),Z6853,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3508,(R (R Z7846 u47 47) u111 111),Z3508,Z3508⟩⟩,⟨⟨Z814,(R (R Z4890 u8 8) u56 56),Z814,Z814⟩,⟨Z1759,Z6130,Z1759,Z1759⟩,⟨Z2801,(R (R Z7022 u47 47) u111 111),Z2801,Z2801⟩,Z3743⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4112,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨Z2112,(R (R Z6550 u47 47) u111 111),Z2112,Z2112⟩,⟨(R Z3074 u52 52),(R (R Z7389 u47 47) u111 111),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4480,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5606 u26 26),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2362,Z6725,Z2362,Z2362⟩,⟨Z3339,(R (R Z7736 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z706,(R Z4741 u8 8),Z706,Z706⟩,⟨(R u27 Z1559 27),Z5996,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2682 116),(R Z6882 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3579⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4948 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨Z2842,(R Z7074 u104 104),Z2842,Z2842⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z990 18),Z5085,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1885 37),Z6325,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),Z7139,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4244,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1201,(R Z5399 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2205 108),(R Z6598 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3155,(R (R Z7456 u47 47) u111 111),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z609 108),Z4568,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),(R Z5734 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2455,Z6776,Z2455,Z2455⟩,⟨Z3390,(R Z7773 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z764,(R Z4815 u8 8),Z764,Z764⟩,⟨(R u30 Z1620 30),Z6043,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u37 Z2708 37),Z6943,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3888,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1073 85),(R Z5121 u26 26),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1939 101),Z6454,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2946,Z7170,Z2946,Z2946⟩⟩,⟨⟨Z385,Z4336,Z385,Z385⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨(R u108 Z2269 108),(R (R Z6653 u47 47) u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7486,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4636 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z5787,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u18 Z2561 18),(R (R Z6824 u47 47) u111 111),(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3449,(R (R Z7807 u104 104) u128 128),Z3449,Z3449⟩⟩,⟨⟨(R Z798 u8 8),(R Z4859 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6079,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7000 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3694⟩⟩,⟨⟨⟨Z173,(R Z4044 u8 8),Z173,Z173⟩,⟨(R u18 Z1114 18),Z5162,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6482,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2982 121),Z7364,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4424 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1252,Z5550,Z1252,Z1252⟩,⟨(R u101 Z2322 101),(R (R (R Z6686 u47 47) u111 111) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3274,(R (R (R Z7662 u47 47) u104 104) u111 111),Z3274,Z3274⟩⟩,⟨⟨(R u10 Z682 10),Z4708,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u30 Z1515 30),Z5958,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u116 Z2627 116),(R (R (R Z6858 u47 47) u104 104) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3536⟩,⟨⟨Z818,(R (R Z4898 u8 8) u56 56),Z818,Z818⟩,⟨Z1763,(R Z6138 u104 104),Z1763,Z1763⟩,⟨Z2805,(R (R Z7028 u47 47) u111 111),Z2805,Z2805⟩,Z3749⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4148,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R Z5245 u26 26),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u10 Z2135 10),Z6562,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7424,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z548 91),Z4504,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1368 27),(R Z5636 u26 26),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2368,(R Z6730 u128 128),Z2368,Z2368⟩,⟨Z3352,(R (R (R Z7743 u47 47) u104 104) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u94 94),(R Z4758 u8 8),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1570 27),Z6005,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2686 116),Z6891,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3599⟩,⟨⟨(R u18 Z884 18),Z5010,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1831,(R Z6263 u104 104),Z1831,Z1831⟩,⟨Z2854,Z7080,Z2854,Z2854⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u18 (R Z908 u2 2) 18) u26 26),Z5040,(R (R u18 (R Z908 u2 2) 18) u26 26),(R (R u18 (R Z908 u2 2) 18) u26 26)⟩,⟨Z1848,Z6288,Z1848,Z1848⟩,⟨(R u116 Z2886 116),Z7112,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z290,(R Z4175 u56 56),Z290,Z290⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨Z2148,Z6577,Z2148,Z2148⟩,⟨(R u57 Z3112 57),Z7431,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4524,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5661,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z6739,Z2374,Z2374⟩,⟨Z3372,Z7756,Z3372,Z3372⟩⟩,⟨⟨Z729,(R Z4773 u8 8),Z729,Z729⟩,⟨(R u91 Z1586 91),(R (R Z6012 u47 47) u111 111),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2692 116),Z6898,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1003 18),(R Z5098 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1892 101),(R (R Z6332 u47 47) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2934 121),(R Z7146 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z336,Z4276,Z336,Z336⟩,⟨(R Z1222 u8 8),Z5415,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2254 108),(R (R (R Z6609 u47 47) u104 104) u111 111),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u30 Z3168 30),(R (R (R Z7463 u47 47) u104 104) u111 111),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z621,Z4588,Z621,Z621⟩,⟨(R u27 Z1402 27),(R Z5748 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z6784,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3418,Z7785,Z3418,Z3418⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4830 u8 8) u26 26),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1640,Z6061,Z1640,Z1640⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6974 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3992 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5139,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1959 37),Z6460,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2952 57),Z7304,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z396,(R Z4356 u56 56),Z396,Z396⟩,⟨Z1241,(R Z5469 u56 56),Z1241,Z1241⟩,⟨(R u108 Z2274 108),Z6665,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3234 u47 47),Z7646,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z671,Z4664,Z671,Z671⟩,⟨(R u85 Z1487 85),(R Z5849 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2578 116),(R (R Z6843 u47 47) u111 111),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3472,(R (R Z7816 u104 104) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z805,(R Z4867 u8 8),Z805,Z805⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨Z2790,Z7007,Z2790,Z2790⟩,Z3719⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,⟨Z1137,Z5176,Z1137,Z1137⟩,⟨(R u57 Z2067 57),(R Z6539 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u26 26),(R Z4448 u26 26),(R (R u10 (R Z480 u2 2) 10) u26 26),(R (R u10 (R Z480 u2 2) 10) u26 26)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5594 u26 26) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,(R Z6706 u128 128),Z2345,Z2345⟩,⟨(R Z3290 u56 56),Z7676,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4720 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 (R Z1523 u26 26) 30),Z5972,(R u30 (R Z1523 u26 26) 30),(R u30 (R Z1523 u26 26) 30)⟩,⟨(R u116 Z2674 116),Z6871,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3550⟩,⟨⟨Z823,Z4910,Z823,Z823⟩,⟨Z1791,(R (R Z6150 u47 47) u111 111),Z1791,Z1791⟩,⟨(R Z2830 u56 56),(R Z7036 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z5057,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6310,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7128,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z296 u69 69),Z4188,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1187 85),(R (R Z5348 u26 26) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2160,(R (R Z6583 u47 47) u111 111),Z2160,Z2160⟩,⟨(R u121 Z3136 121),Z7447,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4540 u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),Z5705,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,Z6745,Z2379,Z2379⟩,⟨Z3378,(R (R Z7761 u47 47) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R Z749 u47 47),(R (R Z4800 u8 8) u26 26),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1596 91),(R Z6025 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2696 116),(R Z6924 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z5113,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1898 101),Z6341,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R (R Z7158 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4300 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5431 u26 26),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R Z6618 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u30 Z3178 30),(R (R Z7474 u47 47) u111 111),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z642,Z4604,Z642,Z642⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2537,Z6790,Z2537,Z2537⟩,⟨Z3436,(R (R (R Z7790 u47 47) u111 111) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z783,(R (R (R Z4834 u8 8) u26 26) u56 56),Z783,Z783⟩,⟨(R (R Z1655 u94 94) u128 128),Z6066,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6980,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3663⟩⟩,⟨⟨⟨Z141,(R Z4008 u8 8),Z141,Z141⟩,⟨(R u18 Z1107 18),Z5145,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1971 37),(R Z6464 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2975 121),(R (R Z7338 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4380,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1245,(R Z5503 u56 56),Z1245,Z1245⟩,⟨(R u37 Z2284 37),(R Z6670 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7652 u104 104),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z675,(R Z4680 u56 56),Z675,Z675⟩,⟨(R u30 Z1502 30),(R Z5869 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2592 u82 82),(R Z6848 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3493,(R (R (R Z7836 u47 47) u111 111) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z811,(R Z4886 u8 8),Z811,Z811⟩,⟨(R Z1736 u2 2),Z6110,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2797,(R Z7013 u104 104),Z2797,Z2797⟩,Z3739⟩⟩,⟨⟨⟨Z192,(R Z4105 u56 56),Z192,Z192⟩,⟨Z1156,(R Z5189 u56 56),Z1156,Z1156⟩,⟨(R u121 Z2096 121),Z6547,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7376 u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u26 26),(R Z4468 u26 26),(R (R u10 (R Z485 u2 2) 10) u26 26),(R (R u10 (R Z485 u2 2) 10) u26 26)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5601 u26 26),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),Z6721,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3322,Z7685,Z3322,Z3322⟩⟩,⟨⟨(R u30 Z691 30),(R Z4733 u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u116 Z2679 116),(R (R Z6876 u47 47) u111 111),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3575⟩,⟨⟨Z828,(R Z4933 u56 56),Z828,Z828⟩,⟨Z1814,(R Z6166 u128 128),Z1814,Z1814⟩,⟨Z2839,Z7070,Z2839,Z2839⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5077,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6314,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2925 57),Z7134,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z318,Z4228,Z318,Z318⟩,⟨Z1193,Z5371,Z1193,Z1193⟩,⟨(R Z2194 u44 44),Z6594,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3143 121),(R Z7452 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4556,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1389 91),Z5716,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2449,Z6769,Z2449,Z2449⟩,⟨Z3385,(R Z7768 u128 128),Z3385,Z3385⟩⟩,⟨⟨Z755,(R (R Z4809 u8 8) u56 56),Z755,Z755⟩,⟨Z1615,Z6038,Z1615,Z1615⟩,⟨Z2700,(R Z6938 u104 104),Z2700,Z2700⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u82 82),(R Z5117 u26 26),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1936 101),(R Z6345 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2943 121),(R (R Z7164 u47 47) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z381,(R Z4320 u26 26),Z381,Z381⟩,⟨Z1231,(R (R Z5439 u26 26) u56 56),Z1231,Z1231⟩,⟨(R u108 Z2266 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3205 u128 128),(R (R Z7480 u47 47) u111 111),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z654,Z4620,Z654,Z654⟩,⟨(R u91 Z1426 91),Z5773,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u18 Z2551 18),Z6820,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3445,(R (R (R Z7803 u47 47) u104 104) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z790,(R Z4853 u8 8),Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6072 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,(R (R Z6996 u47 47) u111 111),Z2771,Z2771⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R Z4028 u8 8),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1111,(R Z5153 u56 56),Z1111,Z1111⟩,⟨(R u101 Z2000 101),(R (R Z6473 u47 47) u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),Z7359,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4408 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1249,Z5507,Z1249,Z1249⟩,⟨(R u101 Z2310 101),(R (R Z6682 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3268,Z7658,Z3268,Z3268⟩⟩,⟨⟨(R u30 Z679 30),(R Z4696 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1509 30),(R Z5923 u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u116 Z2621 116),Z6854,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3510,(R (R (R Z7847 u47 47) u111 111) u128 128),Z3510,Z3510⟩⟩,⟨⟨Z815,(R Z4891 u8 8),Z815,Z815⟩,⟨Z1760,Z6132,Z1760,Z1760⟩,⟨Z2802,Z7024,Z2802,Z2802⟩,Z3745⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4116,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,(R Z5209 u26 26),Z1168,Z1168⟩,⟨Z2117,(R (R Z6551 u47 47) u111 111),Z2117,Z2117⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7390 u47 47) u111 111),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z4488,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z5615 u26 26),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z2365,(R (R Z6726 u47 47) u111 111),Z2365,Z2365⟩,⟨Z3341,Z7738,Z3341,Z3341⟩⟩,⟨⟨Z712,(R Z4751 u8 8),Z712,Z712⟩,⟨(R u27 Z1560 27),(R Z5998 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2683 116),(R Z6883 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3589⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4980 u26 26),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1819,Z6257,Z1819,Z1819⟩,⟨Z2850,Z7076,Z2850,Z2850⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z992 18),Z5086,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6326,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z7140 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z331,Z4248,Z331,Z331⟩,⟨Z1202,Z5400,Z1202,Z1202⟩,⟨(R Z2222 u111 111),(R Z6599 u128 128),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3158,Z7458,Z3158,Z3158⟩⟩,⟨⟨(R u108 Z610 108),Z4572,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨(R (R Z2458 u44 44) u47 47),Z6777,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3412,(R Z7774 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z771,(R (R Z4826 u8 8) u26 26),Z771,Z771⟩,⟨(R u30 Z1621 30),Z6044,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2722 u21 21),Z6944,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1077 85),(R (R Z5123 u26 26) u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1940 101),Z6455,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2947 57),(R Z7171 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1236,(R Z5460 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2270 108),(R (R Z6654 u47 47) u111 111),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3209 u94 94),(R Z7487 u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,Z5788,Z1446,Z1446⟩,⟨(R Z2562 u52 52),Z6826,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3463,(R (R (R Z7809 u47 47) u104 104) u111 111),Z3463,Z3463⟩⟩,⟨⟨(R Z799 u8 8),(R Z4861 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6081 u47 47) u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),(R Z7001 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3696⟩⟩,⟨⟨⟨Z178,(R Z4048 u8 8),Z178,Z178⟩,⟨(R u30 Z1115 30),Z5163,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6486,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2998,(R (R Z7365 u47 47) u111 111),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),(R Z4428 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1253,(R Z5568 u56 56),Z1253,Z1253⟩,⟨(R Z2325 u111 111),(R (R (R Z6687 u47 47) u111 111) u128 128),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3276,(R Z7664 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u30 (R u10 Z683 10) 30),(R Z4712 u56 56),(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,⟨(R u30 Z1516 30),Z5960,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u116 Z2630 116),(R Z6860 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3539⟩,⟨⟨Z819,(R (R Z4899 u8 8) u56 56),Z819,Z819⟩,⟨Z1765,(R Z6140 u104 104),Z1765,Z1765⟩,⟨Z2806,(R (R Z7029 u47 47) u111 111),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4152,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R Z5264 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u10 Z2137 10),(R Z6566 u128 128),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z3105,Z7425,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z550 91),Z4508,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1369 27),(R (R Z5639 u26 26) u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2369,Z6732,Z2369,Z2369⟩,⟨Z3353,(R Z7745 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4761 u8 8),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1572 27),Z6006,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2687 116),Z6892,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3601⟩,⟨⟨(R u18 Z887 18),Z5011,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6270,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2855,(R Z7081 u128 128),Z2855,Z2855⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42200 ok42200)
