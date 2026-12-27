import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s46784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 16107307060) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 990868891822161932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363565) (lf 8117459189826991996954) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745353873) (lf 107212988088350) (lf 11745353873) (lf 11745353873)) (node (lf 8120639541) (lf 1035951069798907928) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 1112516664463523908) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956283577) (lf 8191345268403510935620) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981871590655615122) (lf 1116999921246863400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575601) (lf 131956429127724) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (lf 9445881521099734106302)) (node (node (lf 8486285992611741450374) (lf 126458871177318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 139654084690046) (lf 1925315) (lf 1925315)) (node (lf 8255283307) (lf 9445426597056309575692) (lf 8255283307) (lf 8255283307)) (lf 3522857))) (node (node (node (lf 106663500726406) (lf 3391845) (lf 106663500726406) (lf 106663500726406)) (node (lf 132504104607919) (lf 16107765904) (lf 132504104607919) (lf 132504104607919)) (node (lf 189124053745688) (lf 1112519959240359948) (lf 189124053745688) (lf 189124053745688)) (node (lf 111830139851395718072385586) (lf 7305793455477668479024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269907) (lf 136352529252472) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957909018) (lf 1035937875927810076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 1112516664597741638) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 1062958370958999622) (lf 16980599003) (lf 16980599003))) (node (node (lf 1810589) (lf 131954482987054) (lf 1810589) (lf 1810589)) (node (lf 1859779) (lf 15034023988) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118569510) (lf 8560081958509419560968) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 141304358969537)) (node (node (lf 128104447402121) (lf 138554572824700) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 806229004821676040) (lf 7449862223) (lf 7449862223)) (node (lf 68726792429613) (lf 8781532961585907662860) (lf 68726792429613) (lf 68726792429613)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (node (lf 434227) (lf 136355549151352) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 1112519960179884058) (lf 14832853147) (lf 14832853147)) (node (lf 2007157) (lf 999895880608383024) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 878296495806578716) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525548) (lf 1008901985317273640) (lf 138551351525548) (lf 138551351525548)) (node (lf 6913040483) (lf 127551335628880) (lf 6913040483) (lf 6913040483)) (node (lf 14020088513050675347548) (lf 999920069864292432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362330137) (lf 1135014320964337722) (lf 4362330137) (lf 4362330137)) (node (lf 12027736550504854511682) (lf 1117024661869101120) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500754985) (lf 8707754990291166740488) (lf 66527500754985) (lf 66527500754985)) (lf 9482761497348356702400)) (node (node (lf 1342104577880981538) (lf 774704907478728732) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107619411) (lf 990866690986631176) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007368016167116) (lf 8560280119092047478796) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3547567))) (node (node (node (lf 900803498022609030) (lf 3449251) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1515671) (lf 109961363750936) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 1153019922709741616) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547861) (lf 8781713125362212110384) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 109964250300446) (lf 3825410057) (lf 3825410057)) (node (lf 12953575611) (lf 1080989266169593896) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280644) (lf 1112519964609069148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445872513900345131228) (lf 8707908158857985982556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125355869667490) (lf 125357748936804) (lf 125355869667490) (lf 125355869667490)) (node (lf 1044945627757707400) (lf 136355549610104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 8781650052977196253192) (lf 132506789388457) (lf 132506789388457)) (lf 3326221)) (node (node (lf 1417357) (lf 1026913083681701928) (lf 1417357) (lf 1417357)) (node (lf 12544308438262509879364) (lf 792710508217499660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735787) (lf 792718202181648410) (lf 140203907735787) (lf 140203907735787)) (lf 3260747)))) (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 35737416605737) (lf 109963646206010) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 1112511163147206668) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363505) (lf 999883785980477466) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95668115996806) (lf 13087408180) (lf 95668115996806) (lf 95668115996806)) (node (lf 3825541145) (lf 1144037460855996440) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451415) (lf 1112518863486812228) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284664) (lf 9445723865418042146884) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946378253) (lf 878307491996762156) (lf 1946378253) (lf 1946378253)) (node (lf 17248559289) (lf 1144046258291195948) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 7231817306008113594376) (lf 16443547845) (lf 16443547845)) (lf 2105473)) (node (node (lf 31339370061833) (lf 138553499082876) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480325) (lf 1080990369707769956) (lf 15906480325) (lf 15906480325)) (node (lf 909419) (lf 8117360102938608271372) (lf 909419) (lf 909419)) (lf 3260715))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 123159530569812) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869907) (lf 882803943590625306) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 8560172052492199690288) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 878294296514854936) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 1117015863360159772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699514015) (lf 1071965570952183878) (lf 140202699514015) (lf 140202699514015)) (node (lf 17114816699) (lf 8560280150977884684358) (lf 17114816699) (lf 17114816699))) (node (node (lf 6375596059) (lf 107215269134388) (lf 6375596059) (lf 6375596059)) (node (lf 1459212463387459588) (lf 16107962420) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777063) (lf 7305793433487435923464) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751841)) (node (node (lf 12416524425) (lf 1144052856904466556) (lf 12416524425) (lf 12416524425)) (node (lf 16040845519) (lf 792708309194244104) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399468076) (lf 8191246158425383026700) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 3342703) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466531) (lf 1144050654458658936) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1112497971423395888) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 1153018270220681264) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 963877533110681628) (lf 10671562903) (lf 10671562903)) (node (lf 138551351410844) (lf 864783491727261736) (lf 138551351410844) (lf 138551351410844)) (node (lf 15772475619) (lf 129750358917200) (lf 15772475619) (lf 15772475619)) (node (lf 16980599021) (lf 1153042459476590672) (lf 16980599021) (lf 16980599021))) (node (node (lf 158333969612824) (lf 123158390112320) (lf 158333969612824) (lf 158333969612824)) (node (lf 127008023060679) (lf 131955624050772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311464) (lf 999873890375827464) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3383707)) (node (node (lf 1342130966965370914) (lf 123155772473372) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295916691) (lf 999897532694511624) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 8560289126291302236172) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260741))) (node (node (node (lf 147336437276676) (lf 3375485) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466519) (lf 131951596306456) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 1112497972765573188) (lf 139103322218709) (lf 139103322218709)) (node (lf 1040503) (lf 8117459212916736180292) (lf 1040503) (lf 1040503))) (node (node (lf 12416393353) (lf 1116999920575774750) (lf 12416393353) (lf 12416393353)) (node (lf 12819325103) (lf 123156845461548) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418583777348) (lf 1112518865902731368) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 115457138711704186634747998) (lf 8781695136252470034526) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1368103) (lf 138551888470140) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 131956429455444) (lf 745551) (lf 745551)) (node (lf 136905372803273) (lf 8781713103371979554824) (lf 136905372803273) (lf 136905372803273)) (lf 3277083)) (node (node (lf 1433647) (lf 864785696119324716) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 882782500765073420) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735759) (lf 8707655920994969059354) (lf 140203907735759) (lf 140203907735759)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 1369129474381414440) (lf 131954281414720) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553853078) (lf 1112516660705427468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419314353) (lf 1153006175592775706) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113261375897734) (lf 116561319952468) (lf 113261375897734) (lf 113261375897734)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357382577635406) (lf 1153057307447263300) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 8523849851) (lf 9445732872617296904260) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361549) (lf 131954482970668) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 9150422825756193669166) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 8191047997842755108872) (lf 57731273482311) (lf 57731273482311)) (lf 70926889590849)) (node (node (lf 10920724719606218145800) (lf 1117018065000661092) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906480269) (lf 1144050660901109880) (lf 15906480269) (lf 15906480269)) (node (lf 15906726115) (lf 8781442889593360089100) (lf 15906726115) (lf 15906726115)) (lf 3440943))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 132503030800529) (lf 126458870759526) (lf 132503030800529) (lf 132503030800529)) (node (lf 8255168603) (lf 1112497969947000858) (lf 8255168603) (lf 8255168603)) (node (lf 2023603) (lf 891809488611885104) (lf 2023603) (lf 2023603))) (node (node (lf 14295474329) (lf 123155503407128) (lf 14295474329) (lf 14295474329)) (node (lf 12550774941) (lf 131951998959646) (lf 12550774941) (lf 12550774941)) (node (lf 9371950412022486253726) (lf 120958292295760) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2072701) (lf 8560289158177139441734) (lf 2072701) (lf 2072701))) (node (node (lf 10671579287) (lf 15033983028) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 123158725656640) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 8560172030501967134728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956250849)) (node (node (lf 128105521225897) (lf 83572547813400) (lf 128105521225897) (lf 128105521225897)) (node (lf 22549241934) (lf 882780301741817864) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091621) (lf 9445624755439914237964) (lf 139104396091621) (lf 139104396091621)) (lf 3391803))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 1387172460663054386) (lf 711652307498156056) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718605909) (lf 1112510066051481648) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564565) (lf 8781641067768174051376) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 9150449844055423057960) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 130849870561360) (lf 1876069) (lf 1876069)) (node (lf 17249050869) (lf 1153043558988234832) (lf 17249050869) (lf 17249050869))) (node (node (lf 811043) (lf 131954483134528) (lf 811043) (lf 811043)) (node (lf 8486466154191170060422) (lf 126458871218278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 1152996279988125704) (lf 128108608659625) (lf 128108608659625)) (lf 3260681)) (node (node (lf 7315234829) (lf 86871082696734) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 1071955126732570632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438324271) (lf 8707908114877520871436) (lf 69826438324271) (lf 69826438324271)) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368215) (lf 1008911879848329240) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 135802840023108) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 8781541999571487998020) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 878307491728326696) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 5682227753418909384712) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985967) (lf 9445804950002544263272) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11342766243) (lf 131955624009812) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 131956429471830) (lf 1695949) (lf 1695949)) (node (lf 9150666052579048063176) (lf 7231817308207136849932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211553)) (node (node (lf 11142328850567662002214) (lf 109962840899630) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364932) (lf 891789700019830796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773452463) (lf 882790194729222170) (lf 140203773452463) (lf 140203773452463)) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 116561655496788) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 1112518859728715788) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011731804336) (lf 8781641055673546145818) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 96766755176584) (lf 125357412974692) (lf 96766755176584) (lf 96766755176584)) (node (lf 1116998273120665752) (lf 1080958479038251036) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 12913288357382309134366) (lf 1112510067527876678) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8523833403) (lf 9445795923012080205892) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 121506572230797) (lf 121506572230797)) (node (lf 811075) (lf 131954818531374) (lf 811075) (lf 811075)) (node (lf 61029808365639) (lf 7305703361494888349704) (lf 61029808365639) (lf 61029808365639)) (lf 141304359002337)) (node (node (lf 11342766217) (lf 1135033563021803622) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 630578718045208584) (lf 6376005711) (lf 6376005711)) (node (lf 1126030764565946594) (lf 8117450174931155845132) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 8855234388183685070992) (lf 139653010292862) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 104576584825608357357961242) (lf 135800021450778) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1859795) (lf 8707755012281399296048) (lf 1859795) (lf 1859795))) (node (node (lf 14228357266) (lf 1116999920173121560) (lf 14228357266) (lf 14228357266)) (node (lf 16980123821) (lf 1117015863494377502) (lf 16980123821) (lf 16980123821)) (node (lf 140752589668572) (lf 122053777408080) (lf 140752589668572) (lf 140752589668572)) (node (lf 68727329366109) (lf 9445777909713082318918) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 138551552344116) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649893058) (lf 131956429291584) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870067985174806694) (lf 891787498379329544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700960)) (node (node (lf 3959808045) (lf 131951597060120) (lf 3959808045) (lf 3959808045)) (node (lf 2752593) (lf 74772159815688) (lf 2752593) (lf 2752593)) (node (lf 139104396091565) (lf 1062926485121794060) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 93696104730989123072213014) (lf 1008900884731887640) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846287716436) (lf 1062947930162167856) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16712114405) (lf 9445732861622180626480) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 878297595452440606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341883) (lf 8486466136592473571368) (lf 8523341883) (lf 8523341883)) (node (lf 64328745951333) (lf 999920075568562268) (lf 64328745951333) (lf 64328745951333)) (node (lf 139104664527069) (lf 1153051255569743952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369314467) (lf 116561655914580) (lf 15369314467) (lf 15369314467)) (node (lf 128106595147913) (lf 139653010751614) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8781641045777941495816) (lf 136904835915977) (lf 136904835915977)) (lf 3195149)) (node (node (lf 15906250925) (lf 774711504548495400) (lf 15906250925) (lf 15906250925)) (node (lf 6241820741) (lf 806229005090111500) (lf 6241820741) (lf 6241820741)) (node (lf 13503516619794991923246) (lf 9445795892225754628108) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342663))) (node (node (node (lf 112160656195725) (lf 3408255) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515577) (lf 131954818351128) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 1112510067393658948) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034805) (lf 1044942872669454404) (lf 8658034805) (lf 8658034805))) (node (node (lf 10404369013426366930962) (lf 123158389915688) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543153) (lf 1035937877001551916) (lf 4362543153) (lf 4362543153)) (node (lf 130307766132933) (lf 630578719991365640) (lf 130307766132933) (lf 130307766132933)) (lf 140204578824415)) (node (node (lf 15503515811) (lf 131955758227542) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 131956697989220) (lf 1695939) (lf 1695939)) (node (lf 9150666052578913616040) (lf 8191048000041778364428) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326241)) (node (node (lf 16040468655) (lf 13422952500) (lf 16040468655) (lf 16040468655)) (node (lf 6376054855) (lf 76973800554508) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762365821102) (lf 8707745992987516633114) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 26941189365801) (lf 136349106503732) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 1112510063635562508) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107185) (lf 8707755000186771390490) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13892837521) (lf 107213659177000) (lf 13892837521) (lf 13892837521)) (node (lf 4362543145) (lf 131956428963864) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 1062957271447273523) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956185273) (lf 8560280149878373056580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 981886983818403986) (lf 1135014319756378152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17248559295) (lf 1117015864433901612) (lf 17248559295) (lf 17248559295)) (node (lf 134706081079493) (lf 8781280757807751200776) (lf 134706081079493) (lf 134706081079493)) (lf 9445881521099733975230)) (node (node (lf 1384489) (lf 16107962435) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1135043460572610680) (lf 1925339) (lf 1925339)) (node (lf 893035) (lf 7231916387398939181068) (lf 893035) (lf 893035)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 132503030849681) (lf 136352864796792) (lf 132503030849681) (lf 132503030849681)) (node (lf 189124053729304) (lf 1153019920293822476) (lf 189124053729304) (lf 189124053729304)) (node (lf 2023669) (lf 882802289357127728) (lf 2023669) (lf 2023669))) (node (node (lf 1728659) (lf 138551552508028) (lf 1728659) (lf 1728659)) (node (lf 12819325083) (lf 131954818383900) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099679) (lf 1062958375723958342) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 1071965570347958342) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 1116999921649516590) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 136352864600116) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 8707655911099364409352) (lf 131407277777123) (lf 131407277777123)) (lf 141304358904033)) (node (node (lf 12416589993) (lf 139654084452478) (lf 12416589993) (lf 12416589993)) (node (lf 14966972615) (lf 1112473779482869768) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399517284) (lf 9445615748240659480588) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 483379) (lf 138554572406908) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 882803945067020336) (lf 14967070931) (lf 14967070931)) (node (lf 8389599349) (lf 1044931877553176624) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 878307490923020316) (lf 5838725143) (lf 5838725143)) (node (lf 138551351525532) (lf 8412499016312405999656) (lf 138551351525532) (lf 138551351525532)) (node (lf 106993846205060452603936802) (lf 135805256138832) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224768221) (lf 1044956066809086032) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362313753) (lf 109964250579008) (lf 4362313753) (lf 4362313753)) (node (lf 12027664488512300269574) (lf 1135039060378615872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 8781541966586139164680) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 1342130966160048162) (lf 109961632940060) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 102157552558725185994768402) (lf 990890333439754248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167084) (lf 8707854071681992327180) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178821))) (node (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 2023609) (lf 954846689523826712) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 1153018270221000752) (lf 139103053766869) (lf 139103053766869)) (node (lf 1135043461982748884) (lf 9445795912016963928112) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 204809) (lf 963877533244899358) (lf 204809) (lf 204809)) (node (lf 12953575599) (lf 1080990365681238056) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777378) (lf 1153057309057876060) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2089087) (lf 8781695135152958406748) (lf 2089087) (lf 2089087))) (node (node (lf 15302197410) (lf 126457260564582) (lf 15302197410) (lf 15302197410)) (node (lf 1044945627757707400) (lf 1008923978502946900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 8707908112678497615880) (lf 136904835899593) (lf 136904835899593)) (lf 3277079)) (node (node (lf 1941677) (lf 1035920282936459304) (lf 1941677) (lf 1941677)) (node (lf 121510330785989) (lf 1112485874379390988) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192090799) (lf 8117360110635189665818) (lf 132507192090799) (lf 132507192090799)) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3293533) (lf 286727) (lf 286727)) (node (lf 1369121227842879528) (lf 123157785739322) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951430) (lf 1044912086343639052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419347177) (lf 1044919782925271066) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113260302041222) (lf 107214867136570) (lf 113260302041222) (lf 113260302041222)) (node (lf 8120639529) (lf 1117024659184746520) (lf 8120639529) (lf 8120639529)) (node (lf 52232909938719) (lf 1071964475467087940) (lf 52232909938719) (lf 52232909938719)) (node (lf 1121531563521933496) (lf 8560289157077627813956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241361947) (lf 109964250415148) (lf 6241361947) (lf 6241361947)) (node (lf 17248559281) (lf 9298276000423524368428) (lf 17248559281) (lf 17248559281)) (node (lf 9003074085041039229124) (lf 7305604282303086018568) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70927023841401)) (node (node (lf 57728186064937) (lf 139653010710654) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758931085) (lf 1117024664285020260) (lf 13758931085) (lf 13758931085)) (node (lf 876643) (lf 8191147079233580695564) (lf 876643) (lf 876643)) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833297) (lf 123159664787542) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255152219) (lf 882790197346467866) (lf 8255152219) (lf 8255152219)) (node (lf 2007219) (lf 8707746005082144538672) (lf 2007219) (lf 2007219))) (node (node (lf 10537345171) (lf 107212584681496) (lf 10537345171) (lf 10537345171)) (node (lf 12953542829) (lf 1144037461124431900) (lf 12953542829) (lf 12953542829)) (node (lf 9371954918371161194702) (lf 1112519963132674118) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846250171) (lf 8707854103567829532742) (lf 16846250171) (lf 16846250171))) (node (node (lf 6375596055) (lf 13423370292) (lf 6375596055) (lf 6375596055)) (node (lf 1459221259480481796) (lf 131956831207476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608413863) (lf 882780299124572168) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751809)) (node (node (lf 15637881001) (lf 702645114417414168) (lf 15637881001) (lf 15637881001)) (node (lf 1827023) (lf 1112485874110955528) (lf 1827023) (lf 1827023)) (node (lf 139104396091627) (lf 8560181039900245147660) (lf 139104396091627) (lf 139104396091627)) (lf 3473719))) (node (node (node (lf 1188972292462395396) (lf 3482023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466515) (lf 1144052853481914492) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 98418102501424) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 8191345257408394657840) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 123155771842588) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 123156577026088) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 135805524607056) (lf 15504007331) (lf 15504007331)) (node (lf 16980599005) (lf 1044957166320730192) (lf 16980599005) (lf 16980599005))) (node (node (lf 158333969596440) (lf 1026927930309902400) (lf 158333969596440) (lf 158333969596440)) (node (lf 127008023044231) (lf 123159665246294) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404901) (lf 1044909887320621064) (lf 132506789404901) (lf 132506789404901)) (lf 3178761)) (node (node (lf 1417261) (lf 131951865495580) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1044933528968298504) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 8707863078881247084556) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293509))) (node (node (node (lf 147337511018500) (lf 3391869) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564839) (lf 1116976278525083672) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 107757508788275) (lf 123709890928797) (lf 123709890928797)) (node (lf 974951) (lf 8191246189211708604484) (lf 974951) (lf 974951))) (node (node (lf 101165338640520) (lf 1135014319085289502) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819325087) (lf 900825490133614636) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 1153049059969204328) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634747966) (lf 8781713150650979549278) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3154452519) (lf 139651400097918) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 1117015867118256212) (lf 876623) (lf 876623)) (node (lf 136905372803241) (lf 9445795890026731372552) (lf 136905372803241) (lf 136905372803241)) (lf 3326235)) (node (node (lf 3288719399) (lf 109962706681900) (lf 3288719399) (lf 3288719399)) (node (lf 14832804037) (lf 1112496869495832588) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735727) (lf 8781442897289941483546) (lf 140203907735727) (lf 140203907735727)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (node (lf 97318524526761) (lf 1116998270368809024) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1062926485121556492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837160) (lf 8191345245313766752282) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940489) (lf 117660831580246) (lf 9731940489) (lf 9731940489)) (node (lf 12416524441) (lf 6420241642551826022428) (lf 12416524441) (lf 12416524441)) (node (lf 12913148743045081579550) (lf 108863664291910) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 8389615707) (lf 8707908145663846449220) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286299) (lf 1116999921515298860) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 1008911881324724270) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 8707556831907562078216) (lf 61029942616135) (lf 61029942616135)) (lf 1729453183732744256)) (node (node (lf 10920940896786848227366) (lf 1135032463510175844) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1062970472097415308) (lf 1144052859924365436) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846266603) (lf 9445525676248111906828) (lf 16846266603) (lf 16846266603)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607889) (lf 16107962512) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 84667764465690) (lf 6376087579) (lf 6376087579)) (node (lf 2056419) (lf 8117459201921619902512) (lf 2056419) (lf 2056419))) (node (node (lf 10470228114) (lf 123158389784600) (lf 10470228114) (lf 10470228114)) (node (lf 16980074669) (lf 963880282023968798) (lf 16980074669) (lf 16980074669)) (node (lf 141302345490653) (lf 135804450734160) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889607277) (lf 8707863110767084290118) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12819095707) (lf 16106676276) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1035937878343729216) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 8707745983091911983112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250817)) (node (node (lf 128104984289417) (lf 864774701003046936) (lf 128104984289417) (lf 128104984289417)) (node (lf 22549241934) (lf 1112496869227397128) (lf 22549241934) (lf 22549241934)) (node (lf 132507057823949) (lf 990868890010124300) (lf 132507057823949) (lf 132507057823949)) (lf 3440955))) (node (node (node (lf 110510650499207) (lf 3473779) (lf 110510650499207) (lf 110510650499207)) (node (lf 169332575739954) (lf 1008893188150378520) (lf 169332575739954) (lf 169332575739954)) (node (lf 51133398294557) (lf 999897535378866224) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852564533) (lf 9445723854422925869104) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 1135014318951071772) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 123158725460008) (lf 8523358271) (lf 8523358271)) (node (lf 59930430972003) (lf 135805658841168) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304224653533) (lf 1062977062656868432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 16107962568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 8191345235418162102280) (lf 136905372803303) (lf 136905372803303)) (lf 3293449)) (node (node (lf 59926672416781) (lf 109961767157790) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 1153019920025387016) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 8781695091172493295628) (lf 69826438291503) (lf 69826438291503)) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 2023591) (lf 1080969473886257176) (lf 2023591) (lf 2023591)) (node (lf 139103053717709) (lf 990899676335603763) (lf 139103053717709) (lf 139103053717709)) (node (lf 2023655) (lf 9445624786226239815748) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845128286226) (lf 109964250382376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 6493884492663606050824) (lf 15906676963) (lf 15906676963)) (lf 141304358985951)) (node (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 1117015867252473942) (lf 1679555) (lf 1679555)) (node (lf 9150666052579048063144) (lf 7305604284502109274124) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244321)) (node (node (lf 11879702695) (lf 123156980432942) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1112497969007476748) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 8117450182627737239578) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 97318524493969) (lf 15034024080) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120868889) (lf 1071933684510515212) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011597586608) (lf 8707863086577828479002) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1204243) (lf 126456924602470) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1144000075715215388) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 999907980940656710) (lf 123710025195679) (lf 123710025195679)) (node (lf 8255135803) (lf 990900775847329862) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345243) (lf 109964250431534) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 131956429144110) (lf 1614019) (lf 1614019)) (node (lf 61029808136231) (lf 792708306576998408) (lf 61029808136231) (lf 61029808136231)) (lf 141304359002305)) (node (node (lf 15637749927) (lf 1144040762276560998) (lf 15637749927) (lf 15637749927)) (node (lf 7449747535) (lf 806221308240166920) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8191237151226128269324) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 8855301943827497320592) (lf 1117018061578109028) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967087323) (lf 990890334647713818) (lf 14967087323) (lf 14967087323)) (node (lf 1859763) (lf 8781541988576371720240) (lf 1859763) (lf 1859763))) (node (node (lf 14228357272) (lf 1135014318682636312) (lf 14228357272) (lf 14228357272)) (node (lf 16980123805) (lf 1144046257351671838) (lf 16980123805) (lf 16980123805)) (node (lf 17181712606) (lf 135804584968272) (lf 17181712606) (lf 17181712606)) (node (lf 114852675792889672658419804) (lf 8781713137456840015942) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552459926) (lf 878307492936286266) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 1117015865776078912) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 8117459179931387346952) (lf 1908841) (lf 1908841)) (lf 9482770506747171700928)) (node (node (lf 7181033517) (lf 1116976280136253464) (lf 7181033517) (lf 7181033517)) (node (lf 1728595) (lf 98415418146824) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 1071933684510752780) (lf 132507057627309) (lf 132507057627309)) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515699) (lf 1080958478769815576) (lf 1515699) (lf 1515699)) (node (lf 1567303803656110108) (lf 1112518862144634928) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16712114389) (lf 8707908134668730171440) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 107212987334686) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 1035951070872649768) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 1112516666074136668) (lf 59930430971973) (lf 59930430971973)) (node (lf 16980549869) (lf 1153052355081388112) (lf 16980549869) (lf 16980549869))) (node (node (lf 15369347235) (lf 117661167542358) (lf 15369347235) (lf 15369347235)) (node (lf 128106595131529) (lf 131956697792612) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 9445723832432693313544) (lf 136904835915945) (lf 136904835915945)) (lf 3244301)) (node (node (lf 11879686285) (lf 864783497096069160) (lf 11879686285) (lf 11879686285)) (node (lf 7852499029) (lf 1112473779751305228) (lf 7852499029) (lf 7852499029)) (node (lf 13503584176538449985582) (lf 9445804899425009385484) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162443))) (node (node (node (lf 112161729937549) (lf 3441023) (lf 112161729937549) (lf 112161729937549)) (node (lf 4362543157) (lf 1008922874964770840) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 999906881429028932) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 1062957271447371844) (lf 8658034793) (lf 8658034793))) (node (node (lf 102815008792731) (lf 1026927928699289640) (lf 102815008792731) (lf 102815008792731)) (node (lf 8657575993) (lf 131954818514988) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 8117197971152999383048) (lf 15906709733) (lf 15906709733)) (lf 140204578824383)) (node (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 131956832206950) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 8559982881516640485388) (lf 1925227) (lf 1925227)) (lf 3375401)) (node (node (lf 16040452263) (lf 116557896908852) (lf 16040452263) (lf 16040452263)) (node (lf 6376054807) (lf 135799081926668) (lf 6376054807) (lf 6376054807)) (node (lf 9372026984762097385646) (lf 8781532969282489057306) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3211609))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 35737416622125) (lf 138548129792052) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631447) (lf 999876089398845452) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419363561) (lf 8781541976481743814682) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892968593) (lf 107213927612460) (lf 13892968593) (lf 13892968593)) (node (lf 4362543129) (lf 1117015863091724312) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 1062957276212330564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315284712) (lf 8707854102468317904964) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 981886983952621714) (lf 1144021519011135528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197744817) (lf 9150620983040286703660) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 9445363544462503018504) (lf 16443613413) (lf 16443613413)) (lf 9445881518900173848766)) (node (node (lf 26940786663433) (lf 16107962563) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398220994) (lf 1144050659827368056) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449960547) (lf 7305703363693911605260) (lf 7449960547) (lf 7449960547)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 132503030833321) (lf 138551888052348) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 1153057303689166860) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 8117450194722365145136) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 139651064135806) (lf 10403111059) (lf 10403111059)) (node (lf 16845889723) (lf 1008923974744850460) (lf 16845889723) (lf 16845889723)) (node (lf 140202699612319) (lf 1112518863621029958) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 1153030364848586822) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 139651399532596) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 8781442887394336833544) (lf 128108608643271) (lf 128108608643271)) (lf 141304358904001)) (node (node (lf 11879653513) (lf 1135043458626453624) (lf 11879653513) (lf 11879653513)) (node (lf 16040714439) (lf 792708304630841352) (lf 16040714439) (lf 16040714439)) (node (lf 1639370194860933164) (lf 891789697402585100) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 139654084034686) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 1112496871911751728) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 1062946276331094064) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517438318590189256710) (lf 109964250284060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1135012671697289372) (lf 8486285992607378423848) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15504023779) (lf 129749620490291) (lf 15504023779) (lf 15504023779)) (node (lf 17249050875) (lf 1062970465587003472) (lf 17249050875) (lf 17249050875))) (node (node (lf 158331687895064) (lf 954870336271843392) (lf 158331687895064) (lf 158331687895064)) (node (lf 12027736546106338197510) (lf 1144046259633373248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 9445624753240890982408) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163)) (node (node (lf 1342130966965370924) (lf 954848892573876252) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430150867) (lf 990866692798906376) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 8781641047976964751372) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195205))) (node (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564851) (lf 963853888912785432) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 1153057306105086000) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023543) (lf 9445804919216218685488) (lf 2023543) (lf 2023543))) (node (node (lf 466969) (lf 123158389833758) (lf 466969) (lf 466969)) (node (lf 12953575583) (lf 1117024660258488360) (lf 12953575583) (lf 12953575583)) (node (lf 13134568226422340206660) (lf 1112518865231642718) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023726687) (lf 8781713149551467921500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15302230178) (lf 16107765955) (lf 15302230178) (lf 15302230178)) (node (lf 127556839325832) (lf 1080981572540874836) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 8781695088973470040072) (lf 136904835899561) (lf 136904835899561)) (lf 3162395)) (node (node (lf 15906218125) (lf 131952670801960) (lf 15906218125) (lf 15906218125)) (node (lf 14832804051) (lf 882782497342382092) (lf 14832804051) (lf 14832804051)) (node (lf 140203907735783) (lf 8191147086930162090010) (lf 140203907735783) (lf 140203907735783)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 1369129474381430828) (lf 109964048859200) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 1044933529236733964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057856689) (lf 1062934181703188506) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113261375783046) (lf 107215269789760) (lf 113261375783046) (lf 113261375783046)) (node (lf 12953526441) (lf 6346391615862070296604) (lf 12953526441) (lf 12953526441)) (node (lf 52232641437727) (lf 1112519962998456388) (lf 52232641437727) (lf 52232641437727)) (node (lf 1153058410315186360) (lf 8707863109667572662340) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129237069837) (lf 123158389948460) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 693629114774667272) (lf 1892455) (lf 1892455)) (lf 70927023841345)) (node (node (lf 57727649128457) (lf 1035953271707844708) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906611405) (lf 1117024664419237990) (lf 15906611405) (lf 15906611405)) (node (lf 1007723) (lf 8560081960708442816524) (lf 1007723) (lf 1007723)) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3539303) (lf 2617319431) (lf 2617319431)) (node (lf 106114751733905) (lf 131955757809750) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869851) (lf 1112496870435356698) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 8781532981377116962864) (lf 2056439) (lf 2056439))) (node (node (lf 14295441555) (lf 878307490654584856) (lf 14295441555) (lf 14295441555)) (node (lf 12953542813) (lf 1008898686111252510) (lf 12953542813) (lf 12953542813)) (node (lf 8265145767599913156766) (lf 1153030368271532102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846119099) (lf 8781641079862801956934) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375858207) (lf 116561319460916) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910645915652) (lf 1035937877941076026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 8117450172732132589576) (lf 131407143526599) (lf 131407143526599)) (lf 141304224686305)) (node (node (lf 15637749897) (lf 756688309945958424) (lf 15637749897) (lf 15637749897)) (node (lf 1958095) (lf 882780298319126536) (lf 1958095) (lf 1958095)) (node (lf 139104127639781) (lf 8707754992490189996044) (lf 139104127639781) (lf 139104127639781)) (lf 3522871))) (node (node (node (lf 1188972293469052934) (lf 3359091) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 169328549208114) (lf 6346382606463792283672) (lf 169328549208114) (lf 169328549208114)) (node (lf 9224371956933029675162) (lf 135801497845808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 8560280138883256778800) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 123158389817372) (lf 14429659287) (lf 14429659287)) (node (lf 4362592315) (lf 900825489865179176) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 130849266335795) (lf 15772442787) (lf 15772442787)) (node (lf 141304224719085) (lf 1062971565098647632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1035945575461994582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 1062924286098538504) (lf 136904835916005) (lf 136904835916005)) (lf 3211529)) (node (node (lf 3288702989) (lf 1116978479159509020) (lf 3288702989) (lf 3288702989)) (node (lf 14430134419) (lf 1062947927477813256) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 147337511141389) (lf 3416479) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564823) (lf 1143997876691959832) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 107764152664132) (lf 139103322218701) (lf 139103322218701)) (node (lf 974935) (lf 8560181070686570725444) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1008911881190506540) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 1153057309863182440) (lf 128108474425541) (lf 128108474425541)) (node (lf 115457138711704186634616894) (lf 8781713156148537688168) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6912548903) (lf 123159530987604) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1117024663211278420) (lf 876635) (lf 876635)) (node (lf 132506789159081) (lf 9445804897225986129928) (lf 132506789159081) (lf 132506789159081)) (lf 3440927)) (node (node (lf 4228259887) (lf 123156846215212) (lf 4228259887) (lf 4228259887)) (node (lf 16443482325) (lf 891789696731340812) (lf 16443482325) (lf 16443482325)) (node (lf 131407411994799) (lf 9445525683944693301274) (lf 131407411994799) (lf 131407411994799)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 97318524526737) (lf 1135012668878323776) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120885333) (lf 1062947927746248716) (lf 8120885333) (lf 8120885333)) (node (lf 1085498367919587504) (lf 8560280126788628873242) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 15033565251) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 900814493943431196) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357382577635358) (lf 135802974240838) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 8389615675) (lf 8781695121958818873412) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 1135014320024813612) (lf 14832345243) (lf 14832345243)) (node (lf 581699) (lf 123158725509166) (lf 581699) (lf 581699)) (node (lf 61029942616103) (lf 8781343808202534502408) (lf 61029942616103) (lf 61029942616103)) (lf 141304359002361)) (node (node (lf 10920940896786378440712) (lf 131956831969382) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 135799081689100) (lf 1695823) (lf 1695823)) (node (lf 16040943843) (lf 7305793435686459179020) (lf 16040943843) (lf 16040943843)) (lf 3211569))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (node (lf 7084346957107568115856) (lf 136354475409528) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107586587) (lf 98416626106394) (lf 6107586587) (lf 6107586587)) (node (lf 2056403) (lf 8191246178216592326704) (lf 2056403) (lf 2056403))) (node (node (lf 116558702772370) (lf 1035935126880305176) (lf 116558702772370) (lf 116558702772370)) (node (lf 16980074653) (lf 1035951070201561118) (lf 16980074653) (lf 16980074653)) (node (lf 140752589668572) (lf 122052099571763) (lf 140752589668572) (lf 140752589668572)) (node (lf 68727732019293) (lf 8781650087062056714310) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579355) (lf 16107724852) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 131954818678848) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 8781532959386884407304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956119745)) (node (node (lf 128105521160329) (lf 109961364504600) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549241934) (lf 891811141637423112) (lf 22549241934) (lf 22549241934)) (node (lf 132507057823917) (lf 999876089399083020) (lf 132507057823917) (lf 132507057823917)) (lf 3522875))) (node (node (node (lf 110511187370119) (lf 3506547) (lf 110511187370119) (lf 110511187370119)) (node (lf 516153) (lf 1080950782188306456) (lf 516153) (lf 516153)) (node (lf 68725718605853) (lf 1112511165563125808) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852433461) (lf 8707863098672456384560) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 4228341807) (lf 1035937876733116456) (lf 4228341807) (lf 4228341807)) (node (lf 57731139264581) (lf 140749501890640) (lf 57731139264581) (lf 57731139264581)) (node (lf 17249050861) (lf 1071984262045827152) (lf 17249050861) (lf 17249050861))) (node (node (lf 1859747) (lf 1135014321366990912) (lf 1859747) (lf 1859747)) (node (lf 128106595147973) (lf 136354475868280) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8560280116893024223240) (lf 132506789404873) (lf 132506789404873)) (lf 3326217)) (node (node (lf 1450157) (lf 963857191340261406) (lf 1450157) (lf 1450157)) (node (lf 6241820755) (lf 1153057303420731400) (lf 6241820755) (lf 6241820755)) (node (lf 13503584176538450182222) (lf 9445777877827245113356) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 2023575) (lf 9371810764144247308312) (lf 2023575) (lf 2023575)) (node (lf 121510330736797) (lf 990899682174271556) (lf 121510330736797) (lf 121510330736797)) (node (lf 2023639) (lf 990899676335702084) (lf 2023639) (lf 2023639))) (node (node (lf 10404368998033204142098) (lf 954870334661230632) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 7231754255613330292744) (lf 15369789637) (lf 15369789637)) (lf 141304358887647)) (node (node (lf 15503532199) (lf 123159665205334) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 9150621006130030886998) (lf 1794253) (lf 1794253)) (node (lf 8855486620552901755048) (lf 693631313797922828) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277089)) (node (node (lf 12819243183) (lf 131953073455150) (lf 12819243183) (lf 12819243183)) (node (lf 6376054867) (lf 76971183071244) (lf 6376054867) (lf 6376054867)) (node (lf 9372026984762366017710) (lf 8191237158922709663770) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 125357748519012) (lf 132503030849705) (lf 132503030849705)) (node (lf 189124053745748) (lf 1071955127001006092) (lf 189124053745748) (lf 189124053745748)) (node (lf 958563) (lf 8781650062872800903194) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 16107307075) (lf 5570224147) (lf 5570224147)) (node (lf 4228341787) (lf 1008911880116764700) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 1112511167039520838) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 999907975236288582) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286285) (lf 123158389964846) (lf 1286285) (lf 1286285)) (node (lf 1630403) (lf 1117015864568119342) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 8117360100739585015816) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358969585)) (node (node (lf 97318121824393) (lf 136355548954691) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 630578722608611336) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478821) (lf 8560172032700990390284) (lf 68726792478821) (lf 68726792478821)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 8855301943827497287824) (lf 131956831551590) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832853203) (lf 1112518860668239898) (lf 14832853203) (lf 14832853203)) (node (lf 1728691) (lf 9445624775231123537968) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1144021517937393688) (lf 1237015) (lf 1237015)) (node (lf 16979959965) (lf 6420241649148895789096) (lf 16979959965) (lf 16979959965)) (node (lf 17181712604) (lf 127550328799283) (lf 17181712604) (lf 17181712604)) (node (lf 14020102025499227619436) (lf 9445795924111591833670) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 2080612377) (lf 109964250529850) (lf 2080612377) (lf 2080612377)) (node (lf 1026937276964839618) (lf 1135030264285593664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 8191246156226359771144) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171569856)) (node (node (lf 7181131821) (lf 1134990678645768216) (lf 7181131821) (lf 7181131821)) (node (lf 5839167571) (lf 74774777298952) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 1152998479011381260) (lf 139104127590605) (lf 139104127590605)) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 1008901984243531800) (lf 1564857) (lf 1564857)) (node (lf 1567320846287716380) (lf 1112519961656279088) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980549861) (lf 8781695110963702595632) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910025) (lf 878304192522305566) (lf 1677910025) (lf 1677910025)) (node (lf 8523341871) (lf 131956429094952) (lf 8523341871) (lf 8523341871)) (node (lf 64328477483077) (lf 1112518865097424988) (lf 64328477483077) (lf 64328477483077)) (node (lf 16980549853) (lf 8707863122861712195676) (lf 16980549853) (lf 16980549853))) (node (node (lf 15369347241) (lf 15034024003) (lf 15369347241) (lf 15369347241)) (node (lf 127556839325892) (lf 131956832010342) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803301) (lf 8560289124092278980616) (lf 136905372803301) (lf 136905372803301)) (lf 3260685)) (node (node (lf 15906250925) (lf 109962438246440) (lf 15906250925) (lf 15906250925)) (node (lf 7852433477) (lf 792710503654096908) (lf 7852433477) (lf 7852433477)) (node (lf 13503584176538181550126) (lf 7231916395095520575514) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3195211))) (node (node (node (lf 112161730035853) (lf 3309953) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825639465) (lf 1008923974476415000) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 1112511166905303108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 1071964470836330564) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008776339) (lf 1035935127954047016) (lf 102815008776339) (lf 102815008776339)) (node (lf 8657575985) (lf 1080980470344876076) (lf 8657575985) (lf 8657575985)) (node (lf 134705812644037) (lf 8190984947447971807240) (lf 134705812644037) (lf 134705812644037)) (lf 140203773386943)) (node (node (lf 15503581351) (lf 1144031966183538774) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 136355549806712) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 8707556834106585333772) (lf 7449976939) (lf 7449976939)) (lf 3408169)) (node (node (lf 16040583343) (lf 117657408553012) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 990868890009886732) (lf 5839052823) (lf 5839052823)) (node (lf 9372022478413690945710) (lf 9445615755937240875034) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3227993))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 548869) (lf 548869)) (node (lf 35737416622121) (lf 139647641436212) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 999897532962947084) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 990876586591518746) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892968607) (lf 107214061830190) (lf 13892968607) (lf 13892968607)) (node (lf 8120705081) (lf 1135030261601239064) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1062957272185798724) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 8781641078763290329156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 107213926858796) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 1117024660526923820) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 6493947543058389352456) (lf 15906676933) (lf 15906676933)) (lf 9408965512754617893054)) (node (node (lf 57727112241161) (lf 136354475827320) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 1144052858850623612) (lf 14832738501) (lf 14832738501)) (node (lf 8255299691) (lf 792710505600253964) (lf 8255299691) (lf 8255299691)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 106114751766673) (lf 139651399680126) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376104027) (lf 806241100657721370) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 8191237171017337569328) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 14161207443) (lf 14161207443)) (node (lf 16845856923) (lf 131956428996636) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 1071965570347876403) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816731) (lf 8191345269503022563398) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080595991) (lf 1144021519413788718) (lf 2080595991) (lf 2080595991)) (node (lf 1459221260487139394) (lf 1144030862041055284) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777095) (lf 9445525674049088651272) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751857)) (node (node (lf 15637815465) (lf 1144050657881211000) (lf 15637815465) (lf 15637815465)) (node (lf 1695943) (lf 806241099449761800) (lf 1695943) (lf 1695943)) (node (lf 1639378441399517228) (lf 8117459182130410602508) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 1135043455203901560) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 891811144321777712) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 1071953475720052784) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893331) (lf 954870333855924252) (lf 10268893331) (lf 10268893331)) (node (lf 138550948757660) (lf 9150368779262130241576) (lf 138550948757660) (lf 138550948757660)) (node (lf 15772459235) (lf 129754385449040) (lf 15772459235) (lf 15772459235)) (node (lf 139105067180253) (lf 1071977664975962192) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 158333969612828) (lf 963877535526600768) (lf 158333969612828) (lf 158333969612828)) (node (lf 12027736550504384708614) (lf 123159531028564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760168) (lf 990866690986868744) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3547567)) (node (node (lf 1342130966965354530) (lf 963856091828633628) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698586323) (lf 1112510063367127048) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368015970476) (lf 9445723834631716569100) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227973))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1466535) (lf 123155503284248) (lf 1466535) (lf 1466535)) (node (lf 123709890928845) (lf 891820490371940420) (lf 123709890928845) (lf 123709890928845)) (node (lf 991351) (lf 891820483728162884) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 1035935127282958366) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 1008901985585709100) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170628) (lf 1112519964743286878) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 69827243663423) (lf 8707908159957497610334) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15302230184) (lf 136352865214584) (lf 15302230184) (lf 15302230184)) (node (lf 127556839309448) (lf 1035951073825439828) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 9445777875628221857800) (lf 128108474212521) (lf 128108474212521)) (lf 3195163)) (node (node (lf 15906218125) (lf 1116985076229275688) (lf 15906218125) (lf 15906218125)) (node (lf 14295916741) (lf 882803942651101196) (lf 14295916741) (lf 14295916741)) (node (lf 132507192058031) (lf 8560081968405024210970) (lf 132507192058031) (lf 132507192058031)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 1369129474381430824) (lf 123158188392512) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108003719927611542) (lf 1044912087350706188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347121) (lf 1071941381092147226) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113261375897744) (lf 13423370384) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953526425) (lf 1080950782456741916) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 1153029268759904324) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 8781650085962545086532) (lf 2056315) (lf 2056315))) (node (node (lf 6241361933) (lf 1035935128222482476) (lf 6241361933) (lf 6241361933)) (node (lf 1153027620231119024) (lf 9372080991117006307372) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616163) (lf 8117261021547782684680) (lf 61029942616163) (lf 61029942616163)) (lf 70927023808577)) (node (node (lf 57728185999369) (lf 131956697751652) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738445) (lf 1135043461646352504) (lf 14832738445) (lf 14832738445)) (node (lf 16040960235) (lf 8707655913298387664908) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607913) (lf 125359359131748) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087635) (lf 891811142845382682) (lf 6376087635) (lf 6376087635)) (node (lf 2023635) (lf 9445615768031868780592) (lf 2023635) (lf 2023635))) (node (node (lf 14295474323) (lf 109964250251288) (lf 14295474323) (lf 14295474323)) (node (lf 16980123835) (lf 109961766404126) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918371161129118) (lf 1153057307581481030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9372081034554964132026) (lf 9445723866517553774662) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960982613777399830) (lf 15032934452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 131956429242426) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191)) (lf 141304224555201)) (node (node (lf 101716705222793) (lf 774702708455473176) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549241934) (lf 882803942382665736) (lf 22549241934) (lf 22549241934)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725)) (lf 3359035))) (node (node (node (lf 1188972293469052932) (lf 3391859) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387172460663054386) (lf 1008892088638734360) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1810525) (lf 990890336124108848) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 8707854091473201627184) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 131954482839580) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 1008911880922071080) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 130853897093200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224719069) (lf 1071978764487606352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 319523) (lf 131954280783936) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 125359359590500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1071931485487497224) (lf 128108608659657) (lf 128108608659657)) (lf 3227913)) (node (node (lf 7315267629) (lf 756691608480841758) (lf 7315267629) (lf 7315267629)) (node (lf 14698569875) (lf 1112518859460280328) (lf 14698569875) (lf 14698569875)) (node (lf 69826438324327) (lf 9445732841830971326476) (lf 69826438324327) (lf 69826438324327)) (lf 3162439))) (node (node (node (lf 1206988891270258692) (lf 3441021) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2023615) (lf 1008908581313396760) (lf 2023615) (lf 2023615)) (node (lf 123709890863261) (lf 107760126132292) (lf 123709890863261) (lf 123709890863261)) (node (lf 2040055) (lf 8707755023276515573828) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 878304193193394216) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 1080969475228434476) (lf 12819226783) (lf 12819226783)) (node (lf 15638241507) (lf 1112519965682810988) (lf 15638241507) (lf 15638241507)) (node (lf 115457101795695841518534718) (lf 9445795942803289505896) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6912598055) (lf 1035944475614822484) (lf 6912598055) (lf 6912598055)) (node (lf 1486246157188972610) (lf 1035951073959657558) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835670185) (lf 6493947545257412608012) (lf 136904835670185) (lf 136904835670185)) (lf 3178785)) (node (node (lf 7449485359) (lf 131952939237420) (lf 7449485359) (lf 7449485359)) (node (lf 16443416773) (lf 891811141905858572) (lf 16443416773) (lf 16443416773)) (node (lf 140203773485231) (lf 7305793443383040573466) (lf 140203773485231) (lf 140203773485231)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3293535) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 1144019868133081152) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167513) (lf 1062926485860220940) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837104) (lf 8707854079378573721626) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456905) (lf 15033983120) (lf 11879456905) (lf 11879456905)) (node (lf 16711622809) (lf 1008900885000323100) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357382577569822) (lf 990900781685899334) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 8523833435) (lf 8781713136357328388164) (lf 8523833435) (lf 8523833435))) (node (node (lf 10537361549) (lf 1144021519279570988) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 1035937877135769646) (lf 680003) (lf 680003)) (node (lf 57731273252903) (lf 7231916385199915925512) (lf 57731273252903) (lf 57731273252903)) (lf 141304359002353)) (node (node (lf 11879653543) (lf 1117019164512288870) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 16576544819) (lf 5436465223) (lf 5436465223)) (node (lf 16846282987) (lf 882782498147827724) (lf 16846282987) (lf 16846282987)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 8855301943827497320616) (lf 138553498665084) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255135771) (lf 84670381948954) (lf 8255135771) (lf 8255135771)) (node (lf 2056371) (lf 8560181059691454447664) (lf 2056371) (lf 2056371))) (node (node (lf 14228324498) (lf 131954482806808) (lf 14228324498) (lf 14228324498)) (node (lf 12953428125) (lf 131956429013022) (lf 12953428125) (lf 12953428125)) (node (lf 15101313244) (lf 122057803939920) (lf 15101313244) (lf 15101313244)) (node (lf 70926889492573) (lf 9445732873716808532038) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966579351) (lf 136352529055796) (lf 14966579351) (lf 14966579351)) (node (lf 954875284611965122) (lf 9298113881832055013440) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870068535266164902) (lf 9445615746041636225032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141303419248833)) (node (node (lf 8560118009301034123400) (lf 123155504037912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 22549241934) (lf 1112497968739041288) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091597) (lf 1044912086343876620) (lf 139104396091597) (lf 139104396091597)) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (node (lf 516119) (lf 1008898685708599320) (lf 516119) (lf 516119)) (node (lf 68725718556701) (lf 1112516663121346608) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 8781650074967428808752) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 878296495940796446) (lf 14429642887) (lf 14429642887)) (node (lf 4228341791) (lf 131954818482216) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 140754065293392) (lf 59930162520133) (lf 59930162520133)) (node (lf 17249050845) (lf 1071986461069115472) (lf 17249050845) (lf 17249050845))) (node (node (lf 11611218083) (lf 1144021520621748288) (lf 11611218083) (lf 11611218083)) (node (lf 110514274869385) (lf 138553499123836) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 8707854069482969071624) (lf 132506789404841) (lf 132506789404841)) (lf 3178765)) (node (node (lf 11879686285) (lf 123155906691102) (lf 11879686285) (lf 11879686285)) (node (lf 5704933445) (lf 693631311851765772) (lf 5704933445) (lf 5704933445)) (node (lf 13503584176538450182190) (lf 8781713105571002810380) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3293511))) (node (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 9076653869361316282518) (lf 123158725328920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 990899678147739716) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 999906875724660804) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501156891) (lf 963877533915988008) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592305) (lf 123158725492780) (lf 4362592305) (lf 4362592305)) (node (lf 134706081112293) (lf 7305541231908302716936) (lf 134706081112293) (lf 134706081112293)) (lf 141304358887615)) (node (node (lf 11745419427) (lf 1035945575126450262) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 1117024663345496150) (lf 1925325) (lf 1925325)) (node (lf 9150634525732254580904) (lf 8117261023746805940236) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293473)) (node (node (lf 131404458762415) (lf 105562780467252) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151175) (lf 98415686582284) (lf 5839151175) (lf 5839151175)) (node (lf 8855513644349823500462) (lf 8560172040397571784730) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 106114751783057) (lf 126457260146790) (lf 106114751783057) (lf 106114751783057)) (node (lf 189121772027928) (lf 1071933685114978316) (lf 189121772027928) (lf 189121772027928)) (node (lf 811091) (lf 8781713113267584204826) (lf 811091) (lf 811091))) (node (node (lf 1237139) (lf 16107724944) (lf 1237139) (lf 1237139)) (node (lf 8254873627) (lf 123158725361692) (lf 8254873627) (lf 8254873627)) (node (lf 123710025162911) (lf 1044943977214443590) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599019) (lf 1044943972181082182) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345229) (lf 1035935128356700206) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 116561655005236) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 8191147077034557440008) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304358969569)) (node (node (lf 128104984289447) (lf 136355549569144) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 1112466082901360648) (lf 7449731143) (lf 7449731143)) (node (lf 68726792478765) (lf 8707745985290935238668) (lf 68726792478765) (lf 68726792478765)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 8855301943827363070096) (lf 1117019161089736806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846135515) (lf 1071955127940530202) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 990888681219424304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 878294296783290396) (lf 2080579607) (lf 2080579607)) (node (lf 105565599924380) (lf 1008900885805629480) (lf 105565599924380) (lf 105565599924380)) (node (lf 1859683) (lf 127555362160720) (lf 1859683) (lf 1859683)) (node (lf 14020102025499227619420) (lf 9445804931310846591046) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362330141) (lf 1116999922454822970) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 1144037463540351040) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 8560181037701221892104) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506746634698944)) (node (node (lf 7181131823) (lf 1143997877900525592) (lf 7181131823) (lf 7181131823)) (node (lf 6107603027) (lf 135798813491208) (lf 6107603027) (lf 6107603027)) (node (lf 130307497500845) (lf 8191345237617185357836) (lf 130307497500845) (lf 130307497500845)) (lf 3522881))) (node (node (node (lf 756688309946753158) (lf 3424633) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1515687) (lf 864774695634239512) (lf 1515687) (lf 1515687)) (node (lf 1567320846287667228) (lf 1153018270220443696) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980549845) (lf 9445777897618454413360) (lf 16980549845) (lf 16980549845))) (node (node (lf 204823) (lf 878307491057238046) (lf 204823) (lf 204823)) (node (lf 8523341855) (lf 1117015864165466152) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918533) (lf 1071977669606621276) (lf 64328745918533) (lf 64328745918533)) (node (lf 16980484317) (lf 8781650099156684619868) (lf 16980484317) (lf 16980484317))) (node (node (lf 11544101026) (lf 15034024131) (lf 11544101026) (lf 11544101026)) (node (lf 110514207752328) (lf 1117019164847833190) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789388489) (lf 8707863076682223829000) (lf 132506789388489) (lf 132506789388489)) (lf 3293453)) (node (node (lf 130304007577741) (lf 123156577779752) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327672045637) (lf 806241099718197260) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192090855) (lf 7305703371390492999706) (lf 132507192090855) (lf 132507192090855)) (lf 3244363))) (node (node (node (lf 10671497351) (lf 107212585435160) (lf 10671497351) (lf 10671497351)) (node (lf 3825639449) (lf 1026943870544150552) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344028) (lf 1044942877702815812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283625) (lf 1153029265336959044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 837756402579759250) (lf 131954482937896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11806492703664705568816) (lf 1008923975818592300) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334)) (node (node (lf 15503515783) (lf 125359359549540) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 138554573062268) (lf 1794243) (lf 1794243)) (node (lf 7315742819) (lf 8781343810401557757964) (lf 7315742819) (lf 7315742819)) (lf 3457321)) (node (node (lf 1071961176731410598) (lf 15033565236) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232641470535) (lf 990890333708189708) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192107241) (lf 891797393983979546) (lf 132507192107241) (lf 132507192107241)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p46784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42760718144a1370da484cc3d9212f0ee484ac45b212741143f4502d826a40b241ac83510ce1fa2848c10f2051423e0139080a11b008c840d02700d5013e1c39080809b013c000804ca1170f647df4fc39e7e136c7e1508987d60cf2840c31b210211ea843c3e907c641c2842c31b06793c160648f04a1071d743ba814aa1030fa41f19072a0ff05cc0ff507d852e09da83dc0350126023283cc0931ecd41de01a809300c541d63f887798f6e1de2839d07107093ef633a8fbca0e3165c2ca863ea0df060c0b1506da0d63a8c1d08e9ca0d70e6c1cc8eb4a09b08340f4904d012141a60e785a6a0cf06340255065803a0e12831c0db0169418637e84aea0bf1bd42fc505d8cbe18fa82dc3210c7d4166071814aa0af1e0c419505581d209da829c0b301b60522828c3d3016d1d863db8760a09f036c059504d824a051a825c2fd028d412630286f10bf11dd64228774a08f1e54106504590ce2012821c8670ee2051a207c675081d4106047903f812240f601a8098a07310ec37a9038a07710ec81cc4b3095d40de01a8093011540d618d838b0a020ce2819c0a11ef540c62d3902f906a219c80f502d814240ae2238100a05301b4813c7610f6e1fc41dc5025802a3dea811c02300d540863cb87eea03f1fa41dc501d8cea19c4258501b86ea0dc480cc6750ce212aa80bc13905e2024280ac2670c7614ca809c37706e2149c808c6070bed403e0d48064a01b008c0254769908a1da2368c6090bf11b1636286d10c7d402e01d8357069d4016802806aa0130dcc803c24b04920082802cf170b4d400e04685e714413d26011818d1e9140062938355069d1e5e40c87969fff1bd439c4ffd8fe220341d8836908b505c618e8f0f04ee0d3c1a88171074600841e6840c9ff706d47fcc0e900c93fde1c383eb066d3fd60b68ef69fe73c5c2d2483b903220ea7f8c38b00f93fbe14980ea9fdb0df41c184ac9fd717a42f083849fd303442064f918ce20bb47c847038ce21c0a7f3c0a100413f9614a81b68fcb1f941b74fe38626009c1d883291fc31f143f44fdf804e3f760358fdb87623f663b087b70fe11a2633786889ebb19bc7ae4fd78eb6012c3a7c8590e9d1a3633782910ad21a327d1c66f0d1921d67d188749fab219c41a4f2d8cde3cb27c9cf93049d3f4e14b8f2c9fa315ac7e44fcf85ce1c9418742a1821e378a077c24301de0a827e6c24305413f2e43b88749f9319bc14a86869f8f09b41874fc59f6e01aa3e2c8670f893f0e7b4832a9f831d943ab4fbf86263ee60138fb900d13d762b78f5c9f7b0f142074fbb862601ac7dcc3291f6f1d843db87cc9f6b001c0344fb3901e21943f3479f90c21e7a3d7c8770f5d3e5e2b08f969f63155c7d7c1750a693eb6275863e9f1b19bc14a8f8c9f5719bc2b286869f5319bc7c64f638cba16c43704f2185e217da3d1c19304b23c843bd476d84b23d8c3b647478e8e1e8a127c241049d3e9e338869d0dfd3e96339854b1f293e8e43b885a8eff212c3bf4fa1848e1aa4154485f90c2217a42ec5b502c51e763ce885c9f3f08ac30d4f9d828a3e6e3ac8f9990ce1dc27cbc65d0b62142c31986e08f7f1d1c3df4e159c2a04246e0482b909620aa426c66f0cb23e5412f86868e931d2442686209f2b131429a4f938f761e76436879c9f231aa4381425184fa09040c38f2304a11e963a487a504b1209e43b88269f1f05f42f385369f1b195c3434f8b8c6e09da786c2471e193e2612386710d5218fa7c3ce2b0d6e3892786c6a91e193e1641388770ef53e0e0e88f818b06169a3fbc8770fed3dfe34e87009efb054c0c04f7b888204027bcc675019a0f142064f778cde19647a94b918cde2e427bac2591e421ee253ec66f14f93dce3398179099614ca5c8c2950cb61a2a5c7cb41171e1c345c84f71814204027b7c6610a150c3614981b6860b0c34182827690633d0426d87cb0a8e1d163a288309edb07941c8807a9ed73cfc7a08f69906e1f1e42c87c69ecf0e3c08f80789ecb0a4434647fb8f8a219c3fd479183e209643c88f6390c21ea21a7c31d069d3d863378f5c9ebf0e2c03d4f5d852a1a3253ac2cf05ba29d27adc6250c6a0fc27acc1d700f53d5e14980cd01d53d560ba85369ea70a543454a7b94f62a127a8c2970d1929f614b868a94f729f420a8a7a9e9f05f426285329e9b19643424f4b81aa129c179840d0c6a1c0a7a4c06b1e8f082c7a2c75910ce1e527a1c08b011a018c03080d505de0a4c787478390ca1e0a7a0c31309b60094195474380d61d6c3a187c706553cfe26d85a49e7b1d7479dc84510111e2e3a2878a9e73163c1c24f37888618fa79ac6d90c7d1e1643387849e67111c1c24f31805e012a797c58903de070a796c6570d113cae0d980629e530a3c1874f2790da213a3e7c8650f9d3c962c185a49e4709643cd8f2190ee1e9278fc1a500c53c763c188650ead3c6e0d680629e33144c57c4f1585e61a7478a476590ca1d9278bc83b10321d7a78ac67109421c643814f1381560082788c3a90bf53c3e339817504ed3c3617682a89e170eb40484f0982b20082783c38b06713c1614780ea9e0719c42f88f0182fa14e2572cb8d0a7e2b9277fc1750a653bf6066840c9df706c40cf827696eb19ac3368b7496230b341678b109df309ec17f4ef78982147277ac15700413bce13d828514d5) (q (ReplayFast.packedGroup 6 0x46d60ef8f5ea0bb1a8482e51b38f2e082a8d8c417068d46be2839084a35b0bb435487069f5b13dc7d651ab898a14ca8d4c4e310461f7a8d3c37106fa17128d2c82b04b1468e0f4820aa3430f14206519f8c0617128cec58f0bfe17128cdc18d0096450c1945199813603e28cbc42d01f1465620480d8a327109c22d51918ec201a28c7c7cf0f8546363e78344a31718348c4c4fb0b89461e24988150fa946163e7874aa3070e2430684f90b8946060d6805ea2ff09dc8bec0cf01a600828bdc6b70b513cce1d48f32a2f313441e99084a2ef1adc2d351759ef20d328b9d143065545c63a587cf068545be1b88078a2db001419447e58fca070a8b5c7a922d3200c22d516783ae01da3f2c78d0fc945961c58078a2c71edc43d5161821a01b2801c1552005457e4178828a2bb0e9c02081e90121456e013915987b20ca28abc153004145561f3863ea2a713d4284863ea2a314bc7be514f89fa17628a4c765085a452407a514d8f4e21ea8a5c765085a03e48a4c0110f51451e28983448faf176427e87d6a28b0a6c0e350ed804601a2844c387211143760138328a1a3160c3d450a986aa447a836c3a520d7149c2fb506183a6408a824c1f9011d40e61d2834ca00713bc29184cea0030e9c02080909feb006c0594fe98a4e0d3a7a1c0410fc106760ce81af04ed3be61d3804101153bde00581c290fb0e1c8794877875a400a436c0351e8521ae31690d090cf0e5c8904865872e0eca430c313215121661d690dc90af165c824485587524182429c66b1fe921463358ef68a3f19ac28f45218cd6148228ec66b0a390ca61898328865b0c4c196432786260c9a195c3130655100633684008cfb199c33e46ed8cd21bb2374c6690dd11bbe33486ee8dd719a43754341862a0d021a3c315068d0d1618a8344909f14f45b042538482094a126c24104990d0e18a834290970b3477c4845903641b241fc3ab21d9206e1cb906a8fc30e9480047c1875240e23dac7c10f691e063e087808f6f21843f047a790c21e9a3c6c7b70f191dae3db876a8987219c26147db90ce1f6a21cc81b0871208e4258822905f21b4427482190da21aa40ec86d10411ec643687b08f1f21dc3c74819903221f2062c84501891ffe42287fe878721641e1480f90b220ba3fec8590ff91f4e42c87d28f5321943d4480190ca20fa3f9c865101d188642b86208fc7215431047e190a218823efc8530c41130e40e84c28873200421c43c38fe60f0a1b7c7e106dd1f763ef836e8fb71f741b747ab8fc60dba3d4c7db06dd09663d582588f4f1ea412c47638f4e0962062c76301893f4e3378fd28d1b1ccc3464faf8ce63eba7d8c6731f613eae1e68fe89eff19c47bf4f8f852a3eaa426c6731f1d15362a6884c9f2b19cc7ca4f4b8ce23d2a7a8c66f1ea13d363378f4c9ecb19bc7b24f538cde3d4a7a7c6731e9d3d563398f5486a70c741a946ff8ce21bfa779c2871de50aa612382a88e0f19c438347018ce21c021e8c31f07a11a2e337868a8d0f19bc34346858cde1a1219bc31b066d1c1633887048a6b19cc29a4f018ce63c0229cc6730a7114c633985309dff19cc77f45338ce614ca29bc6730a6d0d4618e8350869b0c741a644cf8642133a19dc31b06753bf633a8efc881719d420544138cea104a206c6750819104633a8410867b0c6c19e5111875a444280ac63120293dde2b28f7696eb199c5ba4f0786363c1a40ac8451029450e3e2874ca283069c0b0433d870e0fa4284833ca27f0e941c25109887e442289ec4d102c144ee0d2805ea2730dc41bd847ca26f07cc7be484783e609da27ec819108d13b627684fd0c7d44d61c3833986360d9419c50b5870e0c6c19f90b51fed44ce37285da9fef0c6c7fb5131875a07e42fb475990ce1d648974039806e00e2897c1d100d53fde1b28ff6807300e413b512d8afa176a895c3b30fd244a64338759224f074403651259f0a064a7b4cf690b49448e0139118a243008c88c511f86363fda88ec7f100921d563db8754a23719ec5aa51199fb601a288bc02f2019445601790d29e4f09643108f270f4d444e0d58276a22300fc0fd808ca21f0a3c059510d878e1132885c13104ed442621e863ea20f003c07c4743804e1d0a836d06d073a0e7c7675043a0e217ca402d043100906d60da82768f5b09643e087aca20b3e6422e476790ce1d9a881c01b016d3e667cc8804a2030d7c2ba50ff87ca18fa87ec1ad02cd43b6223813521d943ee0c6804ca1f31d3487bc8670eb143d618f8384a1e70c6c19c50f18046430a86ac02f21a943be017802321b343640344809901221143e450ed820243ae00a808aa1d31a9c38150e7804606340358f459e8a0842872c25d03fd438e7a2820ca1c313440b150df806a017a86ec6f703fa17e286dc02f004643663ac886721af1d3486950d58046434e0718048a1a318cc2cb85350bf9433e31f907106420e12866c0050385432e12f81fea193157c0b147998f6e1e62863c277218b06a4074805ea1870634798484f909e1882860c14d02c142ce85980f8a17f044485ec0a1017142ee00a8104a173005c0b050b7802e057a85ac3eb0a020cf2859c00f038d42c600281c6a15f11bc1c250ad86360d6c7fb50ab89a21692844c31b211142a601384db0e85429e1e9845aa14b0634851c0e300994286084909f8252) (ReplayFast.packedGroup 6 0x1a86010900702ee09da34fc69f0d420e129bac29701d54dce16e86eaa6e314f4428536f802e05929b6c1ef03894dae1ac803b1fd14da618d838707092e467bb8b9106751d0e1898742a6cf193422b86bea6cb01041d3808ca6c71a443754f7f8e2e0bc42f58f7ea6c31794382535f9fd61c029aec399075e3ecc248535b8b1e171a9acc69d0e054d5e213845ca6ab10ec1d48384a6a7451c0008068a6a3180c1d685f6a69f0e6c1d95309862a4c22788c6f51e214d36017934ba28e4d269808864a68f075c03e5345821e44629a1c2f30e0d4d06358847a9fdb0df47f684ab05e61c0299fc14f02de070a99ec77f0f414a369468f70a677064c99a84e2a67310ec97d53378706171299ac81d0ef90c1601e8304a667047c03e53318b2616448aac3ef22a94cbe21692aca65b04447b8532ba63a434a994cfdb26494c9e3b08ffca64b008c991c10f00d14c861cb931fa22a4c7698283b0a637110408151458f0a43dc2c181d10fb601ac2128005228a040a98cc10d262f10b422d50b18f0a43dc2c181d10fb601b403580f121610dbe1b78f3b08b14c563378572a62718348fac5cb0b8a1a7c8fa5287a326109c94353118fd20ec2987c5930b220fa41f1863ea61b20ec2d2530b8f521f9a984d1470afa4aea983c7e7075d4c163aa87f0a5d74bac1a253038da611ea89ac50722694c063e987eaa3cf163c30181f9075a44448f385c4a5ff3f6403452fda126117a97dc3ab09594be62c192f78b4a20d443252f5a3c641c2979c7ef07654bc601192ef90ca3f6403552ed885a1f6a975c53f1e61403e074900ea5d312cc24052a5863a4a92973c52b04ed4b9604980789f870c4c7e15159804a4562971c58f0bf14b863c58f2ea1af009486b52df87a6107a041c37b01063dc2960d11f2582422296ec1a903323bd404f8276a5b7453c3d552d98012434a8b3c09522cd4b5e1aa9034a5ab47b424952d381b602da968c7a92571204e1fc8812a59f0fe42495275839e49d2966c02525970f64404d28310120ca2964c39f23d1211e42392c7826e022a962c015016d4b0e1c58337210a4b062808364a57f11142219288a57b10b4941529fa53e000c8b452bb8fa61f7295cc80325054ade79d9282a4771d2491d52b587b24ace9418803100e1d943e380f500060ca2958d04525054abe1f690fea55b160c3ed51e586b64792955c11103ae3fc2954d03705de41ea953c3ab027240da952c3a520e54a8e2c181cf03854a862c181c2a53f4a74194486d874e00ec1a7886d06994a764049192a5371adc22f5299850219f294bc27103fd4a56240847d0cbe1a7c31f5293812a3d62948c6a905da1c02947c2f504794a361758102a5170eac09a90369eeb077c03d476d9eea0bfa097c76d025d4a2627885030c7d412604a9048a50f3cec1b752858a02058a941c3d908b54a061ab911ea4f700d404b8847033a49ea93fc1310266067493ec27724f703a486f527981aa10423fdc42b1f9906d619487fb083d06860d081b4a2d310b4919876522d149de07480b2a4eb160c79f5273886649c61d087a8a4af00d404b9257227549be050802102a609dc09981f5011149b608484330252204e249881110261d9c3e980f500120d0a423c08b108e0232935c3d10c7d49a60e68f2ea4cf024417985fca4cb043c900526383f607f413b526187ca47da92fc7570f9e1d7c3c5914700163cba89dc035012e44ea92ec09124b704dc92cc13904ed495e045808d01d2039c423c2ef108d3c7e01a80971e3d49561e6840e957f081c55f525383d20232928c115249f0284081524da49644528b8d115005e0e741fc9170a4971d3487b90eca49307443b0806aa48f04940a252458146490e20183d0a483134491fc1d10b4948f62809088a47721a435e523981b60512831c09b20c548de04d80f4a46b097409d5233825210cc07a5231875a022a917c03d007e09da907c389241d48b61ba844b089248ae8a99084a28f0e7c8a3510b8266442a914d1f70709489e0b6912510a5489617d86eca4470f9c8a95201862a4802910c01702c53c762c181d1038e3c74036521f896212b490ec6f50979486e87c9114a40b0c74902521981ce09da90bc04504ed485630685c4a42715f42d25211871a1b641f684829e67163c799520f8a0e467a906c3eb0171482e8fc8068a41307444304fe9874a3fa214ec29d053e3c9a903c39103ca01f2902c58f227d480e1fc91fc969b0fe42898b4ca4030f647dc51ff814202ca8fec39f0a260d028fdc06b23f33edc19551f78b2647d62c8863ea3e70fe41a14f35871a0e1424085931e6947c6884863f0b260e128efc3ad0bfe163c27d91dea3df13e484451ed8fb620428f5c31b07120e128f4c5890fb547368e690f0a3cf3e542fb51e5871213e487951b7871246da835c58f074a17fc83551e381460f428f0c01b02c1472e8e59116a3bf400c8e851dda04643e480651dba1ee47660e6806aa3af0e2427885030666442424185ad07094756224863ea39b1d3487b91cca3a720a440e84e2a3a30e342e090f58db21b1c88490f50c7d473e8e590f0a0bb0f1c82e51cd839a408a8cfc58f03b2467a8e5d0f9204547263a78048a38f141c84451c5875a40da8e1c4450c7d47063068238a37f002c1a246cd8d9a18fa8dec38d23771b4c2e051b987120d5c8dbc50721e5))) (q (ReplayFast.packedGroup 6 0x3548635477990a21b2a30c0410fde518427e836d0ba94e160fc809526c943fe849845c88df11bc6cf81db83b6047404a807688df11bc73d90ff012e34cc8139384a1ff39ec2379477190a322487f94830fd243dc9c28d3324ae437c1d583a701ce3a347378411290b0fe45155483876621941cd8e6f1d2e51ee0fc9364a70b008c023947700d6072c1b3855f02cd43fe73d846f190a32241dc87e921ee43fc69990ed020e04241b38df90c2220fc25d50ffa4ae0eac1d384bb0c220d7250ec03500c511be237809508de08cc1158e7b28ee367c50e90ff072a0e6c1cb8e971cde1824a398041069a3a6474983f30cf6038c1dc84210ffa1faa87fcc8519120ecc99487e91d0a43dc8768107021237e405084410206057c16480b9054e055436e90fe943b025c69949d384b21dfc0c8446f943611bc78f8d3288df39ec1dc87e921ee4e14a3d8e8508de3a4c3088607143a28344e989c321da048c6cf4a1d9cf60ee43f490f7270a1f9c3e787ef09fa11bc74986071d2e0e6c308822113e24d94737802f068a174c5138a1d05ce0eac38249d39d3204fc0a189d3136a4f94513870f0e1a288c7e98a24a70b025c04a822b046634cc6cf938521d951ee2378e930c22113c25e4a1d9d2e289c9f2808f03d216242ed446f88de34cca3b8035012e28749c1c1f927054e16083810f02123a146fc80a1059211a405c446fa70a038ca3d8095045608cc1c9846f08da0b22a3dc53b28ee28744da86091ea251ec74c4a1d8a7628729c2c53b1cf6520c04a83b91b3e1fa43f5802321ee1d3c0349325222a434c0848e851cde00a46fc831d074e028422093850709520ea3b948303f218241d68e990cf614ec046801714463d340b154838a7651dc50ec6130e6214ec4ee8a230a86150450e8a1f098a3d3c9b28530a903005c7b9834e8faf0e7c3eb9444a8ff00ec1a7547d898a14c2a3dc67b144551e606d804ca60b4c140255477844a087411881831cf6069469994771b3e51e49b28e6ea8f321949829116a8ef01ec03b8371071e02340478e85005201040928e6f10ca1fa43f587670e9e012c001811128a637e28c2c2cf0f213cc60178f31230a451a7a3cf4700d951d60e68d9ea8e701047f454719bf23a34a37c113205951b60cc946b82a6057aa34c09f01ce02daa33c10d01e950462c49410a8cb1414279863e8a9319dc2a48545030613440b354638756022aa30c3a70fde1f9c27e87f3092e124409283f301220d4c0f4850d0bb9517e1cd83991d1d4cde1ba9336a8bb0a0412747ad84860b5c3d6545b82da147e260851ea0230eb40fc9010a8b30eb4020852d069d4bae01287e90fce1fac3e287cf0e9e4bac19549c788960a9c4e345878afa161c8d45457a7764f32a2ac4fb072207948ce5187805e0fe48c38342a8a710b408580f4a8a3073c2c1944f876a513641a85a4a8970094194544986b643caa23d33f10a116ae1c683830b56120aa22c02f0689510e35885a2a883074c035543f85fa052a278c4f10a06442423d543d804650ee087924ca56b042c1b492b4a873043c9665437878a50d606a840ca86713ec2e15431821e50be22e9191a3222032a16c0a907a150ae07193f8a8530d5428090f2a84f3f0403454258536508e0f481c8a8431b542e15303887612cc981541f9df2127c50d541d821e3cf679e806ca837127c53b541986aa46da90bc043242d505e1c58336a82b3f644325413826a0412a08c6e50ba9503e06484aca66b4cd4274540d839a423aa05c02f009150261cf8342a80f440c0b25405a04e4e1a89fc31d227d500e2608f26a80304249c353ff80820e9c1a653fd819a103a9fdc26d04ba03aa9fcc04d27ef1d3c3f583b8a0cb015c4e6d3ef0171271e8328102938b27344e28415138d4c7698e80488edf1dbc0a253f5868a4c041d953f3824a3c2a9f8c0b727df006c0b152c5a58a017a9f6c38721094fae0c1804ca7d31b7c36e850aa7cf048405d53e589420bcc3825333871e4cca9f1c0ad00414f8602e856d06c94f7e2068a7aa7bb07649ad53db8a4e01049ecc40d06a54ec69d88d84a7af4eec19553d5804a01229e9c02700d54f4612580b8a79f1b5c23f53cd89b60caa9e5c60126b5482e013920aa793034401053c78a5a0d4a9e2c38306f64f0e33986710bf94f060678020a77f1a449b186bf104221e29decb4b14ee10645aa43b787320eda9ddcfe107654ee61c183750c02170294cc64925314ede3a38872a76b1ebc4344fbb804e3eea8cdc38306f62dce33986710be52dae04f80b296c700948cd4a7b94f62d8c5b9841716d52d8e20d841916c54ece56b8b5b0a862d829d8c3f91b154ebe2be839b0f511b4637a86d0a75b04941f98498a6174c2c1da53aba56e1d729d4c10d085a03d279ecf3d08b54ac695887e8a74f0e649d2d3112747109c1cc87daa74310b49cfc10b25051216000938a88ff11fc1ba8484a73b0bbc0ff539b8212074c03640d381a603240305399804e4c8a9cbc3f9083d4e561ab886ca7270e741fc926ca7230e4403c538f8b06071a9c6c02f06854e2e1ec938987623f841945387804e01a29c2c31d069e00842ef8f72a2df45bc83d5383875a02323efc77f0fbd4e0684983b4a6ff0eb483d537d82da14fc0ca537b8e0a1bfc12e86250d11172e2b78f528b87170c1bb85caa6f3179c9bbc17d0a65) (q (ReplayFast.packedGroup 6 0x3fec13b44c5898a154477f553f8a020cea819c115206554f61ab90f2aa7700bc9ea5539872e5112a9bc4410236120aa9ac3f9073a124aa99c2970d1154c60e9952f87623f64a524f2b86b63caaa96c02723b154ae00a80b4aa53144c51e5527804e4e2aa8fc02707721fa487b8fd50f8a01aca8f832aaa4b4ebc98355238762548695687e8aa3f16847c1551d87e61082a8dc02921a5546600590d2aa2f043c8455515839a3d22a89c42f2a231d2443486beaa1f074c430550d870a416e18f905aa5bf063496f875aaa171f343aa9114aa1304940455507804a4e2aa82c74910d1540e0f285c8aa0302549c154ff822240b2a7ec4d128a153ee1c58f58945726dc20c8a2aa9f3196c342507386360f8c2309072a9ef0e6ca7ac3b30eb31d643f454f39e9253c60f49364a9df008c87890f9288153b618a8427073a1ea2a75c5f70bea0bcc2cb94e989421c0aa73c3892109539601791f2a9c71f3c8f9538188b60e649c051af871246baa70c357066d537e3f4800b29bb1e1495154db8142041286ec3d321b953661e2840aa98f109c9385299806a025c9c145fb89a242222fac5fb06fa17d23ced4c70f3a4a62a6bc0a101fd535618e804522ad47ce1ce91f2a9a71c147c882e70589534634a86bea99f19142a1828b0cf9533635f94c310dd09363de879f0499532e327824ea99315ac7b054c78c92093aa62c6570d09530e3cf824ea9831a547e654bf85e21c12a5ec70d0d221bb2a5dc2e90bf1441e7b0816283831e0c3b281c503820db488354b9824212f2a33c6c50e793f0621694671f8201b2a5bc483296b13441e9832c8d331a6437653dd8c064f72a59c4d1241552c630786d50b8d52be41a85a6a95b3f2c3bd54ab8dbe171aa54c7c70fb94e5e18e831f27f9225e44b8020a66b1c5479640d385de018403180d301d205cc13b52698cf628d2827c6e307e612aa643c29304ed11be0f0933282e339ec99a9269209e34cc0b890791b3d05c68278d3302e239bc73d8c87272e3a3423781351bf20424a0a806c93b71fa4432446f9cf6321c99a9269209e34cc0b88e6f272e3a3401a89db08de38ac3e08f0b1d3207a4a53c2fd076a40841065397a66a0ed43f487eb21ee1ff40368107021237e405080b30172036c1e99396a66b413c6998397266949a69348e84a66b05c473752699cf6321c4ed904f1a660ec43f487e70fe243dc82287670fe61de49348df9294a367c99a8171251639bc74692cf884e4b3aa52c10f00d94cd64ed8125209e47146995269a09e34cc216810b08b601b41e98d9f24d204948e252698216514c0a2809b01b6047405a4c87a09e34cc2378e2b039607346cf80931907047403b4a3b8352057a4edd04f1a6605c44ed4a1d84160a0c10649db9cf63a5c23786150c2e39bc9348d9f209e34cc01a80932946036c29d839b08de38ac6438c83035a28742af85690aaa52941dc87e70fd61f3c3fe94a90a3614644ed8421146a28ec1fe873709ca284c40f82f705f21e924edc7090c8e10541a18031266a1cdc4ed828b294d276e33e885b10c61e943bf82f7032a276a99ac9df145e0a2c99a8194a95328fc20a8340a94f0a1c4ed54a5a09e34cc01a80932946036c1dc87eb0fe21ff43bc841f07f23a3494583ab1bf2022c0928145020e042c03c838f1d09528e030856d00bd49a6a4a878521ee11bc71594a3000a49a2a51c46f23b238aaa50d1db0fd1413e8278d9f1cf611bc715949f8046527681391d8a937008ca4cc06b292f43dca4ac7e9269d524e36e863ea923110c2555479a8f202caa47c04100415236240847d070a1b7436583e520b551c60d5815ea6db14bc13b504f823a413a8ccc1e100f5413e827838f28ed453e1c085fca09f3a148a787e90fe241143b3877903c246649b6810b28a6051404d904ea33301f41ba812528e23dc46fc842d08ba116c35883d3058e02e414d9198a8ef078403e547182163dc46fc536d9bf251c421380a1217e02cc1e980db08b2052435882f505914c162c4936ca5bf1d3c851514f877239ea23cc02f260a21920b8c041074e11bc7159477012639ec6cf817103d2453c23c948d0bce0d3c1a9805907e607341dc87e90fde1fac87b87970ffa01b4106810702864b7c05d548d88de18541ac900ea29f05c4237826d04e207fca3b8171010207a473d80931b3e01041d3831d08de38ac2f3835301a207341dc80210fd2053487b8785038201b414d8107021203fc6fc447982e23214644926302e207a473d8041074e11bc74b8615073616241ac83b5069e1fbc286914e82e351dc73d80931b3e01041d38c851912024423c949102e209dc0998139291d4546a4683b482e305c402083a708de45441a7852b0a5e18528a8c46f06b2454430a5491826204dca47cdf91d1a04241dc948d8fd23fe687b876700d2000c9194479808251dc73d81710126367c2378e2b1ff20ee43f490f708f2522e02c94898142521e08980b2a9070f1405b44799bf204240e6806c82e351dc0498d9f1cf601041d3831d08de3214644805b069a0d3c1f9855702ea185430d85e70bca177c78580d529063a3409c8135093e128c0b88df9070a0a3414a810907262a7c23c873ca90704946428c8907320ed43f387f3092610cc0d48df9026609daa3bd3651df20bbc02083a708de3214644947706b2185488885e706a6) (ReplayFast.packedGroup 6 0xd41a7900f2216400481985e72c3712dc5a955ed8b1257b23dac7b52c331fbc1dc47b5863a577c01a883b0f165864b0f8359035a01943da83a7069a03341a7852b0b06073c79285a709a21ac4b0d8277027258ac800561b84ba0a5c14781ff0af2400430b849f094e1cf23dac3a7006a587c1ac834d035a019406696190f1620ec20683bb063a0e9c1a68fab004205341898583039e3c9479781c70b4e137c26b8c1f1836373434a8621076e1ed43f395c12c35587eb0c961f008e121cb10515d824a4572b13c01b02bd588641d92751ba60e6ca565619ac4258949b5878b10760c74aef83a7006a49d479284d107721fa43b387c52c3235ec9b696271df2400402d962b83d258a6a6d92a2ac4f00d409281372c4e4444863562780b601649f8816307a6006c19480b300060484a298dc0a6db0d341a7900f08124db2b12c1392c4707f48005619863a04d40509619200158869b5961f863a00d4b0f471385fa1c4a85ec1152179587e3c5883b0626160c93a81cf1b920edc3f487e7274657046e08d7b01424944010961d853605349c7561b839e160c1d3831d069a3eac010814d2546071c0f68fccabaf0e9caeb50eb875604d48758104ac3300840f4814d2545585e7d580209e4b073c79254ad8afa13f43cb883b039e07bc90985a70bb61764105820d143a52f4a56937cac1f10b4b07561583de176ab09c29b2c23078408e82c6ac1f042c22d560d817602cc1e9809b22d1582e00a838f02323dec03f8078ac13442c2949602ac0f02841b9837500424cb40a9910aac0b07f409c8f0aac07442c0408f7cac0310b4a9255ffa75e1f9aafec1e102bd444e0cd91129f0b0ec48a487e6814b029408247df839e07bc3ef945104162874a2d8f8526f957ee2948f7ca18334340e781ef08de07846a383d9085a042c22d880b10761e5c3c5921304164a8c2688183218157c6094843309251ec63d887628f5b1eb431052e183c2059a96ac42725a91e66a3983a72bd236ec2be8d8717ea2fe40238041069e14ac292850d069a0c7429d81ef0fbe36d420484030f3217642eb86e306d257a46c38dbb03de073c0d680652be241040ff82e305d257ec3ca820d05fa36f4362903b058636cc0838f1325060534970880aabf7073c2be8fd50f0a169479795f989a2536e0a681629093111ca6d479983de073c2be884110923f543c287990b4a3cbcafbc20b09a257d60a6906e8fbf07bc0e7857d06260e8496d85d9085e10c442088491faa1e143cc85a51e5e287410584df09ae053c3ef8194abe74a541c2539d9df24e749b255f1827257be8078276abdb07bc2ec55eb823611faaf4c035012640dc069907aabcf0444a6b55e585fa0842a26d44d076d578e08382c2a32b163c8ca525188824942af0ce9b222a351aaefc035200d08ee0fa808f05ca08eaaeec24902c9559e01a9566a58f00f496355db885a043422e50bba1763c2aaecc3750706171aaebc6730cea01041a945ab871a170c2d585c8abab0f141f84d11885a109c68855d387360e5c6a155d1872e0e6469e55cf83ba573636f85c2835f06bc04b936503ea07cc77c83a7063a00d4ab690df200e03a493d9573278319cc1a941af835e06cc04b936503ea07cc77c83a7063a4a6401a90072ae60d4c3398f732781572e01a835d00c557260ee94aaa3e30e348f855c7821e464aaafc3712abd57161cf938cab870e5c975c02f25d557061cc95bf88661ea29f5d40702ce036c9f555bd82ce4dbc118821d011949c6213858924e156ee3ad874f0eae1f3c1ce91170a7e5112adcc60d286556de0179146ab6b068c0b355b387360e5c75655b1885a109c70455af875600d404b8846ab5b10cc09480f6ab57091c16355a98496091c08155a7819e032405955a58396568e1ec8fbaab430284acfc1130171475622591d4ab3b009cacdd1f92a59566609a9032ab2f0ca47f0cfe1077156561cc938aab270dd4ac8c3830b91563e9cc810f21ee1fa484d83b0ab1b1fa41db558b87323f6aac4c67b0845561e3c687f0ab0b054c0b0558386ce0d3aac0c01f02bd55fe1d58090aafb47dc2e4557b86e20df42e45579aae60d4a929c02924a555de25d8480aaeb1b945c055738cea035413b546ba8d609daab8c6d526b155be1b8837d23154c563399314a32b149c8ca5133874244ca9e0c03527820672ab6c0e721bd555e013955710c955aea7687e6aad30cac7f083b6aacf025c046554581a25512936c39d24d9534e7d394d29f8304347e05187873a461aa08c3a1282145a60859168aa930094869535185021e728cac1f926a1010e0219194a31707648c544c38632130a1e1c317078513362669548a97b0b4ca5e469985b21a62a2dc53f28b55176324945ca78f0e949e3516f812645baab2c0cd26e941261d6904890a714fc4294f699ed20caa80bc3ab202d558e3948fd2aac30e2c84250038b2a400a7d5c6751f553e3e32c8f8eaabf0df42e3555d84860914aadc589038d292e268954e9493044ca6b4a179492285c3888a4aa9570e34a555559863a0e12aabcfe1065548562689214aaab0bf41065553839a3eeaaa8c6df2a6d553e1958fe1269d553622885a2aa97109c24955498d5616629d5d3ab2731551e7d98496aa8b033405955438f86456a790cf210be555061a6831d014211047bd810300420354175948102f2)))) (q (q (ReplayFast.packedGroup 6 0x4944a768d88ac132f7cb0495e39ade56fc92d8d8aa5e70fb431f46ed8226040a1e1cb1925e60e5c29d804706260ecc3f487ef0fce1f3caf181e92c79027628d85190afa082c50e820d2426169c9be82f705fa137c348877b1f961e943a486ed07fa0f5c04e842f07854b9e04090c7218a4b9ab1ec4fd0f2e1e147ea8583254659243ed800b295a58f42ed56498b06073c79292a304162874005814f032a0d143bd8827288d591e2688f24ac8b0fe4af84ac184120814560561f80020d12af1d61f25e60e5c1d987e91faa2c640d683131e4a1344af190410756058c3f485830fb610940e787850fce006c0a68f2f271e373414d95bf020a35fab1cc0c904ed03ee12381ad006a582407480fd01f602cab0fc035163206b478592f32bc70e5c1d987e91faa3c942688163072e0ecc3f48fd50b06073c2d386b1024a1fc43bc8785029a587c9c780db053605240a282f52bc5587e1cb83b30fd21f147ea8583039e169c18987db0d263c9426b84df09a204943f887790fce1f3c3c2801b029a4a8c9c781eb03da090c05993f1020e0f4c0a3814506520be406f8001068619b41e08f26a5e72c6497981e9035a0ee43f48fd50f0a3c94afc92a2a5e72c641fa8bf117da14ec02392f31b5e4d3c3f787df8f2e0e6c3ef94aca5e700d41d68f0b011a0ee40e78583163206b41fa8bef06261fa43f890451faa1e143bc8f2509a2058c00d814d02a64e3c97987db073236a409b813904ee49dc08381212506369a979d2f300b202cc08981211ae610b46d352f3824a06b45f7803500ca3fec06d9609028a03c46b94b19963236341fa8d85072e58e40f4961f25e63642b0fcd8d1b0a07f42c184db072e2f7c18988650fd23f543e287db0b460c9c22883d32c3e3622b1ccd8d2c8a58e46c856458a26590e1cb886528ae59063f38001231958e62c184db072e2f7c01a83131e1621943f48fd50f8a1f6c2d183270d6211441e98d892c3e048417282eb058558b63e79146981f0e5c9dd4b19963207a482b8c0ea0cb039c04f80d8981f2c640f483f506460d7401a8dab07720e5c3f487ef1faa1e143cb81cf1e4a4a8c10584d1000a060c832806298172d6c289947d16b92c66b1683f506460d746d583b90fce1f3c3f487851faa0e5c1898583039e3c943ed85a709be135c3498c0b0c2a374c0f78b18981713441cb8c0b181e00d42e683ad011a41940008343068a0fdcb1c5065ab2e4e2c1e98dc1024241949f352f38afa144c2ec84fd25e558fe090847cac7b12241a1563b878258e68af9446a0af136c2c181cf20ae00147b45637a69e1434b1ac7ef09fa57b2b17d10b206558b626d83b90fd214567ea8f2487eb14541fa548787b210b408592b28f6b0c74aef87b4a79b12dc51952e7aada04ea28ac3a720f607a418e95df2bd20d6481b92a9012600d428a9633218e18540be962f06a5415e93a9057254514561d3907b206e0c74aef95e906b24aa40498f67096e145451947b5814253548624515863a577c1d380350c2a179c8888353218a143e06a813a87eb0fd46c787b5290e362c6c8839b075e1fa43e287eb0ffa1fbc27e87851faa1f9c2be8be117ba0e9c01a8313275e1094b168d6f086a10b46c492e7200207a42ec85db0a1a1b8c1a7835320760d641f98d931b1a19ec9e6850f0a2a1074210800507ba039406f829d03914b9e18e95df074e00d409c813725ce363426d961f2c630f4c19352e786b23fec973834ea90f0fd46c787b51b2215f41cd831d2bbe00d418983b70fd21f9cadf8d6f014253549d18d892066442c8629487201d1ed61fa8d8f26d6363426d87b52c4a0ee43f487c5064e0f4c1ec96311b1158ceb12831d2bbe3be49b29111218d58c618e95df26d636346c78fd52c3f160c79f81cb024251a405d946d20a91ed69b58d8d09b60c4c6c58399076e160c3f487e72b7e4e8c3e28d6f1b120c9c1e990bc87eb0c4c3da83f51bae0e6c9a787e90fde1f9c3f584fd0ffa587c6eb83a7006a16240f795ed0fb6176c28684250dc60d3c1a9835907e6374430a962d1afa10b46e1962f1df240ec02c8dd927ce19ec1e9841cac5f127c5198081163558b609a80a1020a4004a6a962b85d207fab0fc0351b960e6c1d385892bda56fc9d1850d1afa370c1a990bd156350dc81943f58f6a0ee43f487c50f0a1d9c822831d2bbe0e9c01a83f52c4a4db4a378d7d1562134419383d307b2370cb0f81fb218e536c77c561fa6ca536e02c93e6956300d41d3831d2bbe58949b68ab103d207ec8638ef900b60164a6d816702c6072c00d81c301660db408381212506370a863c035026e02048634ab1a6ca400402d8059024a4fc40b183d300360ca405980030242514c6e143f58f6a4dac6e883b90fd21f143f387f30fde1d141d380351b960e641fa832707a60f646e190bd1afa57c41f9841506a614342a243f58f6a372c1cc936b1ba20ee43f487e70fe61fbc3cb90451826305c1d380350626134426a84dd2c3e35f409484332b8257c424b857b0b1a0fcc1fa8353069a1d24417879b10f2094cb1585e714020204558562b8dc64dac2e683a726ca17e402d861b02ce1c240e586eb26e60bdc106561f9b960c74aef80a129aa587ca4390c51df240cc02c8dc307b2464cb10c1070165431601a8081218a442aa43c0a126ca0164a43561f8142535418e95df074e) (q (ReplayFast.packedGroup 6 0x59de0bb8162aceb024c641509b8216426ab39c2fd029159860a981fea44b0eac83d9225006a024c95392c72cc2017481b91112ce6157c44f9007218d59ce049911125ce59c61248162acc3017ca5196610341320e0f08c82acdf092c05b566d8006514ab35c1e920ad59a6954813b206d599e80491988ff30f640da841f0002538c3fc566586e24662b31c093006a4314088900900f1598644f9006acbf0e6c1cb8ebaacbb4a9c0ff81772bf940861d990210415595e04983ab254e4b1cb27564d8ece514a912c093006a57a44479006a29b0924315863b0a16058a89ec0e7013e02d21fad53507f210c49cf40d381d24f9a042c0851b1e0fd46d680d31bae4d3cb269657244a45340f481ad0a76363c6eb934f0fce1f3c3f784fd0fd21f143c2839706260eacb2e81ff02a6162496485db084a1b8c25883f30686002c0008f2f0656072c89e565d875607a43e28c13182e0c4c1788589259257b42ed84250a321a5c25883f30686000419583290ca20efc8d4565b87e659660008342a44b06b49a787e70fe61f3c3f487c50f0a48940a9815f02c6072c2688f2f000a0caab2bd64d010a363c0698dd7269e0fd46d6965720820eac8a6cdcb0fce1fcc3e783972299595e0d6934f0fce1fcc3e787ef09fa1fa43e28397006a48947be96538a1a57b2912c397244a372c1cb8c1507f247ccaf880011afa0ca488580a107a603a405b5225aca60db4912564d810a363c0698dd7269e1fbc27e83f51b5a0e5cb04cdd1215f144caf64b6b84d604ea069c08507ea36b41cb8c15215e07ec0fe80d3035a0ec43f387cf0fe64b9c5b58dcb229b0fe48f995f1000235f49c590331b852dae01a8c15035a0e5c1d887e90f8a1f9c3e790450a7617346098c1716d60db42c5858d273e0fcc832914d04ed4e7e1a08343000200cc195832910a219441eb915ea29b4e7cb2c4b6b8f8a0c4c3ed84251ee259346be40d3810a42bc0fe81fb03d20eb42e68d8f07ea36b41cb8c13182e305401a8dd110ca1fbc3f387970f9e1fcc069808b16d60db42c696571b96596cb0481832c9e083c05e906505ee0bf41f983410922145c8a686eaac133054b04565b85f2062c1075657806a36b40fd81fd1b1e21943f387cf0fde1e5c0f48397182a595c0c1964f041e419417e83f31bb20d0c3e080012716370ab2bcc15006a582619196572c115966a378d7cacaf00d4073965186ba01925b5c8650fd21f141cb83130fb6109460a8f711afa10b4b268dc300ae593c0908b6a9ee3044c7b8564d982a10b46e1964d024209dc0738b6a81a7305401a832301020d7406950af875a02141fa8dad072e00d4785808d024a42bc0d695fb2ca20db4b298dcb2cab0edc3f387f32a69594e0d68c15026e04e409a82771afa0ec43f490450f8a4e7eb26939f1b8559460928397062648946e583b70fce1fccadf8d7d2a6a109c6e180fb81f64942912c1ad182a0c4c09b8139026a09dc6be83b10fd21f143ed842d2c9a370a857c0351e16049404283f51b5a21943f387f3215e0db491295351b95489601a8f0b182a04dc09c92252c9f06a40cc8276a44b36b44328397182a4894b04564b81364142857c08507ea36b443287e7006a3c2c1cb8c15062642bc0d48199221635f4adf925b1b9542be04283f51b5a219401a8f0b072e1f9c60a8dad006a0c4c912964b1b9653b4adf8dc31afa42bcb17564b982a00d409b81392c1342bc13b52258fce1f3c3f487c502a63df4286834500024386870832aa15f0c8c1ae900e96330bdc10743dd83d607b43b140858b0602121e1c153215e51b20b4c29b039102160b481e916320fd41e18d85072e00d418983dd1b220ecc3f487ef0fce13f42ed86e3244a0214138825f04d64b24b0484251b160eac258840f063e0f3435040859b0a0e5c6c883b30fd207a43f784fd0bb61fac3fe87e706260212857c163039642aa042c0350dc636446c2839703fe4b2413682e905c61094b048d8b109235bcb008d89010a0eac258903b01b6022c1f98d930c2e108402c870f1669021601a9181010a12c4257840f1f7a0c7c31a8639079a166485780b4ac13531cadf8d89206635ba912cd85072e0ecc3f887790fd21f143c287e703d206b45ef80350626049404082ef2302036c06481452c964b9c0a992c9244a04d46b780f1038a072c0af522585de4ec4208813b1126028435043dd82d22c640d683f507862f7c29d8035075a07ec0fe92e71b0a0e5c1d887e90f8a0c4c3ed84250b9a07a45f08bdf17ba0f741f993b1095a12c437a84bd20ca593413b43dd872e0ec43f387cf06261fa43ed87c50f0a0d041a1800b000200cc0e495970656214434d83dd07ae135c8af416987860fd46c2839707621f9c3e78b19062658246c8857d02d241041d58d8b23e656fc0008d6f271640cc6c44169872e0ec43f487c52c1236442be87f10ef21f9c3e787ef09fa06b45f08bdd006a0c4c092964b2bc605a47be850d068a0d042ec85d5000200c41fb83f905ba565c19593af07ba105c26b86970f6e20bc0a4887b244a1d8ab25c1ad01d215f4189964b1ade5804b27564b826a02846c580b3298e04546c455e397be442caf156098b0600d41d6808d035a57ec78587e70fd20c4cb0487c5035a0c4c3ed964b1ade10b4b27cd892c9b03a409093e724ee0f4c00d90e1064d592e09a80fb1b16) (ReplayFast.packedGroup 6 0x1fac3a787851817546495143c3875a17345cd81cf20ae5a0467f84d10786010477c852706a603541dc91130fd21e14b1443c399ee0f0c1cb94df07652e560428099075a03ec9b2808d002e00a42e683c3004a160c0e78f6909a24fdc59bd06f009527d63bc814687870c4c5ce8b9919ee0e5c1d98583039e1fa43f387a91faa1e143e792751e4a169c1a1834509be135c349963a81f70214680802501320c4c07d8dd707364d3c3f487ef0fce1f1427e8329065619446eb8d8f1826305c2c481ef2bda1ea42ed84c1077e1a5c3a4881f09c614ec289818d0c2a36b44f289f502e64e720bbc025264103ee0428d0101320eb40bb81fd22220eb401283c31df203ec04543c3804a0f0cad0879987a6565a1e1c125004a35f41e18dc30772042cacb87e90fe20f4c3b3877928a61e1e0a283f581364b4a1e1c025182a0484ad382771fc20a4e090832906560f4c26893e701720a4c9f74177804a02349b280fb802e36b443284790fd2060c043c7c521c10216042808717f603ec0498c4d199618bc311803506460eb49bf81e920ae330c0d691811ece32cc1f883d902ee18145b9931507020ddc03c807b02b63c4a0bbccb3189a332c316862304de098c66b830f0dc20bf435b8b36810f59d404340fb84e609bc13a81ff012600d48b7907b01120eac088813a81571e5c3c28fd5039e3c94951820b09a205340c181e102c1021e04295d7008e30645f18bf3072e0ecc3f487ef0fce1f3c0438c21013b3f5418981ef24ea58f2043d5d717e60e5c1d987e90f8a1f9c3f987cf0fde1e5c3c28fd5172a199401a80470b9a49d47929649010e135c0f48c091e1604941fa40878b9a575c5f9839707661fa43f887790fce1f3c3f787970f0a3f545ca866f0cca19cc01a80470626160c0e792751e4a59243d485a71822134426f84d703d207b40f58693035a15cc7858605024a04d46128bdb2ce610d406f80e51e4d0216042809d1b0e39140558e470afa0c4c07d8e41074205dc1e18e43035a41dc1ac8e3118160fe41bd808724b24cb46f043c38156391c07d8e4102ee07a41d0857d01260c4c7b38e3f084e4b6c2898c0b074e38c20bbc3a10afa024c01a831326ca0224718812507f24b547b38e3e81f702ac1d580931896595c9458de120f64a9c7b38e3f085a042c1e192b7107102ae8e28787075a4aa40499111238a4dfc62590c6813b0214055809d02ee03ec3cc8093252e43948b696652d0945b60d6965c82ef05dc07d80930f325994605d2972552432cb4247998126599483d4177875641ec04992a701f600d419181ff02e605dc02f95cb063a3c4c3c4c1e100ed03ee07d91c50f0f598c08e95a681f74dfc1d692a9012644448e2922503d2431c82b8cbe813b021405580fb1b7602745fb81ef20ae36dc1ac8798868f58bc08a9276813b021405580fb1b7636941cf8347035a15f45fa8bf9008e073c0f7968109a2058c0a68f2f0f0e1e0c3c288330f262104af6809d0bb50d1e6d28dbb064636dc1ae861509b6302a07dc085015600d41d680fb26d636dc26d966b1e16023409287891b6a160c0e792751f8620cc41b800500061d943c187c7271e0c9c14d83d307b236cc9288d75068e48cc02c8107069a1fe67d580b88f1300d49b58db72cd63c2c09283ad011a2fdcb1281351aea4db402c834789b649d43fc88371b661f1c19383d327cd03ee0428bf701560c4c6d28347035a1e246da839d07f203ec0f481fd03f64b9c2c181cf24b235d48198db307b2109ca7687e50f8645b207dcdb5006a3c2c09283ad011a160c96a8db324b203ec6ba5259886647b4af84789810a02ac1a38bf70f1206b401a8065201e039c407d2631e1657ec92c4789815602141a381ad101e51bc0fd81fd03d202ac04281cf0b060eb45fb8035218e022c02c96831aea058c00d814d0166070c08381210f1236cc8b5cf3b2579203e0558085039e160c1a381ad075a2fdc01a8f0b011a57ec0928137027204d402c82771aea203c27f854f0ac6157c2fb82990bea41c425080a324ee0adc580480f82c6006c93b8107024236cc95a842d22924ae21a3cda5064636dc1ae83471b6a160c0e792751f8620cc00094e2868f00d4b358f0b17ee04dc09c964f00ca03a413b8f7d0a1a136c2c181cf24ea3f0c419883700021f3c3e3880f068e0c9c20a85448ff3160c0e792751f8620cc001876528a51ed63e5883b24e902ae0428db90ff2024c1d392a926ca3be48b580ab252e1ed4b3440ab998e024c43683590c2a0e9c95493651df20c7401a928b258e595c706805f2cee43947a786a11ece0d4c0558ec5093e042c553516b8126331c01a91112bd2017c0d496572c9e442c766968d1c191fe67508093006a0c8cb3f80db2bd23b5c1cf916b1d9a0fe423787f91d8945ae76b809306264a2c7068f671d8a0f64216810b0b1245aaaf4c093198e57a2b46cf6728d2569c762929f87a6041c94f4085acea0212b45c42d275d57a61d6937f238a444495495e900ba4b9ab44c41912f15a1e1f880b6ad0b024c01a92a92cd207fc08882672c0e01e294bc26d252d5a0e26896818b063c947b48833000a1e0c951567f80c246041ae567d87b206d2b31c093075a4dfc8e291112cc659a21e1c1ff0b060f0a872c25f21c959de1d5907b206e4a9cb3b90c6acf705349505679876e0fe43f387f32be1))) (q (q (ReplayFast.packedGroup 6 0x42f409d533f8092036c9f3409d810e361c0428cf9004a36e404c92e9010e02746d9808522b233e204ec0850132021c6c38cf9004a36e404e92e98f961f343c5875521a60eb40058029011a4ade0f492a2813b0eb40428099258e44440438cf9004a2fec5fb8db906463d041948db701c602743a587cf166e45b6b12829304ed2cde67c80e31b4a0d7c9c689b5082a1f8e07582971445027601283ad258e0124026802903060a4c4074087810a021c04e92b7166e1f8c1cd916d0732395c1b4846f1ca253fc6f5810b25992e969d187e88fc74adc04e8b37174a45b221cc4390fc545b61898d25073615f48b68d1f076e1fa43f387850f8a56fc68392e9298e3472974d333217e49440e583d305360ca4002955aa2db45b42378d1ca2db0e6c18983af0fce5a2ca7f8d06a24b0094a2b4d21823e1fe260bc42725590386429816d01c2449259bd16d166d2e9660b83b0966f4adc04e8b3700820eb419183130b062e9468f839925720fcc92c8d0702222ea63fc83c52a8a10325d2c041075a0c8c95c840908de34741ec83b92c4a2e9c5d587e90f8a0c9c26884db1a42444c9704b37813a4adc68c8397076234641cb8ba51752173418987e90fce1f1495687cf166e347c8f983f9086200041a09457065613049cf4b37884a11bc68e842d166e341a96dc1290866125a95bc09d256e348a95cc34d06a6149c1b352b7982e0edc1d88e5506d211bc72792cd020e042c8168de8a56b14bc1a952a7814204ea927c3b9244f1fa43e29158a44b009488a51ff905e0f728e9c155099d41a62c190688a37512c1e980250a3546960e59332813b45b404e516f81c659f28b6c3b9182f00943f487c5182e512a58cc1bb041d1d8e3b183dd163103ee0c283c2815700a49f9409d81f6575c5e78bb7072e0ecc3f487ef0fce1f3c237811d28ee0dc41bb809d0ce219cc2fe81e9015543961e0915ea1c310ec97450418a4e0d4a04ec3130b061f6c04e93a3085a52b46b094ff1a2902767ea92751ab22f145e0809c81f70ee482080faa13712cc23d5041a082001484d459d86da1f1482283270b3a116284dc7e90f0a3f542c181cf271e169c83bc29b0d62584282bc6f90d5d2f861c7811f0905147600d80b881f70c4c07d8d69269e1fa428e80050f0a0e6c2c48f2f17c2072c9998d568a3b41049a740fb81f60ee428e83991abe11bc08e8d57205a426c689451d8fd241140208bcd062611bc0f0811d1aae51dc5f0836d0a3a116c22c810b0d62344c16491ff051e581a820c7e90f8a3da61948c1787a6146e19584d103c20474192c0b90036059207dcd4110ca03ec43287e90f8a0e5c189851b1ece355c1928be18fb64e8c212842d1abe344c59bc13526592876083924e81f71fa43e28d4101f6146c192c325064e147623783d91aad0c961b687e9208a1344192851d1ac62f3423781e1023a355c03e816726de06ac22d96070216344a28dc39708de4e2c6ab40fb8fd21e146a0839706261f6c2128a1d01f607a4040851b000a070c0e5932d2666344c2168d56943b1fa41898d41072e1f6c212807f265a344c216846f1aad03ee3f48313072e1f6c3e28f0b143a03ec1934a1d8fd22f34268851d1ac611bc0f0811d1aae569c0b393a3222604e46af451d89a214ec0f0811d02ce059400d8153061a02ca28dc7e906260e5c3ed87c5065203ee1e980fa878713048e9851c81f711bc6ab842d2b42344a043c085010e575c5cf817717e5021e04283c319e6009407d8313010e0e541d583ad1b1636441db857d2b2e1f9cadf83d32b4235ba043c085078633cc01280fb0132021c6c8839b0afa0ecca2b87e90fd61f143a7944b06560f4c26884d70a3600a49ea86e78096036c0c193f08a3700941cd83b30fd21f1419587f10ef21fac3fe874f0fde13f45f08bdd011a022c0f481250bb2176c286851b1b0a0d4c1f980e321a610840268149005600b4145945b05a6469228dc02507360ecc3f487c50656512c32887eb0e9e1f9c3e78479271a54ec28d83bd018203840c9877b0f4a1b9c3a44087810a026488883c319e600945ef80fb0b062cdc00b803d008236141cb8a1d28ae41046c681fd22260ecc01280870fd12cde888808d011607f450e8d85077200945ef87e90f8a512c7a08d8d0a4e0d4cab983d90526362250ec5cd004a0e5ca2b8397004a0c4c23c88650fd21f9c3e287cf2bc60caca228279244d1f7e24f84ba87870f0c07d808501321f7c59b8025182e0e6c9a787e90fde1fac3e2879709fa1d3ca25832b0ca2135c50e4c17a52e07a40128c1f1836160c0e79681182e36bc9ce825f01d6565c1ec83d327ce371259bc0fb0fbe0f0c042809926ca2cdc432934f1b5d2cde01287e90fd61f143a7832b09a23da400b8029166d3da601287e90f8a0cac26b944b0ca21fac3a787ef09fa1e5c9b2808d072a3da450ec57d0f8a512c3c28fd50626073c0f7955d25460714af687db0b4e2874106933f00161a54166866b077e4f5441780dd0ec53da60bb8dae8fbf0f0c07d8085173a2e646818f6903d24d3c3f387cf0fde1fa41cd9057013b02743ef4f699a064d3c3f387cf0fde1fa41cd809926ca027467b4c1789ae137c012831310ca0e5c23c87e90fce3f543e287db0f9e169ca2583bf0d2651145cac82f1052214a1e1c085013203ec5ca81e903fa0f0c1dc80250fd2) (ReplayFast.packedGroup 6 0x3eec3ad83d307b21f1c1498ec4901f02140139613038a51043ad87c70e9e1d7c3c581d300ce02647dd83d307b2203c9b281e90526351ca56d4ad21a5203e0429613038a074c7dd83d907a6009ca20875b0f8e1d3c14995e089bf048489e44d7874257c21ebc37106f60eac89c963b0905071604295f503a61d0c04295f503a63eec04280272bea51043af878b0f2e20ec26b84df09b613440e9880f2c260f4c1ec83d7038a06b40b1814d1e5e273476341c583a63b546608cbd03de07147c155f5810a009cacd80852c26203c76b81cd09a2009c035875f0f2e1e2c0f78f2f29a357d4105480f810a598c0e987432cc602140e98fbb07b20f4c01394410ebe1e5c3ab84db09a2584c189965d035a058c124936b139a568474d8cb31c0e203c2c195fd1d8107162c1955529a20712b2ec1d3075a59747615663810a009c0e6806b0eb61f1c19584d1010a009cb0981cd00d61d7c3cb83ad1f760f4c1ec8ec52cbb273401a8183041607a4046805727cd0a4e1498121013e02e24e6c1211399203e0d6803527e251a4074880e9def07a477b565783d24a82b24c3991fbd4db61d380352c4a4db2b1ed027288158ee36b84baac53423c04253cf82424f3ab09d40d010958461cb8fdeac1b15f479f52a7813e4a9ab03c125011157f61ce95be9e63063479855e9a2164002a13c109284e55aaaf1c32102aa0082ab5c109246554860f493d587364f522c3c02728ad16162c28586a94352849a755058aae1852a71d0b10fd1537e1cc8eeaa9a3534434a9504a9bb01041d3834f29874d940be939ca95b002c95053f7a226058a9f9c5eb0be215ca9eac57d0bb14e7e7ad82a8a67f0e6c9c55307824a3be295bc3f3024a552a913d227076d47a620784b0a2db5a2c1cd9306a28747a43f450c18b124c2a7b4c3132a45302ea9083b695d30edc98091f28f9355ac1db459d8b3a35ba3d9c6b720d1167621992ac8a370f6418983b70fd216749d1436f800a53743f4409d8fd60eda043cfab06a50216042808706de0272245d4c30f650dbe245836f0a3639042378e3f0f92378408880a11c82009419183131ed251dc60595a10f860dc4014802f016649c47188f792572391a3e4c129004a04747b4960d0f9a036c3aa91428917146c1b7848b22d912361d680412571122e23784b701c604740f08c0b004a3da43e187c90eea1f343aa852107a600a4017947706e243043ff8313009a06340da84230916052417e820926a22ba2245c48b091a4342860c0251d3a038c02681b5030606341f9816721823b2a8b6cecd004a45c47508041074e038c0128323062611bc762915907b206d43e183f3257249c476b5143821601240a280092c9a1dc2690c66107e1302e0128f692286012c024818301b6302a28dc3ab06de0094191851b29fe038c2378e0722b21f343aa911521a601346ff802922d9146e1b783ab064611bc69080410a361f343aa80e3009a45b60c1916ca507049495b9000a2db078429095fd02ce19840aa83f10a1645a620190c1869a153c1a94d21804a146c3e487cd1e761d549d095e0981704747fa95fc977315f41cf87a896cf15f41cf87da8e5f042c21692cc8a43047405d80b901b6006c02681832bf90dbe1898d4d1a3614846a7857d0e5e35241d0846f1a8e109c1ec8bb9000a531c1b787c3064e16845b34bb986260ca493887c28e5f14846a794ff218114861918313075a14840028003039e1cbc6a4846f1a8e109c1ec91691a1a04445b3839d1a7201045d492b896cf160c3d5836f0f161ac4b0981c6966f0fe44ad472f839e160ca7f8d0d08de351c2168b370216202c41d878b22ee071c6a8829b03c20474b0882bf0e5e2a5a290c3ad0646302c1b4916d1a920e7469c804125720fcc9418329036a1f2c06f80e510761e2c19183ad1a72010495c92831f560c74010814d0b9a2ee45de92752546352c0f481eb03da149c800825901aa20ac2068521078a2d9c69084b6a5070f4c1ec8d211a8d45b67b487c91e7645b459bd28302162cda974c3f90816256a605cc0b1a920c4c2c18f690f861ea4213916d88de351a605c3130b063da43e187a908de351c2168b37a9fe343204ec087010a026467c8db91b0e009404e8dbb166e0e7c6d2936503d245b43e587cd0f161d546054b37810e36e46c3808519f2009404c8b370f961f343c58755222a434c6d2800b256e4d9259bccf9004a0c8c194916d1b4a45c488a8db50e960eac96387cf166d45b667c91591b66009419483d31df20484ad3829385264f9a373c2e70e090ffe3738048813b021c6c3808519f200946dc809925d20274042809922220eb40438cf9004a2fec5fb8db91e820ca46db83d307fe4b1c07191591b6645b4191835f136a0a4e14980ea87ff0eb46da839d1b4a01049b28ef90a4e07f41a980d52b4204ea04ec0871b0e021467c80251b7202649748087013a36d41d685cd1b0e021467c802517ea2fe46dc809906263d0419583291b6e137c26b933f0e9a1d2c3c287cf07fe369402093651df2149c0f481fd06a603541eb8583039e4e7c0e2813b14620a6c92884b687ff36d42e68d8717ea2fe46dc938d288a0ffc9cfc7850b06073c95694470862457a99fc087010a33e499f91591b654cfe043808519f2009419483d3013a0eb404c8323267e00a4017808d011636940fe92b901aa)) (q (ReplayFast.packedGroup 6 0x12fc0a884c30a62150c56c5607833a00d404b8f2b07f249b470580352e12025c795831b2276495c05080e701d20f5cb5d96072de1067610983f924da37c463681a5006a025c0ce808d01120de4099927d22af02848ab419d842631b40ce5713abae2fcc04b80351e565c14608571184264a640d78e70ae1f4e54751570d82224592b85d07502895c2618d900689330e7c37283f90931562e084958b00d15c1e0f981f524f95bd625b9484ade30e7c18a96f51d850f5e1f583d6acab084c6b88d97006a025c0ce808d01120eac0928d9b0866595293fc09724fd2dbe1fc8b6e83670e7c7ee419d835e00d404b81f303ea49f40d9819d06ba5bc25afc67b16bd5c16901809d8fa60272b81c39b1fba5c06000934aa61b13449865587ab0e0ebab77c3f916e1597e0668410a1bf3ecc24c451b89762e02109c035012e4a6486f81a50426146cb2f8c831841597eb2f96ee8a3730748048f5884273c7c0d7832306ba025c641913b01d2039c01a81a5035e084c86f8313012e5c04b2f826f04e618b460c8bfb0b120e6c1d787e90fce3f5428d96b12d6e0aa4b458c032cc6134490985a303961ac409082c68a372fec1d787e90fce1f3c3e28bf31812146c8f98c0300025abab80cc1517ee5accb38839b039613441d796fb906a484ab2fc1a52cc644ec07480e7034a3c7c01a855f0a9e597c89b8276a4df025c93756bb83ea1a82963c3ab258d5ade5ed8bd904ed084e19196b70426072c04b81b30c1a5bec11c4213ad76559c04b81af06465c04ae5835d04255c06ab3832303665bdab5dc37d06e2462cb5d56f58b120fe496a56cb87360e646e6565f806a025c0fa808905ca08f2ab6c10f2d95543636386d90b5e54329ecc63d202a4f6286fc86125325bd40f981f52e0244ec0d281af01ce03a486f81cb2d6609dc6658ca52cbe595c66e8fe302be04841e9851ca4fb55b493e50df835e5c04b7a81f503e63c7c4308323012e0d740d9956d21be03a4b818cc7199609dab81d70110c24a64b2f8fdeae035bd4b7dc3232df55bfe1e5840c8b57009c87b87c500d20cac19481070b555bf6084810f1c0d5bee0d296f783b25acc89d81f503e6025cae5956d01d213ec306931504ed5bd678f8323012e4d94b7a96f70396025c9b28f1f064608e41ae855f2cc55bdeb7b913b01b6025c01a808d07560e549b28861004e3f7c7508ecd07f249b40da8e0d2df30f4cad056f7806a025c046837d06e24d9478f832323160d72b7ac1b306b95bce064813aade3039c0304213842627aab77c3232b955bb636f880eadd7127c20656e985360b02a49c6cb29253e2e3168f8aadcf043c0848d0e95af2d845ae854115ad5b3e083810f0212351c68686df20665b3ca4440f79ee60582079c0f301ee003c1b681c6adcb005405956e38346065c13b432586560ca426883d306495b860878d56adbf0ab408256dd86560ca42d5c4d107a616aa0bdc6a102f609dab6dc1dd2d795b661b4836b21655b5e89e80b9049609dab6ac1dd0b861b6c8fa56d383ba5082b68c38309055b3e78282c8ad9b042486c56cb8212385ab64c4d12ad15b1e1ac834cad8b13ecb3156c39fc20caab60c7992d795afe36f838d0b9118be31783f0ab9b1834ae656bd8dbe16aa21cc3f708715aee19196b6ad731a2432c8162ad370b9c2fc48618b361d0cb4d81d1034a2182ad7c2b32a6d0f5e09083d6a4f756bc1d5826104ba49ea430c1d5004e0c8cb519663020e2182b5bc1a52b955ad615482c0ab97025c0d795caad6709240af56b1875604d404556af86560ca4b56c4d107a607540908324ad573bec11c551f9e5a1a2432d8482a413041c8164743ad36547c3a192091a951d0e0e880270e861344035875b0e9e3eec1e993eaad53060cb3153eb83aa4faab53c041032e14bc89b56a5aa32070ab51d66302be006c0aa8f6f01715a86195969f89a2598ab4dc1d10e861344b4d569d821205147cd8068abf700fcafd54ad8eb61d3c3af878b03d252b2b4dc1a72cc55a661858236ad2f283c3878a349f8715f47e155c3ab862192b4ac1d52b695a4e9ea84fd2d231fbc9a74c3f987e310413b568f83aa08dab46c03b06a15a1631a86e0ad07485c2048352ad0315f42d1567f8ce217d2b3ec42708b157feaff934eacef091c15f566b86da1162b34cff502bd599641d8f82a3f713448fd566383aa059ab2ec3671441595e1cb9526ac774754082563387a64e22b14d5a31a8d584e27f8166abeb01041a655e1821e4db2a59c1090252412a9b6c6b708b91e1eab581290f0d4ae6334866b0ba9203e220811b09010716aeb8c98810b07144078e45010a4db4691806706460264afa817706d20e541cd83991c7250e47308e5500823be495c8e4f026a127c0908de9021227229b6d5e1039607144078e4518b2316c04295f507360e5c1cc8e611c7239549b6963328de016c6f48167021252caafac02707623f8c3f483d321ee01a408495a11bd157860e2880f2c5239127eccfd921d9203e04281d1010a423c04281d1101d4abe23482c2901f203c0e28085004e019c035875f0eb61e2c3a780470132434c88a800b1c62595c9b249cd81424944ad095e3054e4aba430c06f09a247e2407c1c51a3602140e88fbb0e8621841e983d909a2390c71f81ad13990a4e2b38366838b584c04281c5101e07346a680272046) (ReplayFast.packedGroup 6 0x1b7c88f83eb2112475c1bdc37b09051f6619f81d921b643e47ac87d8a6130e2419c47d99cf256dc3e887d921ee1d54992900d024239d286dc1d917f62fdc6cb8507235e0e241f383ef26260ce21f0c1b3012e0f8486d92fb1cf63b147db93251da61d5c3e795b6a5f7008c90d912ea1b7008c19f90db225e4b0473d5117ac4e02e2806c023005e445c024818301b659a21f0c33f012e365c6dc92c11b663edc6db83e1084e10b46da946f1ae93ede0d385012cc506ce0ed817703650ffe01281210dbe4eecb6e41b38b12025c97d81b321f20754017900d26124c947db83fea61300941cf83151b6e56dc3e887c50fb60c9421681131ae943e60d396c4a01b07540178db307fe1f0c3e687cf0eaa56dc8068ec303065b121ffc02506560ca419284d107a6041c1ff90f9270d06ce0129309268221840d98db7034e598ca21c4d12a160caa9a0d5171b714c266d987431d894bee01296af0f9a1d5491252bbad66069c606525d875656d40b090b923c2054cb5d925ca5331d6c3a79548a51f34b4b458d08a4ff1844880527b834e059a937c57d062a1d5c93794c707563522937c57d0a260e7c18a875f0eae13f43e78bb9298e17648a3842d1a9207a40148d0d24af04d40485157812e455a423c3ab108d480e223813525f547063078ce8a37f1b7c2d5518f870e0cf49f684d109ea168c8849340a2af0cfc7ac513b8d62117a84dc39f1eeb008c98f4f5986ca46da795c38d2dd93c7e2689442813b0274a724ce98da6170a672c43b2135086e048821b011531069a787e90fde1f9c27e87cf23fa0fcc1cf83150b124b2493885d5084a10b467e86e319e20eac09a84b0985b183c25e4b6f812a3d9a56cc6df024207741c6860d2b9a5724aec955f09d613dc1c0848307ca47c250ec447026a0402421c09507223dd23ffc13510911fd605086ec8fa710b4085936c87c300bc1cf930887af0c542138213a57653920d9cf41231e56da0d7c6b72d01067600781c8812f06bc0ce929904263234669809729f63084aeb8cab072e0c540d284c3076233bc3f481d121ee42c4036914d188106be0ce8f1f034a4a640d781b307ae0d5c2618eba836706cc0d7819d1e3e025c94c83d706ae53ec6d781d107721fa41f090f71c0a191e084806c87af06bc0ce9710836706bc0ce8213006a025c94c8e7d2e125c3a0d7c19d034a025c94c81af036653ec1eb84c31bad0f5e0d980352e1206bc0ce81a525320f8493d84c31dd64e4c70f41b3835e06740d282132532322c9018e96835f067401a8097253206bc1cb81b32e1253ec1eb83e124f635fcb3c8dcc87af06cc01a970924f607440d981af072e0c540ce929907c20ecc7ee87e90fce000485887cf23e638720d9c1af072e0c540ce8213012e4a6464581b30ffe36820d9c19d2532084c98881d121ee42c4036914d1bf506be01a81af2e1249ec0ce9299012e53ec6dd8ecf07f249b41f08e0e835f067410992991cf906760ce95d7034a025c0d994fb09860f5c6528bf3192a07441cd934f29321fa4002800721ee1e1495690b12ab601b421281af18610f5e0d281b3033a130c04b94fb006a3cac316826f0ce64a641eb8ccb19d2306428997032e0a072c51e8a3119ca184c39687372d625ad21ebc39f033a06cc04b94fb006a3cac1eb86472e2630446048513075e0eac3f7956709fa5482323c097006a06740d98f2b29f60f5c9a787e921ee3f5432381d12e05191e0e894a5242617ec66d43d78ce619d46618bfb0a26074432381e9011a0eac65d8b6f07ae12da323c57d073e176442088430f0a1f4c8df92a0836706740d28213012e06cc64481d92b965bdc8e041b3833a084c2c495d718d20e7c18a8035012e31c40d98beb1eb20e3c63c83af0fd21f9c9d1968b18fa5ac461641b3873e0c540e8934f29321fa400290f70f0a42c45b3955b00da30b421281af853628720cec097033a00d4b8487f4833b084c0d2819d15b2025c32381af24ae06cc6ca4ad9ad66075c5f34647833a00d404b92570c8e0dc41bc80891eb259548ab927e8fff495c0d9c3711eb1067601a87ff036606740d28ad92b963c7c109835918ce39bcab7925695b306949a787e91faa0744b4f92128fab47dcb5f41b395b2069478f8097036659c4aef87d50abe227a0d9c1b322760694109925724f6572c1b8837d23163a32901d2572ade572a89dc19d2276036c0d28213006a025c1db87f10ef2495cae5864706e20df4044918b024a05c4947814883670c540d9819d0736084c9a787e921ee49ec0e890b100da37d48a6c107014245120d9c19d03a20edc3f387cf23e600040d94235800247ca0cecf1f229a0d5c0ce80352e1208d493d8e9c846b453401a9709012e44ec0d28487046945360ce8213035e399a0cec19d15b300d43ffd709012e1fd60d2913b24f608d607383e10c8e022409d82e503aa08d2323c1a5012e5c1a0cec19d0c8d1f56b5981d92299191e1098c6d24f639da261c1d90a0e059a1f0d13b01d2039c01a9709063649ba0ced607033a0c5489d80db24060fe43e887d524da1ffc20f842107a619ec8d783e1259207442138e0d1db23b141c384bf8dae54da1f0c3f92276036cb0392030faa1ffc2108667083e191c3e887850a260cfc243819d2cbe025c01a8f2b062a069410992990b1255749648427085e10c41f087f50e92))))) (q (q (q (ReplayFast.packedGroup 6 0x15f42e68db507423c746d984b7084e1f746ba810b025200443b747dd863a028408980211ee60d4c1f987f907a63de420f88b10ffa1f7278ec041074e0c741f5908902421fe41a98f73289d3c167db87a29a9720cc40185a508b613441e9833a80231d9493980112465211e09492592be20044b2688109063028415386ec8f47151402083a70afa173404b8d970f4636dc1b38f6b069e52040e5850d10621f0e0c1815e8f4715146cb80e3004a01041d387a31b660f640da83f31a951e8e2a28d97004a2fdc3d184ef82420104aeb8097034e598c0ea94c709de057c1f2801b292602cc16483071e0a211c10f90008f47365c189857d1b6a1d0c6ba92730f865aba3a1d4892b423de47e145458afa008c2a287430f463c7401196fd00d21d7c41d81d103aa0c740209007074e575c2d284d102ca598cb4a81532493496c10d4f1d80820c740508135205a212401081070536053478e5241842a40023d1c0230a8a1d0c25b87a324925bf4034875f10764902ab7c3532a3b3dcc0ea93bb82be13140b25241874e4eec2be81d5248256f29ddc1d503a22c02924c041074e173418e80a100423dcc1a981130ff23de4a44523f801a434a3d1cfb70a891d0e3a1924910791d0e84484d10afa48fa2a2c041074e15144308e7501c64c94087875f0eba1e2c3ba8145024a3be4800821b03d208540e892a1029a057a2a2c02300820e9c18e859b0b9a025c9dd95992a3a0424034875f10761d143a183672bea0d3ca40850d10c239e407187a30c2612ccab784d11e9e5a042a2900126ca1ac433b84a704661cf2ab7c023021201a43ad950b8e9e5aa485147a395463c4c53c47438046025c9dd95992a3a0424034875d0eea1d6c3a7874301c6428c869802d005631bc635853b2b32547408482010f4549ee93d8ef8a777008ca85951d021201a49dd8756aa3b21846f853bb8afa218473b93bb1be1542e928829b004644bc3ad874f0ebe1e2c01190d303a2002caad544fa3563d3c010826b254e4002a0dc1d505814eee3b29273062600449198df0a6a700349d15341800e5a2a93fca79136a49bc93dc223200149be1d3941b2be929ce28685412a3a0d4a52acef92002088c10f8a55027e29ca8aed34f0fde1fc43bc84fd028a45749ea5157a342120a880c4c90a6521f6280887c8f47052c0a2828305a21e8a7f9c12521393f0e02083a71a970754afa83530a9e49ea5b3c8611a55287e6d287431ccd274e1f590bc8367076c0d947d98222459a0d9c9d303660cfc04b8a1f1f6e1f645b393411a964d3c3f487e721ee1f3c8a3800100d23d64b704d4b9eb2358a5b3c315269e1fa487b8fd516ce109462081d12e0652946aa4c418afa0fac844838709a2168c3588aa08fb3025c67f85130fb2310467d4ad5884a0eac8f54aa18242120a50fc9d30366025c67c8a1f1a961f646a38aa122ae3532550c09703a249bca524a1f9f6e274e50f89d30366025c5508ad51f8634c4696934f021e1fa43f390f70f9e4d4a7e1c39f2cae21840138d57269e2d7e89187e903b23f0a56ac09719fe33ec2898c4095430cfc04b8a1f06c2274c0d9839f062a173467c8d471a56352c08788610a2635340ec80f70b122a840898d0d085a1ea4aa14a1f93a606cc56a8a1e966733f458bd46f19e12b561cf809715aa33d4696810f07621fa487b806d03a22be687c8d3295ab0e7c18a833f012e2b54b2b886121f2355a56ac1a7012e33ec56a8d01075e1fa43f387c52d1633c4b3195a115b31344b184ad5812e069c2e6860d03b213ecada81612c2605540a985390ae649fc3444a1f812e33e46958861034e5b146a649d3867e025c7f9836115b206cc2e6820115f22d7c0e580f722022ec45d68d310a2621945ae8a1f0fce08c411982230f9e2b545998b17228e05ac14182cf0062274a880c1cb004e0e7c1d991230fd23f0e08387c506492d7e1cf8fdf2e0634c257cc33f012e0d842e68cf519fe144c57c81cb01ee2d747e1860f1a0a4d3c3f787450a922d7a7e1c09719fe33d4b218d0095f333fc289833f0b9a3f0c68081d901ee2be27e1cfc32c1a0004b1688329fe7025c2e6833f03662b648808ff2a5773f6c0365101871a18340d381d9231613ec2c8816102a614e48804ff39fe6025c68080971a66009c1cf909ba7765aba7f9c57d073e025c0d381212cc6531c1e984d11fe6074467a93bb064d3fce268944e9eab3fcc0364ad983660cfc2e6809719f234ac56c83611a9621842898d4d03b203dc09096cf154103de7aa947d01ed2b6604b8bbb177e218456c8d4c87c315f497b41b383b60e7c1f08f7503660cfc04b909b07124aec2838338a5770e2427c908507ce0fbc306853b03b2069c8c592bb262a47da84dc1b307c20c5484d87d9269e1f9c3e795b71ba23704b458d7b022640b49388dc8a1373edc0d9c3e103660e7c84d8f752add426e0d983e121f2542c84d956fa69a3672a85d09b2a15559e0848df2aa17367c9a787e70f9e57141f987e90afa0e7c18a92ad084a542c6cc968b2a434e8c6b8946f1b35542e0ea81a702be055400d8be717d6025c09094c707da0f9405994930c7e027416382c90d52366c78283ab0961531e0ea81a7222d4d0619f8ff68fb30cfc04b8ff687c306cc04b87d907c14c4e09086df2b56436a8ebc38909f2183484283e72da9436e1c4831b0242) (q (ReplayFast.packedGroup 6 0x1f14b5045478736025c2a3876f0f8634ec08783b10fd21f9ca3790f71a164d0403447c3873610ec1d9883518811d0e0848e008d573c5c9094547812e1aac1cd932910c239a4acc87dd1bdd004607885450afa06cc2e680970a8e33dc6d483b70fce1fac3a787fd0e8636543e18da7002235cc7db8dab2b425474a4483d301b60d9425b804d084615045a847c3876e1fac3a787e70fd23f541cd857d07d642241c384d10b461ac4a9b909b1ae51d0e04b8cf7076e1fa43e287e70afa0c4ca25927307a656846b945478afa025c2a38bb5176e34f41db87e921ee3f543a187c31a76043c7da93a28f87422419e84f5221231023a1c0970a8e1aae4308d288a8f0e6c04b93290046151c96087591d4d151e4308023075f1d6473540f18a8a0e6c2be80972bae0e9c07883af090e1aac3a18b99173a151c9a787e90fde1f9c822878509fa1f0c67d884919e25a2c216810b06320c5c22d936d08ba452c8a483db0d6a04943db900110f607a434c85da9093010418e88488f872e6c4584547812e33fc67a84db00820e9c2be85cd06ce0d3ca40850d269e1fa43f78fd50e8a3cfc2a381cb0f851d0e35583af01e215145b387429093028409a88490042400414d814d284529561d395d711611d0e02083a7012e3c14a378367269e0d3c28687e90f8a29543a18d991e823702782c041074e0c741cd859b0b9a025c1b395f5069e520428683b30fde13f49ea81e92002127c0718b5324fe184c9f193ce94ab35c47a08d7a8d570ebc07885450b9a295418e8041200e1aaa5b3c31d0082401c2e686aa94ab01041d380970ede2954a378367069e21842868d090e8634b252ac39b012e566443083b11a121fa408491288fbb0ecc0848fd8875f03c42a2839b0afa173404b8f851e0a2d9c1d78cfd0fd21f9c8228f1d096e33ec3ee801119e11f762138041074e0c7405087dd0226008406d8f73016a0d4c1e98a5523252d9e07885451f0a3c1478e84b70b9a211c02083a716ce0f9c199951d2cc60d4ca1a821a908f01041d3831d108d2d9e5b38f1d0b9a4d3c3f587fd0e9e01041d3951d06a63eac8ae80b71b7e37246bc80db0e8629cc026515d96ce4d3c3f587fd0e9e1f9c3f98041074e0e6c1f98fab14aa57c405b8d7b01b60134539915c96cf17349a787f10ef21fa43c28041074e0c742be80a1004252047b98353063a01040508021200e0e9caeb859b2bc62d9c1f383ef065e18fc206844b01aa0e14266810496cf0c7402080a10042053480395d7245a2d9c80094250209426e219909b2b7d004608580109f0b025c782876f269e1fa487b8f1d096e3e14b7391269f0b17349a787e921ee01041d3831d014200847b9835314aa449a78ec5cd1e39295608387f907ce3de420680d524f6295409e8ab69e0b173404b894f80820e9c18e8367108f57d4a4096168eb31d641db40f19f6e03c23a1c10b073615f4277960122ba04940a08ef9200249ec10f894e89df042c7c240f18a8a0e6c04b88470e8603c467a8313075e1f9c2778cfb28de5a2c67844ef812e2e6c27740f187363c149a787e70fd61d3ca3780f11b3235c4216960121373f0c00390d281e34d3c3f784fd0fe21de43f5874f0fd21f143c287e7004a0cac26880e322b255240268bff1aee002c7e1818301e13c167828be709dd3c161cd80252135287e3f487c52d5d03c61d395d7063a03c477c900103d207d410a93d52b6a4974286968281e3575c18e8125026e051492e80f10396556a3a1c545108e287c04b8cfd19ea0c4c1cd857d07621f9c939874319e1287e2a28847269e1f9c3f5874f143e3c146cd8d99084e3f0c8698007275d3f0e00693ae9e0b1fac3a787e90f8a0094a25832b07a613449f54b678142049405c80b7020e48e250fd34f0fd61d3c3f3857d1196366c3a18d712b82001c91f48cb8fd21f14012944b2d5a0caa423c097108e232c50f934f0fd21f9c87b946f225e2184003928e943f232c04b8861175e13ba465c39b26522184a3788cb1be604247ec934e919751bc430934f0fd243dc8768109185213ba423c76f269e1f9c04b94f7000e009c9d78d2f08661d0c684476f804653da2a2c1b3012e151469c8da50046211c3b78a1f1fee3a6c992810f0eae1d6c3ae87650e9e3ceca3781d51bfe10b4af08ea50616434c22e80090d625ba48cb476f836615147db876e908f06cc2a28da5012e34e42be8e9d0ede4b0474d9325021e1d5c3ae80111e7637fcb7c9192906f1d7c98690888f471dd484e476f812e287a2a2c5cd012e151467c8bbb0ede21846958fb70d570754355476f80820e9c2be85cd012e35241d0876f1f6e3c746a3810f096e1e8c686884707e655ba3d1c041074e0c74050811300422a9c4658f7324f60d4c09283f325a91dbe04b8b668a8b15f42e6854517ee1e8c782876f106e072c355c041074e3dac0af94811ee60d4c7b5815f074e575c18e80970812100c92e9153088a0ccc19891030d3e0e1407586ab060e506a7b5c041074e575c0cb81a3249120de071946f1aea575c1d38bf7116236cc216810b008255bc0ea83a7012e102441b95b52b7a03ac52d483788060fcc5fb95d709a2454c2d2883710721ff479d842108ba4db433b86b11b7a0c2c379873d0e76127c93d48b187d642241c38121087649149b48483098e524a3b7c5450f463c140718041074e) (ReplayFast.packedGroup 6 0x4a41cc809703f20eb48008bb5062a26ec4de85f90dc6125c40890f70ece1f6c03689bf837a56b24dec3150af6163cafe8bcd0eae449a4ddc603076a538c5e64707886604a44d98bff0e0e461c5f74707890e18dc132863d04d20e9c0208ef924f640040fc8215043e1c1c60e8011182a26ec61186d3081a4f642e1873b0ac64ffa4ddc6e5157526ce01194270212002486c492d812e2e845ec802304ce099412d8269125a30fc0fc9001263e30ba496c249049606cc2368c2e91cb025c0ed88e5109624b24d8c399265123961cc842703b6025c18a89b3025223945cd89b1102254d24d8d0f7208a42c44d88bcc91cb0c5419f842707320edc99487e90fce1f6c3e7858311c926ce5ec9329174124b61cc8bb526522fba46dc09717a206cc5da405580a620d402a83b70fd2411487b8399012e236c4968bcd1362210c5cd49b1a732571c5d783d3235d24b687b8427012e4ab400381db225e2e6a46dc053106a01541db87e70f9e1fa421383992652212c46d892d03b62fbc18a92ac925b239404a81112e1a4e4464248e597de30540d99539183a1434471c1f9075a163c30185f691b720d402a83992652212c1db87e90f8a512c1e990bf115705dc5f7446d863a523a02ac05300aa2ffc04a811100f20dd4ad4424d896e26da02ac09717860e64123824b00460ec43f487f121ee1de4034806b020e072ca6b81252cee0bd4829405380a60c74803804100a7311c02a824d08da2e9c25b863d04d2104c6238c5304ca091c9288c27027604a41fc8ab313aa238c029446d80aa314c123846d189e494461381290866461a43fc11f27a111b6023887e80ab11b46278055174e21fe4258c47072e4ca43ee8bde9097010418e900680ab015462387ad863a00ec803405580aa11b462780352e12310cb2b808517be151e1c892e48297111c8754055820e11b462785470e121eb4b3780db00aa0bd408e8bdf02961dc487b938709ef21246214055acde0154b84900718860c746239657023a2f7a02ac4f7048e014402a8a19141a282432a827b1f26212a3d6c46d0c5618f442483f08a8f11b425e824c88db0934132825b09660c3c236824d04ce099412d8631048e048495796d688db096c12684b30c561a246308265061e10ec31b8269174e03ac071854710fe26cc4dd87110e1e26f44df846d1371151e3ee809889ef093431b862b04ca096c13484f7061e31842a38ba70d1212ec3d680eb097a038c535809908760e3c4558a5f0e1e0eac1c28a6d14d217843804835823615122a3c9b104ca096c27b830f0a8e014c02c831d063624a44558c471886050c1cb83b10fd243dc9c3809317bd151e27b8c6104ca096c187824d13ee222431b862b04ca096c34484bb097a280c21d87110e1e28145038a0108db11b49af44f7849a151c46d84f7174e314c1328269125a12dc07188e5184e04ec0948a5089ef236c5d384f70132151c41a892d18a618ac12d863d04d210340718a6514c60fe420a8c4714d601041d3868b0ab20d4a496c25b04d203aa41ad0bf1069236e27b88db125a26c649595de925b0164b3748db8a8e314c27b824d04ca09a41e9892d189e2394613813b0252236c0298aae925b26c4083810b125a309a4d8cc53084e116c4068761012600d45ef97092732310a496d5a906fe577a472c46b0a8920d6629826504d2309c09d8129155d151e27b824d0966151c41a8849806a5c2241ac31b04b60924134824b174e03ac071802114c20104623839707621fac3a7804d2cde060c19981628a8f313c315825b0c7a09a462183f107b22c7c4968053174e03ac0718a6280a7014c80344f7849a18ac31e84f7189e1eb42a38c4307e20f644fd45478a8e5c223d6c25b04d22e9c07580e31361151e315825b0c7a09a401d840f13fa27e402a835b13621a2c20c8a0289ef091c259925118a609941348c27027604a44e8424d89ee151c126826504b60c3c3848bdf048e282c4ff87ad146e1a543278849056e20d42cd86bd10de1e7c12948499392043c0848c4f0a8a309a41acc5903a227b23d6c6d70576313c08789c8849b13dc1238a0f0f5a282c4ff827b106a28dc42488e5049a212a472c6370c561c2437085b1146521263d68c4f09ee151c5ef810f1392283c41a8a37057a577241ac9ff04f6091c5058c4f0c6e18ac132825b106a212c38486b70e221c3462c8a33146a28e434385ff0e0120d63278f928f5b13dc2a38bdf048e1eb4358812105851eb651b86df18b2407c7ea8f828a8f320c27bc4f70a8e1eb43eec25b04d2092c08e87c381d602ca3d6c62b0c7a092c08e93d101660144b8483f08a8f13dc627824904962f7c04c80352e12310cb2b8c47063a008227bc26704ca096c31884f717be026401a970918860c4c042838d2dda309c0848fb907a60484b6b44f784ca096c091838f09ee151462c85470876120435886d7061e59dc0e585832061151e613826504b60924134824b18a604ec09488e50166008402880ea8a8b1104ad444f782461b7c0f395aa86330e348fa86d90b8503c627b91f0802306cc04b857d0a8a0e6c07880110a8e33dc5f88bed0fba1f0c6d383b10fd21f9c3f590450e9e3edc6d5946f1ae65a2c216810b09de452c0038319001a0c5c22d845d024e1a54025864d031e061c3d647dd99ee0e6c6ca80250766515c3f48dab034e))) (q (ReplayFast.packedGroup 6 0x1f5a8c3c5f31e4243a28b5c1cb1f7545767a694f92109456e206834ca253127c8d050fd87b2554a875c5130afa0e7c2ec50e38bd60bc438050d984fa0652859c01700c5087610e907e96872e3c5a18b938e1e2e4a5a1c70b16852e4e3888b92967b1c2c59e509b87d642fa84cc75b0f8e456a23ec441022a11f2843c5ed02fa4402840c761264520c62258830a0df109c9c05053abb2120281ec7e91faa40c62fd8f249fb30ea42fe85f70dea186a7dcc1cf22ed3ed601a96b09f2707bc0e6878d05fa438a7c2d6b1026a052c01f962b011d3dd609a84ae9e7f0c7418d835d111d3c768438c3a9e0b0ec466fc7e921ee1e3266cc6d52795328e25e8a1a9937409c9924c9786a6179c519406f804601ba63dc11728ed31d61c6930298cf00d4abf4c5982f2132c29a4c538e6615743434c4f8522196439a8688988f1c449a84195849e4cf40ca427f84fe093a620c5530d0a3e8c313825f0a652e562ae8f4c8c5f19ac2608b948c47028493b8623187e3d6c01c948901ce09dcb27815302c60084330905a8c47188c3174c3f8c7a18ac1f840cb8192032c0454a158e16285251cd6971471133e2c884ce98770c6c1c39354985f0234177808a985348840324c27871a1b4c9e54c1d821a01a260ac3972651301e32d86888f1b0734a52476b8ed61e348594bff80a631b25efd3492a712f660d3892c97a343dc897800721612f3601a826704ca577c0ff8bc986f202325e1c041074e0d3a596cb2d03721f5a3eed0f907c11f0e133825b0f861f7427d81b6974f4d3c3f48fdd0f0a2e760028f2e97374bc46334abb8752417a3eec2490fb9297e013887789a2566a3eec1e502c91f0e12481e502bd1bb62c7838d26a91a8604b808487c3099c12d89bd07c207640db43e18492141c0b1405380a6080452f80850d42321418d900714be1a840298201010a32144248bcd07c201044728ca28d43014c1008a5f010a1a8442495df063a319ca0a86a100a6080452f80851092577c1bf83e103a601b49cd81072b5230a2350c05307c2074c12d826904960ee43f490f700da041c3e14631808221dc1a743e180a60804318826704ca07fc3ee80530402297c0428be7109230540e787dd0c6230741cd8a5f182a014c100808517ce099c132825b04d2092c04c936517de0c541f084d121122ffc07596010166044cb5b46318fba297c60a8053040202145f3826704ca096c13482470496073c2c18631155e0494350936517de0e5c18a886525ee1fa426892ad084a42245ff84ef0dda5ada350c07f2e1118c63ee8a5f182a014c0f48abb0fba014c1008a5f010a2f9c18d826504b618c4134824b0d4221940208bee9577160c0e782490fd21fbc7ea87970b4a29941054a5fa04e297a557c3ad17363c2a52fcabb155e297c0294b9ba07a023a52fc20100da041c0f18a5e9577078c55d4b9983c60b025b3c0e3136d2c7e1c484f90b811ede1ea87b6955f072c5578abb8fba014c1008a5f157604845ff4abb8fba29ac5f380530402297c083826704ca096c13481132d6e10b484c4ab386d22022557c1cd00a529b61c681210dbe10ec2414a6b83c626f2534c1e309f643f23eeca630fb92996268906e94c700d4049966694c3096c134824b0f85297e132825b048e0afc16386d5061d294610080848fbb014c100826704b6092412581e102ca057c0db85610ace1f744b280208fbb09240f0815f02ca099c12d8053040206dc27d84d10fba014c1008041010a319c6428a37872e51423eec38b2e121f74125811d2332014405949ad81c626b250cc18d08f1281e538813d153928160f289bc90ff0fac43f4a038c7618ac12481d729f626ec4fec50b02c926ee0eb89ba93f7074484049f783a227560118fdc93a30744a9748ab824222aa4dec2490a0e05924ddc1a72d6524b612492848e0f0694b59446d87624c04a724055812a53ea029c0530492092c02a846d0e0e0c6ca478097048e24b45e48b9b176a1ffc1cb8ba10212096c13480eb076259bc3f483d307d6411498b8bc2925b025c133826504b609a4123824b125a0e5c4728c070ffe5adc075966f01660f4c1f5810717fe0ec42169094925b0c6c8038029048e2fbc64d80230ffe5b3461748e5872e3dd246dc5c30d621172455c6df2b551c1e236805500a6025c123870724a222ac5d78be71852042487690f70fd221944258c669157091c3839251012e212c46d88ab1735236e04b8861125a236c0bb88e5185d236e46d86030b1e5722496cca302ee2f32397c38d24091c1e04b826704ca096c13482470e0e2ffc6038b9b17ce1ffc39796b68e0f1c1c04b8247125a2ebc63d8c8518ea1ffc087932518521d7421687751e7611743588baf048e416417a81dd058124b604b8247125a2f245e187ff021e4e645d0916b0eb924b6a8b824719b21ffc61d88e58212409c876470780221c1c63a886117fd1c1e04b862b04b6091c3838baf18f62f9c64593250ffe043c0fc87570eba30a43e78f3b085a576c9b686b1191e182418586f50bea1cec286868b2a72149c6334707812e099c132825b04d2091c38387ff10c25adc3978b9a8e0f2184603446d83b6014a02ac05304ca09a4243805502762394236809520923be47b38cdf0366325a236c8e504ca09a4243813b0732025c124824b125a1c1c5cd89bb08da236a4ddc1090866) (q (ReplayFast.packedGroup 6 0x1adc9ab548f8bce400297ed24524554ac636984baa4534a9c9065227ab76482a8fcc02523f2408a8fac6851e9a195c2e05083a64a043c84151658f0a4ab40f7914780264a8a8a2c09300f5321e1d68035222201840318c2f0196321a89dc6a50dfd426609096bc95670f64559938a9cc70e3421d86d318ea12041e98e629e730c4c9384e65875a3ce272fd2fd07613966355806c8a8f151c0424e538522547a409c43302520e74409436386360d8a724c49f24f138f631c863308990f5e1ce83d69c5f18e431383f097130324571c4a102752b865c48ae10a7a2b8a5c4c5430a822e226f6cfab00420d2c06b84109b27047490347d78b121f5a693c31b257e48a21ffc3ff1c9131961f383ef23e9317e95f933687ff317c1ff8e2f18c30e2c5f0c11d28ed0ffe6308e3d18be0ffc72c94ff1bda2f84729842d02164ac44324c6198be0ffc72c94ff1bda2f84729842d021645949668d2697c3317c042839107fe39641d58c6118ca3d9c999811f08765434049921117c2349c1f28025264247dcaac8e3c98bf364c62f8e5f1ca5317e62f8e2f1cca0e340424e65a132399471e50999c92364c62f8e2f07fe3964acc8ded282a5002732ce491b260ffc72c843b18be38bcacc80851bda4814a0094971cc9398e0838fbe9cbf317c71790991b26043c62f93871c5d317e72f8d93228a394c62f8e3d1c920e5c60a83b11a4e1fa41ad90f7294a46dca474e5f98be45141aa941928e6398c7328e5307fe39647248617073612f44c1960128de37b2631c58f075247aa62fce5f228a394c6c9810f18be398c1c48c631c9246dc1ab8e3d072e0ec43f487e721ee41143e7806900da00040e591471cca141c8d7858f0b920f4c89d4c639b264514729810f07fe39646938023264a1d6c3ae874f0eea038c86981450052049404c946298bf397c7298c6318be489c69393250eba1dd43ad874f0046043c07190d3214641640a2802d0056063c168876caa7b17e42f9817d0a69489e913859b0c36535e25e8b52a44f166c729810f06ae38f4724839707621fa487b948f00d945166c9911f07d6471c09090bd1bda042491e861b1396536c04c446d80b22a7a1ffce4907320ffc729846d1c7a45146c991651a4e0ec43f88779244e37b4959c10b213d489e8a28d93244e38bc944c38b18f50036006932aa44f45146c98e4908da38f41ff8e5322ca489c6935165874e024c81b9165272a049408381111c5e4acc6f65145a28a4a2469383ff1ca611b471e94d70eba3cecae383d307b238bc1c494e0a9af4e648dc8e2ea28b4a2469383ff1ca639241cc846d1c7a0214717835727fe0fcc8a287e90fce41143f995c72be20f4cad08deca51339241cc83ff2652394a3d1c7a30eb9151694490f287ff39241ff8ded08da38f41db87eb0e9e151471783eb2502349c4d985211b2515161ff8ded076e1fa487b94011b26047c1db87e9062610cc1cc94d7076e1fa487b9401240e364a1ffc46d1c7a0ffc73280a108820454906872f010a38ba1ffc3a12a7a37b42a283ff1a4d1516aa0953d1bda11b471e848724a23e4472483a109762d64ac3831d014200ec010814d24a20a6c08a85cd18ca16240e485d316a20e9c2a25541890e54f46f692511f220a6c0508e49074217342368e3d063a0ffc693803b06b2008425d8619029a3dcc9a78b7b0fd22e042e987850b9e07221ffc1150142483471792511c920ec43f480850f8a0e34a2583d32b5e0ffaa9ec5cd08da38f424380ed025254f4aa08e2f25020d5469384bb0c32038c5418ab72aa74fecb795541886639241d0831322860edaa9ec4331c92447c717953d1b26009cac5553da23e38bc1898e49023e481caff8e62a7234b243f45145876e3922236d1451b260e749c880931c9211b46935391a28a364c08e9165a72202148b28e2ea28b4514724551d804645c28a2c3f9073a0c5424384bb24da0ec46f687e90fce028487b87cf0686000499180691ca6041c79591451cc553eeb7d934ea4b300bc92c4c3ba0e230eaa71c1fd1e15535e9568e62a91f074473153b58222481a5c9c6950d7a4ed47e64b8f8a86311a5a2c16b0406064a5a1cb43171e2e4c5a2548d84be09c4075546187164b92a27c09926c944de1ab803b00c92d0e3718b42967b1c3c59e4197832e44daa13c19b2bf5509618a95fca5930c54964486d909621b2267c4f3099d314e1488c52a51b02849464a039eda280a13fc65504fd508e0d59612a48b110c922539590924e52832c60f2da500de01b9064a4ab0764adc512981aa44a2068c0d124a9331e0298cc68a8b1514aa053db874a4f6a9f5c121291941ce2339072853b090c14e53d98742518294ac38325294f4635283848f271e4c10552b387b210b4959538181424a34311535f9f3a43b29a4c6f10be503e6034806d085a000c3ed81bd01f12ee618a8bb88da30ea43685341826a319a98fccdf077142561da83d321294c76289963510c94c5e1ab803b035a14040329175aa7a0cec1b891749e3700ec78d530d86b640d2981c6a125ef024c7b652f18722141ca2a833889d70634a1540f189d603c296ac1e52665133e0aa852d099d4abe04a8084a51f028c8a95285804658f293fd383007a07e4303823b2d5549764308084a3cf4e0c02091e6860b4e0c8888304a4b30e5c98e524983ca17123ebc51303de) (ReplayFast.packedGroup 6 0x2aaa667c3832422498264fc4b31cc514be617813a808b0114297834e99270264a794465875a1192636c30b0e751196235846508ee013a632c3ad24fd312e1cd950697b3077c99943e987d241ca5e6c50718ca46ba5cec1cd173a4762596c027021a10b44044adf8712539c9228d2695a30d9c9ff4acd8d9218fa565c399039a3f72564c58f096e12f41d4860120bd08ee0d39221270508e6046803d047208ecb714ac784820b44562cf2329952b0e38a9358957b0a443434a7985221cd46034a6385ce43a2028c051013127f6177917e93770bbcb1c49ad8cb654ca06bc0d7279121fe89d8fa70b8d2056903838f0a0e46bc98784772a051f760f381230dbe414a2e7c3f906da0dac3ee88150922173c1db930106811f763f683b68fa31ac4a17470788d60fc231dc46907e118ae3158053198e278c31d884317ed18ee3158053198e278c0ee863b211622ac658463b83ba041cad586df021e32c2315c59b0e0e092c4f1863b0c56075c4dd87d08e0f014c4f1886117ed092e4f180970e0e278c02987dc848f091c125844728251f765ec8cbe8e0f096c29d82d704d2014c0758bbb01c6212c1b28a7889ef099c12d81b72d650b5e16b8707039a13dc4f147078e0e331c27b82d7039e278a383c0531b262fda27bc2d70396092427b81a702bd13de3838603202a13da3e8c24913f91c1e0298cc705ae21fc0e88bf689ef0b5c0e58707048e180c3ee80531776333c65f84f71406324a27bc589067e144c1b08b2c85af0b5c27b89ad012e1f440298cc70c1a077480a8cbf0fba298c1b08f1913cd298e3e88cc709ee025c3ee82d70c1a4054501c041074e560a4f3c053192527661d3804127fe15541a947d189ee26b43e889bb00211f460298cbf0fa2212c64947d189ee025c5dd89ad0afa56dc3e88fd5215659c411295dc935b0b5c0298cce925b07fc046485d80463cc2414d0f727351aae355902289ef0b5c27b892d10ba20a2496c55720292176133825b0ada06dc02d8bcc9053014c5e18c9318960b5c66784f70c6e099412d882917ce00d4803885d0ad6182c3808cd5061e0bf44ab890912a616e4385895490bb324c65f851312c520a6625818304ce096c0db8bbb0ac257744148c6d03c60212414c02f206a46dc5fb8cc700463f5c830479d83de27c22a3c4c10a2b20a440e84e689ef278c27b82d700a6151c5dd85150f3a099412d8be7006a182c187900719aa0bf425e89488f3b217430a4547831a32fc496967118da13ec0424515909231b42a3851517ed151e08f85468a2b31b41258fbb07a6048405c44f793c6014c4ec82f905ea0b5c28a86150a7613dc3848247135a0b0c396872715961e7456f49ad823a096c1348be7177603ac04c89ac93b30b5c28a861509ee27642b487331599276629d870913b21c2439b8acb26a22b7a4eccac926a22b4228ac2d7199e13dc3058cbf05ae182c80a862b04ce099412d81ef03fe2af456285b5158614f43458ac689ef0b5c13382650c2e014c6678c4b03fe07bc0f18abc85af0b5c27b85150c061f0a28accc705ae145443fca0303ae08c4b59451590fe14540298cbe8a2b13dc5cd82d709ee21fc28a89e304b6099c0db818d03c2276228ac9e304b6099c0db82492ce2057c2688071173606344f385150e99279e125947889ef298c16bc2d713ce13dc02982d713ce331c5dd8bf71896008c2c1806b0ebe20ec2d281d509a257724f3c60313c7014c62542d790fe278c300805319aa32fc5fb82d713ce2e6a5e5d1db0e99279e0298bf705fa439a16bc053109231b4013885d05fa0b5a42ec249030621740af49e3840221fc663808513c621245ff49e38c7618ac4f189e709a2142c18d884b200e00a45e58bf725f22fba5e5cbcb176a28dc5dd4bcb831a47724f3c25b04ce08040db967093c72f2c6068cbf204643dc3f488651096327a4f0c9e713c614f44f044f7812e13da5f3c6a1109231b227bc6a109ed2e6e0298bba90ff014c30385ff0c0a585c5cd8cc7049633540428c6d0b065c240208c9310fe32c435b9177106620e4a768f3b196e2f9c22c845d07a6041c05c4be7848e092c212842d282630d25cdccc7010a2e6ca398355175e2f9c8468c6c97372e6c0298c4b17ee33545dd80232046160c802875f0d6e20ec8188cb097372ebc5f38b9b18d9585e2ff81ad125a1a845ff5613894e0bcc06a87030c6a104a05fc2db017e1e92693c5031a4d3f160e781d11b050cb60138fc50659583630c84fb0c2d581e1bb8336abfb55fca5555fb85c6087c18755f585c6088418755e1894212e2ae6c49f096d1d0e3a18da6aacf559c6cc55cb85ce1c0aae4c10b1af9571639b861aab771a8404c4b5b85ca0b8c5ad43038606593aadcc0851c5556be0cc958480a301440484e159c2a56bc0878d7aab5f042c70a4e139b7e0424709559186e60e042e44f45aaf656a4ac884ae85af47640e68f4481df0b5c07748c5918a00828a7c379229d2d6e01a8088909f213c5ad437b86e20deaad6c1550c7d56a61b88375095d48c691881feab370b9409d52b5808a0e9495a558786360d7aabfc3772da12e2eb46834d074a3dca572d4d50a65213e4278b5c95c32b845728b8a91271054449556f81264e52962cf6129f24b12aadc31325595566011969caa8317ac0ff50818b2e0e12406d081101954360878ab2a92f)))) (q (q (ReplayFast.packedGroup 6 0xc6c6d18dbd10ca1fa43e286a119aa0c6c9088da3184a308c647838106fe0dcc190831f29260484b5f8ad9090533566e383d9191e0c6c18f86a1097a25b41f8865f0cc25642647d211191e0c746d88e991b7a05dc68281e30d41323e6478cd507a60074acf4cd5a2d63a62648c37306420c7ca499536991f324464781cb1d324f4c87b87e910ca3842648c1cb1d324f4c3ad87c721ba3a6401381cb27a61d6c3a78c8f003a02dc06d940b06fe0dcc190831f1bfa33545ea8d5b17a6324266acc8f03963a649e990f70fd20dfc1b986a110ca335c66a917f15423b226fece99191e04249004c8f863a32bc65681cb1d320dfc1b98321063e3eec1e98c8f1d5e3246a498aa0991f569474c49c7863648446d18c91191e0dcc0878109138e3a246fe905b2dca0fb4a9b49c7863648446d1838106e60de40838109138e37f274cc31b27d6078c74c53eb863607541ff831d1ce64fac87b87e910ca39fa9f5c31b2422368c6488c8f03960e041bf837306f252949cd8e891bfa566425d93ea80f30dcc03d82b700f15c06a498482adfb13ec97c56fb839a5842b7cc38106e6077498d56f787f225e2b79c18301b6017ab78c31b063a0d7c44756ed863a0c6c1ae56eb9d72543c75e56e992b64e5c45756e586420c6c18f8c8f1922524ab70cbd525f235aab6ec65d0a152cb61ec8b2cadaf105c45c5081875611148404d278712349a021c0e700853f1e1308fc6ad8f00ecb6354098242590a939c4410e5d303627d85071b3a36dc6088c0d09e6141426896d71b8244249398cff004a0cac3e387eb2db949ce27d8c1109e6141460684d10a0e5b5c6e091091b6e5b7401a84fb0a0e367404b8c1109e6141460684d12dae3704884838d06261fa43f387c50f9e0cac193800107a65b846e994091b560c741d390bd23e20e146bd92450af649cc6e4540989f6374c1e985070a0a0cfc8f9940906ba372420a900f18ea1a2cb068b60adc300d41c68db70e5e39946d5835d072e403c1a1868b082a259ab6ec865269e36ac3978dd2adaf36746db83d91fc20c9ab6ac0252ad15b4eb3b8f950be51cae3958abcada3110ca3256cf9b4634dc4338e72ad9b09ac29a8f20ad8b07348fc56c19ee646ac0b145378a6a14dc26486fd075217e2b35cfd5208a1adcb359176ad7b015c7f756bb851a08bc7e753678e161a449b356b783c23fc2b5ac6590a155ab6492871112455aae51d96a9803649da7bac44707563dd2866c1d1219a44bab50c0c905e6128409d8f9124a212e24ddc28f05c626ec13b80cd09615a361ad83570a694cf617282e3011d08661718219061d2d16327824f267a2d129a4c7331fa148be06a96eaa3db47b424b50c9ab4e444a7fac2cf05fd314e7c785c28e4b196462945e1a42e0d4a254d22f012101d639282330952079c17382b700ea185c2f485eb1e525b9404844a985ce08cc392830f04be01d404c84a90dce07fc63344a98bd62aba03ac4a905ce08cc392830f051a098479482b7055601fc2f08703094a432403a85bb0c363fd404c50c9ad2e3faa7fac0650abe3fd49a441958ca606522f0c5e90bc21a9c37c90c9027512a617382330e4a3ca415b87012d2e12a2864c103138e006c03a85bb0132186c864806489531a9435382330e4a1b9c254968cad3b0a446035697803a02cab46c3850b76185ab45d05b09fe4d22b40c67302fa09dab3cc55f06b959de2f9817d0bf159be1c485070b89599e2c1875f0eae1e2c8a387a88a8b0e242a255fd87120cda8cccc590a6a0c8401050cf8b1e17fc2f94ce98192566a57ac3e507da433a30ec38b01264662274c60b19d11396272861d09d12bc65788af4abe7163c1c683ad16e6416c8848e64869f0d3c686525d83c6170a525c6df14951f560f187d49747333cabf4ba1a112398c8a94631887e1a7c241434f820e5b9c5d18ba12cce342492e834f0c620d9a525d4ab199e57f2318ce6303c613ec0b3856d06310d3eb338d0924ba009c03395f31fb6342c1d38041069e292c04c863126ca52047a7927e94971b7c1c681dd161e5b045258d149fb71b7c01383971fb601ac0e585ab13b557ce92e86df071a009cb378d0b072e3f6c03581cb2be616aca4a8d14acdf1b7c01394731a2a0e6c7ed91d924aa341a92ed25d1a25599e5d18ba121120fac1c396559cc6454c27a94932c9b10fc24156438a3a49faad6c6c90db646bc28383e72b5a49fab1ec4d120c958e65be8b7f0e222ce2b18c63f054a0b0ab16cf4d29f24fb2b0bcfdb288157ce2ff935aab570f8ca3cd1092be550d633d8420a8270f4c21153c98fd22e1e0e585aa967f2e145c38711167d2c3e301935a961b14b48e94b0ba2120f8c838936895e71b5430585c28b5b16b42de838495e32c2c579870b15e12c2e387870d16152bd65878af50e222c329c1c6df2bf9318e95f8c62971b0cfc289947d17194d261468162a63745fc2e3530f804a4f5a980d7012a9d4be68bf81e32b2149fe0f18164a4230dcc5f051fb87020c8418f837909fe153c9a4863ea3b7197c1f8517f8d921b6c82d50e7884e1adc22c507384d609740db505f89a25b0a829c0270dbe52ac2e081cb23f53bfe25194348aaf155c77f485182de174c428419382d6081c0c95015884a1162802c11b26353cc604f964e9cc7028c7314f1988060d4a731c12107ca02e2555caa90e1e) (q (ReplayFast.packedGroup 6 0x1b040f1887091530e041b983790bfe17dc2a885c090e30e041b985c70ac25642360c295003e0ae436085b102c91b061c08bd288af007c22b88ff0a6316e42d8816089c3017c1af4457852a323c1b1890311fe17fc22b89010e16241447c82e70e0a127447b8fcf051e10644544457852a23fc48188870b360e041b985530aba23f42e488fb0982192c270882310e20a4415b82ab117e23bc34a86c108ae301c47a42958a6235b44cd829505ea3bba14ac36317aa0a5447f4eef91fe0a344a84d6d910e0c6c63f8c8122fe3bbc0f195911ada52e67c795809adb0d8c4438c8f063638a4a5c959106420c7c17e89530e16255c4a482c11f223e2424e86611ad9567e20a8944a9730bf44aa54438e22261aa05c8b90e2222b29f5c4e1104b209497cc747049d3bbe298836305220a34480899b12061c2c4828eef00ea220a777c531051a5602298c887063631fc640917f0a6135b64a28415128d14c61b185311ada2f5498d8c8f061d14c629892f91dde462c97c831b110e323c714836305fa223486e894295e30734578531b80320de497dc2e312dd4be64438c8f063638a41b1801906f20bf447891f5861e57d44b7c2e5012114c6647836306420c7428685311f5e14d412f826b133623fc2f28977061e25ba4cdc887063631fc640917e910f47d44cd8886a44b1794298499b8b6216e4656496f86420c744a68faf11e1221e18e853b0642221c8fa896f1336489429885e506c60c6c1ae9050a44b0c6c18e89970a862634b3c8962933725bc8fa88870a76323c1b19225132e359c4cc88fd0e160a347e7899aa44b0c8418e853106420c747d785e51202240c385890492df14ec190831d12de14d412f8fa292ef240c386890492df14ec8fa801f12de16e42d88f8d02c125be29d888706c626644b7899b0e1a3d944a6496f910e14ec18f831d13023d44a7c88b512de105c4bb9215893a102a8fac53b110e0c8418e89950a6a097c6b692149bfb37f44cf4887910e14ec1c0837323ea489293ac53f11fd48964439215a42a267a14ac2951ad9485633d8362910f007c443927ea42319c434e905aa39b09eca65518b87020de48c4d6bb051a57d42fe516b80b202da8a7c54112cd45060dc893e9de33884445c1cd1b29221e44385b52b01221e2d883631f1e221c8a0853b21ba5aec66a48878a0a3bc47c785b10b6a1434190831f22d6453c7c48885110e06e4445516b86c617ac45288a30e1622828a0c53b06c6414486ec31b063a016c1b0505192ce25a4385896a9de314ec777cc8f0c313afeb5689189ad735ac4814ebd92c214f44b34e99933e26546fec54111fd35b61c083731f521a1c32c85c0991f0e0418d8379191e35b4646860316e535b618d831d036631a26b3cd671331323e0ee838106e637f464782d722fe172400f8ced02bd35ae47887111201359e4cb8711129933b61b1831b063a06947c7822f19d70d8466ac94312ce1c444b44c8f86362ffcb7c4c23844e227a5eac9a1133e1c444a84b0f8d3a297e4d1870f133d271e4d1870d134121de2b1896486c70c6c1b1887724220c744e396cf1cfd0d8e43b8c2306c63354587436394be0d8c43b8c8f24222f5430683ff013207344424bd586c60e046478bd386e6462252fc3631846323c908838106e637648c488772422308c6ec8363191e007c3068099111e15b42af816086c721dc90883631a0a375458795c31b790d8e1b183ff17a62f5430d887705ae009c6118b0f191e297cac896e122fe286466b4bd597a60b5c43b836307fe308c647838106e6359c6768e991ddd2f4e6118c8f07020dcc5e98ceb19da4c6c7774bd390ee0d8c1ff8027161e323c1c083731ad617142e384d106561f343aa90c317aa2f4c8bf4d6b90ee0d8c1ff8c23161e47346b54cd59db205dc6b5436399aa0d8c4b24cd586c6308c5878cd51dde180c0d98ef099ab0c7443b8c23161e0c8466a86030a62258c2898edb2b8635b266aced92b8635aa1b1c31d10ee0d8a611ccd5161e21dc18d8c2325f634da75cd21b00d5308e66a8861184533566118c8f24220c6c00f8da319aa134426d91411ba9335618d92111b4621dc682802506561f343aa831b2422368c5878877244a3412611cb0f10ee484418d8c231b4634140129443191e32b600f816498470ffc0e98c8f10ee48446114b0fa4220c6c18e8db11ce633545878ebd2dd621841ff4b0f863a21dc18d8e73242236c46a28caf195a323c1c08373161e0ffc74cd17f0b921344b624b0f863a0c6c73992111b62009c6578cad07020dcc1908379161e43d47579323204e3a9266ac31d242236c418d8e73004e323c1c0837319aa0ffc74c93d30eb61f1c430832b242a3af274cc31d242236c474c81d11d793a6666a83ff1bfb0e041b9918a99ab0c7465792111b6232b466a81d32dfa3af266ad211040221dc6478c238132221243bc31d184648446d8809707fe0c6c7398027195e32b466a8ebd10ee4be266ac31d184648446d8809707fe0c6c739802728821d7c41d8cd524ea3ae266acc8f003e06b40af4b0f863a48446d8831b1ce6009c647838106e6172458784d11d7e553c7524c239846025c1ff4c2399aa308c647801d039a242c4428fbb00b2414266ac31b191e007c00c801d063a057c4e381ad06ba257ca5c88c484330a3410c4c259ea23d840324c23a422) (ReplayFast.packedGroup 6 0x20961b186b100f2007c4128bd5119221c448c816291930d8c14a831b0d6201e45ea81710d6e254c38589571d0631fc4a685411ad623bc30d482586360a54190856f0b425ad42b7801f2992058a2d0c01f0aba15ac0b1456f80f225422b2c363003e24644a1856f02c5087618d8363052a159410e81d50b411fee7ae89648b530c7c18e9214843b560400f821d1f1e05922d0c2fd1f0d08761b187110d6201e414a831b17aa244c47b8171043a1684b568991040a15846768f868acb229c14a83630636007c2b285a9057a1fec0b2865d1f2e2c3c37047fb8b52229c15e95808b5315944538079052a0d8c18d8bd5134a05c448288251192072c18d801f056207840b1893912821344a2e82cd0b521e6c41c87af1e760bf47128d8308ba576c3fd4825934a0a1c5ea8321063a05747d889391326359c324853d09822094273490586c6269438789a9052a0c6c03c8bd5122a560410e96ad11de22140dc8941022e3c32477c31b063a069c0d28cea843b0bc42f5821c919308ac45145658aca2322466c65b07e1232614a83210636231c32c89050a15231e00f81631eba25a22b2c8a7052a007c32b82bd02ca0c8418d850b0aca5602453c8a7097a2332453c07911860d8c00c837911a6229c468870f119a23544678f7f11dd229e46680791186234cab188a708d2231c1bf8373063e0c74a8f8261081e105c46448d386c60dfc1b9801d11a6120c38888d112df26b4059491d882e25e245dc99f13461c2c4d048859f8a51d4715407980f2221445d8c2311d5245e00f82912d71243600f865d02c523ae0d3958091830b8cb4d48bb803a22ec15b931b12ed22ee00c837911764bec18748bb910a007ca384079910a0d8c1b9896f118201e411988bb00fa4ccc15d88eb04be097413c828d121a07fc2f584bd124d243625e853b121a23e448e8931168a2622475c2331f8e0d8c1bf831f06f20c747e7830f124e0b948f484b89177230403c82331f8e25bc442829506c60dfc18f8379063a0adc15c8075124e185c45d830f05ca47a425d48bb857201d41c08379051e22ec2fe855520a122ee040891714be1c2c47588bb027a234a52fc8d111d204f445c491791aa22f409e88ec9183007452f95f5051e230415b80b29183297cafa828f052a25bc74c83631182244c5e489150e16245c2f58616979300746214a5f852a22144b78e9900320de400e808d01220b941878f2914be23044898bc9122a310e15d80b297930d8c385890d122e128425d4a5f84c60b5c1c0837f003e0aac15c80750d5e5a2a4b7c96f00320a44afa8bc892df0a44afa801906f208cc4b7830e91830c6c52f4885852a0c6c6218171118201e464882b7110a0adc6b64c919886324474cc2291adb08bcac04c91852a0c6c62181711eca230403c8363192222167e2888499230ae400e88a111461c2c4528c8f81660a3c7e74c8b89423e4263fc321063a4892621c89f118300641bc88c1056e310cac0828d191d2f4e488898f0b422682460cbd31182310e116958091832f4c460801906f2310c63f8c8b191f0c3cafd896e99170c8418e825f051a14d474c4c7f852a186a621c2911f52301e16382e1061d2f4e14a8227003a0ae47cf89a101660d8c7a88f29133e0b9c38589a294bf3f140b848c186360a54749837314be23045e994771b392f4e14a8bd31f3e233a460c373063601f46ce8bd303a223025e9c31b18fe3204084810f1bee3a0c4188c9107da416a52fc2f5020e0adc156831b052a3a4c73c831b0b060c74736837f062200741cb83b50fd21fc43ed8779028e04940828df7216210b46ce93331d05266e15b958092ef443c1874927930e262c3858988852b078c14a81832b012486190831d0bce3c0248cc9431152158c5ea49058ac625a2360c8a90d8123c600f81629153157c2ae8cd4910f16d4160487793121c344c546c190ee2f52298d4431311115e00e80b6852b1b0414a86570cde0e041b9832106360c7c1bc801d1e5a3f4c12d90f52d0d0a5622b86c10a62221c2cd832106360c7c18e88f1052a3dfc78182f126b222a44c2849d12f2105431d8970915326444cb8937098209ec32993ea852b0d8c14a845711e222a448289010ada259a482c70f120a15b44b548a987020dcc2e288a9133d23c622b86c106c616c452f86c1052a0c6c18f86710d3a2ffc7d6445788ae0a54478895110e315b44a1463b8cbe18ea360c457052a0d8c360887091ef269c38689a490e3115c14a83631ad623fc2b488f28a63115c14a836300320de443888f10a6225dc47f88f90bfe4f94048453190e223fc438801f0a6123be78a809091531c4438789a90b72268a438c457052a0d8c454891911de21c475f48ef86c623bc493867122fe0b5c49048ef8e1e24842b589229153115c14a8c8f06c60e0418d8379115223dc477866f0ad645fc2fc8c4303de322a477c32106360c74477895112ae0b5c2ff8fb122fe25342e98c8c91ef0c6c3388bff22fd23be18d88f70e1e267c16b85b922fe23bc48948f78636268c16b85b922fe245c477c205188922a622b829506c600641bc88a910e2024447788f5134a1c3c4c493e5135123d61b194430e221c349f289a691df0d8c4aa89530e16255c9f28948917f2f542b68cd490e30e041b9856b0aca1702360c4fb07020dcc2e0856d0ad6335222bc29508ae))) (q (q (ReplayFast.packedGroup 6 0x1a44334837f00320de400e893f05b2138c2d082b711a2040c05f8901051a47d205fcfc70c9e09f4329892302d602fc18782e511d203be24580ee817f090412e828f1172532c3cd80bf0c921e92329c27d04820b8c49095f5132e0a3c0b688b929961e6c3d787a501de192606088e912f6127c09d45a186c61c2c49f84e31f8e24dc16c864f04821a44334831f063a192449182e3124257d44cb825f04f20a3414785a103fe240445c879b0b9a05b47e586ef0f4a121c060841312f519261b1870b2282244a2d0c279049d138e11988a0844302f41b186e311760884271856d20a1138e1b180bd0dc6138a110c0bd06c61b8c11084e3adda4142110c903017a269449c86490502085c4aa83630dc622ec18d831d0a7616844c990510aaa26641af84c1008e4df43bd877d104e2074428885309c624942e6859b0442185a2d0c0bd06c61b8c45d855f20a102f614a80bd130a1e844b88653127219547b28c4f0b4225a2329c0bd130a1e844b8864d052a3d9462789650b433d742ac89a10cd21a4449a898f11fe2654120827d098216849cb8979077a1d243cd824e8b430f4c22b40bd852a1a344b4877f0b420a5434680bd04ff257c3d08958817b0a54334831f063a257c7b285530ad6258c479816d1256090413e865312b6103c9cb8e49017a22bc470827f05be3c8a329c27d0c961a441de92f9098219a4310824112550a5610b89510ade250a10bc363042e1b8c3868295138e15bc4b44217842e0d8c36082f5134a0a1c412899319aa2f5418d831d06be0d7402385550ada359c6b58653127120961b182f50d82209466a48718a9631fa412c6c106c60bd45ea831b063a59e2360c2170d8225a42b196ec8f4300744d6853101651b0610b88c68d6715a4a7c46538a7e05b40ca421786c6194c10b86c10d6621dc4c290e30c4a3f4443846b38d82194c10b8825110e1acc2b7892112d616a487186250d1e1aa4a998fd111e625644b088af12b624f44b1828302da1934060866d077a090c16694028d67221c1b18321063a271c4b8898f0b523c0c326896512f226547ae866d077a49d42608935048247343cd87a10e92208c35984e2910f0d8c32c95330efe271c4b888b70b522472360c653042e0d8c3fd8887104a229c36089c70ade25aa360c38106f20c742d48c8b27ca1b0434788bf115215343bf85f6917f0de4b76856f0ab253aa454c5cd12ca23cc4ac896112b624f42f2864d077a090c3178962914f3d744b586c10c4a3f444b24887930a5324438c87112fe1dfe3bf94b890e31344478482586360c7c32d853111a60fc23bfc5b5104914c618d831f08d6233213dc321063a258c7d888f2842f0d8c38882f511a22f5429882950efe23a44538217127e1aa47c882ed21c612743808ebf12f617940618d6702de1c4449b827b158d085e3bf836305ea1c44438940b06c622fc14d82f5052a2f54190831d11523c0c17888871226085c03c801906f241fc0458071010a186404c85b500b215da443c36305ea2f5403c838106e6072c4508223010a221c2e448a985ea2f541bc88a8917f0a5417a8bd506f217ac454cebf114222a40dc8912915308ac0388050914f0d8c5ea8321063a19ac3368d6712f6179429c849d04d61c12438c3630e221dfc0a088e88ff700641bc80908eff0d8c14a853105ea2f5417988f509424d842f58d671d7e05bc17984a106c61c44645893f048623d42f58b11063a584c9b08b7512f61dfcb5083630e225b5c4b9477f816222e4779893701822b12329c3630e22194c3bf814311711dfe08383630ca614c414a85650e221dfc09f88e88eff0bcc5c446c185e653a20c8c41712b501e603c81910ca7041c00e896f01710876329894880f30644083807906c608743bf895312aa1c2c4ab86c112911dfe0c8810706c6087429882950d831594786821d0322041c03c82c28acb0dfc00e81031916040214ac8f70e221c3c4d4421d8322041c03c8363003a02e432f821d08d2252432989850ce21a7416b905a844b197c18d831f07e1087618d831f23b60644083801d017106461b18079114e08742b286c10322089423886530d3a19c44c282d720b624342b6895e844b007c5ea88bf1152058a0c8c6c10aca08744538079052a0d8c190831b044a142c312865d17aa1fec49b89a511ee09ec8e68c7f21c61e846b396ad0efe06446b5815d122606e449f82ed02360aa20c8c16f06360c7410381930322453c02383608ff70a5418d83630d8201e411283210a1619745ea8565114e1c444828f9f1145089636088a700f20a541b1801f02c6059415e8bd5044a186a360c295003e1fec3608163104b0c8418d86590abb157428546c1843a229c360847113091b063fd8079052a0d8c190831b003e1b040b147fba9921fea360c6590d82142a329c98b0e1e261a2d0c9610adf0c6c18e856906b91596453801f0ade16842b282bd02c9168600f856f02c601e44a589290ca620944a985a11ec120964a58321003e0c74494816328ba3ec43d0894d104614f426084e68acb01e42b7836317aa159400f91068adf229c03c829506c6209415e81d50ade246430d4825914e087408d8079052a2424412895506c6007c160815f1f1e254c3858f0d12ad2096091832106364fa44758884843b229c03c831b003e08744128955057a057c0b28f9712a1) (ReplayFast.packedGroup 6 0x240c0b68195127105ce0b985f686c70c8418d96dc844b158c0c0421d817e0c6c00e831d03021a3411287bb0ef60d8c10e89850ad21acc8b583608ef708943bd89848a170c8418d85630a151ef6213839918151dee0c0831b063a1dec1af46418c82150c29f89968ef7060411280bf00b21c9c3bd47bb85761eea3bdc68d0ef511c605f856d21b908963dd8471030218ec00e8225016d1eee0c08707803a1aee31d80b28d1b060418d831d08ae1a34134825b1f7a18ec99a8c3f08d21caa34ac31d2b0d18ee05f831b063a15ba22bc181017e0c6c18e84570adf01641af4561adda0602247c64f239a4edc35e427d84de0c3a0cac27d03290bfe1bf8379095e12aa13fc31b063e34820c0c95f12ca0604479827b0ade259c13f87090e6e1cb4391894312d225ac348848f0ac20a2e0c8869505fe246a13fc18111e615bc4b382d706c602f44b4828b12861c3c4b592110cbe09fa2b7c7312991064605e87090c860c8418d831f10f220840c889590cc20fc47b7844f0b361aea17fc0bf063e0c7417f94bc891f0a1c05e87090cee02fc18f831d12c23af43fd885b104e3f2c42894bd12360bfe243840b0102256c24788e085171cb4190831d1f6202fc11884bd23161b7c30b41818302259c145820105fe15bc4b4872d097a1b7c042456f8302259c4b0831f063a02f438487370e46533c4a1896b10b6081c4138fcb123652f4490848712c6102c59b945a85ff18ec4b480bd0e6e250c103891b1242258c2a08c4712550a2e0c089670516007c00c801d0ade18ec4b480bd0e6e1c8c4a1896b05fe231413f865d86360c7c330870685ff0b4c34880bd0e12190c190831b05fe1ef43dd885f104219f49b386bd0a7625642cd8f6e8c7702fc16b83730e5a19742d88363242225ac387894304660aeca3b95ba8adf06044b389610ade207431d8968903b02f439b8943171e24aa2b7c18112ce09fe4ac8191882a106cb744181863e0c74398827f017a25a4ab18f2d115e09842078190817f227c2b780bf103a223a05fc0bf0301207644f831b063a0d7400c835f29464e5c450889311211fee322853d0cf902fe05f863b86360c7c31d468d8cbe48422b7c56f111d19064c88541131902fe05f868d00325bc402f8063008e227c43b881d0e621fec2b48a7d0c8223e44bf893102da14fc86c481d903a228243bc89f0d1a0064b788063113621c618d831d0aaa0d7240ec1810d1a0064b7880bf00c6227c18d831d0e6e59e440e888d114622645c788889057390c71885131c8d2096480853d11f520763468882902b02146c147fb8cb20064031805f0ac629f23d2d677233217ca3c3c0bd0e120c8418e8935133e4d4429d8faf0f0d0b361668b9285b70b6c4bc47a1933e1e1e4ca853d131d1dfe0428e7a8d1b1a3444f477d84c209c40db46ef92ea1bbc4b6477b895e1cae459872b12e912be1bf831f06f20c74205840f01aa12ba395c419130d1bbe20b88b28d1b1a3479f46c19d7a258a34ac5d326e51a362b6888e842f085c05e89548ccf1efc17f465587063fb212cc26904b1010e04f804283270a0c0c9465383ba52c2324ca05102918ae1c895028b4300ec5c54565873a59120cbc03f032d138e0fd942689c318ac5ff44a18cae1caa24ec3cb1dfd01161d28044817b1ac405e448b82121e1a16cc139218d0ab603f9602852b0e8c458425984c25a0a114d41f27fd03be1bb929481870e5c89140bf914602f600f80bf01860d8c07780bd130a249cb5d815e8303007c00c801d112d02fe061836301de02f44938985003a08a415b8c8e817b0b6406180bf051e57d412c831d27c2006400f831b06ba15540c0835f00b212ec18f93fd05ae02f4452867105ce128401b8276817f02f406180bf052a22f416c848b024a04f446a87fb05c6138a14ac019017e04941bc80c305b20964156829501210ab6b5d831b00320c7424e40bf84b20b64061831b00320c7405f85a12d760ab424ec23309c10ab62b28295056e0ab408d95e10939168605f80bd11da04d425d40bf85b203bc06180bd017e269c45e88ed05ca122c7e3813b093e10644be44e381860c3c146899a891708cc45240bf84b20b64061831b00320c74b5d969709160b9c05f8fc7052a0adc571849d91ae23640dc88dc891708cc02f83611102181c9f242d984b20c6c18e835f05b222dc12c8059113d0b6616c80bd134616a4b4442db883222da16cc0ef133d0a060f3809884b3259407780c306c60964b5d905084b303bc0618259050223cc438896712c60a2c8a7888f046601d414a890b12362d1449542959f9e097c1739540850303bc828836284b302f44b580c304b20a0400c80c304b20a3c0328079111e01d404c9591255d0a0618380c281df030c05e829101de15bc4b582599f9e08cc44740ef818625947ae891681870a5410b89490976085c4a9894912520a0412080bd12ae1274250894711be030c49d869501de106445640c38186085c4a9866706c62f5405e895706420c7c3548f892522438c2e685e51d7e359c16d816f04b220ac9b88415129619844a240ef842e02f44ab8953129212744a384a101de02c4acf40ef842e237c4a989290502193c07788c28443166c04240bf85ce3e8205ec21706c61b8c05e892711760884385895306c61c2c27180bf05c2007418782ad221d02fe1b1870b126e)) (q (ReplayFast.packedGroup 6 0x5e611189b680eb18d431686330c6e03bc21f844f14ba2a0c0bc827b150e11fc2408371071a0e1c10b8a7f0c9601d40c882010d1e18cc384871d0e66182435f8a8914ea29c443993bf0f7e174c7fa8a810506155c52b40758c962974312807514ae4d242b58fd114e21854384871d059e17349df8a8880eb192c52e868f0c4a01d40c987090e3a1ccc35f8a7114ea21cc14186668327297430b861b0b9a14ec2a98a810bfa214c354882d14de1e040dc8a5903260654538407594ba081c1018a7114b226dc148873300ea1a1c30b85530bf909ee0bc8a830d86064405d42178c6618942ae41918d6629da0bcc6cb150a2a0c2278a8703221c443858a7115121aa45378a5d02f2065603a89b68323190c0bfc68f0d7e21bc3cf945d14cd05e60dc8a58817f00640bc817f004102f600c90e927a21c0a03cd3b31f2a2b5a00fc109054100761ab93fe803300740c880bd00f20e041b9831b063e0c740ca82170e620d742b185c1003e121c20580192dee39ba00cc01f017a01e400e82170e620e0438f837903220c6c18e835d0ab217cc188801907f239c473389a3091257fa00fc0bd00f2007410b873103221cd431d88b7003e14c44a88143119d007e00f80bd00f2007410b8731032218ec45b841712e1007e05e8079003a085c39883810e3e0de40c8831b063a0d742ac85f306e606542b185c10d2a00647378e8d1d2e39ec1cf84b3003e0ec47428d9f0fd21f9c08790f70f9e59640344019817a01e400e82170e620e0438f837903220c6c18e80bf06ba15642f9867f0ac60654337837f063e00645e9827b1c92103c134827120b61abc143809084f7007410b80bd00f21cc44bc4217803a06441b185691309065600e81910cae085c2e59671003a064405e80790e521c54257866f017e0c6c18e81950ade1bba10bc01d0cae064410b850a803b064413d8871017a0c6c13d80bf003a0c7417f890f04560a2c7108e23072e2f7c1d98d170fce1f3c1a2800101264bbc6c1428b803a09ec05e807905161cdc4c0428b803a09ec0c8847111fa2534103891f003a25340c8863b116a02fc040814111cd09fe04b8e2084f7064418d831d06ba02fc00e82d300b623c42a7899483032194b2092ee803f024c05f401d803e02f403c832106360c7c00e8457042e007605f83f1051601c40f183f1020e007c13d850d032202f405f831b003a05c46428c8905b6367c74985610ae6159c6998059016e198432e827f20b6060439545678a1a007c18d80bd05b63a4c0b8827b07e2041c2b08573063a39bc6448c85032201e401191fb1d2e0e7c7ee8e7a8ac30c6c18e80bd1cde064405f818300b634cc01780231fae01ba145c27b017a01e43848913120e0a2c16d9350851706441c083730516171a16dc0bd0636007c0b8827b05b637f40ae891087e31c1c0c8436386360c741ae8190803f064418d831d003e59e400f899f04f624440ae8dfd126a02f403c870926a10b4e34a8190832b02f403c831b063e197c0ca83f0803f0b6c00f82d3017a01e43848363133d0b4e05e80790dae0dfc190831b06220c7c1bc82d70e5a1b146408c71203231e43028c7d05a632321b1d3511269007e00f82db04f6143405e80790e120d8c2b98787134a4d4449c436397a607840c880bd017e0c6c18e8e6d1b3a23c40c1805b239634c200fc01f032211c40b1427b84f60d8a22bcc8519121b121b1c1cb19590bfe13d81cb0322007c238816085b714340c887a10c8211c4412427b84f6060c0e5958084f7072c13d8191051711c4ac0427b832202fc47f856721b9085e05e86d500f106464b280bd00f20b6c4b28321063a06447d882170a761b0413d85b106c509ee0c889650306085c29d8321063a3ec4360896708ae25ac13d80bd00f21c244b4869112be1cdc145894283230bfc10b853b12ca02f403c8709063a23cc4b3914f0a86258c4b0892118fe51f448d896b0b9a180416e836312d21a440c8936285ff259405e807905b71cc44af42d3884e57fa10bc2ff0ac216a405e831b063e0c74205821705b60c7c18e840b12b6259405e80790c0a21141d982d30fcd085e4b280bd00f2257c39687310e46085a169c0bd0636259403c860b02e21c24188895f0e5a1cc4391873712d2259c4b589430c86122416993af277d16a617f80bd06360c7c18e8e7725d2399a2b0c2ff089e12dc4af42178e6e02f403c8709042d115e4b280bd08ae01e217fc965017a01e417f84578e46257a17fc48712ca02f403c870905fe1cb43988737042f25ac4b489671286190c10b42db966e39b210ec21f0e750656361905a830302f403c831f06f20c74205840f01aa1bcc81d40bd843a0dcc1c08195017a17040c086a10d290a1e10a962a844b0e5c9fa40bd86360c740c080bd06b9085e143867d10ea52f205ec21d017a085c308860b010906562b081950abe06020cac561032a089410e80bd042e06043a0899f0c7616a416d41958ac2087405e8217044a1cea05ec181003a1aec22b80bd0cc2007c15b8164817b087422b80bd06fe0dcc18d831f07e2048424040bd843a060418d831d017e0d741af804700b6065449a821d08ae29e40c0831b063a02fc1ae835f008e016c0ca868d133e02f4384831b063a0d7429d93508d1b0c6c18e80bf06ba0d7c023805b1342065629d87370aaa157c05e89991326) (ReplayFast.packedGroup 6 0x1f9c3f582011a0623563e287cf0e9e038222bc8b30b3601cc0298dc11b8a22640088d9908ae231e46c8cfa88af004422b8d88916701cc1cb83151166231c46a88d71ba2374c67f8507236e0ec42c487e925da35ec7da805b11bb078c0b348d780a6235c6eb8d010366236601a856e91af0eac1cb91e5235e340c1e981b3076202643f490452c1e3e1467848d5918e01cc45983ab00a6011c43287e9208a233c46a8f591ba123561cb88650fd2411418a88d528de22e46be48d5a35e0f4cb07850100a651bc8d783ef07ce0e245ed81e32b5a55f2467cc211bae46bc1e983e707de583c8fb8d7f088e47aa463c0731166231c4678d9f1b3a29a467a48cf80e622cc1cb83150ff621943f488cf1ba6162497688d1a8de35ea467c8650fd2234446748d3826a1ffc0508c670042054cb1548d1872e0c54a378a69117233c2467c8650fd24114466c3d91193583ca378d7e918f0e5c18a88650fd205dc6d0946f1ae222e62c492ec91670eac0298dc11806370c27d88b31b320e248f291af19f60ee43f387cf2a7214341f383ef23ee22e2459cdc11b8605dc5348cfa82d305340b4407380e62f841c588b3118e23241cb83150366025c2c188650fd253fc9768d1491930e5c2cd8085062a2324b0094ff2cea3422464d6751a69231e4598be1071601cc46381b3012e3562463c59b010a2316b3a8d2c91773b8c44c8e8291672f8403988bb1165230e04294ff1bb922ee1c581db264200142cd808510ca1fac3a787e90f0a4114a7f852107a6583c6ee881d1bf522dea28881d09a205340b248b387160e5c0bb932107623a1c00287e903661e1440e8e2480e722cc03988bb17c101ce45983ab072e01cc5f08391071622dc1d88d330fe2024c9459037006a1de46fc81252302042c91c4073808e2f841c8838b116e05c41af8a2129fe01cc6fc810b154522fe7b691b701260d9245ece9325ee34c245dc39107163a4a45cd1d323860e1245bc39107163a1245ad045240e041c976842d0af61174358862a916705dc6c987fa8f771eec04248b184020382457c67f1a01185e259861688af0e5c1d887e90f0a115c99048ada09e1752454c38d1b9a15946bf9537256211f2453cdd323ca3682452c8991bad013e1d9804f0fd1228e3b3878501e522862c791ba913f582ca80489b8e6e120244cc1b301091fee35087fb0109225e88f91ef06c9224e1c7889188760eac1c245af8b5e2e8a447c6b7295e0ec2446cc1719f9222604b8887a516389a441c60515312206049803520f640dc0f4812504165bcc0a24877812e38aa43ac11d152921c62cc838490df07e41b9485f8cd619b41a048518486071a416c3d32c1d20963c2881c90430ea48cd9018903b07bc95147fb836635a23dfc58d0fb50386017802524b254e402580e106551eee0d98ee48f430ac411b41df8722077c04a807b23cd1a361c4869f084a4794631868d210a3854853479fa8de35c2242c58f06460e5c1af8099143612dc25e83a90dea18042f9850d090a08923c3c3d9168d1e060bb8cfa8ef7086418782e5155d1cd61d48b731e6e0e12399c6b11cbd1cae0498c868e5307a4aaa47238c125a62388c6030e211c560ea96988e230774364935a8e0f19cc33785768de74224377c4d1146d1bb693185628d9717e404095a88033006484045ad803216b2318c0190c611b1600c94788d8300648be46bb803227f20bdc01902f5035e00c80d68d3f00647324695803237b2346c0191e6519fe00c86ec81e3006407846678032577a330c01923e1197600c93e28c870064803464180321a7a31dc01926a918de00c92dc8c5f006479a462d80323faa2e5c0191e110e1600c83848b530064789457580323bd2010c019004115be00c835b035a0194280833b01623fec9f183ef07ce039c0a981550a7215d42bb86170cde1ccc393963104ed013e7ea83ad255a3c94834842509a21ac49f683e9009d15ae37a84b68acf078cad685c88ac7014c92d8aae8ac3057c1ae90b28abb111cb6f902a8aaf5aac60382c88aa7078ca194531a69e142e3f484afa1ee1e145ce447f87b20c9a23cc50d0a7e468c2fb44718a1a4632235c4bd09591196b318ad9298d115e0f7800525450fc600c803525ba49f21e7c78b2d210e0630591bc86ff0f3ca32437980320cf41c383ad21e60cdc27a846507d256aa11dc50104750dce339967e80f70eb404a860718ca01ec1bb8b7286c7487425843218dea5b4a18fd25b09510c760eb81f9012a0eb411c4289872e4f5c9c488652b862f7c23c84c10ca21fac0b6874f26760a24a9d431b87d6047c05d431189821454a2342ff90ca2f7c3f487e71faa1e143e781cf0b0641a479292ad288e4e3416dc6930c96130487242d3a55a10a47ea92ad20d23c9421586b90c5d0b3e2a78336854349fc143815e850b0a14793428b80323f9a143c1750aa23e5213dc59123d638ba09fca07028204fc527425587960f349028ae48447024c9e64217876a081e8498458832b021471341938e1a1c3c523419188d611a4164417f871a55420bcd2ff077101d6541807502f206440c98a850d862a1c3218709089e05fa0c9c191150a01d421f844f0d1e1b2c54384810c860e3430b861b0b9a17ac29d8a890e161afc9df886f04aa217c33e419180ea064403a89b7149e020409f8a52832329c414887332be9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c09742ff8b9a0bfa28ac5010646173430284bd143628bc2b4856d098228d44ef86450a2a214a40fc7eb0e9e1f9c3e787e9072e0c5440f858325da4e8c599481f8b361f142e68397062a22c43c0c58325da54822b8c7eb0ffa1f9c3e7831100e602742e685710c0e069c87c8d012a7203842868d9f2022140440f45718fe21de43f5874f0fce1f3c3f49045062201cc04e839700a602642b885010f02340460c8d8f271a54e41f9850d01c653940268dcb03064b1c41286050dea15cc2fa868324c520966ec84bd287e480cae44781875a163c2ff91af163e47ac1e986b1202915c6039809d0ae21c7e0428d9e8ae301cc04e83110ae2121467a457180e617fc04e8c0d01320eb43f387cf2a721434867835f143615c438f8ca2862301cc04e8dc10622025c0d680351b121e046e180851b3214041ad833b00ca0f4c06d81cf0772025c6c487eb0ffa1a3c6e386050af219dc211468f8fe21de43f787972aaa1a3cb39478194d23702347c12503d22aba188c073013a37041cb805319f60c4434787811b320ec428081a70c0e1f9c3f587cf0ffa54e42869131103f15cc1bb8677210a038ca09468f99f62ff46008397062a36244328bdf0fd21f9c7ea87850f9e4e34990942b07ee0ff4002818928a24ab483492a307ba1304349864b105d0c461d68dc12006300c6e1858f0bfe1e046cc81d7a35e47ac82e8b1e813b014c04e809700aa0e5c03d836107621f9c3e780fb83ae0eb49499501209207e404a8377005227c44f58a1b068a06e42868a090bee17f43048c8a813b318407d839707621fa404e83150622160c95692ed27464c0c34788871bb91a3e3f48fd520d2073c22a84e48a33035c01b44e58fe21de43f78797075a2202188c0fb013a173418a83970b064e941d887e925da166c042831105fe0fc64618e2685ff0c541cb87e9255a160c7ea8f2520d2073c35c845105fd0c4669794ff1a110bfe3f387cf0fd21f143c2953928960c4207dcc6101f63a0c98181771aa903ee04e805301f606b4029930318f20eb42718093255249f207dc07b0b9a0e5c18a822118ee31cc69682ff1c49038643287eb0e9e1f9c3e787e90f8a00bc0708025289654e4195804b07be03ea04ecc610139077e04992a9228a44441f8409d80a6027427281df008e4c0c45e41df8b9a0e5c02983b10fd21f9c3f587c50f9e1d3c28c81df1d2622c46b145199b261192272c3ad00a65154271807b010a11946448093255206b493e407b83ae01ea232c3ad072e02140b88d33005e21943f487e70fd641143e7874f068a14342908be119060f4c1ba83772c1e17dc6fc8081265902766308465072207948a2809c88cb3a147708cdd08ae4abc0eb8c64813b515404e8d5488af021474242d3834e119204ec1771d0501ce18a805300e6115c04e84e50a320b4c34781b3269e1f9c938859b1b92236467e468f8b3623846e942d38a320e5c18a804705a606cc2be9601274a02640298dc9181235e428080a1096e56844188a1b14660f9c1f7863f0ada4884af142d385a6374a28cc59b072e0c5446b88991b36109ca9244e5813a01cc22b88250646139428c88b51b92372c8f28cfc8a33375c4538d0289cb20940398457072e00bc43287e70fd61f3c3fe938d2a72143445981b30a3247cc2724679981a4c22272c047013219b419180531b92372c6048c050a0246bc1e983e707de12dc8fb8a33145e038c1fb91d30c161394211863f1b9e207c33c868f0e9122ce8f98dcc904b02740398457114a209445988b51b9229a467e48b3872e37346d088650fce1f3c11ac235271520960398457013a0c5443287e7104a49c445948a5914a367a459c1771b350276039845700a637046e28dbf03663624459859b1132366404e88c69167370c6068dc110ca1fbc27e858903de44cc6e381e315e5115e22b88b318c2166c1cb8315117623540d9934f11321f9c938934f0fd21e1445b48d5872e0c5446a8427255a276a46ace8f2606358245dc59b072e0c5443287e90fce1e1445d81b3113249c445bce2703c222da45dc8650fd61d3c3f387cf0fd21f142cd8397062a22c460b8e8e916322c404248b58772109c9c848b398c2115c45988b51b261fec6998171044522d618a88650fce22ec45a927102ee3a2a45dc315113249c474648b5872e21943f49045062a481c27d8107116a22ec9ab86b10c5615ec9d248bb82ee04446fa48b3904a22ec7b688b30126359245dc7fb1d2d22ce1cb83151eda481c27d809310ca1fa408888b51a29209604e81771d1d115e63084568f772ba43f4800b1049115e22b859b11761eec0d988991d020edc3f487ef0fce13f43e788b31a5a024c01a91812cbe5bd2459ce25072e0c549c681ef255a122489647bb9d0e4c0c04288651ab208043f487e711aa1faa22bcc611b261eec7424073872e0c5403988b308ae237c6e9960111a1237e22b88b300e60e5c18a805311be239cb0088e900a600442cd88d9162d23a61cb83152c022f7c28c801111d223aea378d6e91d315f49a787ef09fa4ae43cb87e90f0a3f5424381ef039e5574a28916520d244b4106864b085610a48b194bc91cf166c16988e19a06025c46c42d390ca1fa43f387eb0f9e1d3ca9c80e3009a3edc60d8397062a0b4c6c848df8b360e5c18a88d7113258043cf48d79b42219404286a10fd2) (q (ReplayFast.packedGroup 6 0x230c3d3850d0dc621ec2f986eb0e12186a1efc0e5072e0ec43f480c1062a0f7c04b84511a010f7e072833f00e60e5c1d887e90a76030418a83df07ee239c228d2ad085a2c5a1fbc397067e01cc1d887e70f9e217c3f480c1062a0fdc6c792ad085310b447543f7806a0ec43f483df0fde1e5c1fb83b10fd23f5424385cd0fde1e5c3c2805308564ab42c19451039e41a4214842d05f2223c12284d3031611542288749105e1e6c43c824f0dd20ff46c08bdb0dea2a6c5938b25015e0f9c1f7832f2bc6006431f43fd8ffe587414543f7a08a51bc6be960f07b60f5460990450a7610aca378d7d021610b4976845d0b16230c3a4879b10d2093c35e8709097a186c59443df810a367c997879e81cb0eb41cb83b10fd241142c780e523d646bc283842507a6116435881e32b2503961cb83b10fce1f3c06080e5012e238c67a850d2c3e4e2a072c33f00e614ec1ae839707621f9c3f987e9208a03040728cf507be12dc6cd856507f235c45a5965f29110f7e01a900f17d6014c1ef8d712c1e078c1e9946d28d21bb21efc0ed0f3d039619f80730a760d741cb83b10fd21f140608485006a403c07284b70a760d745a986011f46078c5aa946d0f0e0f4c71783270a6a14f42a188ba81cb0cfc039839707621fa43e283df0fce1f3c42f87eb0ffa1fbc3cb904501820c5447983d32c1e0ca4193800109aa0d0c1a285170a7a14fca378bd71ade0ff41fb8423085620bc072876291e70f645a38b490c0212f2435c6f910d523c6517853d146923be0608d9f1b461f4c3cf48ed8dea163c3008851ada6137217cc6b909b2168a122c24510a1062e0c582f904211efe21887be91d300dc93144dd83c622ca1efc4dd07be0c9a461c18b05f2230a450c38d0c02228221bc7851faa160c0e78f25255a41a4a23864b098210dc8af48e786ca46dc68048e1812e42d21f1c3e3235d237e98a93308407164c10148d78b22474a46ac5892c2923463059432918f0f6c1ea882e918b02fc8cc48c396320842215c42b0f7d22f69f08f5d145628d245dcb511462016c56d48b7812e340a244c8650fce1f3c3f784fd072e144c2be934b23fa17542448fc288730e5c18a886503a2160c3f487e71fba1f6c7ea878517a21f3c00280011f0616949c7834506861a4c26c84d3048619ac21c48b5821e397a459c6012841229e72896571c59221e17994e2836312d4519419f8756067c0d8831e91034e2c6e2482583a2529240fc3970ff7008cb0b47f585364e3a3c0d1f31b951d4e1cb868d83a64aea33cc3ad06f213941b245718dfa17e228ac42721fe0eda274c0bf2d19139619e90030a022c2c842446582464b921f8c6d50c310c6e8388384850b46cc3a941c7838e3d9a060c46f0181071e88f8059063503060ed8c61018103eeb23833881830fc427280fb1c4a364c22b88c510ca1fac3a787e70f9e1fbc3cb87e90f0a3f546398c77072e0c540c68a1917be4e3402680050a2e14440608583039e4ab48348f252546071c10883c10d36192c0f6828487e303ec27484e518c20e5c18a84651b2621943f48e2b0b064e9497683f088cb59d46c988650fd20e5c18a833f06c2119408e81e11faa073c956906908aa2a52232cd3308ca4d3474b44e580ce0cfc039447f823a320c02b80ba81f74c0c07d43bda5ca451408381cb09c903ee19184e900ce0e5c18a833f06c201cc07d847f224a219426d9457178a2f043f487e700023f543e287cf044a0c9c1a1851107a60ef42c192ad0b461a4c32686212a221d1c08e8709082a094c05d8f51164511fe07d8067067e01cc6c995c31aad03ee28a8067067e01cc6c984e906460d841cb83b10fd21f1423f80fa8ad33f542b440fb80ce0cfc039839707621f9c3e792eb01f61fea2b4c5832a9a4ab223fc4db08fd14566c9808486430ea419044e980ce0cfc29d8072846b0edc3f387cf072e08d2188c6b71f0109f67ea917b22f259aa101c445070905b6039846f00a6303436f81e328125afc09088dd09d20b2466781ab04f904f60bb8da081c30eac92b409d84062c4a039c073013a0c44070813d02d9052e3048f10827b14541cb831507621fa40a5839707621fac3fe87e70fe61fa482283ad0a2a3044029858f235e1a348f583d31b9210941fc906f2a6a04f420f4515812e219428081ad06b60cec01a806501b60f4ca24837506e247948018ffb07de0f9c32e80e702ce05340e580530fd241143c2960f0a2a1fd4418829b0c7e4e3c60c451580a62f6c6b7868f0c7e498c42b8d8082db03841888073013a05b46ce88650fce1f3c3f49045072e0f649c5960f000235ec8f9946f1b91114e33880a12c763e24ad083c71ee105b61cb816d07610bfe17992e282db1fa40b680970b360e5c18a80850f0105b653486a11b3d04be1fc8d9a81c30c44039809d0b9a0e5c18a812f19fe21943f480e11b3a19e40a5cdd10b064e8c97688d11b91038643287eb0e9e1f9c3e787e90f8a03842cd88b0825f0e5c1d88073013a0c442b8881f1f6e01cc04e83110ae2207c3f48fd5072e0c5404c812f19e6160c0e792ed274645dc6788cfd1a0a20fc0a58605056227ba097c073013a0c443f387cf2a721fac3a78397271a1454286866d0a021fc43bc87fd0fd20c5417f8bdd2762121c07183fd009a060c0b685730cee108c2c192ad08a64bb482c814505a2) (ReplayFast.packedGroup 6 0xeb4272412f825e00c40198053018205dc1a38d9d17d6366c80183b70b061f9ca1284351ae110de3f487e70fd61f143e7874f11610d1e21b839707661fa43e2834705a600ca21bc347012e10da1a3c12f006200cc02980c1072e0ecc3f387cf0fe611446ce8beb1b36138ca72856519ea35c4050834688a310a404241778852030438f8d9f012e05dc680412f88a204ba169c12105a5114604b8053032e10de01880c11b3a05dc67f419783f20ea430384e3034e5a3c183830106e60c7a097c397025e0304214881507661f9c3e787ef0f2e1fa40188197006510d673195a110624bca0cbc121072e217c7ea85cd00a60c540428d9d17d62f943cf8fc5255a3c942718435086e1344a228cf5035a11440b196a924b504be214803301821c7c6cf809708b100c60188097032e1354097451187d6442497a936889ab42d4019412f8852025c26a88650fce1f3c1cb80c10a224bac097938c8a2300cc06080971cc6048443287e90f8a014c67a8b9f09b60c9c288907107a60ddc1c186dd0905135606083971b3e372c68092eb076d065e019819711c200c2236c3870cf1065e019843b0062025c1d6805301820e5c23688650fd21f140908e63032e0ddc2cb859509aa2fac57a970089ab014c89284db064e2e7c1e99700832f030404b8033024207e426a81d5075a014c2888beb19ea2f7c28685fd032e1be437e831f05520c1c15f451190ca1fa43e281d503f20eb41cb945709b60c9c00083d3044a02e428e850d002a057c89882310119135609a811b204a3c2a236c429006603046cf845982ee22ba018c0c1085211640198053072e00c42368d8f1b160edc3f48be31b160cf41d68315067e167423cc44102364da42ca9071161602a41e89279020111b60198031075a1bcc01983870852014c0608c19024210be1f583458c622e82018c429010a030422c871f1b36030421483b70fce1f3c3f787970fd23f540428be517d2360c019844f072e0c544429523146e1efc834818b085e134c26c882f2a220bf4aaa821107ba14fc018834488b311b422c80190066014c060847917c62e82242ca4100b22a2a23cc46d08b20064019842900a6030443287e91faa42245d084d11e4a3062236c4590852030438f80330c7615ec06083a9087610a4042888510ca1fa47ea85a70d622fac00c805315ea2a8222cc429006603041bb83870e3e0ea4214803301820214acc8d71018210a40428be51b060e5c43287e70f9e217c3f787970fd23f5429d8033089e0c544429523146e41a40c58693086a134c26c9511105e1c24aaa83dd0c3600c423c822488a31f0463387291b4510ae8cf93dd0a0a13cc36395f2885300cc1a08033071a1a7c21f841d8dbe04840f183fd858e0b2417082a886830e34220869e825b060c46e40df83c65afa039d6632b4220c49114033867e01cc06083970066037c6e281b3077236243f784fd215d037e0608033067e01cc29d80df19f60d9401784eb1b1207e45748bdf1b7e14340a584bd194604b45a940df818200cc6008bfd067e01cc1cb8315012e36241dc87e90fde1f9c3c287970f9e10746e180df1b7e0fe48f98341001600c49569451039e1efc28892a3085e13640c591fe81bf1fbc3cb87e90f0a3f5404b8d89006a30045fe92ad28a2073c83483fd0d26134c26c818b1aee10d4a88882f2aaa1a3c06f83dc883b0cfc03980c100660ee43f387f3006a0eb4601853b00a6163c20e8dbf096e15946bb80a12bc610a41ae91af23d6112c8aa442996a618040728dc6883b163c3f78819012e362401a83ad0a76078c4768dc7097a19ec38986b101ca0d74283959323d5039629d900f1f46446a019c33f00e614ec0608397062a0ec43f487e70fd61f3c3a787fd0066011c9a6944506ca039409e91b701c6375c026853f0a8215a421140e5867e01cc1cb83b10fce1f3ca22853b008e0d9497580e5083a12dc50d8b530c1204b220ec50d032e238c0fc83ad067e01cc1cb83b10fd2411429d8053029621ac47784bd143604b4898882106ee16548aa8336825b08c4569853f0a822d3c5ca8b5481cb0cfc039839707621f9c3e794450a76011c1b287eb0e9e030404c8459096e4b1c071804d136a15043f14033867e01cc1cb83b10fce1f3c3f784fd0a76030418a80e507be00cc30a83f7025a36446c791fd21d645b49d881e9268235ba096c33f00e600cc09643f786ca08d604c8a20825b0e5c1d887ef09fa1fa43c280c1062a42bc6818dd7006a160c0e787c925da37341fe8d7e8067030419f8073072e0ec43f387cf08520fdc1cb83b10fce1f3c42f87eb0ffa1fcc3f784fd0f2e1fa40608315085642bc60d8dcd084e54d411a8ae907f24e8c096812b1b4200cc9ae88c30f4e46bc43d83d30dd619ec20e4429872e0ec43f480c108a2364421492c888a3166c1d5839707621fbc27e87e9208a014c06090af119e23346d043f79b224ec48fe43df836622da072c33f00e60e5c1d887e901820c5407283df096e0fdc04b888d1a010fde1d6839707621fa429d80c1062a0cfc1fb845908a2305c6c5445986ca026450d4451872e0ec43f480c1062a3f549569069084e10b422a8d790226522423689c887ef17341cb83b10fce1f3c42f87f30fde1e5c3f4853b01820c546e58c130f02363c213953507f210ac01980310f5204b41a0935d0af6))) (q (ReplayFast.packedGroup 6 0x1f3c108938f20d209141a182fd0d360f04a884225872e00c4a988032830321943f490f7006210e42ce912e82db00c41cb818081ef00cc3a980308067025c0b680f7006642b4112403381ee05b401985cd067e18541f8908907d6447ca3e86791cb6536ca9443f182da089633c95b881ef05b401985cd00a60cfc11288d902da00c41f880f7021e3b8207bc3f1020e05b401985cd0c2a00c41cb833f0a264d2c0008fdd039603dca948b5d00b60164b3443f182da00cc01883970aae175472d422582da00cc0188397044a1754715422582da00c40618225021e393a0b6c09714d219e40b691c7071a00cc2e6805300623f6c0f186df024238a46228a4b2e0a18648708e2682db00cc018839702da47942b286790d1e144c9a5934f005200043f78fdd09fa072c8f28507236e17342c485d903d223741f8805b011915960b691af07de0f9c1e9838923ca141c019805300620e5c2ab85d51c9a315c8fb87330ac905b653480310c2e05b433c810f1c491a3e0878e4c8cf300cc01883970ba9185e0198031072e155c0618e290bab07345d340c3818600c22b4d6570061155e018934b269e000497f4033812e00ca039c1d50aae05540af404f821e55b466e80728067014c019804f006215a473085d5021e042472789d31bd117560298c5b075a00c41cb85d5067a0ec43f487e7211243dc3e784f500d2596c28845d59c9e00c41cb831507624d143f487e70002000c87b87670f9e01b48f98e5528de37a497681bd232d15a60298033009e00c42ea8569021e3b941c3810719de014c84483eb2ca917560298033009e175419e805300620cfc30b810721120fac73189d309ea44f42078109187a0eb42884617a15a0cf419f83eb223e048473193e700b229f49fe89c48bab014c019804f006215a4087956d10ca00c43f487e721ee1f3c8ec800128de47cc76e45cf90624554ad0404fa38e173c0278c5d0acf46bc1f783e723ee0e2428385668b9f013c8f28507067e078c07b88d70b9d0fc61f891a68b9f46bc01885cf021e04246708e19106245522e7d1af07a600c42e78ce1264e1e322e7c1e32b5a0e248d785070b92164c8aa459d80022ba22b4c031072e073495d45658b92072c95d404f80620e5c0274489896a22f221bcaab1539013e2c783890a0e078c2e486b1116646bc8db966f0d660f4c25e88b523ca141c8db88dd2b5a016c66d926919c500ce019804f091210dc74b803101820e5c0299003110a4aec2abcc89021210d46fc404f891210dc742803101820e5c027451d910a5292244c085086f29a4019c033086e122443287e90fce43dc3e78e2b006203041cb888523b24aec000810923e637e4acc8e8c891310dc0198053091238b42c78c45071a145e34f843f087a519406f448980620cfc36f81e309123234090835d0592292c0e686190e6e2bda244c1e30dbe0e349e581210aad10de0198429044a56e2214cfdb00610fc61f8957a844b5bec0184033806203041cb803308ae595c027c8852a5d00ce018833f06ba00cc45388650fd243dc02780518f1a3a1a019c16d006a014c01880c1072e21943f387cf201e00cc7128c45268a54bc00081cb068647cc1f98e2728da496c4748562806700d401888650fd243dc80787e70f9e0eb402980c123b200cc00080e7044a14342148c79190e498c8f9805700a23a047be925a885300c466f886487bf0c94083938682db00c4097c027072e030caab9389020e13441e99642809f54b40184033806221943f490f701820e5c01981cd25765224ab340338f1a00c6018812f11c200ca018c12f00660cfc02783df02da15f406080310b3604bc01983970c2a4d3c3f787e709fa1f3c2148d8d0a2612248fe85d51b160fcc371843b075612ac259962d07fe19ec5c6908888530f7c0b6934f0fd23f540199031025d0f7e06080311b2204bc01990890dde05b609780310066030419f816d0366025c6eb8347a26a069c261416d806603041cb833f02da0d1c1dc87ef09fa013cb048d8e868f471c019416d806600c406091c71bad04be1a38031018204bc2cd816d1b42366c0d983b70f7620520b6c59b006203041cb8899010a37341ef83b7224a10da097c34700620304452812f1b42366c0d98d8302da13ec2e78ae90772002c3f487ef0f0a13f40f78f2f2266072c5798da282db03040188da10366360c1cb931d1b3904be01880c1068e04bc01880c1114a05b4018833f06ba147428b842900661b4c1c681e302421354ac9889b0591147625d861916a5145e43287e70fe600c401980c1072e373457488a9000258ca26ac6df24b910a606084d1260230321a3c3470b3610a4018803301820cfc0978815010a0ee46d087e91faa1e1426a835f0132286c30b8a2089ab06b440e95f91e49116663a845187da49820b6c53b067e05b2214c031006603041a3859b08a210a4259833f06ba184c228812f102a02146d1867b05fa2d847b28b3488a3374c44c8d9c88530d1c0608033087600c443287ef0fce13f43e7859b072e0eac2148da1224a0f7c04244298a2615f445691fc868f03040198031114a05de1d5813dab320e34101841c825f06cc09e83de806300cc097833f0062013e85692c0806303040298033085200c40978177070e0e5c18a833f1822013c04b8678809f014c608804f1b1905de1c38c191ba2) (q (ReplayFast.packedGroup 6 0x12f488d456d826204ccb2781668a9307348ec875f0f2e1d1410585430a7e15245824569875a17ac22b808c8ac7098c3378cd7278a57d457845618bd6129463345579c7a0e1228bc71926b10f061cb90e885b30b6428b80011b720004630877e83bf0e2c1d681de85b30b641e0849783b2125a1e0cd93078115060aa8162878300045fd8bf70ace0f02238c16318b22b82229c05b02cd0f0619f80011b66361c2c783ad03c6150423883c124fe2374459803318b206a417e8f21061e2bba1e0cbfb17ee078ca368035067e36dc2c783ad0a0a13ccb6983971f2a0f042fb8db508a6158491881a902b21aea229cbf70102114c6ba810b102515060f1833f06c202644f54471800218046de81e31b6e2fdc6c38bfb075a0cfca3682fd0a8216cc7ca842908e212e44f645418c02078c2c7927f11ba31648c48aeb00b627a216cc2d90396125c28bc00103b636e224bc33f07e3238c62c82a085b30b6463083f1000236e21f8c1cb00020cfc4de88bf17f6159a16cc00105b21dfa16dd4871af90b666c981cb0002361c6cb8db705b2011c01782db16c613441e9816502ce440c0a9830c85b300040e5833f1b2e2fdc6d98bfb075a33e401a946d07e21584643808d011630bc0d4805d24c60b6486292a7016e569c6da929f1ae90fc60008cf90396361c6cb8db307e205940b380330036060c02b82fd01665224a0381071aea0f4c216880908b6000c40588030f2e1d9410781b9232d0fc667c81cb17ee51b401a8db31b6e2fec2c783ad067e3e541f8842908e25b4c1cb957126b511c65fd8bf7085236d434f946d0b1e0eb430085b10972115c2fe81fd010211c4a3280a3078e51a482a80b688e3112c3568d75058204a43928219156a2ae42a08aac88af0eb42f580bd05e640fa214c69f00325b421f8c33f1f2a2fdc6db8bfb0b1e0eb418a83750b665b4c2fb86e301023dc46ba842d02160f046da839d0252125c4088767137e4bb21e0c5050dea1be4a3280a306ba1a142e58078872f09ac7ca8f2085b700948b990c2806736e44598dbc8063181c1d68032800300c44728000851318c491542218b1e078cb37419b98b6030e2e78de88183078c8ce4033870e080412581a70a024c5427240018002030c01990b48003219400087e90182030c0198031072e066c5e38bd102da343a0cdc7e921ee0304412803083030edc6af40c180660cfc06192c100020e5c98880c3006600c41cb83150182355c5e780f91a2605b60508201049607542e795e309ea4dba07cc76721ee043407c40c183b2030c1c491af0a0e080412580c1034e183446f91828183030c019833f06710006a0a80c1006206040cd806b000205b2108c10d069d05b606180330062043c084834f13a651bc0b6419b83a200c20c0c2db018105b65748d52818300c419f80c10066026402980c302da041c0878109069e20fc0c0819b0a0e078c7ac8af3097627b20c0c34f0302066e4e98d5682db00c40608033013201b402980c3006600c419f816d0303072c8db850707123d6446e8165233a159c2b6819b002e09bc8d3892c82db0734691412f875a461c34f40c38186239401840c3806604bc0b680c3036634d2061c033025e05b40c08d31044234cc01880c3072e400c5d78197042256346974181825e00cc1108d330186113c0c0421197662ebc5e884351a1105b6108812f00660884699816d1a2d08460978033044234cc68b80c3089e0842110c033025e030c1108d35036604bc0198d3500620e5c2ea8d1684430e345d98baf0b1e145a097c0c3025e02140188027143e2192097c429018700c4472812f006634b40618d3300620e5c4e840c3806604bc69680c3006600c41cb81b3268a0ec469a80010fce11c4471412f81860804018802710c20a242b480c300622184019812f1aad030e0198031078208841f8810f01850fc6712881f1a59088611083c1806600c4061810707820fc47428e251a5a078c0118bcb20190fc608780308783030c0838031004e15a422b81e3181e0c92061c03301860fc41e08d2c87e3219c01843c1806600c41cb8c151e0a345a1a1d4930c7e09dc15282c68067025c019422583a2160c7aa40f783aa5a8a019c22501ee00c41f88033215a043c1a1403387e203dc0198031072e278c2cd810f021207442ab8fdf188a0f046ee45578d4238921f8c22501ee00cc2cd80c1067e0fc4856850106b60cec1f7944906e206b438389e3185248840b180e701d202b4058856f2bc6054c2e7915504ee498c2b186fb29c6215c25b8ce907fe1a2421b43f1806600c40609415270e3f1403642dba24e00c2112c22501ee00cc01882db021e04241a189d30302379a1a1c9e3003e314428942db806600c41cb912a844b03dc019859b044a00d407b8033072e00c42c38c4513c60b6c08781091c4a27346ee42db80660e5c018858701823f1495d4225810a38a207bc0f70a7600cc0b6c5830062074c1cb83152c2e21940b695230baa00043f487e70cd63f543c287cf1e4a41a4122944705b60d0a07bc0f7044a0fc4029803301820e5c10885570acb53f4844455799b63854289c03508730284af185ce87e300c401981d32c220424029821119023a0c6fb83c1806a2732108c5830062074c1cb831510ca28dc977816d2a461fa43f787e70982136429f8005000219ac7ea87850f2e) (ReplayFast.packedGroup 6 0x163c5b9834b0db61b242de88dd2bba4dbc31f86c7078a3d5c30b434b87120d9c0f185c3074a163c5b980450e3e13dc1a588c102e6057c00b834d0e66440c14780cd04ed1cce1d281e30b1e0e242e1871f09ee0d2c0b9815f002e0d3428295d48697078c2e1871f008a0e9416087330efa3f94186834b002a028c8ad434b874a163c2e584b70e823e441a585f28e67078c1c8838910ca170c38f8099074a589c0af8017069a1ccc066852e8e6714141c495d5016d1c7e0228505074a163c5b9838903c6080417f824b0e3e1c4c0af8017069a219c18386ed04ee033439980b690cf07e4b474865a91256841b38f7927fd015e02b9406840b17ac102485f87962b4242bca7d00763ddc02f437f874a00ec3d387ad00420dfc902483f874a00ec3d380652072056406b964e8ad71d042b5873a8d770e9401d87a70f5a1aea0b9d073051a05ca2d6c0a301720f1c2d6481f8e162e023c3c3a5011630bc3c348199f5640e2376c0450dd9205639f87410dee41f2102cb31040a2c523a5c3a50e9520262c784b715921bd4040872486970d2c9de4193942e064c50a8a1290070bcc05e47ff874a100c22183530bca12c23f1c1cd1c951f2622290568f832894511870b144d1eee09994e28f6f2cfc59e8b830e1a2cea3d3c67527811e1e16b83a526ca44442f395788f03283c4f9820513d91dfe2068ad08d9b1d0437886cc8e971d2cb1141738efa05cc0db40d9807603623b1d67102c6006c0a980b324ee48623a9c3a50e961bf4392474b85e60bbc2fc41739e1e05ca06cc09f2a8a039cad380d88e8b482c1938db3253a36d217fc603074a07dc17f90008e6b07e411b4733abaa0362394cb8116fa1c3c59c4725874a17cc1a484b08e3f006c04f96e302bd1c661b3834c8e27068c90b85ca8df7440ca3490548de71bcc1cc83b113ea1fc2379c1470ee21de43e28ffd064e3a02377c0a1270202e2376d573242e40e2375c2f32b4e04ea374c6db0b911b7636d863e87770eec1db46c786ce40e2360c2f326b11af638484b48d77475490244a58402092c25246b38d8214ba34dc0990a5d12961d2858f0c062dcc939838d11c607e48ca84a50d3e14b480092e3087a19848e882f30a0604ec06a8ad0894b180c1d284a48d270e64aa383b0894b07e434f9001094a4b8a347c4a706a519e61f984908adf2acc2b7810b1ae5171e81394008a5f14bc045458da04e30722b7d2091565158e6db867b1b79125e95a82768857106c51443bb8fd24114b3e43418072029c01042d987b61eda072c6c9089900ce01982010496180c87c80e5071a10aa125c24b09c100ce019945525aa0392019c2d900022fec5fb80330682111c33f80e509f61ffc0898f7111ba0a8c864434180660b640008bf717f635d42b38d970cfe03941dd8a69085a042c9668cf88067000416c8d870b360d0407285ff09f6125c6ba81e30226137446e933700664a3453484b703560bf41878099141d125e16c80011b6a0d041dd842701ca13ec2ff8d870b3604a408581e30aa600cc358910520950d0616c800117ee2fec2c7838d0dbe078c06f8121184e13cc28291092aed0b661a0849705b20e34000858f006a18ec33385628ad30e3434f843f1142180427985052be5158e1c6869f087e10f4033858f0dbe078c06f8c270b8e51942b485628683000424b82d9071a163c31d8e4106824e4c6f044978002163c24b8d1b0cf2388c2c6838d0c7639042b78e4306823784a008109244d15be2b7858c8cf3125c0008d1b0046163c1c4858d0c7645c4720458d892e000468d802328760eea2b7c001092e31344f191de892f125c1dd838d0002163c2b7863b1a920d049c98d0c8adf125c1dd806700020cfc04c856f0646163433c83610682382c0848121138519e687891cf0e9a19360e591be8b1b0e342c785ff20a515be24b83bb067e225c24b83bb071a00042c7858d1cf243c43a587cf29ca15ba2c6cc7117fe477a2b7c63b1ced125e0008497177e2eec08792010ace34aa24bc023243647621ddc0e500020eeca2a8db28777000471f83ad05b2351c0178001196632c407285ff0a76163c2cd85cd039a400c0eb8e7527a6472c8fc8fbb0eae1d6c0c286510f9e1d3c1e191b12a750b6653480e48543006439a40e5867e039400082d91c7e238c62c81d905410b6616c920f01ca0b641258001189a159a16cc59b05b2039424b800124ca388a106c2fd1671039610680e5044108362cd82d90002083476190fd1cf108362cd82d9041a0734000856e841b03942cd82d9000207341dd8e752b3a4f4c268875f0f2e137410643bb8b360b6433381cd067e0d7407283ad0002535c2c694a50eae1d7479d83ba8b1b166cad182d8841b134400083ad0b1e0cfc76482fd2bca08340c181e90bee162e62c81628777043c6358c6f0e12163c5b9859b067e1374b6986f50de239dca3293572b8e53b41dd864d0b16163491d4631821e52943af875d0f2e1dd42ce461783c6501a2cec2fd209903962cd82d901ca0eb40008ec30b1e0734ad18e7923d610942ce40e58b360b64300858f00020eb407291eb235e53e421284bd039a1674764867b03c62c0a2ced1af0b0f0f4ca0e40e5800203940e6856fa39e58a469540e5867e0d743008001006a073425e856f01ca3b222b7c0010b0e0cfc1ae8c250add161ead18e7e8adf)))) (q (q (ReplayFast.packedGroup 6 0x3c3c8c4406380c249cc053806304d2096c13282670f860f8402984e1177632dc61a813b036e026465f818d0252273a031c0610ad201841c684cf074a163caeb90f500c2575c05384cf0b1e018c31580990e5e442419e80e589760d9c50d40d980821e1a031d5d7099e141403140a7894a0182031d1090e5d018626783a50b1e078c16b803b0f4e018c26e95dd00c212f4053869b11ba069418782e705ca230412a8f450ffe1b72053c4dd097a078caee83a500761e9c26780a70dfa095406c863f0806524206cc1e30db60b041758f44814f029c46e81a903c65774ad783a500761e9c9638276814f23740d481e32bba56bc1d2803b0f4e029c02d8277081240e2030c06309ba0b5c0f184b900c21a6c06c88dd034a086418789f305c227b40dc8a0a81b3163c031806101b21a6c26e82d7074a57ec46e81a501ca0a5e172903e81b3481c15d862a80c3018c26e84b905ae0a5c030826d054a029c51a82ff00ba28ac20683c501b10bfe03184dd09720b5c03082a51436029e01d805b20720bfc1e580a706fe16dc902437f8b1e1d2a17fc1e32bba0e9401d87a7099e0bfc053c1e306fd018614b806309ba12e416b81e32bba56bc1d2803b0f4e163c2cd85cd054a06940d4964f01ca01841a980a7078644fc2db8a3287871e1c99b40a78b86029c2f3878107fd018601d80cd01aa01841a49231146228d451789f302de14f432283c281cb078caee83a500761e9cb2781a9034a133c2c7805b28fe40e437684070696179c81f839118f618ac0729204854b018c46e429783c6018c26e85ac84ab163c36482a50f91036651a842b136d029e2e185e50f6d018e16b8063014e199c36340a785ae018c0f18cd9014e03640d281a904aa0c3a06cc0a701b20956172962281b3078c16b96b300c6336428280a7157a12e41d2803b0f4e46e43548fc7061e0a3c90280d928ca0f2c1e38a7a81b318d47ad93de814f018c16b80a702b20a5c0f1815901b20b02053c1e300c6336425c84cf05ae0e9401d87a70b1e5acc7a680a708961b242d894651e42481412a83c7069a29ec02c8a328897078c16b806319b23d34053837f892e0b02053c44d03c65acc1d2803b0f4e163c05386c90b6255c4a32967704ee1a7c1e39468852f1b241bf40d9a40a1ab41bf40a7899e141435d81e305820aa4356920480c714141d282d700761e9c2c783750b6616f480480a700c62b2425e86f52cee0364345856b118226ec41f925b0e49036616b806306ea16cc2de803b201212f4282825d061215ac42b8297101220fa031c2d7014e16f42d98505074a163c06c868b00c623043548fff061d018e01d90090b7a16cc1ba83a50f4e078c2c7844b00c6172c16080a3013e5194152964e80c70e9401d87a700c6017c3a9946b0812503a225c5b306ea0e942c786cb0df2519420192b524b612b206cc2d7014e00ec80485bd0b660dd41d287a72372078c2c7825f04ba06a451d962701b20a3c02f844b0d961be4a3282a9080612b497385b316022cbc0dc8b1a889704d42ae40d985820b2437d8113273d029e25b85050c2e0b5c345858f074a16cc22588c105ea00ec80485bd07220dd426887a723721aa41878739014e1bc400d815328ca09dc20383d107a6036401b8107024a1bcc3a28e751cee20148c946a9812e0b5a30bc5b30896141416b91b903c628ec1488309051e12e488195d50ded13de5be881f16fd112e25b850508960b5c345803b201216f42d983a50f4e078c2c7874109ee172c1608f910bf2027c93144f78a0a112c16b868b0b6616f43a0803b20120e943d381e30b1e13dc073946d058209dc7c894ba89ef0b5c8dc81e30b1e1d2ca44815f0c2e440a225c4b705ae16f40f182c104ba097c130803b201216cc1d287a708960b5c0d48f4d089b03a414c444b8e7e2054354948905510d2e2c78b730b860bfe36d8acc85af0bfc26e82d685ff0bfc1a5844b09ed0b5e25e834b03c6133c2c7844d0dd217142e482d70db61b2438895d70c7d1c46221913e8dd30d2c22682ff09ef13dc363d5d708511a6e14688dc889b112c17f83910712078c22683a526de560c2f3944e889b0d2c1d2901b05fe13dc22581e30b861b6c26786c90c7e100c1c4844c8b5b3d840b3444da6de1c62225c39105fe02642d983892cb90bfe1a5858f0c06080412584cf05fe467c28282a085ff0d2c100824b05fe0e942c7860316e6483c0f184cf0896170cb4a86db0d92485c31f84030d8d112e301920f06ce1c7a1a5cd930b5a0d2c225844d03c633641d280411f8e1a6a2d6c44d0696133c1d2858f0402180c388919f27ba092c5b98505057616b431f444d86961c4c22581e30b1e21ac389834b0896141c374888d0d92217c226488d83c60d2c389844b0dd20b04356849705511ba61a592048897078c267858f240a575c224844b09ee4754a3286e889ef078c27b486b8b921b24902844d07960f1c8d7836726de40e2434c6870582097435682a88e270e942c7860316e60804125834b233e1c44a3280a3074a163c3018b730402092c17f871310cd21967e481668def2dc45be84191505125e1759622814f1bc437b9465242e008405383cd092d1cce5c08b7f0e1a2ce21a5c38903c621941a582d70c0616cc2db88dd02ca575c3be907302a609dc186828d280e185e9cf82c086970e240f184cf074a) (q (ReplayFast.packedGroup 6 0x1844f3805703ee3e3435884b9034a08141b0907326b20bc2102c1931eda07dc02d803300c2279c02b86b1240e041c2c7821904aa06941c8919f04d212e40f28f8d0782081457b41a59d4a3adc28a8eae832700cc03089e700ae064c1c491af034a118c34f41a583c6064c0fb80610b1e0694b374341a36e01841b241a5a36e46bc7ac805b29b212220c9c193006601844f386df00ad064e25c834103ee00cc03089e700ae06940c9825b006601844f380571f1a28e41e0c05b05e10d06019806113ce015c0d2819303ee3e348399359096a0d021bfc3ff039a36c21a0c36105e32d54598870f16b1069603081f7034a0d8430184b516a507de10c803300c2279c02b81f705d716e40b3409d9582027456742699c6238d428a8e3283ef07dc10c803300c2279c02b858f04aa0eb412d96770be6150429a425ba6b20bcc1788aae84ab0e4492441f7843200cc03089e700ae163c30181d9046e469c8f090b903ee4d643d24219806601844f380570b1e13cc28285b10b7a0a84019806113ce015c097c5bd0b62163c1d6869f07825b4a02bc0610b1e015c1d4812f0c021bd4428412f8b1e0954134825527ba08640978057006a10a4b028263061d095610c812f00ae095412d82a5806a5814132c69b061d09561c48219025e015c03082650b7e19c437e86f928ca0bac12a830f051e0dfa12ac0970433163c12a826904aa086402b425580c20d948db812f1eca00cc1c8838d04aa096c1a085bb05ae026415287c08683095492e425b8c0607642e14255872201842d983f700c216fc1f8421980c200cc2688507043104be02b83a900c2163c09786010dea1cfc39d96d32cee17cc25993b90a6a189c13d8a7d1ea64fc2097c58f04b609a409783c7033206a402b867f097a00d4b0283410b1e096c31583a900c200cc1c4901b04aa17ac18f43c78b1e096c1e3826983c6172212ac4bd06ba0b5c12a8268878f0d0412d85bb02cd0f0eaf191548683096c92e42ff9b5638dc3188ea884b704bc02b80610066025c12d85b30b6a10a48a2866f0ce231246578af117e5096e02b867f0a0a141c27980610066096c16b8f4d097a58e212dc58f07220a82097c06106ca015c33f80610066163c8db812f0c56096c30182d70132283417e82fe84b7163c097862b0b86076411a412fa36e015c030803309a204bc2d9821988522edc6348c95004a5b0a097c50509e6015c2c782a1072216fc11a806111c60a1c39a4079a7de198caf1926a807306a401c863680af078c02b86010b864f2c2c7955f16e601841cb82650de2519409782eb07221344b37803304b61c841ae821928da01e210cce9f1b563ac410c8e6c85d706a40ac83412c9d096e02b86010b1e0184b37835d025e015c30085c3184e00d4032856b0a0a29f2097c58f00ae1804b37806106c204bc9e58391046904be02b86010b8601841858867050e238a02bc05725aa078c097425586ba3d847a88c28825f015c1c6825500c200cc2c785c909a213cc28385050d3e44245f98c692b3a312202bc12f25ee078c02b40b3a7de02ca02bc25b025e095403080330b1e17242e1957b071200d402b808d03d221341e18bf318d2312464a8ca1193a009c2a4956880af04bc01a825b04aa015c34d95fb061e0b9478540578066018412d858f0b920e2409780571f222e6202bc2d709721edc43281670cb6015a0c9cdb107fe07340c9425b84b6141c097806105d619c41e1c35d190d096e27980610b1e0bac12d85bf0b6a0eb4b6680bc84b70bac7c885050a0e13cc097825500c200cc2c7825b075a00d425c82d707865b34b1c830f1e5206a4b2843c38b66115a1bfc35d06e342dc03242ff9c623614719958f1c410bae030850706ba018428380331e9a12e413482d79d4a3abc6d8958f1ce509962c783710b665b4a0c9cea51b6239ccb248eb6825f01841b2819304ca04bc12a81e32af60b5c146816685af4cf41874265825e064c13281e3054b0eb42e185eb04cf4dbc04642658326166c51289f9144e2834348870d091d064e2c78255025e18ac04c412f9b2600cc03084d10a0e099c097836104ca16cc15281930f82298c3164193854a09942d981930bd217ac401808e83270a94019806109a2141c133812f03250a9612a809884d32d645ab870b16a9099e7528d451ce65b5475b42658066018412a84d10a0e099c09783610b1e0eb41cb96d3017a16fc132817300f2026488842679d3e34fc75896d51cd904be28284f30cde2af409785b30b6a1a7c8ea8868825f01842a6858f04ce16fc09742678a0a2af4132c0610b1e557cb698f910581095604b825484b72af4160425583b2180caaf80610b1e170cb6983970e0618d49ee838d241e0d8425a8f4d1eb6102c5a38b55082a2d2a10cc0272ad10186030941928aa086412a82690c7a014c2708bff17ee4f6c0e6867f2b4632c212ac3a50a4e433c34e85ff0b1e3c845b984fb099e095412c91130ae6195c9108f190c7d09562ff83a50b1e149c79090cf16e613ec83584cf26b2145c561871b27e61b340d59113080e178210cc06100c717fc2a9406180c219fc0318667074a018c01d87a700c249cc1c684cf0b1e43d489f843f087a4424a3288a10b92170410c852f04c21e1a10cc03b04320fb49f88f510cc508662ba805b1031018e030867f00c5029e7e39073051a) (ReplayFast.packedGroup 6 0x3a0408781790046025c69740ff9d1e3734ac78ede80a303fc028870906c1014607f82ff00a203fc09b829103c60aac1c694ab0af609541d086e5062608e412c8de0855700cc6dd80331c8e0aac70782ff8e120b2a155d4b31f365002148c13700a200cc38484bb069504de028813701fd04fe9208ef8826f1c2401981370dca12ec09f425597f6068a11cc433025247b209fc1dd05c504de0ee823881ff364c028870909720bfc019834b01fe1b9409b82fd1c7e0a446c340ff80663b1c72384271b2636ec087825527321ac43ae87752966412ca1f8e0f024a036c08980a11ee204fc07f82ab2bb10d2e3848e231cfa0bf4372813685ff1c2425c80510066077417186e51d8e39f417f8d931b750bfe21386e5004e043c55380971a9e4c94a17875d0e1a1dd408981470252383a171c709026e2e0417a8fa7297e58e4629823685233ce4aa14255804e50c20dfd5d7195501466c98050837b57ec17190ca825744ec37f86a707090146095839900a206f41db87ef09fa06fc37288d483cf0e3401393d3270e072c08385c32bb252da0dfc3b70fd243dc10082fd0e1200cca9684bb0e1204dc59c86e30dbe3cac27b8d7f052204a418782e5156d06f609580510066000402981bd0696142c1db41bd80020e346d08e71191a0e9c1db87f10ef252cc6fd81bb8882045485e816f999e0e12028c12b04020e6438480330972260c17e83b704aa28cc59c87e90dca026487b80512a5a37149d3816f03960aaca5381bf165d05be4c193a704022c04a3681bb037a2c6cb158b2e80a301446d0412b82de04ac0f392d505fd0d8625d82ea85ff00cc6c8839900020ed41a08d8483cf04ac5ec816f0256079c17f870900661b9425d82558e1209520f3c03302de1c2425d81e686970e641a58d9485ff00cc45b82fb804a0bfa175c38d0fb904ae0b78709006612e40f382eb0256364c6c842eb8e1204ac17d41e78e120bac6c18e2d07221b945c081e710fd0bae384812b05d6368217dc2fb1b2622da17dc399004a2204175c095146505be1cc803302de0bec175837100020ed43f4834121ee31241b0437198ba0ed43f490f706c30b5c9e9434b876a0d061d380410dca0e641b042eb87320baa17dc16f073200cc17d8e2d0dca00041da8e210fce01041d3834a85f71c2401983410dca0e3417d43618fce0d2e13393d90fe607a42869001275a0d4a1a0cc8d04850bfeb6495ce85d7077401383b522321fa408387c505d50bee01981dd10fe146a175d5cf296a4e0a16bc1cb03450b2e25d8f2a848707740d1416f8e1200cc25c82d702571b945c081370e0a46b437f8fa7297e09b413582cb05e62cbc31a863316fe2c6c55b82432002104c29c82fb025604a45b88b7b298219b40b787b085af0e6401982d7004e0bac9a28e5085d7009c1cc8b5f07690b5e7168e87012e043c8908d34854b517c2ea8e8e84e735e421682698626430212cc6e50e1200cc0e681e304b1099e1d3804107421b943f787e727b213f43f9850d22660d4c1b6867884cb000468c425b8002388212cc87f1611095609b8b8105ea3e9c9bd9638847300cc66981a283af1c240d841c5876a1fa487b8b8727a504de5c086e7167104bea178369223103060dc8b2e80c712d439440618e0a1bfc12e86250d0d015ea7c91ae8067015c27d84dd0b1e015c2ff8063038a018401989e7075a2dcc8ef900309f603040f1834b025e0dd409b41c5875a07f42b84137826e1014235412f89f6444c46e406380ae13ec26e80570bfe018c87c84fb0389018e02b84fb09ba015c534812f00c60eb402b90030b1e018401989e70bfe2dcc8ef81d721f251540f1825b06be12d4394837f15ed04be02b806309f6078c097406380c6015a11ad5d72bd1088641a8434834722ac0d140c189f6030210cca6b0acd08161d1825883ef110c92141b78b2e1f220d5c4f311ad069617792e683470484525417580ae3f620b9c583219904be79680a78356059a02bc03300c2279c02b86d5006601844f3805702ea029c15d9206814f05d4019806113ce015c2c780a70a0e0eb411082eb0b72059462c9188814f05d4019806113ce015c0db812f03460a94019806113ce015c09781a302ea06dc1d684a10b1e0d840d28173014e0baa097c03300c2279c02b8175036e04bc0e282eb051a1dea0e2c3ad0b1e2304132417382e64eca0dbc3ad0b1e180c0ec81f911822dcc11c85f9045a4d640b381a38b1e13cc28285b10b7a0a820c9cf2906e105d66c98193043200cc03089e702ea0e248d791b729f21a7c33f82210682158446e8567097a016c51c8cae82eb064c33f819307520864019806113ce015c2c78175036e00d416b960503ee23740d185b700321a7c22181990352279c0e286db040907166348c95038a563c5f94205863e18fc42691d2834706640d480352c0a068c1d4858f16e6593c92d831f258e016c4278c590be2035c25881e3266d07de71b8dab039a0bfa0dbc17503260ea410c803300c2279c02b858f06c208d42dc85b704060e142218167036e1b6c31f809923a6213413341b784c609cc0db41a59d3e34fc71b949f1b55068e7c688dc82eb064c1d4858f0c062dcc0ec803300c2279c0fc88e30e6a05d429b81a3063d064e03081f703263db40d291b700b64bc20d2c19303ca4ccc10c8193240e041c1c8919f0066))) (q (q (ReplayFast.packedGroup 6 0x26e41d3804107d6032c85e852e856f000471a835718aa092c15b82e386f208e215bc0011c6a0aae1ab961a852341c458640ff81fe01c404182911dce0adc049907927990a4607f846f050103fe07f8291010601c407f8ee705560ade2758d5e8557020c07f80011d6608b61ab8b53250212da07fc083000201c407f82ab01320adc11681d32a1e39aca798d2e856f021474542ab81fe020c0388001045a074c155950f18fa39ac01d83b90fd243dca52939b1d0237d4158c22102aa0a2a155d08f1d1503fe041807101fe0aac04c93cd07ee0ac40e983a705c60adc6b085fb29f50b8e774949b1ab90aae04180ff00e20aaa15bc1d3031a3d2492991dc85570aac158cdc909d633f2155c09907ee3be402095d7074a4f3402981d313de28cc1c384bb07d21b5c9f6953702b61aca07fc08300e203fc11c80011b52206c2ea8eb481ff03fc1d2803b06ae1e9c02983792c350a967bc833a81ff03fc81e83b8852f0fb41f286c485230214746422d810a366a038c083045a01c40ca92d7000238d2038c22d08de021411680711d1a0a060f084b7039e2c02139c359012621b2038c083045a000403892d71d6501c625b8a330716073c25b8b0100e251da116c083045a000471a8d8b1caa01040ca87e106aa395c1cd89d11c9642b412ac09929b908b6041822d04a909661ac8f1a84ab00047598dcb010a3a347a18eeb073609548548edc84ab0004759810f2232008c98b8d5e845b020c11680851b36074c0008e6b04aa02646979365004652b48304255800239ac6cd936b054908b6041822d04aa42b404c800104e63ad46d48d3d03a6526a12ac38700a60eb47a18001193a1392116c083045a000404c825504b209ce1aa94dc84b3206c75395311b5109567a180fe845b020c98b80ff80023a9c6d480c783a64242041c0ff010648f406341e7a1524b02063cc6103ce031a0dec1d30379031e7678ecd01063b447608db51c82074ca52875b0e9e3d0c74e80c721aa3522063c4e30a023b040878cbb196e51240d6803506b60dd41bb80650af20cec42c84b70d060f4c13b941d16022a9c15880c9018e0414ad8408381fe020c766822d08de39046da8ecb1d9e074c0f784af1e9221046a490eb1d3a08e61d38357003a402ca408694845b020c2378ecd01063b2c7208db503a608b465d8cb706f20eb419e835708f238249cd875f107640c20f3cecd03ce3902116cd490132473c7a494f11d39079e6da81d31d8206f6a5281b98ebe050e41d921309a21e2c3cb81ef29a2207207fc0851ced030641d90688107020c25b8ec11d9631847668e411b6a074ca52875d1e761d7c41d810f196a32e479290690c96134c35a8aa716020adc1588b39165e2ca417b91cd0f361ebc3a494c107aa583a041cec11c823b347658e7709b60f643da832680af020c06091ef00661c2404180c101fe55d401980830182015c76381e309f20e242e2857b006647946a783d728323a8a060c03300c2015c041803319a60862030c6e500c1015e04180c10372015a060c0330e12050c7d38b810dca020c02b84f923ca1ac4060800114660264a0c956107a60bac1dd8eac80af015c3848143010612d423491ae80af00cc38481431f4e020c0de92070576015a0dec03314661c240a18fa70182020c04c87090db61a1439482b90a0e114c8db41438106050c38480c1097613e42e191e5050228ca0a1c709006612ec3848b7f00c2050c3858f6516f906e68f786bc80c31c245c086e71f4e01820a1c7090e660186030963881ff44ec7d38b1e81831c2401981dd01821b9425d82e28183020c1c487090066077443f80c10976050a060c00101060e24384803303ba21fc25c89830182460c2bd93a71d5a0d545a940c194660774580870900ae0c1c10f8b1b01fe13dc15780c081ff2af47d485030b85015e38480570e51020e6c9805181fe014401980831d9e36d4720817985fa04de0f781cd095e411a041c13705fe020a09bc03300a203fc09b80830dbe05e41dc87e90fde43dc3e2879703ce362c60481ef05ae55520bcc05101fe00cc0bc413780023a3c72b8dcd1c3a3ad40138109280244643af875d072a1e5c3ba8041039a1672041c0ff0e1212e4028813704b20ee451987e9013243dc08980a1010649dc0dc8d8b041a0c3cafd829683734e643f193d2826f03fc0198051026e0e6c0bc823904e636fa0bccd9b054a389a09bc70909723a3c72b8dcd1dbe0834b2b8a331f8e3ad41d380412b3606f404840ff8066014407f81dd026e06cc0d195d71939050e0ee86df2bb20e34384847b09ee5a74399413783ba339c0d140ff90861c2425c8051026e03fc76082551b6903fe01980510e1212e409b80ff03ba0b8c0bc8113154e36fc371870909722c044c1839b077228cc3f38143043e2c6c2e881b90f522cbc22a82af16fd05e60288709097204dc01980ff04b2077417186e3004e05e45198143045a087c58d85d316f643e47b9815e82871c2459c87330e52050c7e98a8284b3366c7408255821e044c55341378066014438484b903ba04dc73b8ec11b6a56c4087802704aa1c2401986e703ba2a9c15d85c309ee196487c8abc84ab00cc0ee82e3021e2ce4386942e826f03fc1cd8137047236fc6bc810b085a025c67e802507624f5c3f484d1208a236a11cc02702f2043c70941379b36) (ReplayFast.packedGroup 6 0x1b5c0428e23070e313412583eb016b04841bd8344810701c400d83ff016a026468d8d871c7e109c08793250eae1d743ba8083062a0e7486840b59b0e02d407e8085017e388a07ecd871c7e043c0428e23096e27240898de102524e544eb8e3124f2521205acd872b76388c05a80bfa50238c41fc89d301f902d6add8e231b0e38fc25b80b5262e56ec7118d871c7e12dc05a801d1f560e9c1ab947f017e1a54626824b047207440ca83d329c21bec1bb8858816b043c71883f9016a03f69368de0816b044c0508aa52cbe536405a40f3810a388a064c67306a1020e1448e30803701c400d8083010a03242378e7b0732367c0798df902124542079cd9f110a00047378c89076e1fa487b90231a6600ec15840c9810611bc06440cf875a0104293900106a617d4179850e819303cc04280830036091404c8001078e033c67a8d95074e010477c80e313720324158852e819f01c400d808501e6091404c839907d20e9c0208ef901fa14bc06480cf2c421a3207ec07100360214079824507e2026404183e926ca3be402081d300020f1c029839901fa0bdc9ce40fd826203f493143f187321fec69b40fd9402173408d89ef113a113c36b830914860b0c50891cd0c9e03f43cd87470aea209c43989e50d7e1a442c08431148a1eac2f8883b147a214c2d243e980020e643fd8d2887a3260caff424581e6021400d80711a56365c0e990230eba1dd412290a11be10916079801b010602146cb8d2b03a6408c3af883b18e23c94268903329120ac40988fef244103ce041846f01e601c41cc80850106113c00d8001076a1fa43f787e71faa1e5c3f983e9048a36546b883a708664b6caf883f32d8e22146ce945120d24ab40c584d90d225334499424580020e641da87e90f0a3f5487b844f03a6585c0368007020e2ea41f883a72d8e160c1228bd128a23e0c6158df70c96134c1e843f1a73637ba1f4c001078e00d415843d187321efca8992ac878f575c63442f782a60a2a079c08308de006c04280710106365c01a8e7f0dae074c17b8df1025204249cd875f0eae1e2c3b2812101e62a3c14d95a72b360b0a17bcc710561084e1ce82128107006c0388083010a3a1473d839905ee34cc0008e6f078e0f4425b83b10fce1fc43bc92b31bf2260c1d38041022249c41048e9687a339ec69983992652367a1e3cd33072313ac74942f79cf63a141dc93cd0fd2024c87b851d1b3d0ade09484ee85030e9482040838502020a104c52702072ea41a940ff87960f340814083810a020c038801b01fe36641db87e907320f1a07fc08300e2006c1c881d307320edcb0b87e90006001c87b87672ad601b48a68df28107006c03880851b2e39d40e994a5032a1d5c3ae83d30eca1dd4ad0848b1be1006e038808301fe006c10482b7038e00046d6800107721fa43f887670ef20fac4e9848b1c050ade104822300e2020c07f801b073200047558f051b59082600d92c104110aae0008eaa8413318415b40d7874e575c1f580d6803731841559281055642a407f82ab0132331c51984bb0036021e02083a7273a530c04394d4803701041d38c2f1df2575c19e838722220fa49f684f522120bdc952801b02b605641e889ef13ca55cc104830914210aae15582b687c3001c9d343c987a614821b8d0952ac103fe07f807106c2020a07fc281010601c407f8371073215941db87e900020e646d383c7884e4ab425b898286e30dc404182e3a62e0d5c02995d705c60aaa1c8c399084e0edcb0b87e9000e4ab207fc08306e201c407f83b70fd2074c3b383992c2e000cab5952f0002014c01a839103a60f062c185fb28990e4664c837f8872380207fc371262e0d5c0e9808300a60074aeb8bc304721a541bc84b701fd0dc6041807101324f341b0c3990ac90d2e9ff92b72001020e630808285ff00ec1e483c50b420082144cff31df1020e0418db900e20a241a58ea107f249b417f434b9b7242a476992811a9a02640c690a30ea23be43ba8125213a042417fc9d31c190a26041807105123a847628db9021e12dc4098aa702263832144c2b706ae36e400e8bc3096e1a540e680ff960203fc0ad833a81af0cf4ab084f522120e2c08f87f923c60a22041cc610105032e3be813a8107032c04180d701320bfc6db8cf9031a27943be8cf91fde038c4dc42ff85fe0fac15b42ff83a602644f782b7067a0e1c9f684f502b60bdeaeb83a700820234425802122123eac175c385210e0d4a06bc0832502035a07fc03b160200747bc8fab0aea44da06bc2ab0107032c1fb808307d6020c065807101fe073c6d283f901ad03fe0418387066e4fb4065807101fe2da451980591506106c20b8b7d16e219643458261082103fe5f383870976074c9f680ff192a0cf427a910901ae0fcc8f1863f0d862a8206bc33d006a0e1c19b80d727d903fe1c3833703a600d49f683f9067a035e07f80d729b628b206bd65f0822098406b868b02b62c1c20d8a5a81ff2bf45b2815b1f560082041c07101fe12dca6c80832dde3692041d4d901060f4c0e9819481ff12dc5b48a3328d210445b88417150601645a940cb98c2032c07f90a9056f02649e64195884e507207fc0cb01324b049e64083896e020a065c35b10fa12dc1ad8b5281075bbc74d407181fe065404180ff00e20adc6308d1f000238d404c93cd01c6)) (q (ReplayFast.packedGroup 6 0x43dc60e834f2231087e0ee86d50591081e9388013039107ce223827a825f0e6caff80072231003610480550412003409740cd9f66110a006c01104a20334a37824b074e575c1cd81f326520e6c6be83b10fd2162400692ec83e7113c0ee8adf04f60f4c21292bf2b261ac4103934e819b004412582510736173426783a70082137427080cd024a07cc9ff835306aa0ec47b987e9004243dc3b3809b264a514c6be41f381aa3eac09d840d27f6520a066c4dd09c20e9c020900103ea087c10a80cd27fe0d4c1aa9377076218cc3f482a921ee411415f82c1020e1ac487693571b95033680081f503e613741d380412bae3eac0108fb7108e033413b840d02aa18d41e584cd10e1033606680411f560e9c10d8847016e0cccb3144e1abae05b226ed5d7043112962528352899f09442e684ad874e01046178ef9254e0084267852f01aa12b2267c113099513361989694899704c41d38041205a0a2c22684ada7fe0d4c1aa8f72894b14cc8808e3d23d5128613880d506a614cc880855684f70e241018adf04f64552226c7f907ce103220dd36f0f4d0a0e1f3924484a30154125801103660154128841b1eb236b2128c1b3083601546d68bf323ad04be104824b089a04bc02083a70506326c7db848f00aa160c60f8dd31b9a038c1dc8f6b0fd21fac3f884891faa1d3c3fe877905f2013482c814514e60b44092927b200207cca378d7f2d82049c1288b2a891f0e642c1843187c210c2244c107021640b46bf4283874e575c1258c9b091e12241418dcd28de35fc216810b15be0f4c84b448fabae12241c4828301c60edc3f587f10e9e1de402692b3030635fc28381d9179a56d4ac2910b24f5122602a8dd6850702548da412f889a0824000812f00aa36ba097c44d041200046538ca900464c94087875b0eba1d3c3ba84891d7604bc07190a321a641640a2802d00560b44141876c89134c943b0810f1ffa11ae1e98457a9ce57f427c8364889b113c0fc844d200204941dc87eb0fe21d3c3bc80e3009a05140a48183020e0bd40ea96632d1e114e16482bf0c121a8c7b1444d8412114c226845708d6015400081f91ae6038c1dc87e90fd641143a781d50fa601346d881830e4511fe071814508f31dc43b987670e9e4b6407a446ba5560004a378da888af115c02a8399000235cc1d890752565115e00092ab17e605b2229c1f90066114c02090012a02049422684571b9604d46be846388520ee222bc03300825404aeb83b70fe21de4959816d1af9114e0198001089a01546d6444d83f2008c992810f08971d6c3ae874f0eea02ae07190d30156051221ac3150869110e1cc954a887b0edc4ae8ba4825f1adc097443980324bf2104c1db041110d62c1821288630ec499593530fd110ae1e4960e82c33d3c0b044158c0e149c34785f48413092c00084151b2a01041048da1073600442c48d9f21f24d3c3f487e7208a10ac2098d70885710b4085914922961174092829b0d623be4800821f283508260008d95074e01040fc842b032e181c0678113041110ae0008d95008207e4785812500660ee42148d712912044c0988fef01ed10a63f887790fd21d9c822810b2c1e514c0a283d307e9105608784150736106c2c4934f0fd2446400383e101f234bca378d0888370e6c9944415821e000464d8d291a6a010401981f91e1634cc09281d100da1d5c3ae87650eea3cec0a280db29123424b07964b2751104e1458f73140510160f195a102261bbc3118e2f23aa0a8c36d82c687ef047423f9116836308b40d843f18e12181407643e9806a234a1a8c42706e10d160008da685ef593c02f4245800239a2116c61b006618620cdc35b0335088e7a892c4833706b4280953f0af226b461440d789b65b0a05fc26b2355020e0008eac80e301c400d824b0106391405a80bf01da000406b8e3881e7020c00d8071016a02fc84d80ed8036020cadc40bf9c8a0e6472795b9071602fc69183b10fe21de49598c7b1bd102feadc80bf2ade38e205fc0011c8902d6038801b0106363c05a80bf1a4626cc6f489d32b7102fe72280011c724a04adc40b58036020c7228d8f00e20e6472780b52652348a05ac0830036363c727810f1c8a000471c80710732092cadc801d07e602d46f495f11ff2204205ac0011c720d5c5e1803b01da0a2c265819a8107020c63080710036020c05f83ff01e60e6405a824b010a389402083a720f2345c07183b10fce1fc43f987790446377409495f125b605241f986e305ea4ffc1a983670ab21b5c39d4223874e01041c78c4508820e14220838f217e494414583e507da4a9426640b5816a03ca05fc083003601c40428e230732109c22782231a2e0ec43f390d1001b001c00640b5810a096a041c01b010602d405f80990002361404282f71b0502fe0008d85010a08b46c140b580e2020c00d80b5013202fc12282f7a6ca3be417793cd05c704849144245848a021402095d71a2e26cc144c2b11bb909161cc80851a2e4ca471240bf8002346412289b31c66377c05f95a0848b00044d88d18816b01c400d83ff01060914171824b05120e1c36b8001189202fc05a4289800208e47194245873200040428035078e0ed411c87e91c4a0ac45e88ddc84730edc3f490f70b060f8489740fd8002361205fc00107a60e641f58fe31c41020e00d83ff0106) (ReplayFast.packedGroup 6 0x6cc6e2404f801a092c027810d2152295410e91c7056d09c61388b6a856f09441d887e921ee43b408380bf874e01041f590890ff202fc1a98f4f200102fe1f587f9241a02fc1a942518736537a10ec24b14aa42a48e38dd71ba2372c12583b9068237643f587fd0e9e1fbc27e96cb074e0104071821d009a0d4c5398f730b12008412885d884cb10ec201849f0cc2085636c847a82c30e6c88c410d809e575c1d380410496166c854810d02c20cf41f59089042a13d4800910926d2166431a812f245e0d4c7b980bf0041085619e95d7074e01041f5908909ea3d3c884835326d208742cc84bb0c6a04ba0b0c023074e10ec9b4857b225e074441b410d8b360e9c020810d2d9600441d980e30fd61d3c3fe804d030609941a98f73004202fc77c9001042a0582132cdd307e60874a1a8dda84a307a480080bfa11202fc953421d867a0e1caeb83a700823eacaf1910926d2166431a86410d4a103413080d50d1649ec77c821d20010436aeb83a7008210ec9b4857b0022374c07183b90fd21fac3f88fd50ffa1de412883f306a6421c8008125021a0512128c421083e19ec1e98ddb0966463a097c3872456190423d404fabae092c0978251009e137476e89b302da385a027c25100463dac2618ee50736013c88c42519b86038c1dc87f10eaa01340c184c2825f04bc0f9c02313f504be0088dc4821b041c076c38707d6422478f8482819319d406440aba35a534c36a82c480fb0fac23e400d801a01f468b80ab01da09941258bab021a0e2c00c82b8821b4a2468f80331a46341c1cc8583056d03b603e800d015603b46838cf30066133469140ed99e600cc691823903e502ae006807d1a2e02ac692839b2512341c2168d931a4615f408583b106e21fa43f384d11faa452c83b85a28157003403e8d2519e602ac69180ed1a0e10b4086812e81db03b40f9d46f1a3d03b611c8cf28157003403e8d1719e634941cd8bab089e092c0008d19074e02ac68f80ed1a0e10b4086909515bd03b60008d19074e2eac12581f28157000468c8cf31a4a0e6c9a787e70fe602aca0c83a700820a2c7b9835307e6110c09280991df102ae1288d0680fb003403e80ed04b6318400080331b0a38e4011810f26461d7c3ad875d0f161d3c3ba81d10b06434c77b80aa81db01f4006825b001a01f407680011c7600049448ddf07360ec43f490452c1e0f4c96140ed800238ec1cd80011b0a008c6248fdd03a2086471c407d85d601f400680ed006638ac1d38041089a53fc6ee84a10a4e0d4c1f983b9021610b4071844f0fd21fac3f890450ffa1de43e9845d084241641ff86b10cee0bd4302856a894301f417580e306ce0ee49ff87eb07e61d3c3fe848f8792107a226c00d00fa03b40198e2b091e389a175c07d001a360c01182eb0732389ca37858d1bb90ba61a083b881db01f40068e2d07360bac1d887e90fd641143a780ed29fe10ac6ee40098006002499540ed80fa0034716839b05d60ec43f887790fce1fcc1d380410496389c21392b31bba0ba4092954b0d260fcc37293ff06a60d9c2aa8d9301d90ba680095e705d205ea175c07d001a4ca46c1407d801a01f215dc0192bae092c15cc283052348ac8a983ef0522455203ecc6100fa0e9c020809926ca3be409282b92d620ee422787e921ee0aec00f90ec857710a46b742b9889e12dc1dc87e70fe60ae41f98c968573110c64d8d8a84bf36441a08d8a80fb01f41aa903500fa50641aa8bc30a1a4ffc04c93651df207a406a8229089a0ee408387e90fde43dc27e90ed1b224f546c7407d98c201f210bcef926ca0e9c020849b245e0baa03ec07d074e010404c8ef90506085c30a8a33245e05f210bcef9074e0104aeb844f049609ec24e817da9860d4a03ec44f074e12dc256838b00fa18540388709025605f47b294c50e6505f60388709096e018c27b82b905763fc203ec44f00fa12b4125838b074e0104aeb8111842e0e9c0209001094204ec13584a5081a0f9c8d7407d808201f4b5894ff013101f61d3844f0a160e2c0be861501e61c2409580f30e1212e4384838b0222457403e84f70572018a0bed3b50a1505ee94b83a70082575c0ff825f02fa05ea256c0990959142e02083a7013230bca2780412cc20a2a270d3ef2bc5133e839907e842f4a5c10b91eb1c7a4ddcb7f8352842f164c2c89155235d05ee1a98fab02f508261a080b4801b0824006821700aa000467b84cf00663504087850b1a1613840e894a50ebe1d5c3ae878b0eca3cecb6c87d32bb60a6c6a286b10616506a285c4e128de5742270c03313a23502267cd430022350487c8f5888c700046a1421784120154104800d042e138402081f91e16049423183cb008207e478581250066344c80f90f70ece59b499144cd877213343f4446388c633c210bc209001a133c12595d7042e340c10c8d69079707448484217874e575c227839b0a16085c27296e70a1e10b41e5450f8022344a1e5d5d7074e0e6c10b812f1a26094612883cb0769085e141844f04f6077456f8d27084a564c1e986b1042d142e26e84e5089e5b9c688812f1abe344c094958b00064ea43b487ed269d13960088d00899f138410444cda1ee07448b0441b83a243dc5e8834f00d90f2e3f4800701f10b0632990650a0647da15fc2190a0e106a154c3b5000e450a128c3b50fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x46c281f31c7109060838217870e10ba104d5d7049604be19e8387211213d48848e6325490436aeb8041075a0e1c31d944f187617b478c404f80620024027833d049600046c28c491c761dbc71c850707c61f52027c0090062471c854810d009e398430a8e5504124d3a086c009006242a42cd8615021a02d409790a9067a1c24342859b0c2a575c1d3824b07d6422485e84f522124da42bd876f1cba395c6f5867b073210cc4ce930a825f364412f934e821b0024018804f849601041d390a9289e10ec9b4908706a6100caeb838707d604bc04c8216806300340048d89006200cc0f98e4e8063002400680311c9e314410c403180120034728839b13ee3622004c031001200346968b6f001200c40278073800234a2027c031001233d40068d2d1766092c02780331a6607e480096a70b0607440398d2f07320edca2687e909a2106c06ed695221501ce0e881351a120424814404f976601cc0278d33129e0316501836708fa4ffa039caf9009f004469a403180120034027807316de0034004804f00e603140188ff6818b0034004804f00e6118c0d98011068e350204ac0011a8101ce0008d3a809f0154004800d0496013c0398094817f0cf4aeb8041074a0e1c1f59089217a13d48848511254a101c1e68283018902561258009001a013c05f89d3012a03748e38d691a2609446af958b08660aa206ec3eb07460374aeb8ade81bb2f3c14a40bf8b3602e406e908909a242a405f810703a253ec95d83991ac1037621d83a3211213449b4857b03a240bc2d240b989ca340a04ac3eb235e3402027c04f0066355c67d8bc703f240040e880951aa60e641db87e902da106a04ac1352dce40a2027c04f09ba355a027c0111ab100260068009012a0154027409580124e14004800d012a02e402a8f67048902e6004800d00aa2dbc74380951df204949a787f10ef2459c083909c809f2dbc1224009817200240008023009e00cc00680dd1cd239bc1d781f90002061c08495991bdd0376004800101720f1c02781f900660034020810d01ba0aac0c340dd801a013c00480b9021a037410e824106ce4ffc0fc900105af0354162c40d078a42f2120c1f904820e644fb42419bea04240c3421d83f2400402083ad0c0e149c80980cf06a617d4098840d1e960f1425f40dd809e002405c81f9200201041d6841506ce07e4800962500020f1c12586ed04f24ffc201922f094e008c2e68b59162a19a416e8f6b15a62c840b582410f2200ac06e911d077104360fc9001004600cc74281872ace04d43ac8e808173013c0fc8009000200cc006824b021a02e475581870212274c70141878046087205cc1f9000202e40c389f70732274c7534187a5820b1205cc023017204d42238f0b002a00a408090d3020e492a05cc001058a0e1c00c82eb05ae041c0848c31223e0fac84480b9030e0d9216bc12505ad0bae21d83ad203a11b2162c00100461d0c10ec44b21d9061e05184ec821b092c006804f001207e40199001024a04340c3821d07323b7416b810913a6386a10ec03303f240040c395d700463f741d881cb0fd243dc876816d020e55b4aeb804107d60b8c90687f9092e0b9405193c729260b120c3c1252bae00cc09a818706d20a5410e42d781c64d7a10ec0232ada11fc70b4187abae00cc14a956d224105261c38f1d087104360f98009809e003400481f9000236548008041075a038c0868d9d06ce4ffc1dc83f30fd61d3c3fe804d0842060c33d8da30c121c52086c1250002365430385270bea0d4c37183f3094e366c1cc90df076d0026004810d049600045f9846c821b092c039c07303f24004aeb8041075a0fac84489d3067a13d42888fab01aa0316010813b27f6440a039c3870032575c1c382b8801300046d38f431b8207e412580011b4e40040928c0317fa30042e680e307721fac3f887ed0e9e1de402681450292060c0c3818f05ea01cc6df84b7073200240629185163629743048f511b8e19ec58e40c580560fec0624073ad4e041c0fc83ad2c4a0c7c0ea968f08a65a52027c00d0496013c086821d00e60bac0008e711cda4d3c3f490f721da1fac3fe839b078e1134737838d05ae042407186df0c1e37bc739953707a65622226c0010ede39c2175c44d00020f1c1b382eb17864ffc2418e96889b00041e3836717864ffc2268483908e11f61c683a708760e142c8908720021144132444d8736010400083c707661fa487b90ed00220aae08482aa80e7043410e8001078e01cc738839b002239bc30682d780460b5c7ee4073821a08740398001078e0bac15b8e9685d7008c22682eb28be53d2226c023200207a42c181d1225e1d7c3ad878b0e9e5a92175c0e3024a04d4aac8dfa80e7043410e807300020f1c15bc60d048503c61d3804122d203c2039c10d00e60872155c2b11bf101ce1cd876f07621fa487b81a700e643b210ec0011d0e39a41cd83b313aa1fa40e590f721da041cab38011205a3a1474082e91d121b5418582c8815702ac39f410d9b3236840d980111b2a367c086894f071a0e9c21d8a03070a421c880900106ce5234071926e821b36840088d9f0c1a2fac121404f801a013c12592c1043a043401180011d5a53dc7ac8eaa843b56cc10e834500023264011860d07123f740e58bcc843b0aac0868023000253dc756410d9b4e) (q (ReplayFast.packedGroup 6 0x5b9c67d810b19e107160198051038a501467d41c587360714a938cf084cb000469d952719ed04661c78119268d0606430818084ab33dc4308d4084574d3c6b4419799fa0e640cb41f799f621846ab41c586260e6c1d888b90fd1065e21381779ed23402028cd03004e2acc6ac4031801202146c98031001a014468e800919e6009c0198d2502ee347cac58d0708820e340008d1901323be41d3804105d204c41ff94c30da60d4c0c3c11b22ad05de019800d00a234740008d190132061a028c00d0012563c679400d801a00240288084823f0ea42018527208501466c9800d0066047c06e800100a200240bb8d851c6a0edc3f4864d1fbd05de006811f00a2002404c817726ca07a401980dd004a0ffc0cb80f11b21065e01980dd269e065c9c487e904be0f4c87b940102fe37920bbd36500820e9caeb811f00660144006824b0da605bc94b852e82df0e34220811502de54da08fc05102ee224c006800104960714624811e838b01440bb88930496575c08fc11f0b5e4cca0c3c24b02c105de006809900a200240198001049656640b08d850b8e377a0b0c43b071a0eac1c285912bae3be402094c308a209941a94051801a00240428d9300a1039637a86050be50146006800900a203946c48d8b010a0edc01987e71e723642072c00d00a2002401280e50456392a072c0e501ba4ca2028c00d013200240b08d89010a00340048025006601420b0c25501ca39441cd802526560ec401487e92d6243dc00f938681cb00cc04240dd87360e6472b4051a67e3642018c085001100360068b6f001a00240128031006605dc028884501ba0ec43f487e721ee1f143f9832906560f4c26880e5270e041cb6d40e5800200cc4228da91b5e36c437292db02fe35ca06ec033108a000430780dd05f636a2028c1770066009402880e501e20e64acb83d3030e05fc70e40f19fbe0ec40e591bf0fd10396012949521ee1f149c383290656041c1e984d12db501461d38177071a00cc19196cb00a203c4095930f09760d9c0728bc316a608c41198c4115a62d5417885431ba903c60bb860f00665b2c01283b10fd21f140b0832a80a30c8c306805101e20bec6e7416189a2573a078c0332d96009436983b10fd21fc43e2877906520cac1e984d107024704abf81071fe604fa06ec6d30389031601983232bae031430695d701e20e341d5843b070a080c0ec8f6b24aa470418c91e1080607dc234865480630024012824b02c2000401880dd1d6636b4115c399076e1fa410ecfdf21ee1f140e583de81bb00040128861002236a45f98daf07325b541db81f9075a449426887e91b56556c27184331ae64cac01480dd012100c6004800d02c200c4115821d04ce232c1db4267801a0024012832304ce07e480081871c3642f409883e50efd099e0128eeb143e4d3a10ec21d04a20ec43f487c505a508ae0128dcb143e0eda018c861004a0c4c115821d00620e641db91250fd21f9c3e283290b060f4cae090bd1af500c643080311b9108ae0088861004a0c4c6e683b70fd21f9c3e28583065257041e990bd1afd065e13383b682c30034004824b000205840cb8dad00020094acc81871c05065e0008861075e00440cb8dae830f50043ad87c72d5d0586004824b1ed6009482f966281df127c253840301de524c2fc822b059100360ed800c81af049434940cf81c62a0a006c009001a033cac7803310c2035c15483991db9035e430803300023aac0fc9001026a55b40c340cf801200341258033004a058406782ad01ae56546e540d7804a035c18987bd1b910ab61568001006636a41cc8427076e1fa4aad8dac855b0eb4020852706a60fcc012916e819f00040fc8033004a300c6e18da71b7e51ec0209001073255a4a2b84d11b82069c3038527019e0ab483685730bea1eec2cb86830e05058600081f90066058416e8dad2002049409a82da85bb058416e8001068e0ebe0188daa868f058416e81f920020c8c501803307260d9c9ff849f094644fc175c5df16a50b761048001004a15ba155c107021640b46b94209875a07e402084152001058600083ad03f200cc0128dc31b4e0104800841501ae3702006c00d0012092c0b0820904ab0094a8642098002009415582dd1d5a43e417584d103b2082476f8255076d08260ec804106460822175d20b2daa041c0848edf205a386216ec02503b209549a742ab9dca0e6c154c02504b73f7c1d881cb04ab1fa487b87c507bd05860068009004a05846258255004a12245594255ad964e2a0b0c1611b8508267b58a0323c23dcc01041619b8a00940b081d92a9e134429d80011b4e0e9c1918367290205920b0d0f91b8100360048861004a00446e2800d025f0da4b658489259500c67f08f40801b2184a838dc4801300c4004800d1a3a11bc00480311a2e003468e8bab0496000468c812f001200c40008d191a2e003468e8d250736471c69183b30fd243dc3c28cf3289e07a40b94031806200240068e2508de00c400481610066360c0f9c88521190586004803104b605841b3825482c300c400481f31c56096c1d38e2d0736360c011800d1c4a311412584fb0dbe078c26a80df2b262bcc4ec859107fe0ecc1a081611c4e041c201862f01321f7c77c41f3801200c4716876f1b0500c66308030809f0ba40384031801200c402782090066) (ReplayFast.packedGroup 6 0x2aca4f8dac8157039423780aa81cb02ac019800d0002006c07288971ce10396055801b021a44d400680090736000400d820101ca3652086c00d001202ac000801b00a6043427c83e3067a1f541cd85d517e5043600680090002006c2988d948157364c00d80ab0222006c086800d001200cc42280010a62369c6d4858908610436055801b021a0446019800119560862086c0ab001a002400d8053073646bc1c480010a622fcc1dc87ef09fa57b41d5850d040606ac8aa40ab80360034055800881cb3bc44ea40ab800236540198e710736222c4ea401b81ca006c055800d18c234ca072cd9301570e9caeb801b00a6003400480ab1a6634040e680e51abe0e640868d5704824aea086cd5f073254ba072c00d0012014c00d80ab1a6634042988d69039a0804072810d1aad03961dc87e921ee01b48b08107205a344a055c171074e02ac0198389285246bc283800d00120804a27820301c902fe0068009040212b205acabf15d902ae019800d001233d42988d34803702ac630811100820e9c055800d0012014c100809901164d9409780bf015600340048111040202640209365025e1f840fd8177074e06c4384801b0bce0d4c7d580b5096e00840c68a3113be05647f288f0816b374477380231595018e05a8709096a018c9ac9638821b0cf40864177801a002408880ab008205dc3f0805303020634aeb800d00120804a2781fb074e010404c808b24b64b1c3f08187032e3fbc7f2828d038a2f0c1a9849f094e28cc2f1822d227e1cf4198832f280e0af405d41c58bce28844dc8a4108320d24516419780820e9c4f289dd0bce178c1a9913f06620cbc4f0956527e1061e1418375088a0a420c0d49f1ba105de00680090402513c0558111013204be0f48041074e080461794dd20fe0d5430a817713ca063409741779bae5454776412f9ba2008ca5041118156014c09781770222575c3244111801a0024100803328320e2402083a72bae4ed40884177825e05c6019800d0012080404c8086825f02ac1c48041074e575c0298203025e46bc90380af078504be1d380ab0712080c019800d0012014c100944f0a0e46bca1480e5899e0104aeb84e122a902ae07280ab001a00240b8820100360bf438484bb01c62a0c59c93fb1e5102ae072800d00120e441dc87eb0ffa003407280ab1d2e05c402095d700a6400c293828128560fcc201818301c6108433b857309fe047e31f86f9023d02ae00680ab00820e9c004839b07721fbc3f584fd0e9e1ff4af6850d06a60fcc091c0e3091d03966c980ab801a00240558d9f040207ca055c00d0012080401980ab01ca368474a81cd192503961cd80ab001a0024b1b8a02815700cc00680090156527c6d040ab806600340048201073602ac04c939d291a17546cd83b901c60d044dc860b1b4502ae0198041074e003400482010132022ca61939d06a6523424f8b6680a307a47a3403187520392006c0ab14a200c40ed8001001a00c402880ab04a903be00a8fab018b40e41408366801b02ac528800c815700cc05580c508c6364c00080c5015633dc0778d93018a02ac01995d304c903166c980c4819b03341db40c5806602ac0628d0300a2073401980ab018a423c68140c580a2080404c80ab00660e6c062838d02464d3c3f387f30dbe04bc67e83a700823be4a618353024a0fcc06a84930a5e10940c3412f80a20804062809900a600cc0b0412381de031605580c500a208041cd8cfb07621fa43e2809900660f6419384d103c605da077c6df004e4d3c9e49498818b14c402840ab81564b5406240ab815602e40628001004a00cc6d7839b27124c3c1e984d1281103166c98001015602e46d38033189636ba055cd93018a01041d380ab01de02e400682010066373404c9365076e1fa43e2944b252e0f4c0bf852e818b03bc36f83a7071a0034100802500a610ec1c280c502461e64abf40c5806602640b040ab801a03bc06291a50155031606281cb001a0e6c98784d1030103be05c803301de493c09740ef9b2600341cd930f09a203bc0e58181840200cc04c817780820e9c6179365273a41fcac240ef817200cc06280ef025f364c6e240ef818a02e401280332a0e364c09740c5801a02ae012859b06260e6c9a7930f27121fa43f7879709fa19442c480ab077e1f6a055c78503de5574af6820b0a7e02aa05cd49f001902ae05585850fb6176c2ec8697098246a2055c6690cd61772028c031001a002405c80510156031467e8399173e01040bb8433056233c2062c0ab004e21840c08d5f0fd20e6410e40ab815633f40198d03173e07741748d050c1e068a055c6df03ba00cc2d587e9076e4d3c6b04051817200c4006800900a202ac0cb8cfa815700240068031017201440fb958f0011014625b805119f60f6467e80331a06077417483bb20de341435881070616183c0554051804e00cc0288d531ab20ba40624051804e4d14087839b00a103166a98d5b2c7a55a205cc031001a002412581c5018a02e41d183232bae0104a3d962503f23c2c104836727fe51643768307024203ba05cc0b910c208ac3f490f7270e5004acc834e84cf04d477c41c5801a002401881c506460e4c13383a300620024191804103f23c2c104836714064ffc2518403245e0bac1c2426783ee51bc05c80272dce2aca0e2d46f038a))) (q (q (ReplayFast.packedGroup 6 0x361ab803b0746402c7839417098a0194058865d02b63fc2004c00d012a02e4039800d001202e404a80bf19ea006c100809926ca07a406b8d2f07320edc1b7961681af02e40068095017e00241008cf50036074c06b9028817f11bc05f40d799ea026408482671a1102fe05c800d012a34b405c800d012a0cfc5d68bb10082039469783b70fd21f9c05f87f31a6a03b41f9828101ae34c2076c785001a002400d8399084e110c0929001255a07a48a340e5817200340048095003608040728cf50132513c0e98ef904ce07a4a5281251a121d7c7e0878b001e4a8a072c0410172003404a833f017e34d40628009175e2ecc00d81e1039e0394501836715ee2bec24f948e81cb1024b12811f28e502fe1cd80e48173025400080bf017203b469d8bb7176a11b2076c123021e003400481230036074c81440bf801a002409180010036074c03380950402026405f836906da10941da87e921ee3f5403685a7020e1154076815909963be20acd2c11a7503b608380ed2dcd02fe00680090246000403380950036056424383992c2e001caff80bf1a8505660918067001a0024100809902b202540068009003605c4b0b839b2ba635841338d1482e3025400d80072bfe3584a378d1482b3048c0068009003604be813939a824702e404a800118c233da072c3b50fd21fbc7ea87850f2e13f400d800d0012073c0f794512bda082c29f817681af006c0068009076e1fa43c28fd5084e0e640e785831e4a41a4a91917705f2134c35a8013062e4a8c41781e903da21e4800936301ad02e6630800d00120804a2781e90036160c0e783b90fd21fbc7ea87850f2e3c94afb81c281574d3c3f784fd0fd23f541cd81cf1e4a07bcaf6853f2041025605580b901ca025400680090002006c9428daa81f7075c03840ab81ca0034004820101324d940f4800d0012006c0e7858307721fa405587ea81cb003400080e501f6048c2378e688247003400480950002039407d8e6d031a0ee49fc87e90fd6036c822874f0a4252240b840fb801a0024072838b012a006c1dc87e91faa03ea088c72d05910396630804101ca03141f983b90fd61ff43a7812281cb044404a800d001200046308e6d1ce206349a787e90fce1fac3a7804d01b611bc734948901ca37ba088c46f0036166c04a800d0012080430a8c6106ce4ffc5e1850d129e04bcb4981e92002127c5a940e58736006c2be800d001210b49768fc3000e419a05cc00d09d6002204ac001017204440c280e51e86056400d859b001a0024100800101720254088818501ca3d0c0c38da9039e369c1db87e91faa0c420c3c10d1b61061605c8111012a5b2c0728001030e36bc28081852112369a0c2c1110172000404a81851b51061e088809501ca0034004820106aa4ffca9f83c5081a026406a8ef8816b02d45734185803600340048427076e45943f44111812a0034004801b0402166c0888c6107e20614237801b001a000473583b70fd61d3c3f490451ce639a41e490e6830b11bc04a811100820a047d583f3001a0024100801b0b3631841f883b90fd21f9c3f88fd50f0a1fcc3bc8021029a061400680090036038c0c38e89250659ca0c3c00d0012006c9418442830b3a043d98e90822311bc00680950222517c29d80090002006c1da87e90fde3f543c284fd02ee0034a2f83b50fd61d3c3f38e87001a3a3c213945f0036160c86883e1247d044604a92d710360ecc3f887790fde13f43f487851faa0e2c00680090002006c04a881b0a7605dc0008eb51d5a4acc63d8e04812b025408880e506aa00340048201013208a2088c46f012a0104aeb80530222149c7f496250502081408fc4e3222609dc801840303c24b84a11855f023d0446088853b001a0024000801b025e06061cd83b90fd21fbc7ea878509fa05da097c00d1d0e0ee43f487eb208a1d3ca7f842b1bf5044696b80958a7602e40978111000236bc006800903de006c0e7839b00020ee4a7d90212d261fa40c280951faa192c834412f88de04ba0bbcf2520d2192c40e81772bd904be088853b001a00040978e691ce24d3c3f487ef1faa1e1427e839b0002006c006800928a207bc83492a32bda1ae40bbc14f012905c64168dee825f0e2c088853b0a0242141e9800d0012000400d81cf025e56cc75683b3079e3cbc07187eb000a002c8e4412f8036003400481cf00020e2c24383b90fd21fac8228fd50f0a09f43fe960f20d23c94a1580e30d6a1ae40c4841f084619f442d88630f5e1fdc41184e70c3e0544200938f04ae3f32088c1110172000409780e502b32fcc5f7846c825f11bc088c111025e00340048001003639a41af94ff039e37bc08581e110e904be6308111875202e40068009000208040728da707721fc43bc80992856038c0c182ab0a0205149109508821b181403840e580360034004800101ca4a146ca40e5801a002400d859b0402221404c9365077207a43f487eb0b0602ae3c2874f03860014a8c40958a8e147a00dc01b01560254000801b0156003469491b706ca003400480330156006c6a195d31a5203949038bb70c9234ec9a787ef09fa235437187e9208a041c28383511a7a46bc1e981e506e2117c21686b11a16234425e8f7481cb00cc055801b1a860034ae980090baa33da055c00d0002006c0558e6f18c2003400480010036) (ReplayFast.packedGroup 6 0xd406b80010036020c02980030066316c71c8e5506ae40e4063945907e6393c06681290185025600d80830012035c0018033012a113c00080ed006a0eb408f83572072402cab783f31b9603341cc83b7024a04a43f790012c4635f43cb81e90bce03cc38482fd294e12e410781cb041a060c0c9411f800600cc00d800901ae020c00080ed1b5a3acc1c583bd076d03b671c956f1b1d006e0048159204e000c01980d701da000408f801b294903b6041800900a6000c0198001006a58140918357008a40e406480ec824736b465281de823f00240298003023e000400183a90106014c01980bf994a039475540958106002402980030066000404a956f018e370a04ac083000600cc0048dad038e3aaa041c1230106074c0b880090006014c04a80c7074a402c01d8357207212dc34a8fab15ee15d40ad80bf226d020e09183cb02e2002406b800300a602540638123074a402c296803b06ae032472583990105048e004800300a602540638171096e048c1d2900b0a5a00ec1ab903926d60ee45a987e926f23f5480080d5081a0bfc0974171801202540acc00300a6047a097d6470675048e00480952ade035c0018053018e36249b583a5201614b41ab83b90fce1fcc08f8d8b096e0e645a993790695047e01d835720720324022960501db1024af740c780760d5c064837881730b6443d4095801200d404a80ed018e000402980b919320ee43f490f727360dfa05cc09501da074c00080b9023e0f0464e411f80060eb402980e48173000c1d680ed012a000421d80b9203a0ee409a87e9105230c205cc09501da074c0298003205e02e2076c0ed07960252076c00301ae00041d68c4900a638cc072c121042d025604a80e50716002400183bd0771039606b80950002000c01981cf01ca0d142c180ed023e36a40c38399111d047e004800101da0d6c01a81ad00ca000c27183ad17e6014cb028ffb01ce498c18f40fd875a04d41b1920281db025400080e5068a160c5f881cf17da36ac1dc87e90fde3f543cb8f2520d20be40c584d30d6a03b46d484b7274e0c5c49786210e8e094a076c7e90f0a41143f8858317e22fb4a3782ab1ae610a4216876b2c1e049c1ea88c7053a0f740a792a281cb000c04a8001039e2fcc02983b90fd23f5405c83611b5102e61c3863b1e3a15ec85593ec812b002406b8053000602540008c4903bd025606b80fc8107173c00f912a80e70534145400d91461dc2001c003238e035c0398003010600040068e3b1d760ee43f490f713a64e6c7024083801a002403980030002071c6d74073800201cc8e3800280e7002400180d7001a01cc71c83b9038e1fa42578dac80e7000c03981c7001101ce001833d01ae0034004805300e6020c84483eb09ea53ec0e581d30242398c0698bf3227a51b41a140839b0a0744a7d40738bf6000a027c0b90975003600492810007000c0068083000600340278001001201cc97b8da680e7002404b85311c65013e000800d0006002404b8e331d56013c03980ab1d5101ce9868008809f000c0048097001a38cc2988da6801b0004004804f25ee000c004800d012e38ec98f8dae809f000400680030012025c71d8ebb018e18746d7400d8002000c004800d012e0e6c1da87e921ee1f9c9a280070f1a03e49388ddf07d238d200dc1d10f1a38e2006c0030012006c97b800c8037002430e839b0012025c6c28dad07721fa43f78fd50f0a13f400d80ab1b55006e191853b02ed00365f98218800703b400180d7001a006c7728edd012a013a001c0ed00e6035c006801b04a254bc9a283b100061fa404a90450ece01c407295c72ad60ba41e995a11c3d03960e68e5480e703b400d800900e655bc6eb4073801a035c00d80092ade02540278dca801b035c00d8009001a03940398ee51b8614c472740738036035c0728073023e4c7c730411f801201cc1cd83570746402c08f94812a5e072c9dd411f8736002428081ad02ce072ca97407380e60396004835700760e8c1a6840300a603240724073801200341d1900b0a1a035c00d8dd71b1e0e6c03940eda3720022072c3890406151206bc097001102fe01d835722e9006e00d859b00120d5c01d80c9012e55bc5e1850d017e037404a83b500e2097c06b8e570472394206bc009012e0ed43f490f70b3601c438484b90fde13f47ea80530afa0d042ec83d11c9607a421694a5035e40046f281cb09a215b205fc009012e55bc00d80bf0736364472881d10012025cab790911b2102fe00480972ade006c05f80d71b124d3c3f4946f17a2378a06bc57d00120d5c5e1850d012e55bc01d934f0fd21fbc87b84fd0bb207a463380e1024a035c00f912681af13bc6b740bf8012025cab7801b1b2239440e88009012e55bca978d9081731c24038409580120d5c5e1801d00761854a82854b054a019200dc01b00120d5c98b884680e758d49a7401b839e006c1cd8009040201cc848812f07d23862039c01b28de0e6c0048053001a073c6e2836b06d20d5c6bf810b1a961d943c1961910761e5c79284d1039e00ec064900f00e640040f494d1254501ce092925b28a6026ca6a401b8b06073c004800d0746402c286803b06ae0ed4a2887e90fde134487b90451faa1e1427e833b0b4e57b400d961717a201b40b9800703d21f6c07084551c31006e1e988c91b89)) (q (ReplayFast.packedGroup 6 0x470741598002382209ec0011c0d04be0008e10825700046864123800237fa08fc0011bc103ee0008e4281f3000476540f7800232f2079c001198503c60008ea281db000474e40dd800234e206bc0011d3d03360008da48193000474d40c7800238c205fc001192902d60008ea4815700046a3409580023542043c0011a35020e0008bbc80a700046cb403b8002361a004c0011b6d001e0008bfa800b04ac5c24003874610ec1c240018012000453480048003001c0008003007600140198009012e009ca4e95171ca100ee0008009012e000c01d940d000a00cc06e80868077002404b80050002000c0138c9f045a5b0c26884d48007002404b80350002019c00380050066000c6468e2d07721fa487b81cd00da04246fd82b100750006003800500a600cc0018009012a020c00081bf260637141dc87e9208a10149d08d7e8107001401980010012025c04a80ab074e020c05a884700b601640f181212cd102d609e800481570024003800500664c0c6d74095800e0014019800301563682003c095016a009ca508006816b02541898009000e08041cd800500a600cc0018001017e4c0c05a934f0fd21fbc3f387c509fa078c202946d0b1257b43ed850d018e35dc6b983d9273a2f0c193805b09a22372063c009000a078ca36803500a600cc001842d2b820d146df83a7273a2f0c1a9805b00b2100c46e815f28ca3d6c88140bf800e080404a800100124c0c05a8005071a0e6c134842503c61b7c09081a309020b2439b822c816b575c5f9409d824255fa04ac0950a62001a04ac0ab000e080404a800100120e6c00280530066000c6cc8beb077236543f487ef208a13f40f195ed0a1a2f0c202946d1ae24e74b07805b00b20f4cb1380b6812b001496a800704020004002838d00120e6c0018beb0772365401a87ef0fce0e9c27e87f32bda14345e1835307e602546cd8fab024257c46b8844102fe3cac8948100812b00140f183a70012014c0198203080651940b395af00b64e72003c39b000e0254013825a812b001c004930301ae02540038313000a00cc0048d89269e0f643f487e7208a583c9388d6f07d2362a04ac007073602540438005071a001c18980d707362f8c9a787e90b121f6c21280011b0a0e9c1c285930b22088420e408781e20012003c00301ae0e6c00280330012021c712934f0fd21f9c0558d83268a001c93880f91c4e0fa46ee40878012000c06b8035188a00141c681e30dbe04840d182b105920b1c116841d0e6e1ab42404083800a014c0198161010d010e04e80b48077001402980030012043cab38c790809001600486a1000900e673181210685004e08980f6800b000c00280130156367c01c931f1d0900e600280030156367c009800904020004737803b19120ee43f490f7056222143238df88027000c00288770011001600286a10011001681380130086002401a800300020f1c041800900a6000c00083c703a601b40839441000a0ee43f48fd50f0a3c947c18173271e134435881e9053600e480040838002074c00183b90fd243dc9cd94a51bde0ac4041403985860b1c17280390ec5010e00480430076004caeb80030012025c03383b90fd243dc7e294a500da3894084828880870004001827f0011004e05580090d42004c02180030012366c1cc80d71b060edc00087ef1b2a13f49b583591b42594c5e1401380121a8400940abacea0022009c0430006002405f820100a6004c000846f01260f1c07d8615238a1cac9bf911106ba03640d481a48027002405f82010086000c6ce8d9b07720e640098d99096e109c0638d710b06548c21e948b1129004e0048003017e08040008d95007636741dc87e70fde1e5c3f487850086366c1cc8be917d602ac0c5945109a6136400982b11ae1004e2c187f32b7e57c4009831707f64a8c9c781eb053902fe0218003001202fc23780d71c4e389425b81e10126225403b89ed020e4e9c2cf8514817f000c00480971b05010e06b8043017e021400480530006032401a83ab019a00041e380ed04e64aa49458093206e37bc96381250216068402f83b901b65c2a076c003000200246ca936b06b236845e1839b2c6d033606483ab0012014c24380031b06311444482732552024c6ee8e21258e10b418a81a12bfe38b4888927c819300240018d99000209cc73440c383c20fda05fc0d7010a035c02183ab000600041e38009006a014c1dc87f10ef202fc9548093206e4b1c09282f701b605140838788817f02fc06183b9000636743cf80c780061fa48228fd5000236545f487ef0f2e1e143f8810b085a583c1ea83db08523f1409281270316160c792876b2002134c14e81e9029e070a061c009000659d46c140bf8012000cb3a8d988107000c122404388de035c04280d70106014c001800917d6360c0008d9500760ee43f48fd51e4a1344b0281210ec606a40cc964f24b6010a055c003039e360a041c083012b41e4004408381ae000c0048083067e025429d82592b7636840c08d828107035c041409581ae000c04a80851b41025604280031b0602ac6ce4083800600040428d948037048407b4003812a000c98f80c28007000c019801b001200d40418053017e0d5c81c80c9018e51641f98edd07320edc3f387f32be2173c70b40bf800600cc1d680010106014c05f40c38012) (ReplayFast.packedGroup 6 0xfe405a4027804e01346c9808518c20712026c2ad041e0444026812d010a144c0e2412d809a0444156820f068d01360888229043a062404c80ab01c6008c0268085042e07140e990610ebe1d6c41d874f2426445487d84d1019208341338ef906aa4ffc09891a10675013615682190156038c10e81c5009a041c19241118452087409e812d055a0864088821d027a04241148189038a050c0bc820482874e1c3af878b006a0ab40c4820f0daa07347979305029a0a6c0f180211732057c04f83028223087409e8109045202ac0718111025b085c0e983b72735044605582ad0432013610e81c5270e482c3ad84d10e9e04b402640278222009c0428239048205ec08f81132d6e08844f18513028505ee630803b028610b4085822b03a23cf403683d30eae2ee406383570676134472c41438076021c011824c8223009c088803505f605ec30e8143054a0ba408781d303160584a3784b70379062e08782e903a601b43ae8f3b0ebe1e5c41d828905e2576cb0786b90d6a0f4c1ea83b30c2a0b74792818b09a2134c19d86210e8e093c500805900b64fc20a1c027022205ec30e82fb006a050ca3784b706de073c0de810f000e144a0dec28b0142044c54b8aa70aea1854289815b06b61c1a0a1c61d06a206f40e7813706a209a421681ef05520a440e7857d076a050c1ab801d1786202c40b8d4b07e614349b6845d2c1e1e0c40081c109ae175c35a881d0d32054405c41bd86a20bac13f828d02e207347c9878d085a07bc3af87570eba3cf43c581c11e760f541ed8f2f053e576c0a8923a82f7009c0888035010a075c0d0857d039e07bc0bd817328de0a2c25b81bf029a0e8421396670fca1e3418a898300a6071c139861482f70684085817b037359d4029417b839a04de0dc806c822304446308027013206f4a378113096e29844e4810f051a0a9413e81f30afa038c0f783d7026e27cc06693fb02f506f604c802706a206f414682a504fa073c1da80e302863be43bb9246837b06f40c982e901c6008c99281d306c61d6c092874f1df2445407841bd84c606f412a426381c6008c992875f0eb61d743a78775222a05140928ef904a607440a14111804e02140eb81a1030a04740e781ef17c2320c0f0814306ea202c088817329fe4cb425b808115cd044608587d3152e2a640d787370221061604c83bb00a5009e0138221045608640c2424d8076043c043809901c64c943ad875d0e9e1dd488a83b8830b364c01d810f04720c4c1ec8b2d023e51bc0c283a10b124a1a09bc0990499009e6c98263004e0efc1318027026e096c10c4137a3ca08648dc80bf01e6073492f878c804f00d43218d93004e0a94003805307b216240f1834714d209a41a8842d257a0d844039487072a0e7c1d087c7024a03340f9832728c613440b2816700b65202013c10f026e068401383d9165a0d240b0946f032d04de1de810f006a190c1a3951702e607bc0e68f930f1a04dc0d7875705ea1b540e0829b17310ef60d295d724ca02fa131cd9301320ef413183bf800e0862131cd9301320ef40f1821904ea098c16c80eb01c607344d743bd9b260eec13e805301c60f6401291590f9a06d43aa83f32a7655240668029074e05f21ddc10f2a2e079401180e3264a1d6c3ae874f0eea44540a29307038d0ee6063930702890ede3af814303110c9605580230312078c19287cb0f9a1e2c3b08b9c876b15f413480cd039e10b418a839f02861eaa1d9c35b2a7d0ec601981d6875f0a347a080088753524caf543a5ada60e5c05e410d8e1204321d1c1bf07f2071a1cdc6292d090306060880a8733202c41d917687231adc2d1438f83c659a21c0c1d30b0d0dfe087836286f3042c3e98f9920950dc63ca820a86df0b0c289436b86ee165c2ca915521090da60e8941c86c73e740364101820204142ae87a086c30c4c96843518216043c134434f81c6420a1a6d6bf08a242621a5c16d291209d413180ea869346448c940618b9a018203cd67100f10d1e10c8404843f0c2c10f4213862a084a1a2c03307e10afe0f182be86870e7496743179ea20c5a02bc48700ad01f61c3807c86831124a16424984921bea18fc3ab063d0cf632086e086573e9c37f86a708f50ca628183ef29cd0016372800485830e241604317a9f202ea000c0012b610c46000856285ff000441542fb80022f9a17cc001186d0bde0008c3285e3000466842eb80023322174c0011dad0b760008ed485b7000466042d980022efa169c00118710b0e0008cca855b000465942ab80022fda154c00117e90a960008dba852300045fc428d800236e2144c001199909fe0008cc484fb000467c4269800235d2132c0011b79097e0008cd684b700046694259800232ea12bc0011da509560008d4c84a70004750425180023b32122c0011db109060008e4484730004711422b8002391a114c0011c7d08860008c4c843b00046d9421780023b12107c001196108360008ec2840b000476441f780023b020f9c0011b6907b60008ed083d700046a441e5800234aa0efc00118dd075e0008e7a838f000473341c5800239d20dfc0011ced06be0008e7e8357000473c41a5800231c20d0c0011cf9065e0008ece832700046a7418980023b1a0c3c0011db506160008e4083030004705417780022e5a0b9c0011be105c60008e0c82c3)))) (q (q (ReplayFast.packedGroup 6 0xcdc1ad93ed04d63e541378849006a0eb40fe88870bfa0e0c263847b0d9e144203ec38729c20cdc1ad93ed01ba09ac7ca8035012e08b403e81fd110e17d203ec387066e0d6cb168097045a0274a70803527da03741028411065629ec02c8b5b185e01f43949139016a04bc0f681071025027601a93ed070e538406e8205013a12ea102c3ab2c0a10ec80b813926d212c4263840f0c6a46bc2cc409d870e538419b835b27da03741358f951092025c38486d70966081417782f3040e009c1d6809d0bf9084606681f3102609a2107c25304a2204c0b8420784de436a102c38709660374384826f066e0d6c4248097006a538c86d802683d700840cec153049103761c3833706b6025c0ce80dd03d608b4102813502fe01c2102c19d01ba0e1c0f593ed29c2212409d83ab08760e1426382051c922a8412f91e3292508160ce813b08760e1cb1f41eb8dae54dc672813a81bb0e1c232833706b6538404b87092c5a03740f582050cf603ea102c387066e0d6c9f684d129c22124102867b05ba03cc06b820721b6095a103c12503a6484c419883d0fe61d8424c939b01f204d40c0420589a200cc102867b04ad081633d8f25107a1d849cd89d3030107ae1c394e1066e0d6c384962d012e08b45b680970e1208b45be8e4916ee105c24240dd812e1c24116831101ba2df45a08b6d1c923ca45bb8417151506761c394e103d6319c0ce8e63081d06761d5843b070a4ce425884b30bde067438041eb870e0cdc1ad94e1006a10440f5820514f601640458121227108169e7962c83d707ac1c394db066d07ae25d86d7006a022c090837a823f0374084811f05fa04ba06ec03b05fa099205cc1610366048a055c7a32649020e0088196801f0724007825503ca021443081db04f9003e0078c6104f9003e002803304aa0744055800f000a020c019825503d6109c05c8125096e043c06e836300da3cf420b87570eba1fcc3ba8f3b092a051c22e94970dc60bd435880950c121cfa06ec10f024a019c02083ad01325074617836307a64a9c96940b980ce3be480081f90131020e019825503d6109c06e8315073a43443ab8083104a09f2041c0dd03d60e740198255062a109c95688110686049486888330b060e2c8248087039e3c948bb84d1012a043419c4055873a0fe421387570eba1fcca768f3b068612442bf85812326525c22e82df01724d8a007c00505b22e6c055805518c20814888800f03f218240a5947b060a1b44264823d06d6154429a400fa58e51bc095842d04fa0844019825505b2020c5cd808703a64e6ca0e875f0eae0f4c1ea83db0f16081c0f4926304f20704951800f029e05447e081270539081e1d5808f011a049400a92d306c5081604c82d9173607e4304814b157613241bb859706d6455419b854f05720d9202ac03304aa02ac04a820504fa53fc09587d3101620ec2c180551f72021a102c0ab012a00cc12a820528de04aa102c6b72bb6599440541c9806600120dec6390c4e13cc3ea419d888a1a941c2418b83a209020c4c38d0242107436f964c804f18540384005804e00140ed8189031606cc06441938866084a0c5c2ad0312062c00882170432025c02090f90825062e15681890316004410c8216831704f404b80ab043a008c0e2810900d2482c3ad84d12a15001601381db000904fe17481b304a50016013800502d204fc0968023264a1d6c3a7911502f703c4008825282d30a3400882a4827f009c1d38041000a043c0889325069e038c3af875d05ea1e2c3ba8145024a04fc800821b03d205a40bd82e903a259ec145417b851616240a681c9053629220b4c111264a1d7479d875f0f1605ec17481612bb6160c0b4417b802205c4aed858902d31ac40af81692835044604b82550022064a002c00502f204b4087908b00464c943ad874f222a071c05f875d1e76080412580970652115c1e983e70692116c8fb8ad5028500161d38111012e05ec152827d28de12dc0f984270742044c2c4818b0712506410f826506224574002418b8316014a0bdd5d70222025c0ce8193021e51bc0f58589084e0e841b0817a833b0444011810f01c64c943ae8775028a049409f927b1ee210943e895d883170c4ca54915882f30a940d980cc825b025c0ce41118402092c04b8111075605e4152800704fa09a41a880e3036610b406692cd00a60e24a0c827b15be0a0c09682c10622457455480b1150904b6100824b185a126c0964179812e043c0bc818b033b064c0d980dc8317008c992875b0eba422c3a78f3b222a048c0e3846b2c1d05e608780972bae05e4095842d275605ee10c81e482f3575c08781110756080412581dd02f24c94071875d21161dd40b9814504f6049493d8c5e82f3008caeb810f07560804125842d264a038c1a79439285e1d7c3ab875d05ea1ac43c587650eea3cec0a2960f024a0f4c8008adf03d206842c4941b053606748cb412d827e317a088c097096e0004088800704fa0d44966821900a504460008097021e04440c981eb03660e8406e83a70b120d8415f81e4822304b40a1951d0222048a0a1c197036603b2096c10f00464c8c3ae87751fe6422c1d3927b200207a409682bf037d04b601193230eba1dd43af878b0eae00042cd834900ae50bc1ed834f25660b340b08589040d04469928f9b2565013621b8aa503da) (q (ReplayFast.packedGroup 6 0x6ac0028605039e2a6203bc00503c201dc0e481d7040200340e78a99152218143be96bd01750376021805301ba481c0eb40dd81a60714060c6b701821f4a069c04301a311bc02940c38086014c085846f038901be03781d6808756840b981090085024e0e883b08087010c0df800d03ca008c034875d0eea1d5c3b295a1091605ca021c06f03ae00340f280430472008c0338069002206840e8875f1076030c04981c68187075c2c181f9034a2ffcb539625063e42acb4a4093801a43bc0f24079aa360382039c3a703b20e3410194652b7a0c62037c0450391010e0e6804280bf082c1d881ef0341010e02f800d03ca0ec40d0806f0eb61d3c3af878b0046010c797405f80ce00340f2806f0eb61d3c10080990046017c9b29115038d017e00681e500de1d6c3a7875f0f16008c0f492a10087002c021405d826e0682021d0d303c9003604b8035001a030c0218033075a1a8417d81d7034a077c11c805303a60174036875f0eae1d743cb878b0eea017c0b9859d035e01cc0e2842d283a0f6c1ea8079024a049c78581e903824a840a6814f02a2146414e827924c501f60e9806d0ebe1e2c950814d10763c945328f4680f3010c01986a1001a075c01a83ad012e08e4061805303a60174036875f0f2e1d743ba859d035e01cc0e2805f02e610b43ab876506c60fd407a4073808600cc350800d012e08e4061805303ae017402f817303a601b43ab8765034a0bec01a812109be034c9e7926309663c2c0df81252466418c1b1405f801a010c01986a10186014c04b823903ae017402f803503a601b43af878b254207a4785812506c6036ca44405f806a01ca02ec0c3001a010c01986a100a6069401a810f0212071402ac2b102e5010e0068097000a010c11c86a1008b05fc0c44043ab420034021804503120012022c1cd0d42075c0d08173021204da021c0c3001a014c350800502fe030c006805303121a82006c035001a024ca3095611ebe056c0ae85a900bd00361d991af00fa025c006820d01f6095c00481d3021e01b43af883b2c8e0ecc00680f3109251a401a820701ee0b6c03e820d0012025c08785cd235e095c07d81d300da0cec1ab80d700aa011407c400d801a134419d908506ee081c1d9946910920174003809d008501761d98207001a134419d908506ee027402e835706ea0eb42e691af012e043c03c86730cca19bc9e182c302ee02fc11081d10f1a07a402a8f4704b2150c29f901d010228fa04ec357075a00d4a7181fd185e0bcc02d858b0bf901e600684d128d22124021405d801a134419d8357040e51a403e8849006a0ab406495a1027a042440981f7008b5814021d64f033a058a006d1af00fa212404b800d043a08a415682171e4a20f43b0939b0a2604f2006d1af012e01e40068241021e0892006c079235e081c09c800d008651a4424803501a2043c022820f2c0a593c02e80b7014602749f840d181ba01e68d782070272003402194691092025c01a803b051a05d47928583008a20e441e826906a23cec216821108ba1dacb0286b10536593c02e81b727e24a3c05b4045a35e081c0228139012e0ecc116800d00860eb4a34807d109200d43dd922d2c9e034425b8411068207ac0a2871d0e2e1bc403c4145a45a0d040f5964f27de05120f5c50906620c6a0a2c341245a0084af1815304ee0514393868120e218fc15386ae828b578c184946681a300d43dd964f012e08b437a96b101c23dd402c92630e62571414c40458086081c1d683b3235e51a44248097006a051438480712c0a1bd40688b73008a54f4b27854081a305148d780970e1201c4006804306ee0e0c842946f006a081cb0283ad235e01f4424805d016e026c06880a3243e027409282c3000e0b4c0e88fc080bb0eb401a80db00b20174888808b24fa0494161800703a20d441b141758076073c1464145801a010c10383ad076646bc03e8097097a05140388b790a120cc47a6833d074a58e427b85972b95051603e84bd040e212401a9605104205141bb85972456028c0f5414580fa003425e820710422124a3480352c0a593c0a285411092081c0068145210a0dd403e84bd104251a401a96052c9e010c1d683b302ea18a4207921f27de13a42fb8ae10102088a0bac3b30d0a11c20a2c50909ea0cc415040458e120c84038400d866e0ddc19d8043040e0eb41d991af28d2212404b8035008a08b40068139028a3c2c0ba85fd0822221c378813b0682454a0a2d1af040e51a409c80351092403c9314139812e0b0c110800701bb3c9478b878c801b025c1d9822d067613d419b837706ea081c1d68849006a19cc14388c51f4a4de42f2806501a209ac78580db23c60284953812522a651b425581cb0e5a1abc14d835106c605140068268808b00d410284f5075a21245b9953d072e593c56b8f03118a3c2c05192a70df2454a021c207075a0ecc8d7946900fa212401a801d29c2402c1ab95d7008a0ddc19d80430e9657ba021c52d008a00d49bc8f0b2b9a575c01a95ef024a025c01a813905ca3eac34a85cb02b6019406d8043048200ec0e880dc840f01f400242059722196453e8064825f043c02a878c81bb025c114837f00750276198801922a501f6a348387066e0d6ca7093ed1092025c01a80dd04de0814208809d00fa1c2409780270da613c2097c38729c2) (ReplayFast.packedGroup 6 0xf4c04b80330d4200841f583e707de00dcb02946f008a013c1148217027a4e6c084875f10761e2c028801922aa578c798803880a300341f580350c860cd4197900f00a20194058876280a3025c11481830332014418f404f801a00cc350802107de00d432183e707a60fac02290712c0a0eb408794a5283a1d7c3ae8425085a1e2c79d838502e2117c19a804d8d62024c04f964f27dd011615682d3085a507201bc00f001a00cc350802107d60f9c25b801d08160fbc03380350c86025c01b81ad06b63fec08685012006138c383806503361a24289915501ce02c42bb8f8b0bca538c1728b31023e013201bc00f001a00cc350802107d60f9c25b801d08160fbc1d68067006a190c04b8037155e0494022900f0d164ef406d80e7015a1974462815306fe0ab4838926704ed011601a83ad011a003401986a100420fbc1f386430666016402d948927de2314af1804504de41c404e4045812e2abc00680330d4200841f783e707d60eb401a86430276098413a868b20e2455402286f10bf900de007800d00661a8401083e707d612dc00e840b07de0eb404b81fd009e0cbc19980370e124574116833d017a13da01bc1fd03f607a41d68033001a0f4c04b80710bce178c1c28425006e06a407480b3020e3cf4114807d042d00de3458037010227fc51a8a31145e14f49a84037806a022c01b80591f165224886404f83fa003401986a100420f9c20583eb096e0fbc2e68067006a190c04b900f0d16011438480710bce286c5ba8081006e498c15682c302ee0884021812f04b10116116830f00c5007600683e7075a00d4805801d0d2a103477e80d5226e02440ab85e71601003e0078b9b05b2011412a804f16de09f408883ad10c2039401040558c0e07e427181a72d1e0c1c180831e809f021c027809505fa011412a805d04fa074c04c80850042003c02a806d0ebe1d743cb87752aaa50fc0a381e901b60494044812107d654aa027c04500ba026400780850042013c1f593e6809f1b5c0428021070e04841f59089223e274c9e790e12aa6013c77c836480ab017413e8045010a0084007810900a90176237800e809f157c027404580ba0114007405d801e0b645cd805f00d6078c02e406b801e0df406f405f87a60b645cd800f21b6134402f80211b26021c13e81cd0659017e0078b9b05b20774019812d074e01760de834d1cc61414330405593a604aa021d5d7017d00e632185830b4a3e0c26886b127de024a001c38d006a190c1d395d728fe000c3308525108d0086029800501a200840f28039204600840f28039264a071402183ed07ca014c0d0805500ba071a02ac1cb034a2ffc1d3806a807300840f28053008606945ff875b0e9e015401c81cb00be071c1d3800507ca0fb4035c06b02aa19840e881d680d7057c0b293bb05262f0a02fc02103ca1d6c3a780550072014c0d0805d8366073411c405580460694087810900ee071201cc055007208e202ac02100ce014c100809900aa2704090800480ab078c02e81d68073019c02981a1008606945ff81b30022071c0eb83a7000a0f941f681bd0cc10086029804300d609b4135825d012e08e401a81a1039a16240f780390ebe1e5c3c581c3029a0a2c010865d02e602bc084805d03ae017c0c1838e807306945ff878d038a0fb402a81d703c606f401c406b812e08e401a81a1034a07340f7806b0ebe1e340e28121056201540b981d70212078ca3681ff152501ae04b8239034206940f78589039a00d45ff878b0386053414580210cba05cc057809f0212593c02e838f03ad014e02981b900a6025c11c83b100860f4c0e9806b038a06540df806f085a51bc0b9406f812e08e41c083b080d7014c04b8239006a0ec402a806b0ebd01560d2939b00a901ae1d8858317fe069402183e507da41c402980970472074c0338035075a1e2c03595e3004218fc884814d070a4e3c950847508e60a6c0f4809324a21abc3758aae80d720ec5ff81a5012e08e41d881d3006a026c057809f014205cc9cd87570eca55ac0df96052c9e42ac3b140538762010c0d28bff03ca01bc237805303a2008c035875f0eb61d743c5874f0eea01e403f817302420f941f6907101c6427c88a81bf038e18ec0208473012602b452689ab03aa0262049d5e3004218fc0a687f5036d01fe7f9903280f311bc0298023034a042403bc1732a360ac2037c3b100860714037810f0216014c0b981e118f61f6464194ff29120dd411c84b71ef23dc40e78aff00fe03141d1406f808601bc03b81db038a0ec42c183d30472073c03c81af07324a6a03cc239038a05cc1e980790e9a4114b07407983ca0ec40e781e101c643ec08e8883035501de0e2806f02e610b41d8804307a60da4029406f838a07941d8804307a601bc0fc87d900a620940498023032a1d6c0df874f00f101be0e28239030a0ec40e7811703c253fc25b8a968087010c02980bb047201bc06181cf00ed030e08e818303c2445a03bc077037e02ecad08173025208e403780d3038a0de40d7810b01860d140d083a10afa45243c981ef0471030e03b80bb2b4205cc06981c5021606fc0218053023a04a400681e115222a3483980ca8177010c0ed805280ef010c029807703b608e203bc04300a653fc08e81730186034c0218053001a079406e81af0392075c0f08077031a))) (q (q (ReplayFast.packedGroup 6 0x9a400382a5012e01440f9804907421b9430692db102e13f4a08850d03ba2f0c002931306cd014601982011b2605e4003824b000a0e344488451248a01ca024c70900ad00561c681ba80271f6402c801500660a3403080490012008426d858300b6099400783af0f9620ec1c8821d02361104100824b03f20eb40038051251a5b8c009406180b2001c0b64015802a01765b7800480af07cc25d805680b3016402e811b2b320182031c46d0041017602d946f00b212e408980630066012404b8365153e01741a5802080bb218402e406380b207e4019804900b6025c02080e100c612e4089806500420d9c430805d153d019604b834a80c7016408d81f900820384030c05b097600cc024809713a60c5c010836710c2095c88d824480b3019c00ac04900b6001408d801500c6184c03580590976018416e867b062e2df2031c005002a016c165404980c601dc02480650c1a003c00a8143023201bc0bd406580ee0124036806300b6003c00a84bb0286046402b806500df54740b4406d80b601bc0c3406b80b601ac0c3404980820e9c03b802d00c6016c100824b001e005425d8119009227649ff835306aa14942958559004201b4382807900f605bc0b48861022a0f941f6962f048a18fc5a180e3051e01d203dc02d0402092c23b8473052d01e600a805b097600b4100824b06820ea2024c063002a012416b927a809300547d58077005a018c100824b00fa07d4558807b0092103477d807f0102021c07f8079055e08fa043c11500c501fe220807f020901262208131009201fe15a8f7a80fb00541d38077005a08041258051234242f4031407b80b6005425d95ea80f30acc802407780b607e430380770082149c80082811e9617d203bc06324a201f430381f900b6018c220801500ee01e444f800f055e12ec394807a80fb181c0fc83ad00b6018c220801500ee01e42fc83770bea0dcc100824b0cae156c83880a90236401472982b3046d01e67c886c1217501de00a81f90c0e0eb4031805b00f200540318077101d01ee0f682652a3a02d203cc3770bf23e44928407780b612ea031c015000a01dc031820104960eb40fc860706e6014403c85f50a520c1c100824b060209da03cc201049607e43038373075a0144019805b05ce3bec05e83930476089c280816680ef0804125807b000901be0d980b48033008c00c406d8402092c12e81f5046901ae008824480cb016c05a805702f5018e02d84b90402092c04b8005075a07e4303837300a2018c032937515050196071800e80c7080412580050c0e07e41b983ad00a200cc02d84b9012e018c303853b16fa4d445944063ac721ca41cd93590d3a10349fd86e10cbe29ea02fc3ad0de2165c2fc405b80be016c00283ad03f20054100824b0c120dcc028830b0b9a12dc3848b3916360b4404b820100c607c43c787b902823fd4541827901d5018e04b816b15ba3fbc0a08a8280bf017c00a805b000a182425b8ab680bf016c09980050402092c30481f906e60eb402881d52dc65a6202ec10f042d013e106804f0011016e02e89d30042016c22080150402092c04b8b6f02361b5c0b49033251a20c4430813126860b0c09f894f0c2231b402083a70d0609dc295810280bb183c01f824280b7274c04b8015113e0804125860903f20dcc1d680510042016c00780e3217a003c0f9802507a646840da83f9091a033202dc0210402092c30481f906e60eb40288033002a025c007886104a254741298041058a031202cc08304a1012e025825680a3098413681310951012e00882dc809304c4052403f808606cc437825a805b010c0d9825a8053011c0074015888e04d41d580972b32014400a8041007a041400281f901fa3ef40148365005a181c01f82ed00b100fe2fc85f506ee153c8424029ab32014401e8041088e001407e840f0c7218a47de83ab026a07e404790490066005450e8107007e00a480e824700ba14d40a584bd0d0a2154254804904ca446c0044049800a07e40a58685001e0eac011806900b61d6c010874f066e012c02483770306036c2fb823305310176acc80050c0e0144223813503f2005408282a300b1016e4308fbf07b2085a02cc135088e0eac80e8247033e0402028c0e103f20012016c09700820d7a015c1d30d55002e0e8802321a6428c005802d0056063c9c781c305aa1e42027c10f015500e60e681ef0071013696f9324808b041c8168350807312bc1b84037a9de0b7201ac04502e90076020817c80332034ae3400f801e00341e98035012e190c00c8039006e00cc35080210c3a0fac1f383ef000e00ec146821d0a2609a41a8960f101620ec3c5801d2c0a160c32185a520d21344026401d801a00cc350802107d612dc00e8210806f00d40068097000a0fac83c8021000e1a8436f83e507da048432181e30faa068c01b82c90e6e583201cc0350c86025c00681cb0072001499983eb000e0084350834d034600dcb068737032100e604b80330d42008430e81748033003c04b800d003200e41f58005006601160e6818a8073072c04b80210d4200cc00281210dbe0e34b558a69058e0b24170830f21c22ea401c81a30e6e00da01cc67304b6575c02180f304b20d745a64037871a1b7c0908f2b090210fc1fe4019801e00341e98019000a0fac7dd80208033003c01a8643001a) (ReplayFast.packedGroup 6 0x8c00880491df24d940308709004e017c06c85e700b60d4ca1b81130ff1002e0048023000e0324076800f264a00643ab875d07a61d943ba95a10916048a004c0110012002c0128007019a003c023818d00924d940f490a5006a0a12012c1c90047008c015803f00a6001c01280128057001c0118013250200440248023000e004c1d38041185e3be4021802a8047003c02380231fee003c003802301ae063400880cd038e014c019803901e1008e008800f008e01240118011001e011c02483a7008230bc77c80070086014c010802b90960a5417140258022003c0238049004700cc8e3836700a9001e0118007001600466c9805318c20082003c01118c200940088023001e011c02480070556087401581c90a020014146836b0b060f5c0f98045258e51bc13480c104ca18140188abb10b25a0405386830612272c15e856a8057003c011800900561f5c152402b801e008c004818d008e012419f911106ca2774071804b13690096008800f008e42d2008c02100a607240108053001e009401192d5002245c40f9401180460aac00380210022014a011c00f008e0cfc011802b0066014c96080208057008c007802f00560084029802d27a6072c36f85ab21ad00b60158021001e00bc94c402b8046003c023806700920cfc84491c703ce1344a3e802d0056017451e402b805600dc174402b90ba00ac12b4023800a003c01180671d7200cc01a401d819a043c06440018002007201ac0010069009e000802680c300040d8405f800201c200fc001003d017600082fe80b30004a27405780022aba02ac00129b9014e000808480a300049ce404b80020c32024c001013100fe000823880770004114402d8002185200dc00103fd004e00080c6801700ec000c0010066002c01680050402092c008c38d11221144536400b801643e4000400b80360044000800b0066004c04b800f03020b741b388470b12064c06b401b802200040058033012e14ec1b3884700c2015a005c01302b2002c0088049037d002e005801180a20002005c097001e1d5c3e780010066065c00580f92b6e253c076400b84b2000401982b70009000602c800100360154033803f00a6020c0bd8861004200141d5843b26d215ec002838700aa006c033801105e20a240078023021201a43ad874f0ebe1e2c10094290016012a029c01b012e01544308053007e016402182010496017c02e846d0191017600080ed03f2006c02a8097001e008c08480690eba3cec021820104961f4c05a931900ba1b441e983652c0d017e00780e3003607e4011803f021201a43ae8775248e400201fc0550036019c00880590002004c0ac816102460eac0fc803f20010166100824b00aa006c0098097001e0cfc430802100b20b4c02b943d08da04f202cc00f0036008c02c405d8c0e07e402f814b0da2148c1bb836b22aa0b3a000c06100aa006c03380130002048c1d38041002205840fc8f0b007f0494009800f0036038c02a886102e60b4c100824b03a20dfc072813c8003000401f80548003004c243800100ba004c02a801b012e2184960817280bb004c02a801b001e21840b9836d05ee0be4011820100c617347a1805d0301018e00980550036019c008816080bb44bc3af875b0f161d3c00540598212493202ac05d000a018c128805900aa075c100824b14a9018e009817100c3006c084800f004610cc84f812908f1017602a81d7002605c402c80410036025c00781f91e16049408480ab042e017412895530866427c3b883eb0ece48dc05b405d80aa075c00d801302e20164084800f03f2010478581250156085c1c382010575016602a8097001e006c100824b0586075c129813f287a11b410b4055801e006c009817128021d6c3a790a303060424b4f920a800300040fb843302790126a00801a807f10d4007401b809200fc0ed80070402092c0b483ad0c0e016402a947b0462039400d4059809200fc0ed828d02d2160c3048265075a07540098269043a1f4c405883b07221344ade4055812e01240ed8169000e08041258063009200fc0ed828d02d2160c303800903aa003c19183af09b61f2c41d85a30d62048400d822f059100fe02a803f00b9015e00980b8807f00fc100824b0639015602482010496004c04b800f000e09a41468057019a05e42c18059004a0084236821d085a084c0f9805506ca535c0fc814b0da21c54143836a80b3015c0bc81f9019a0124146801304d2001c100824b012e003c8b8911503e61d343a890450f8a1dd402a83af06ca0084236821d021610b482c936d2c1e0bd413283d32d1e052c143833a80af01240b481f92002004c04b800f01c6015c02c955309762a0a02cc057012e003c071804902d207e48008041000e080412582090622016425e87df0292031202ccb7d1ea22a0a02bc04902d207e4100824b00ae07cc7b5871480af01240b481f900be0e9c00382010496121c02b84b700b2119c2308af480b301240b481f9090e015c25b805f000e0804125809700b2028c077915327d9016e130923480b3025c024816903f240040099553016d015e04b804902d207e48008013090e554c067800e809308046c9800704960124132805703920e3422c889080af364c0248265006605e404b80050da6014492a894e80a300cc8e38004809300cc6c981790026)) (q (ReplayFast.packedGroup 3 0x26d401993fb291a03c400d879c800700040038011001e011c02480cd13ce00240218005019200741d6908b01560084092850100ae022c0fe8017007a4fda000c00b0042014c4258d930006012477c800b0042014c006838d00660e9c0038043002a01440008271093a224424f840308a208548fb40038016008402987ad0005003600580210392014a001c033000a00240038043001a0d641f683e508a2000a005c0091e8642a4002400980460024003800b01ae004c064804d001d002e005802500460024008946f001e011c02480591df207a4092803500323d2402740198076007c055400b8052002c02083a7004a) (ReplayFast.packedGroup 0 0x1000e003c0718011008e012400980090006079c0e3835f00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46784 : (runProg 6 (evenMask 217) (s46784,get4 s46784 0) p46784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u90 := (R u94 (R u82 (R u74 Z1350 74) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s46784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,(R (R (R Z4834 u8 8) u56 56) u90 90),Z1201,Z1201⟩,⟨Z2196,Z6079,Z2196,Z2196⟩,⟨Z2887,Z7364,Z2887,Z2887⟩⟩,⟨⟨(R u71 Z334 71),(R Z3984 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1398 27),(R Z5037 u48 48),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,Z6556,Z2379,Z2379⟩,⟨Z3091,Z7754,Z3091,Z3091⟩⟩,⟨⟨(R Z666 u69 69),Z4304,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1634 94),(R (R Z5490 u48 48) u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u82 Z2583 82),Z6728,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3259⟩,⟨⟨Z985,(R Z4656 u48 48),Z985,Z985⟩,⟨(R u101 Z1899 101),(R (R Z5849 u48 48) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2708 37),Z6931,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3515⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3776,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1236,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1236,Z1236⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6096,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 Z2929 57),Z7643,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4040 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1470 u30 30),(R Z5152 u36 36),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2418,Z6588,Z2418,Z2418⟩,⟨(R u121 Z3137 121),(R Z7773 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z4408 u56 56),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z5610 u36 36) u48 48) u90 90),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2619,Z6825,Z2619,Z2619⟩,Z3297⟩,⟨⟨Z1025,(R Z4716 u56 56),Z1025,Z1025⟩,⟨(R u37 Z1972 37),Z5966,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2771,Z6999,Z2771,Z2771⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4898 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z6288,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2946,(R Z7662 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),Z4132,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5333 u48 48),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u57 Z2490 57),(R Z6615 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3183 u30 30),(R Z7803 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z783 16),Z4508,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1786 u36 36),(R Z5747 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2656,Z6853,Z2656,Z2656⟩,Z3316⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4753 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6005,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2800,Z7023,Z2800,Z2800⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3861,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1381 91),(R (R Z4981 u36 36) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z6490,Z2356,Z2356⟩,⟨(R u121 Z2980 121),Z7685,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4216 u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1580 91),(R Z5404 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2562,Z6668,Z2562,Z2562⟩,⟨Z3205,Z7837,Z3205,Z3205⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z4568 u36 36),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1867 u104 104),(R (R Z5783 u36 36) u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2686,Z6876,Z2686,Z2686⟩,Z3380⟩,⟨⟨(R u94 (R u82 Z1138 82) 94),(R Z4793 u8 8),(R u94 (R u82 Z1138 82) 94),(R u94 (R u82 Z1138 82) 94)⟩,⟨(R Z2142 u10 10),Z6055,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2834,(R Z7335 u104 104),Z2834,Z2834⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1212,(R (R Z4839 u8 8) u36 36),Z1212,Z1212⟩,⟨Z2214,Z6084,Z2214,Z2214⟩,⟨Z2894,(R Z7372 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4000 u8 8) u90 90),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1402 27),(R Z5041 u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2394,Z6560,Z2394,Z2394⟩,⟨(R Z3101 u108 108),Z7758,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z673 16),Z4328,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1645 94),(R Z5505 u56 56),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u82 Z2587 82),Z6769,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3264⟩,⟨⟨Z1006,(R Z4668 u48 48),Z1006,Z1006⟩,⟨(R u101 Z1937 101),(R Z5853 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6976,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3522⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z1242,(R (R Z4869 u8 8) u48 48),Z1242,Z1242⟩,⟨(R u37 Z2281 37),Z6254,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),Z7648,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),(R Z5175 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2428,Z6595,Z2428,Z2428⟩,⟨(R u121 Z3144 121),Z7783,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4428 u90 90),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5634 u48 48) u56 56) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2627,Z6839,Z2627,Z2627⟩,Z3302⟩,⟨⟨(R u82 Z1029 82),Z4732,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1998 101),Z5983,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7004,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3825,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6460,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R Z7666 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4160,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5341 u90 90),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u121 Z2525 121),(R Z6619 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u94 Z3193 94),(R Z7807 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z4528 u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1799,(R (R Z5757 u36 36) u56 56),Z1799,Z1799⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6858 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3341⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4761 u8 8) u48 48),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z6010,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2804,Z7027,Z2804,Z2804⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3873,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R (R Z4987 u56 56) u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6536,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7735,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4244,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1590 91),(R (R Z5436 u48 48) u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2567 u18 18),Z6692,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3232,Z7844,Z3232,Z3232⟩⟩,⟨⟨Z936,(R Z4584 u36 36),Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R Z5798 u48 48) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2690,Z6881,Z2690,Z2690⟩,Z3446⟩,⟨⟨Z1148,(R Z4802 u8 8),Z1148,Z1148⟩,⟨Z2160,Z6063,Z2160,Z2160⟩,⟨Z2840,Z7340,Z2840,Z2840⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4855 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),Z6088,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2903,(R Z7376 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4016 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2403 u48 48),Z6568,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u57 Z3106 57),Z7762,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4356 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1659,Z5529,Z1659,Z1659⟩,⟨Z2597,Z6774,Z2597,Z2597⟩,Z3277⟩,⟨⟨(R Z1010 u18 18),Z4684,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1941 101),(R Z5870 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2732 101),Z6980,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1246,(R (R Z4884 u8 8) u48 48),Z1246,Z1246⟩,⟨(R u37 Z2290 37),Z6260,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2938 121),(R Z7652 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4095 u48 48),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u94 Z1534 94),(R (R Z5243 u56 56) u90 90),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2434,(R Z6606 u104 104),Z2434,Z2434⟩,⟨Z3158,Z7787,Z3158,Z3158⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4444 u48 48) u90 90),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1750,(R (R Z5710 u36 36) u48 48),Z1750,Z1750⟩,⟨Z2641,Z6844,Z2641,Z2641⟩,Z3307⟩,⟨⟨Z1033,(R (R Z4738 u8 8) u90 90),Z1033,Z1033⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z5991,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2790,Z7008,Z2790,Z2790⟩,Z3591⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4924 u90 90),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2335,Z6472,Z2335,Z2335⟩,⟨(R u57 Z2954 57),Z7676,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1559 27),Z5370,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R Z6623 u104 104),Z2541,Z2541⟩,⟨(R u94 Z3197 94),(R Z7811 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4540 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1815,(R (R Z5769 u36 36) u48 48),Z1815,Z1815⟩,⟨Z2677,(R Z6862 u104 104),Z2677,Z2677⟩,Z3355⟩,⟨⟨(R u21 Z1105 21),(R (R Z4771 u8 8) u90 90),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2112,Z6022,Z2112,Z2112⟩,⟨Z2821,Z7031,Z2821,Z2821⟩,Z3644⟩⟩,⟨⟨⟨Z287,Z3877,Z287,Z287⟩,⟨(R u91 Z1390 91),(R Z5005 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R Z6540 u104 104),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7739,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z628,Z4272,Z628,Z628⟩,⟨(R u91 Z1597 91),Z5461,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6715,Z2573,Z2573⟩,⟨Z3239,Z7851,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z964 91),(R Z4608 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R (R Z5819 u48 48) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2694,Z6922,Z2694,Z2694⟩,Z3470⟩,⟨⟨(R Z1173 u7 7),(R (R Z4816 u8 8) u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2164 u108 108),Z6067,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2850,(R Z7354 u104 104),Z2850,Z2850⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,(R (R Z4859 u8 8) u36 36),Z1232,Z1232⟩,⟨(R u44 Z2233 44),Z6092,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2910 u104 104),Z7386,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4028 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1446 u90 90),(R Z5098 u56 56),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R Z2407 u48 48),Z6580,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u57 Z3118 57),Z7767,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z706,Z4380,Z706,Z706⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5547 u36 36) u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2606,Z6820,Z2606,Z2606⟩,Z3293⟩,⟨⟨(R u82 Z1018 82),Z4704,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1960 37),Z5953,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2748 u85 85),Z6995,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1250,(R (R Z4888 u8 8) u48 48),Z1250,Z1250⟩,⟨Z2299,(R Z6264 u104 104),Z2299,Z2299⟩,⟨(R u121 Z2942 121),Z7657,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z4112,(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R u94 Z1541 94),(R Z5295 u48 48),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6611 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3175,Z7793,Z3175,Z3175⟩⟩,⟨⟨(R u71 Z770 71),(R Z4464 u90 90),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1761 u66 66),(R (R Z5734 u48 48) u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2646,(R Z6848 u104 104),Z2646,Z2646⟩,Z3311⟩,⟨⟨(R u21 Z1044 21),(R (R Z4747 u8 8) u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z5997 u104 104),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2794,(R Z7013 u104 104),Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u27 Z1377 27),(R Z4959 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6482,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z2974 121),Z7681,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4200,Z560,Z560⟩,⟨(R u27 Z1566 27),Z5392,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2552,Z6654,Z2552,Z2552⟩,⟨Z3201,(R Z7816 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u82 Z913 82),(R Z4556 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1854,(R (R Z5773 u36 36) u48 48),Z1854,Z1854⟩,⟨Z2681,Z6872,Z2681,Z2681⟩,Z3373⟩,⟨⟨(R u82 Z1134 82),(R Z4784 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u44 Z2128 44),Z6038,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2829 u56 56),Z7035,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3882,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1394,(R (R Z5017 u36 36) u56 56),Z1394,Z1394⟩,⟨Z2375,Z6548,Z2375,Z2375⟩,⟨(R u44 Z3064 44),(R Z7744 u104 104),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4288 u48 48),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u16 Z1623 16),(R Z5468 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2579,(R Z6723 u104 104),Z2579,Z2579⟩,Z3251⟩,⟨⟨(R u91 Z977 91),(R Z4636 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R (R Z5839 u48 48) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2699,Z6927,Z2699,Z2699⟩,Z3475⟩,⟨⟨(R u71 Z1184 71),(R (R (R Z4828 u8 8) u36 36) u90 90),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2175 44),(R Z6071 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2856,Z7359,Z2856,Z2856⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1202,(R (R Z4835 u8 8) u90 90),Z1202,Z1202⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨Z2889,Z7367,Z2889,Z2889⟩⟩,⟨⟨(R u71 Z335 71),(R Z3988 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1399 27),(R (R Z5038 u48 48) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,Z6557,Z2380,Z2380⟩,⟨Z3096,Z7755,Z3096,Z3096⟩⟩,⟨⟨(R Z669 u69 69),Z4308,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1636 94),(R Z5491 u48 48),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2584,Z6729,Z2584,Z2584⟩,Z3260⟩,⟨⟨Z989,(R (R Z4659 u48 48) u56 56),Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z5850 u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6972,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1237,(R (R Z4865 u8 8) u36 36),Z1237,Z1237⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6098,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u121 Z2930 121),(R Z7644 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4044 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u94 Z1476 94),(R (R Z5153 u36 36) u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2421,Z6590,Z2421,Z2421⟩,⟨(R u121 Z3138 121),(R Z7774 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4412,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1712,(R (R Z5614 u36 36) u90 90),Z1712,Z1712⟩,⟨Z2621,Z6826,Z2621,Z2621⟩,Z3298⟩,⟨⟨(R u82 Z1026 82),(R Z4720 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1995 101),Z5968,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7000,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4899 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z6454,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2947 57),(R Z7663 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4148,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5334,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2511,(R Z6616 u104 104),Z2511,Z2511⟩,⟨Z3187,(R Z7804 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z789 16),(R Z4516 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1787 u36 36),(R Z5748 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,Z6854,Z2662,Z2662⟩,Z3322⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4758 u8 8) u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2086,Z6006,Z2086,Z2086⟩,⟨Z2801,Z7024,Z2801,Z2801⟩,Z3632⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3862,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1382 91),(R Z4982 u90 90),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6491,Z2361,Z2361⟩,⟨(R Z2998 u90 90),Z7686,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4224,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u91 Z1584 91),(R Z5408 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2563 u18 18),Z6672,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3211,Z7838,Z3211,Z3211⟩⟩,⟨⟨(R (R u82 (R Z933 u66 66) 82) u90 90),(R Z4572 u36 36),(R (R u82 (R Z933 u66 66) 82) u90 90),(R (R u82 (R Z933 u66 66) 82) u90 90)⟩,⟨(R Z1868 u108 108),(R Z5789 u48 48),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2687,Z6878,Z2687,Z2687⟩,Z3427⟩,⟨⟨(R u94 (R u82 Z1139 82) 94),(R Z4794 u8 8),(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,⟨Z2148,Z6056,Z2148,Z2148⟩,⟨Z2836,Z7337,Z2836,Z2836⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4842 u8 8) u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),Z6085,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2896,(R Z7373 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4004 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1403 27),(R Z5051 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2395,Z6562,Z2395,Z2395⟩,⟨(R Z3102 u108 108),Z7759,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4332 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1647 94),Z5506,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2588,Z6770,Z2588,Z2588⟩,Z3265⟩,⟨⟨Z1007,(R Z4672 u48 48),Z1007,Z1007⟩,⟨(R u101 Z1938 101),(R Z5857 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6977,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1243,(R (R Z4876 u8 8) u48 48),Z1243,Z1243⟩,⟨(R u37 Z2284 37),Z6255,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2934 121),Z7649,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4072 u90 90),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u94 Z1528 94),(R Z5177 u48 48),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2429,Z6596,Z2429,Z2429⟩,⟨(R u121 Z3149 121),Z7784,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z731 16),(R (R Z4432 u36 36) u90 90),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5643 u56 56) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2630,(R Z6840 u104 104),Z2630,Z2630⟩,Z3303⟩,⟨⟨(R u82 Z1030 82),(R Z4733 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5984,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2781,Z7005,Z2781,Z2781⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3830,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4903 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6462 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),Z7673,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4163 u48 48),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1553,(R (R Z5345 u48 48) u90 90),Z1553,Z1553⟩,⟨(R u121 Z2529 121),(R Z6620 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u94 Z3194 94),(R Z7808 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4532,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1811,(R (R Z5761 u36 36) u48 48),Z1811,Z1811⟩,⟨Z2674,(R Z6859 u104 104),Z2674,Z2674⟩,Z3351⟩,⟨⟨Z1095,(R (R Z4764 u8 8) u56 56),Z1095,Z1095⟩,⟨(R u121 Z2102 121),Z6014,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2805,Z7028,Z2805,Z2805⟩,Z3639⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3874,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z4988 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R Z6537 u104 104),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7736,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4248,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1591 91),(R Z5454 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6698,Z2568,Z2568⟩,⟨Z3233,Z7846,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z941 27),(R Z4588 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R Z5799 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2691,Z6882,Z2691,Z2691⟩,Z3449⟩,⟨⟨(R u21 Z1149 21),(R (R Z4803 u8 8) u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u74 Z2161 74),Z6064,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2841,Z7341,Z2841,Z2841⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1228,(R Z4856 u8 8),Z1228,Z1228⟩,⟨Z2222,Z6089,Z2222,Z2222⟩,⟨(R Z2906 u104 104),Z7383,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4020 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1428 91),Z5088,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2404 u48 48),(R Z6570 u104 104),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u57 Z3111 57),Z7763,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4360,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5535 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,Z6776,Z2600,Z2600⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R Z1011 u18 18),Z4688,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1957 u104 104),(R Z5871 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 Z2734 101),Z6981,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1247,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1247,Z1247⟩,⟨(R u37 Z2291 37),(R Z6261 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2939 121),Z7654,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u90 90),(R Z4096 u48 48),(R (R u74 (R Z506 u66 66) 74) u90 90),(R (R u74 (R Z506 u66 66) 74) u90 90)⟩,⟨(R u94 Z1535 94),(R Z5269 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2464,(R Z6608 u104 104),Z2464,Z2464⟩,⟨Z3160,Z7788,Z3160,Z3160⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4455 u56 56) u90 90),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1752,(R Z5712 u36 36),Z1752,Z1752⟩,⟨Z2642,Z6845,Z2642,Z2642⟩,Z3308⟩,⟨⟨Z1034,(R Z4740 u8 8),Z1034,Z1034⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5992,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2791,(R Z7010 u104 104),Z2791,Z2791⟩,Z3593⟩⟩,⟨⟨⟨Z174,Z3839,Z174,Z174⟩,⟨(R (R (R Z1332 u10 10) u18 18) u30 30),(R Z4930 u48 48),(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R (R Z1332 u10 10) u18 18) u30 30)⟩,⟨Z2336,Z6474,Z2336,Z2336⟩,⟨(R u57 Z2955 57),Z7677,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4184,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1560 27),(R (R Z5375 u36 36) u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2542,(R Z6624 u104 104),Z2542,Z2542⟩,⟨Z3198,(R Z7812 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4544,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1817,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1817,Z1817⟩,⟨Z2678,Z6869,Z2678,Z2678⟩,Z3357⟩,⟨⟨Z1111,(R (R Z4774 u8 8) u36 36),Z1111,Z1111⟩,⟨Z2117,Z6026,Z2117,Z2117⟩,⟨Z2824,Z7032,Z2824,Z2824⟩,Z3645⟩⟩,⟨⟨⟨Z288,Z3879,Z288,Z288⟩,⟨(R u91 Z1391 91),(R Z5008 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2372,Z6545,Z2372,Z2372⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7740,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4276 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),Z6719,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3240⟩,⟨⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R Z5820 u48 48),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2695,Z6923,Z2695,Z2695⟩,Z3471⟩,⟨⟨(R u71 Z1180 71),(R (R Z4819 u8 8) u48 48),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2170,Z6068,Z2170,Z2170⟩,⟨Z2853,Z7356,Z2853,Z2853⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1233,(R (R (R Z4861 u8 8) u36 36) u48 48),Z1233,Z1233⟩,⟨(R u44 Z2239 44),Z6093,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2911 u104 104),Z7389,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z406,(R Z4032 u8 8),Z406,Z406⟩,⟨Z1447,(R Z5126 u90 90),Z1447,Z1447⟩,⟨Z2412,Z6582,Z2412,Z2412⟩,⟨(R u57 Z3124 57),(R Z7770 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4384 u36 36),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5568 u48 48) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2613,(R Z6821 u104 104),Z2613,Z2613⟩,Z3294⟩,⟨⟨(R u82 Z1019 82),Z4708,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1961 37),Z5954,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2753,Z6996,Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1251,(R Z4891 u8 8),Z1251,Z1251⟩,⟨(R u101 Z2304 101),Z6270,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2943 121),Z7658,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u90 90),Z4116,(R (R u74 (R Z511 u66 66) 74) u90 90),(R (R u74 (R Z511 u66 66) 74) u90 90)⟩,⟨(R u94 Z1542 94),(R Z5309 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6612 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3179,Z7794,Z3179,Z3179⟩⟩,⟨⟨(R Z773 u80 80),Z4472,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1762 u66 66),(R Z5735 u48 48),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2647,Z6850,Z2647,Z2647⟩,Z3312⟩,⟨⟨(R u21 Z1046 21),(R Z4748 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2064,(R Z5998 u104 104),Z2064,Z2064⟩,⟨Z2795,(R Z7014 u104 104),Z2795,Z2795⟩,Z3615⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨(R u91 Z1378 91),(R Z4962 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6484,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z2975 121),Z7682,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,(R Z4204 u90 90),Z565,Z565⟩,⟨(R u27 Z1570 27),(R Z5398 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,Z6660,Z2553,Z2553⟩,⟨(R u94 Z3202 94),(R Z7817 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u82 Z916 82),(R Z4560 u36 36),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1860,(R (R Z5775 u36 36) u56 56),Z1860,Z1860⟩,⟨Z2682,Z6873,Z2682,Z2682⟩,Z3375⟩,⟨⟨(R u94 Z1135 94),(R Z4788 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u44 Z2129 44),Z6040,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2830 u56 56),Z7036,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3883,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u27 Z1395 27),(R Z5022 u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,Z6550,Z2376,Z2376⟩,⟨(R u44 Z3069 44),(R Z7745 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z647,Z4292,Z647,Z647⟩,⟨(R u16 Z1625 16),(R (R Z5469 u36 36) u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u82 Z2580 82),Z6725,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3252⟩,⟨⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z5843 u48 48) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z6928,Z2700,Z2700⟩,Z3508⟩,⟨⟨(R u71 Z1193 71),(R (R Z4829 u8 8) u90 90),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2177 44),(R Z6072 u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2857,Z7360,Z2857,Z2857⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1203,(R (R Z4836 u8 8) u90 90),Z1203,Z1203⟩,⟨Z2209,Z6081,Z2209,Z2209⟩,⟨Z2890,Z7368,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z336 71),(R Z3992 u8 8),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u27 Z1400 27),(R Z5039 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨(R Z3099 u108 108),Z7756,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z670 u69 69),Z4312,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1641,Z5500,Z1641,Z1641⟩,⟨(R u82 Z2585 82),Z6730,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3262⟩,⟨⟨Z995,(R (R Z4660 u48 48) u56 56),Z995,Z995⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5851 u48 48),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2712 37),Z6973,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1240,(R (R Z4866 u8 8) u36 36),Z1240,Z1240⟩,⟨Z2276,Z6100,Z2276,Z2276⟩,⟨(R u121 Z2931 121),Z7646,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4048 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 Z1477 94),(R Z5165 u48 48),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2424,Z6592,Z2424,Z2424⟩,⟨(R u121 Z3142 121),(R Z7775 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1732,(R (R Z5616 u36 36) u90 90),Z1732,Z1732⟩,⟨Z2623,Z6827,Z2623,Z2623⟩,Z3299⟩,⟨⟨(R u82 Z1027 82),Z4724,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1996 101),Z5981,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7001 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4900 u8 8) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),Z6456,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),(R Z7664 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z534,(R Z4152 u36 36),Z534,Z534⟩,⟨(R u94 Z1550 94),Z5335,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u121 Z2516 121),(R Z6617 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3188 94),(R Z7805 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4520,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R Z1788 u36 36),(R Z5749 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6855,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3326⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4759 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z6007,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2802,Z7025,Z2802,Z2802⟩,Z3633⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3866,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1383 91),(R Z4983 u90 90),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6492,Z2362,Z2362⟩,⟨Z2999,Z7687,Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4228 u48 48),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u91 Z1585 91),(R Z5412 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2564 u18 18),Z6680,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3219,Z7840,Z3219,Z3219⟩⟩,⟨⟨(R (R u82 (R Z934 u66 66) 82) u90 90),(R (R Z4576 u36 36) u56 56),(R (R u82 (R Z934 u66 66) 82) u90 90),(R (R u82 (R Z934 u66 66) 82) u90 90)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5792 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2688,Z6879,Z2688,Z2688⟩,Z3441⟩,⟨⟨(R u82 Z1140 82),(R (R Z4795 u8 8) u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u74 Z2150 74),Z6061,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2837,Z7338,Z2837,Z2837⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4849 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z6086,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2898,(R Z7374 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4008 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1425 91),Z5058,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2400,Z6564,Z2400,Z2400⟩,⟨(R Z3103 u108 108),Z7760,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z680,(R Z4344 u48 48),Z680,Z680⟩,⟨Z1650,Z5507,Z1650,Z1650⟩,⟨Z2594,(R Z6771 u104 104),Z2594,Z2594⟩,Z3268⟩,⟨⟨Z1008,Z4676,Z1008,Z1008⟩,⟨(R u101 Z1939 101),(R Z5863 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6978,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3792,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1244,(R (R Z4879 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u37 Z2285 37),Z6256,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),Z7650,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4080,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u94 Z1529 94),(R Z5201 u48 48),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2430,Z6598,Z2430,Z2430⟩,⟨(R u121 Z3150 121),Z7785,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4436 u90 90),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R Z1737 u38 38),(R Z5667 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2632,Z6842,Z2632,Z2632⟩,Z3304⟩,⟨⟨(R u82 Z1031 82),(R Z4735 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5989,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2784,Z7006,Z2784,Z2784⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3833,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u30 30),Z4906,(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨Z2325,(R Z6464 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2952 57),Z7674,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4164 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1554 27),(R Z5363 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),(R Z6621 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3195,(R Z7809 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z830,Z4536,Z830,Z830⟩,⟨Z1813,(R Z5763 u36 36),Z1813,Z1813⟩,⟨Z2675,(R Z6860 u104 104),Z2675,Z2675⟩,Z3352⟩,⟨⟨(R u21 Z1098 21),(R Z4765 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2106 121),Z6018,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,Z7029,Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3875,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R Z4990 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,(R Z6538 u104 104),Z2369,Z2369⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7737,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨(R u91 Z1592 91),(R Z5457 u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z6700,Z2570,Z2570⟩,⟨Z3234,Z7849,Z3234,Z3234⟩⟩,⟨⟨(R u27 Z945 27),(R Z4596 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R Z5811 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2692,Z6883,Z2692,Z2692⟩,Z3463⟩,⟨⟨(R u21 Z1150 21),(R (R Z4806 u8 8) u48 48),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u74 Z2162 74),Z6065,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2845,Z7342,Z2845,Z2845⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1230,(R Z4857 u8 8),Z1230,Z1230⟩,⟨(R u44 Z2226 44),Z6090,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2908 u104 104),Z7384,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u71 Z382 71),(R (R Z4023 u8 8) u48 48),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1429 91),(R Z5092 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2405 u48 48),(R Z6572 u104 104),(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨(R u57 Z3112 57),Z7764,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4364,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5544 u36 36) u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2601,Z6777,Z2601,Z2601⟩,Z3291⟩,⟨⟨(R Z1013 u18 18),(R Z4696 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1958,Z5878,Z1958,Z1958⟩,⟨(R u101 Z2738 101),Z6992,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3811,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1248,(R (R Z4886 u8 8) u48 48),Z1248,Z1248⟩,⟨(R u37 Z2294 37),(R Z6262 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2940 121),Z7655,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4104,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u94 Z1536 94),(R Z5293 u48 48),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6609 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3166,Z7789,Z3166,Z3166⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4456 u56 56) u90 90),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1755,(R (R Z5713 u36 36) u56 56),Z1755,Z1755⟩,⟨Z2644,Z6846,Z2644,Z2644⟩,Z3309⟩,⟨⟨Z1035,(R (R Z4741 u8 8) u36 36),Z1035,Z1035⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z5994,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2792,(R Z7011 u104 104),Z2792,Z2792⟩,Z3596⟩⟩,⟨⟨⟨Z176,Z3840,Z176,Z176⟩,⟨(R u27 Z1363 27),(R Z4933 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2339,Z6476,Z2339,Z2339⟩,⟨(R u57 Z2956 57),Z7679,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1564 27),(R Z5377 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2544,(R Z6626 u104 104),Z2544,Z2544⟩,⟨(R u94 Z3199 94),(R Z7813 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4548,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1847,(R (R Z5771 u36 36) u48 48),Z1847,Z1847⟩,⟨Z2679,Z6870,Z2679,Z2679⟩,Z3359⟩,⟨⟨(R u94 (R u82 Z1132 82) 94),(R Z4776 u8 8),(R u94 (R u82 Z1132 82) 94),(R u94 (R u82 Z1132 82) 94)⟩,⟨(R u44 Z2118 44),Z6028,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2827 u56 56),Z7033,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3647⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u91 Z1392 91),Z5011,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2373,Z6546,Z2373,Z2373⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7742 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4280,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u82 Z2577 82),Z6721,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3245⟩,⟨⟨(R u91 Z971 91),(R Z4624 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z5829,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2696,(R Z6924 u104 104),Z2696,Z2696⟩,Z3472⟩,⟨⟨(R u71 Z1182 71),(R (R Z4822 u8 8) u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2171 44),(R Z6069 u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2854,Z7357,Z2854,Z2854⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1234,(R (R Z4862 u8 8) u36 36),Z1234,Z1234⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z6094,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u57 Z2916 57),Z7390,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4035 u8 8) u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u21 Z1461 21),(R Z5141 u48 48),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2414,Z6584,Z2414,Z2414⟩,⟨(R u121 Z3132 121),(R Z7771 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4396 u48 48),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5569 u48 48),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,Z6823,Z2616,Z2616⟩,Z3295⟩,⟨⟨Z1021,(R Z4711 u56 56),Z1021,Z1021⟩,⟨(R u37 Z1969 37),Z5955,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2758,Z6997,Z2758,Z2758⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1252,(R (R Z4894 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u101 Z2307 101),Z6284,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2944 121),Z7659,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,⟨(R u94 Z1546 94),Z5313,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6613 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨(R Z3180 u30 30),Z7795,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4476 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1763 u66 66),(R Z5736 u48 48),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2649,Z6851,Z2649,Z2649⟩,Z3313⟩,⟨⟨(R u21 Z1051 21),(R Z4749 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u57 Z2067 57),(R Z5999 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2796,(R Z7015 u104 104),Z2796,Z2796⟩,Z3616⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨(R u91 Z1379 91),(R Z4972 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6488,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z2977 121),Z7683,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4208,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1571 27),(R (R Z5399 u48 48) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2555,Z6664,Z2555,Z2555⟩,⟨(R u94 Z3203 94),Z7834,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z4563 u36 36) u48 48),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5779 u36 36) u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2684,Z6874,Z2684,Z2684⟩,Z3376⟩,⟨⟨(R u94 Z1136 94),(R (R Z4789 u8 8) u36 36),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u44 Z2131 44),Z6053,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R Z2831 u56 56),Z7333,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3891,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u27 Z1396 27),(R Z5029 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z6552,Z2377,Z2377⟩,⟨Z3074,(R Z7746 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z656,Z4296,Z656,Z656⟩,⟨(R u16 Z1626 16),(R Z5477 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2581,Z6726,Z2581,Z2581⟩,Z3257⟩,⟨⟨(R u91 Z980 91),Z4648,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z5847 u48 48) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z6929,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3509⟩,⟨⟨(R u71 Z1194 71),(R (R Z4830 u8 8) u90 90),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2179 44),Z6077,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2858,Z7361,Z2858,Z2858⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1206,(R (R Z4837 u8 8) u90 90),Z1206,Z1206⟩,⟨Z2211,Z6082,Z2211,Z2211⟩,⟨Z2892,(R Z7371 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u71 Z346 71),(R Z3996 u8 8),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u27 Z1401 27),(R Z5040 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6559,Z2382,Z2382⟩,⟨Z3100,Z7757,Z3100,Z3100⟩⟩,⟨⟨Z671,(R Z4320 u90 90),Z671,Z671⟩,⟨(R u94 Z1643 94),(R Z5503 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u82 Z2586 82),Z6767,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3263⟩,⟨⟨Z999,(R Z4664 u48 48),Z999,Z999⟩,⟨(R u101 Z1936 101),(R Z5852 u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2714 37),(R Z6974 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,(R (R Z4867 u8 8) u36 36),Z1241,Z1241⟩,⟨(R u37 Z2278 37),Z6246,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),Z7647,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1483 94),(R (R Z5174 u48 48) u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2427,Z6593,Z2427,Z2427⟩,⟨(R u121 Z3143 121),Z7782,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4420,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5624 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2626,Z6828,Z2626,Z2626⟩,Z3301⟩,⟨⟨(R u82 Z1028 82),Z4728,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5982,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7003,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6458,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R Z7665 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4156,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5337,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u121 Z2519 121),(R Z6618 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3192,(R Z7806 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4524,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R Z1789 u36 36),(R (R Z5754 u36 36) u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6857 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3339⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4760 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z6008,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2803,Z7026,Z2803,Z2803⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u91 Z1384 91),(R (R Z4984 u48 48) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2366,Z6534,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4236,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1586 91),(R Z5424 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u18 18),Z6684,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3226,Z7843,Z3226,Z3226⟩⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u90 90),(R Z4580 u36 36),(R (R u82 (R Z935 u66 66) 82) u90 90),(R (R u82 (R Z935 u66 66) 82) u90 90)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5797 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2689,Z6880,Z2689,Z2689⟩,Z3443⟩,⟨⟨(R u94 Z1141 94),(R Z4796 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u74 Z2152 74),Z6062,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2839,Z7339,Z2839,Z2839⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4852 u8 8) u48 48),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),Z6087,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2900,(R Z7375 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R (R Z4012 u8 8) u36 36),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1426 91),(R Z5069 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6566,Z2401,Z2401⟩,⟨Z3105,Z7761,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z686 16),Z4352,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1657 u80 80),Z5508,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2595,Z6773,Z2595,Z2595⟩,Z3271⟩,⟨⟨Z1009,(R Z4680 u56 56),Z1009,Z1009⟩,⟨(R u101 Z1940 101),(R Z5869 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2729 101),Z6979,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1245,(R (R Z4883 u8 8) u48 48),Z1245,Z1245⟩,⟨(R u37 Z2287 37),Z6258,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2937 121),Z7651,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4084 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u94 Z1530 94),(R (R Z5237 u36 36) u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2432,Z6600,Z2432,Z2432⟩,⟨Z3155,Z7786,Z3155,Z3155⟩⟩,⟨⟨(R Z750 u7 7),(R (R Z4443 u48 48) u90 90),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1749,(R (R Z5689 u48 48) u56 56),Z1749,Z1749⟩,⟨Z2639,Z6843,Z2639,Z2639⟩,Z3306⟩,⟨⟨Z1032,(R Z4736 u8 8),Z1032,Z1032⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z5990,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2788,Z7007,Z2788,Z2788⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3835,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z4914 u48 48),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z7675,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4176 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1558 27),(R Z5366 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R Z6622 u104 104),Z2537,Z2537⟩,⟨Z3196,(R Z7810 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4539 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1814,(R (R Z5768 u36 36) u48 48),Z1814,Z1814⟩,⟨Z2676,(R Z6861 u104 104),Z2676,Z2676⟩,Z3353⟩,⟨⟨(R u21 Z1099 21),(R Z4768 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2109 121),Z6020,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2817,Z7030,Z2817,Z2817⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3876,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1389 91),(R Z4995 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2370,(R Z6539 u104 104),Z2370,Z2370⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7738,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨(R u91 Z1596 91),(R Z5460 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2571 82),Z6704,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3237,Z7850,Z3237,Z3237⟩⟩,⟨⟨(R u27 Z954 27),Z4604,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5818 u48 48),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2693,Z6920,Z2693,Z2693⟩,Z3469⟩,⟨⟨(R u21 Z1152 21),(R (R Z4809 u8 8) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u74 Z2163 74),Z6066,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2847,Z7353,Z2847,Z2847⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,(R Z4858 u8 8),Z1231,Z1231⟩,⟨(R u44 Z2227 44),Z6091,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2909 u104 104),Z7385,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u71 Z385 71),(R (R Z4024 u8 8) u48 48),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1430 91),(R Z5095 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2406 u48 48),Z6578,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u57 Z3117 57),Z7766,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4368,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5546 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2604,Z6819,Z2604,Z2604⟩,Z3292⟩,⟨⟨(R u82 Z1016 82),Z4700,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1959 37),(R Z5922 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2740 101),(R Z6993 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1249,(R (R Z4887 u8 8) u48 48),Z1249,Z1249⟩,⟨(R u37 Z2296 37),(R Z6263 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2941 121),Z7656,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),(R Z4108 u56 56),(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R u94 Z1540 94),(R (R Z5294 u48 48) u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6610 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3172,Z7790,Z3172,Z3172⟩⟩,⟨⟨(R u71 Z768 71),(R Z4460 u90 90),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1760 u66 66),Z5723,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2645,Z6847,Z2645,Z2645⟩,Z3310⟩,⟨⟨Z1040,(R (R Z4744 u8 8) u48 48),Z1040,Z1040⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z5996,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2793,(R Z7012 u104 104),Z2793,Z2793⟩,Z3613⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,⟨(R u27 Z1372 27),(R Z4945 u48 48),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2348,Z6480,Z2348,Z2348⟩,⟨(R u121 Z2973 121),Z7680,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4196,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1565 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,(R Z6628 u104 104),Z2547,Z2547⟩,⟨(R u94 Z3200 94),(R Z7815 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u82 Z910 82),Z4552,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1848,(R (R Z5772 u36 36) u48 48),Z1848,Z1848⟩,⟨Z2680,Z6871,Z2680,Z2680⟩,Z3372⟩,⟨⟨(R u82 Z1133 82),(R (R Z4777 u8 8) u48 48),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u44 Z2119 44),Z6037,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2828 u56 56),Z7034,(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z1393 91),(R (R Z5014 u36 36) u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z6547,Z2374,Z2374⟩,⟨Z3052,(R Z7743 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z642 u5 5),Z4284,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u16 Z1614 16),(R (R Z5466 u36 36) u48 48),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2578,Z6722,Z2578,Z2578⟩,Z3246⟩,⟨⟨(R u91 Z973 91),Z4632,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),(R Z5832 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2697,Z6926,Z2697,Z2697⟩,Z3473⟩,⟨⟨Z1183,(R (R Z4827 u8 8) u90 90),Z1183,Z1183⟩,⟨(R u44 Z2172 44),(R Z6070 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2855,Z7358,Z2855,Z2855⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R (R Z4863 u8 8) u36 36),Z1235,Z1235⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6095,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u57 Z2926 57),Z7395,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1467 21),(R (R Z5150 u36 36) u48 48),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2415,Z6586,Z2415,Z2415⟩,⟨(R u121 Z3136 121),(R Z7772 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4404,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5608 u36 36) u90 90),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,Z6824,Z2618,Z2618⟩,Z3296⟩,⟨⟨Z1022,(R Z4712 u56 56),Z1022,Z1022⟩,⟨(R u37 Z1970 37),Z5956,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2762,Z6998,Z2762,Z2762⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1253,(R Z4895 u8 8),Z1253,Z1253⟩,⟨(R u101 Z2310 101),Z6286,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),(R Z7661 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4128,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5320 u48 48),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2488,(R Z6614 u104 104),Z2488,Z2488⟩,⟨(R Z3181 u30 30),Z7796,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 Z780 16),Z4504,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,(R Z5737 u48 48),Z1765,Z1765⟩,⟨Z2651,Z6852,Z2651,Z2651⟩,Z3314⟩,⟨⟨(R u21 Z1057 21),(R Z4750 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2070 57),(R Z6000 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2798,Z7022,Z2798,Z2798⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3860,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1380 91),(R Z4980 u90 90),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6489,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2978 121),Z7684,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4212,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u27 Z1572 27),(R Z5400 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2558,Z6666,Z2558,Z2558⟩,⟨(R u94 Z3204 94),Z7835,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R u82 (R Z930 u66 66) 82) u90 90),(R (R Z4564 u36 36) u48 48),(R (R u82 (R Z930 u66 66) 82) u90 90),(R (R u82 (R Z930 u66 66) 82) u90 90)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5780 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2685,Z6875,Z2685,Z2685⟩,Z3378⟩,⟨⟨Z1137,(R (R Z4792 u8 8) u48 48),Z1137,Z1137⟩,⟨Z2134,Z6054,Z2134,Z2134⟩,⟨Z2833,Z7334,Z2833,Z2833⟩,Z3665⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3976 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1397 27),(R Z5036 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2378,Z6554,Z2378,Z2378⟩,⟨Z3089,(R Z7747 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z665 u69 69),(R Z4300 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1628 u30 30),(R Z5481 u48 48),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u82 Z2582 82),Z6727,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3258⟩,⟨⟨(R u91 Z982 91),(R Z4652 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R (R Z5848 u48 48) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2706 37),Z6930,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3512⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z4831 u8 8) u48 48) u90 90),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2181,Z6078,Z2181,Z2181⟩,⟨Z2886,(R Z7362 u104 104),Z2886,Z2886⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46784 ok46784)
