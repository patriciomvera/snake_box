import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s39995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 17180917808) (lf 57349)) (node (lf 15503515811) (lf 125353654517856) (lf 15503515811) (lf 15503515811)) (node (lf 131955422757064) (lf 131954818580532) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121131061) (lf 1071978765091717214) (lf 8121131061) (lf 8121131061))) (node (node (lf 13490004101) (lf 1144000076588236828) (lf 1062958370958917692) (lf 13490004101)) (node (lf 417815) (lf 8412471988117571960860) (lf 417815) (lf 417815)) (node (lf 6376104027) (lf 139654084493438) (lf 6376104027) (lf 6376104027)) (node (lf 141304224719085) (lf 8707754990291166740488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838725143) (lf 131952939196460) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311901) (lf 9372062967922403770396) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 81367283400724) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 8781532962685419290638) (lf 3416479) (lf 3416479))) (node (node (lf 120956816408724) (lf 109964048818240) (lf 120956816408724) (lf 120956816408724)) (node (lf 8412670170696942895236) (lf 1080962878158569516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823949) (lf 120958292295728) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195205) (lf 8707800032884510294036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3277185) (lf 114362497499206) (lf 1335435)) (node (lf 7315267629) (lf 1135032463510175844) (lf 7315267629) (lf 7315267629)) (node (lf 12544200348022960848916) (lf 1144024268998164538) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443416757) (lf 81372987424776) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745222791) (lf 1134993976845107230) (lf 8707800059272789360708) (lf 11745222791)) (node (lf 9076653869361316282518) (lf 6862972507520915324956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 1117024664285020260) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711701987074490430) (lf 9445804897225986129928) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10330428896601853558792) (lf 95666840535086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341791) (lf 131954818400286) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 1153057304226037780) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 9445723835731228196878) (lf 3211535) (lf 3211535))) (node (node (lf 14966579343) (lf 1135012668542779456) (lf 14966579343) (lf 14966579343)) (node (lf 14027399367) (lf 109962706288684) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 891820490371940420) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244369) (lf 129752707727386) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 107212585041944) (lf 130856782774366) (lf 1220741)) (node (lf 130853629116558) (lf 1144050654123114616) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330671253) (lf 1035933474257371200) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 7674539163777948139528) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 963862688562855976) (lf 8191345269503022563398) (lf 14161240211)) (node (lf 12953526441) (lf 1080966175619760156) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 882803942382665736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841377) (lf 7674539167076483022862) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 32437673631771) (lf 963869285632622644) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 864783493874843688) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 1466416) (lf 8121016421) (lf 8121016421)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 1679499) (lf 1116987273641721900) (lf 1679499) (lf 1679499)) (node (lf 1144045712696983726) (lf 936857582130823238) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342685) (lf 7674728324857902694426) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13355786375) (lf 878300893853155356) (lf 990906273405468720) (lf 13355786375)) (node (lf 417811) (lf 864774697781821464) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 1144030867007455316) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 990866690986606600) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 810742500255236140) (lf 9445732879214366670928) (lf 117108525703317)) (node (lf 1126004372998078618) (lf 1080981568782778396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612319) (lf 882803942785318926) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358904001) (lf 891790796242944014) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8043618172539877081226) (lf 109963646165050) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1614019) (lf 1144006672785342504) (lf 1614019) (lf 1614019)) (node (lf 16040943843) (lf 15839158380) (lf 16040943843) (lf 16040943843)) (node (lf 3473719) (lf 891794094777925652) (lf 3473719) (lf 3473719))) (node (node (lf 15369347205) (lf 1135023663659057236) (lf 15369347205) (lf 15369347205)) (node (lf 7449747535) (lf 1144024268192858158) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1112511167710609488) (lf 2056437) (lf 2056437)) (node (lf 3260781) (lf 9445669799132769419290) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 14764703804) (lf 548871)) (node (lf 8486285992611741450374) (lf 16107266144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 131953475715124) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 5460875831733246869512) (lf 7852564565) (lf 7852564565))) (node (node (lf 7379454317793297612932) (lf 878296495940796446) (lf 1062970465587003452) (lf 7379454317793297612932)) (node (lf 1564857) (lf 9297915703657241051164) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 1135039061720793172) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345131228) (lf 8191291192222633558024) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671546515) (lf 1135001673426501676) (lf 10671546515) (lf 10671546515)) (node (lf 68723570745373) (lf 7895981169550786134046) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 98416223289364) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 8191246159524894654478) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 963875882702389312) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512300269574) (lf 900822191598682156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057627309) (lf 129754385449008) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342661) (lf 8781641052375011262484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 878294296514854936) (lf 130855172161606) (lf 1597603)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1080989267377553466) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 7305577260705321746440) (lf 974951) (lf 974951))) (node (node (lf 14026924169) (lf 774711504212951080) (lf 8707854102468317904964) (lf 14026924169)) (node (lf 3825639449) (lf 1080959578549895196) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 1144050660901109880) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358887615) (lf 7305577264003856629774) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84122774184073) (lf 131954482987054) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 6641602578033813061672) (lf 8523341855) (lf 8523341855)) (node (lf 6913024071) (lf 84666422288410) (lf 6913024071) (lf 6913024071)) (node (lf 3227925) (lf 9445795893325266255886) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140077751713934) (lf 116561655455828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 1117002670294368300) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 990899676335603763) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375445) (lf 891797393312710682) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 131951597019160) (lf 122052099407920) (lf 1006706695)) (node (lf 26941189365801) (lf 6346382606463792283672) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1144019866924875840) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833403) (lf 9127297032) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 1026927928699289640) (lf 8707863110767084290118) (lf 29139004497941)) (node (lf 16711622825) (lf 864776896805077020) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 936823494652878856) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023611969) (lf 9445426598155821203470) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404369013426366930962) (lf 1035926879670681652) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 70922862534705) (lf 109962437853224) (lf 70922862534705) (lf 70922862534705)) (node (lf 197920146899044) (lf 2023484) (lf 197920146899044) (lf 197920146899044)) (node (lf 3178801) (lf 122055723565076) (lf 3178801) (lf 3178801))) (node (node (lf 12148088995) (lf 139651400097918) (lf 12148088995) (lf 12148088995)) (node (lf 1794187) (lf 9150611975841031946284) (lf 1794187) (lf 1794187)) (node (lf 141303419347153) (lf 1112511167039520838) (lf 141303419347153) (lf 141303419347153)) (node (lf 3375457) (lf 8781532969282489057306) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 109964250284060) (lf 999920069864292400) (lf 13355901063)) (node (lf 1466515) (lf 1144024266716463128) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 136352864600160) (lf 16711868569) (lf 16711868569)) (node (lf 70926889361469) (lf 891787497708158984) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 117110136348821) (lf 864785695783780396) (lf 8707863122861712195676) (lf 117110136348821)) (node (lf 68723839311931) (lf 1116978477548699676) (lf 68723839311931) (lf 68723839311931)) (node (lf 139652943790238) (lf 1112497969141694478) (lf 139652943790238) (lf 139652943790238)) (node (lf 141303956250817) (lf 1062927584633159694) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 51129237069845) (lf 963877535123947578) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 1135039058768003112) (lf 1613893) (lf 1613893)) (node (lf 68726792478821) (lf 17180917811) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440955) (lf 8117450179329202356244) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284316078212) (lf 117657073090646) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5302181903) (lf 8486529190285791756334) (lf 5302181903) (lf 5302181903)) (node (lf 2056439) (lf 1071971068510322768) (lf 2056439) (lf 2056439)) (node (lf 3211631) (lf 9445723842328297963546) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 17180917820) (lf 1204357)) (node (lf 3825606697) (lf 138547794247776) (lf 3825606697) (lf 3825606697)) (node (lf 8043744303020015894674) (lf 1135039059573309492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 7231763262812585050120) (lf 16712114405) (lf 16712114405))) (node (node (lf 17985536004) (lf 109964250300446) (lf 7674737355146901635140) (lf 17985536004)) (node (lf 1564851) (lf 7084324429206577840156) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 131956831207520) (lf 14967070931) (lf 14967070931)) (node (lf 1139548161054703836) (lf 8191345235418162102280) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642887) (lf 837765197531136046) (lf 14429642887) (lf 14429642887)) (node (lf 95509714816837451367415836) (lf 9371720695450234617886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564549) (lf 936847138716516372) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 8117504219226196017166) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777367054) (lf 1026926277485690944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 127008023060679) (lf 900825490133614636) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 135802839924796) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293511) (lf 9445732846229017837588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 864774700667502616) (lf 129756331606096) (lf 1409359877)) (node (lf 61027123601455) (lf 136355549110392) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785941) (lf 109964048465984) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 8707529810309797806088) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 878300894658461736) (lf 8781650085962545086532) (lf 1204243)) (node (lf 8120705081) (lf 900818891990007836) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 806222407751811080) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140203773386943) (lf 8707529813608332689422) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 1135014320159031342) (lf 12416393365) (lf 12416393365)) (node (lf 17114341567) (lf 8412490009113151242280) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 891797393312735258) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424537) (lf 7231817312605183361044) (lf 3424537) (lf 3424537))) (node (node (lf 1302681) (lf 13422911584) (lf 1302681) (lf 1302681)) (node (lf 647235) (lf 1080980470344876076) (lf 647235) (lf 647235)) (node (lf 140203907735783) (lf 999906877402497092) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359063) (lf 1071941381091885082) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 1134990678310223896) (lf 999906875724562480) (lf 1543626759)) (node (lf 1369121227842879528) (lf 1080956279746527256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134471) (lf 1135039060378615872) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 120955406614536) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 131954482937896) (lf 9445795924111591833670) (lf 83417800140907063963435012)) (node (lf 67624059232283) (lf 109961632546844) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825364451359) (lf 1062947927477813256) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926620958785) (lf 108861181181966) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 120407060603027) (lf 1116991672963498036) (lf 120407060603027) (lf 120407060603027)) (node (lf 11806492703664705568816) (lf 1117002670025932840) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925227) (lf 16577511494) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 882786895388868628) (lf 3326257) (lf 3326257))) (node (node (lf 15369412771) (lf 116561319559252) (lf 15369412771) (lf 15369412771)) (node (lf 14832771277) (lf 9298276000423524368428) (lf 14832771277) (lf 14832771277)) (node (lf 140753663541456) (lf 1071965570952183878) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539297) (lf 8191246166121964421146) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061028098481635332) (lf 107212853477404) (lf 1071978764487606320) (lf 9740061028098481635332)) (node (lf 11363716797751741530132) (lf 711654509474201628) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711753881) (lf 131956697792612) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 8117450172732132589576) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7822230218758660702340) (lf 954870334929666092) (lf 8781713150650979549278) (lf 7822230218758660702340)) (node (lf 33539064438813) (lf 1080989265364287516) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 990890333842407438) (lf 70925010329693) (lf 70925010329693)) (node (lf 1157564759124345024) (lf 990869989521588238) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 4093878293) (lf 131953878720570) (lf 4093878293) (lf 4093878293)) (node (lf 11953940565910645915652) (lf 900815594528817196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 107764152565808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309885) (lf 9445615752638705991700) (lf 3309885) (lf 3309885))) (node (node (lf 1368103) (lf 131955757768790) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 837768493180338228) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 999920075568562268) (lf 2056371) (lf 2056371)) (node (lf 3359091) (lf 491568) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 122058944790596) (lf 1204359)) (node (lf 101166412513416) (lf 1035953271707844708) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 9298023806540972556346) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 8707502788712033533960) (lf 16980549845) (lf 16980549845))) (node (node (lf 1216014782356905990) (lf 107212987695134) (lf 8781541999571487998020) (lf 1216014782356905990)) (node (lf 1564823) (lf 8486276978811053899804) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 1135043453861691488) (lf 16846119067) (lf 16846119067)) (node (lf 69826438225983) (lf 8707863076682223829000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 31337759285257) (lf 109964250431534) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 900825489194090526) (lf 4362592303) (lf 4362592303)) (node (lf 15369789637) (lf 1112510064172433428) (lf 15369789637) (lf 15369789637)) (node (lf 3260685) (lf 9445669792535699652622) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 131954281373760) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575395639430) (lf 1080969475228434476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368015970476) (lf 135804450734140) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3244363) (lf 107762474844186) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 954870333587488792) (lf 129757136912476) (lf 4630683653)) (node (lf 131403384938639) (lf 139654083993726) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 1144024269400817728) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 693629112627183624) (lf 17249018101) (lf 17249018101))) (node (node (lf 10403094675) (lf 109962438205480) (lf 8191291226307494019142) (lf 10403094675)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 693629112828510216) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445881518900173848766) (lf 693632411162066958) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416393353) (lf 878307492533633076) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 1080959579355201576) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 999883785980239898) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195163) (lf 8781343814799604269076) (lf 3195163) (lf 3195163))) (node (node (lf 12953297049) (lf 126457260564582) (lf 12953297049) (lf 12953297049)) (node (lf 1486246157188972610) (lf 9371909854331165917228) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144046262788374758) (lf 1071964470836232243) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3539287) (lf 999883785980313626) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 878288799225069596) (lf 990900775847247920) (lf 4765048839)) (node (lf 1466419) (lf 900815593186639896) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 9372081002112122585152) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 140746616209416) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516339626131) (lf 1135014319756378152) (lf 8781641085360360095824) (lf 99516339626131)) (node (lf 104466155454618) (lf 1135017067730141212) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664121374) (lf 16577052686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002353) (lf 129751902421006) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6862900449933387776138) (lf 1144013270727770164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 565315) (lf 9298113868637915480104) (lf 565315) (lf 565315)) (node (lf 13355992209000642732130) (lf 14764703795) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3522869) (lf 999880487445331988) (lf 3522869) (lf 3522869))) (node (node (lf 15369412777) (lf 131955623551060) (lf 15369412777) (lf 15369412777)) (node (lf 15906611405) (lf 109962840506414) (lf 15906611405) (lf 15906611405)) (node (lf 958515) (lf 990906279244038224) (lf 958515) (lf 958515)) (node (lf 3539307) (lf 8117504225823265783834) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1188972293469052932) (lf 1116978478823964700) (lf 990899676335603772) (lf 1188972293469052932)) (node (lf 1098979476296319124) (lf 6641584557038233780252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117010369560772760) (lf 1117019164847833190) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792886373586534460) (lf 9445615746041636225032) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080579607) (lf 107213927219244) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977629) (lf 1117024659453181980) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922204) (lf 1153019920428040206) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 1135009370007896122) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 7084360466799689891884) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639781) (lf 108859637678128) (lf 139104127639781) (lf 139104127639781)) (node (lf 3440961) (lf 8781541973183208931348) (lf 3440961) (lf 3440961))) (node (node (lf 11342766243) (lf 1135024763170685014) (lf 11342766243) (lf 11342766243)) (node (lf 184724396580942) (lf 1080969475765305396) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007157) (lf 1062971569863491678) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 14764703792) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 13153894460) (lf 155653)) (node (lf 11745419399) (lf 125357412614240) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 1135017069340753972) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 1153043562411065438) (lf 8389566565) (lf 8389566565))) (node (node (lf 11342651529) (lf 1144021518205829148) (lf 1071965570347876412) (lf 11342651529)) (node (lf 516119) (lf 8486258964412544385052) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 1144050658216755320) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719069) (lf 8781541966586139164680) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838659591) (lf 131954482970668) (lf 5838659591) (lf 5838659591)) (node (lf 33538661785629) (lf 9372080982320913285148) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772475619) (lf 98416223191060) (lf 15772475619) (lf 15772475619)) (node (lf 3449251) (lf 9445615749340171108366) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 109964250579008) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 9297969755648862617644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823917) (lf 120954265763888) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227973) (lf 8781587009179482718228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3309953) (lf 120959567364166) (lf 1597579)) (node (lf 7315365933) (lf 1144039662764933220) (lf 7315365933) (lf 7315365933)) (node (lf 12544308438262509879316) (lf 963872581281824826) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040562678857908) (lf 666607514862911496) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11745353871) (lf 1135014319085289502) (lf 8781587035567761784900) (lf 11745353871)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1135039062794535012) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985967) (lf 81373390077966) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1261038683667218440) (lf 107214061436974) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341883) (lf 1144024267119116318) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 10335182874) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 8707863079980758712334) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 1135014321366990912) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614601) (lf 1026930677746794540) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324271) (lf 891820486345408580) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260753) (lf 130852219371546) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 1026927927625547800) (lf 140752387571806) (lf 13221666949)) (node (lf 130854635823246) (lf 1144050657881211000) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002017000365523092) (lf 131954281021504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523849851) (lf 8117261021547782684680) (lf 8523849851) (lf 8523849851))) (node (node (lf 7748434236364146507923) (lf 92368305651752) (lf 8707854103567829532742) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 9150422815860589019164) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616360984732) (lf 1112496869227397128) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023841345) (lf 8117261024846317568014) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10404224882845128286226) (lf 98965375418420) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738356260913) (lf 1080969474959999016) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040425) (lf 974896) (lf 6913040425) (lf 6913040425)) (node (lf 3375405) (lf 108861583835156) (lf 3375405) (lf 3375405))) (node (node (lf 1368227) (lf 138551888011388) (lf 1368227) (lf 1368227)) (node (lf 1794243) (lf 1135001672419639340) (lf 1794243) (lf 1794243)) (node (lf 141303419363565) (lf 1112503470458011718) (lf 141303419363565) (lf 141303419363565)) (node (lf 3162463) (lf 8117450182627737239578) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10134610055) (lf 878304192388087836) (lf 999913472794427440) (lf 10134610055)) (node (lf 1482931) (lf 1080969473886257176) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 1144031966519083094) (lf 14430150809) (lf 14430150809)) (node (lf 68727732019293) (lf 999873890375565320) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 8781713142954398154832) (lf 99516071190661)) (node (lf 35738222026805) (lf 9371909845535072895004) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 882783600276701198) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751857) (lf 936826793187737614) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1286173) (lf 109964250529850) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1080989266169593896) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 15972810803) (lf 16846282987) (lf 16846282987)) (node (lf 3506487) (lf 990873288056471572) (lf 3506487) (lf 3506487))) (node (node (lf 15369412741) (lf 1135023667417153620) (lf 15369412741) (lf 15369412741)) (node (lf 5436465167) (lf 131953073061934) (lf 5436465167) (lf 5436465167)) (node (lf 2007267) (lf 1062963873282097232) (lf 2007267) (lf 2007267)) (node (lf 3309933) (lf 8191345245313766752282) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 14898937916) (lf 9518817198302440767492)) (node (lf 1384489) (lf 16107724896) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 1135006070466150452) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 78074452492296) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171595) (lf 878297595452440606) (lf 1071977664975962172) (lf 1171595)) (node (lf 1515687) (lf 6420241642551826022428) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1144046260975550548) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606975724) (lf 8707800026287440527368) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642899) (lf 1135014320024813612) (lf 14429642899) (lf 14429642899)) (node (lf 95507501207548606221221916) (lf 774706003769131038) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6778806341) (lf 135799618633748) (lf 6778806341) (lf 6778806341)) (node (lf 3178761) (lf 8707754993589701623822) (lf 3178761) (lf 3178761))) (node (node (lf 52228882882575) (lf 963877535526600768) (lf 52228882882575) (lf 52228882882575)) (node (lf 12027736546106338197510) (lf 837764095133827116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 135805524607024) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162439) (lf 9445723839029763080212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 774702708119928856) (lf 140750776959046) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1135033559263707238) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 1117024661466447930) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 7674512142180183867400) (lf 974935) (lf 974935))) (node (node (lf 1712271) (lf 878296496611885096) (lf 8781641078763290329156) (lf 1712271)) (node (lf 8120639541) (lf 9371729701549977747484) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 1144052859924365436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358756543) (lf 7674512145478718750734) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893321) (lf 1116988374428614702) (lf 10268893321) (lf 10268893321)) (node (lf 12953575611) (lf 7084324435803647606824) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 98416625942554) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 9445804900524521013262) (lf 3277077) (lf 3277077))) (node (node (lf 10671595673) (lf 116561655914580) (lf 10671595673) (lf 10671595673)) (node (lf 13490495625) (lf 1135017068803883052) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 990899682174271556) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391829) (lf 936833390257504282) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 131954482806808) (lf 891820483057057840) (lf 1543577607)) (node (lf 35737416622125) (lf 900805697581842456) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1080989267780206656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 107761266884616) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190542357) (lf 1035920282600914984) (lf 8781650087062056714310) (lf 46731190542357)) (node (lf 16711622809) (lf 1080969474154692636) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 936847137911209992) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 9529851918) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10404369013426501148690) (lf 1035935128759353396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11806208975238779568176) (lf 1026930677478359080) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1621361843396968488) (lf 13154803780) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3211569) (lf 129752305074196) (lf 3211569) (lf 3211569))) (node (node (lf 15369314467) (lf 963886877818667092) (lf 15369314467) (lf 15369314467)) (node (lf 1925259) (lf 1117024660526923820) (lf 1925259) (lf 1925259)) (node (lf 140753663541484) (lf 1062958375723958342) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440993) (lf 9445615755937240875034) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 1062970465587003440) (lf 13356032135)) (node (lf 1482805) (lf 131951596666904) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 138551887888480) (lf 16711852233) (lf 16711852233)) (node (lf 68727329366109) (lf 990866690986704904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 8781650099156684619868) (lf 6641530511650192507012)) (node (lf 33539064504365) (lf 1134992876326617116) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943757470) (lf 936826793187762190) (lf 139652943757470) (lf 139652943757470)) (node (lf 1157564759124410608) (lf 1071934784022118414) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 4093878299) (lf 102263910301754) (lf 4093878299) (lf 4093878299)) (node (lf 1459221260487139394) (lf 1144046258022760488) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 17181335680) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506491) (lf 8191237155624174780436) (lf 3506491) (lf 3506491))) (node (node (lf 1026919682362589316) (lf 117660831187030) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 7449862223) (lf 9150620984139798331438) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1112519963803762768) (lf 2023603) (lf 2023603)) (node (lf 3285391) (lf 8707863086577828479002) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 108864805060676) (lf 1335429)) (node (lf 3288670217) (lf 138551552344160) (lf 3288670217) (lf 3288670217)) (node (lf 1744981) (lf 1144046258828066868) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 7305550239107557474312) (lf 16712114389) (lf 16712114389))) (node (node (lf 17985536028) (lf 963857191004717086) (lf 8117459212916736180292) (lf 17985536028)) (node (lf 1466535) (lf 900814493943431196) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 136355548954720) (lf 16846151899) (lf 16846151899)) (node (lf 1153060609204256988) (lf 8707854069482969071624) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7895918115861830975622) (lf 864786795295408174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714830349899516968988) (lf 900818892124225566) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604257418382426180) (lf 1112503467102568468) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178765) (lf 8191291195521168441358) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 1026927930309902400) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575462789314) (lf 7822284272944942678060) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368016167116) (lf 108856349261875) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342663) (lf 8781713109969049321492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 878307490654584856) (lf 130855843250256) (lf 4630585349)) (node (lf 61026184060943) (lf 136355549569144) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804037) (lf 131954818678848) (lf 14832804037) (lf 14832804037)) (node (lf 2023639) (lf 8781316786604770230280) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 837761898996252712) (lf 9445732872617296904260) (lf 1812111379)) (node (lf 3825541145) (lf 810733701276532764) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 666607515064238088) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099734106334) (lf 8781316789903305113614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253525) (lf 1144021519413788718) (lf 1253525) (lf 1253525)) (node (lf 12819325103) (lf 1080958479843557416) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 936833390257528858) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490073) (lf 7305604288900155785236) (lf 3490073) (lf 3490073))) (node (node (lf 12953313433) (lf 13423370336) (lf 12953313433) (lf 12953313433)) (node (lf 745551) (lf 9298113870836938735660) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 1112511166905303108) (lf 132507192058031) (lf 132507192058031)) (node (lf 3408215) (lf 882790193923850266) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 1135014318682636312) (lf 1062957271447273520) (lf 2617368583)) (node (lf 1369129474381430828) (lf 774702705234247704) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134423) (lf 1144046259633373248) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 122054918258696) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 1116985075893731368) (lf 9445804931310846591046) (lf 83418980732527781374738436)) (node (lf 11585104751533025091634) (lf 1026930676673052700) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 1071955126732570632) (lf 69825364418591) (lf 69825364418591)) (node (lf 14167680482238421270592) (lf 114358739402766) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 120409073885339) (lf 1116999922052169780) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559295) (lf 1135017068535447592) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 13959299123) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 891794094777827348) (lf 3375413) (lf 3375413))) (node (node (lf 12148121769) (lf 1026937276360065108) (lf 12148121769) (lf 12148121769)) (node (lf 15906513101) (lf 9372062976718496792620) (lf 15906513101) (lf 15906513101)) (node (lf 140753663525072) (lf 1112519963132674118) (lf 140753663525072) (lf 140753663525072)) (node (lf 3539301) (lf 8707755000186771390490) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1188963496369373188) (lf 1035935127148740636) (lf 1153043558988234800) (lf 1188963496369373188)) (node (lf 12416622741) (lf 1080950782456741916) (lf 12416622741) (lf 12416622741)) (node (lf 136353804878024) (lf 1117018065336205412) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658288700) (lf 8191237149027105013768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957683957892) (lf 963864887586111532) (lf 9445795937305731367006) (lf 7822230220957683957892)) (node (lf 68723570860077) (lf 9150611967044938924060) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 1112510063769780238) (lf 70925010329681) (lf 70925010329681)) (node (lf 1157564758855909568) (lf 999877188910546958) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 6241361941) (lf 131954483085370) (lf 6241361941) (lf 6241361941)) (node (lf 125907840344261) (lf 8486285994806401679404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441399468076) (lf 135802839924784) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935))) (node (node (lf 3154452519) (lf 131955758227542) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 1080966177230372916) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 999920071542030428) (lf 1859795) (lf 1859795)) (node (lf 3391859) (lf 13153894448) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 129755526299716) (lf 1335431)) (node (lf 1417261) (lf 131956697751652) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 9371810782835944980538) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8781289765007005958152) (lf 16980549813) (lf 16980549813))) (node (node (lf 1216014783430647814) (lf 1035935127282958366) (lf 9445624786226239815748) (lf 1216014783430647814)) (node (lf 2023615) (lf 1080958479038251036) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 1144050653250650208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747998) (lf 8781650052977196253192) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10330428896601853558792) (lf 954858787842981934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 864777996316704798) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 1112511163684077588) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293453) (lf 8191345238716696985614) (lf 3293453) (lf 3293453))) (node (node (lf 10671546511) (lf 131954483134528) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298226494919463764140) (lf 122052099407923) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342667) (lf 114359544709146) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 963853892469833752) (lf 130856648556636) (lf 10000343173)) (node (lf 131404458745999) (lf 139654084452478) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295802005) (lf 954868680561950784) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 693629113432489992) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161191059) (lf 109964250382376) (lf 8707800060372300988486) (lf 14161191059)) (node (lf 12416622761) (lf 7084387479601361141788) (lf 12416622761) (lf 12416622761)) (node (lf 995415378645057692) (lf 9127223304) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9408965512754617893054) (lf 693632411967373326) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253513) (lf 109963243511860) (lf 1253513) (lf 1253513)) (node (lf 17114325167) (lf 9150368779262130241576) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 1071941381091909658) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359007) (lf 9445426601454356086804) (lf 3359007) (lf 3359007))) (node (node (lf 1581213) (lf 16107765899) (lf 1581213) (lf 1581213)) (node (lf 1679555) (lf 1026915279752134700) (lf 1679555) (lf 1679555)) (node (lf 1080995317913796782) (lf 1071964475467087940) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3195229) (lf 1062934181703024666) (lf 3195229) (lf 3195229)))) (node (node (node (lf 9597689991) (lf 878294296783290396) (lf 999907975236206640) (lf 9597689991)) (node (lf 434227) (lf 900818891721572376) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 116561655103572) (lf 122609976631447) (lf 122609976631447)) (node (lf 16846250171) (lf 882780298319101960) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670547) (lf 1144006673658003496) (lf 9445723872015111913552) (lf 117108525670547)) (node (lf 137451705688242) (lf 1144024266984898588) (lf 137451705688242) (lf 137451705688242)) (node (lf 105785658228184424395685918) (lf 98415820537870) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002305) (lf 130851414065166) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8043492070650799079562) (lf 1144021519816441908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 581699) (lf 131952670408744) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 14765416540) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1062930883168043028) (lf 3359031) (lf 3359031))) (node (node (lf 15369314437) (lf 131955624009812) (lf 15369314437) (lf 15369314437)) (node (lf 1062970472298815684) (lf 1026930677881012270) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1007699) (lf 1112510068198965328) (lf 1007699) (lf 1007699)) (node (lf 3178861) (lf 8191291202118238208026) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10268778631) (lf 1116999920441557020) (lf 1062957271447273532) (lf 10268778631)) (node (lf 466995) (lf 900812294920142876) (lf 466995) (lf 466995)) (node (lf 136353804779672) (lf 1144040762612105318) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224768237) (lf 7674737322161552801800) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1677910023) (lf 1026927928967725100) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311925) (lf 1135039057962696732) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922192) (lf 9932529684) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3227907) (lf 8117450176030667472910) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 1135014320964337722) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172896167502018) (lf 900818893063749676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307900350637) (lf 114354578415664) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522881) (lf 9445624759837960749076) (lf 3522881) (lf 3522881))) (node (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 22549364817) (lf 9298023803242437673012) (lf 22549364817) (lf 22549364817)) (node (lf 8389599349) (lf 1062971565836959838) (lf 8389599349) (lf 8389599349)) (node (lf 3375481) (lf 14898937904) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 13288128572) (lf 548869)) (node (lf 15503581351) (lf 126453166162016) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 1144024268595511348) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 1071986465699643500) (lf 8389566549) (lf 8389566549))) (node (node (lf 13490135177) (lf 756691608145297438) (lf 1153030364848504892) (lf 13490135177)) (node (lf 93696104730989123072213014) (lf 1080956280014962716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 1144052857240010876) (lf 8255168603) (lf 8255168603)) (node (lf 141304224653533) (lf 9445624753240890982408) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671562903) (lf 1116987274916986924) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 6641602572536254922782) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 81371846803476) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 7674737325460087685134) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 954868683447631936) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 139104396091597) (lf 122052099334192) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260741) (lf 9445669795834234535956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 878287699444989976) (lf 122059079008326) (lf 1335443)) (node (lf 1351139265865973805) (lf 131956831969382) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 12544308434414017740820) (lf 1135009369001033786) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 666607515668217864) (lf 991351) (lf 991351))) (node (node (lf 783713206178758790) (lf 1144001176099864606) (lf 9445669822222513602628) (lf 783713206178758790)) (node (lf 4362543157) (lf 900815593455075356) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1117024664419237990) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985951) (lf 666610813397794830) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1261038683667202056) (lf 1035935128356700206) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228243487) (lf 131951999320094) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 84665818284058) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 8781650056275731136526) (lf 3293455) (lf 3293455))) (node (node (lf 122606218076303) (lf 1144019867797536832) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512009) (lf 1035937877001551916) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 1112497972765573188) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293521) (lf 84666422263834) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1613957) (lf 1035911486507892760) (lf 130857722298476) (lf 1613957)) (node (lf 1071961176664227982) (lf 1144052853146370172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1116998268757999680) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8707556831907562078216) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 107213658783784) (lf 8781641079862801956934) (lf 1220629)) (node (lf 16711688377) (lf 9297996768450533867548) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 891787497708085256) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 8707556835206096961550) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10404368998033204142098) (lf 107214464090164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222010417) (lf 9150449844055423057960) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121016361) (lf 491571) (lf 8121016361) (lf 8121016361)) (node (lf 3440943) (lf 114359142055956) (lf 3440943) (lf 3440943))) (node (node (lf 1859747) (lf 138551888470140) (lf 1859747) (lf 1859747)) (node (lf 1925315) (lf 1144008871808598060) (lf 1925315) (lf 1925315)) (node (lf 132507192107217) (lf 990900775847247923) (lf 132507192107217) (lf 132507192107217)) (node (lf 3211615) (lf 8191237158922709663770) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 1062963868517138480) (lf 11208351879)) (node (lf 1532083) (lf 109961364111384) (lf 1532083) (lf 1532083)) (node (lf 16711868617) (lf 126457259802720) (lf 16711868617) (lf 16711868617)) (node (lf 70926889492573) (lf 1062924286098276360) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136316053) (lf 837764098019508268) (lf 9445795929609149972560) (lf 117110136316053)) (node (lf 35738222026797) (lf 1026906483659112476) (lf 35738222026797) (lf 35738222026797)) (node (lf 139652943790294) (lf 1112496869630050318) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304224751809) (lf 990869989521489934) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1946378261) (lf 954865384912748602) (lf 1946378261) (lf 1946378261)) (node (lf 1728707) (lf 1080990365681238056) (lf 1728707) (lf 1728707)) (node (lf 1126030764565946594) (lf 15973376110) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3522871) (lf 7305793440084505690132) (lf 3522871) (lf 3522871))) (node (node (lf 810742502202294404) (lf 1144030862913814612) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 6375989319) (lf 1135002771931267118) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1071971067906097203) (lf 2007251) (lf 2007251)) (node (lf 3342701) (lf 8707854079378573721626) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 15838576700) (lf 1106053)) (node (lf 26940786663433) (lf 136348770959456) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1080989266974900276) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 639585917098639368) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 878307491057238046) (lf 1062971565098647612) (lf 1269899)) (node (lf 1515671) (lf 6641602571436743295004) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 131955757416534) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975708) (lf 8781587002582412951560) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671546503) (lf 1144008872681259052) (lf 10671546503) (lf 10671546503)) (node (lf 95509714830349899919687724) (lf 1080958479172468766) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852630117) (lf 891794094777851924) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8781541969884674048014) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 105562445185088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027736550504384708614) (lf 1080966176693501996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127590573) (lf 130853897093168) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 8707863083279293595668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 878300893584719896) (lf 120960238452816) (lf 1089541)) (node (lf 61026184060967) (lf 1135033563021803622) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916693) (lf 1135039059975962682) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 8117233999950018412552) (lf 2040055) (lf 2040055))) (node (node (lf 1712265) (lf 783718703467708456) (lf 9445723865418042146884) (lf 1712265)) (node (lf 4362543145) (lf 6862999529118679597084) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 135798813253640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824415) (lf 8117234003248553295886) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1253527) (lf 1116999921649516590) (lf 1253527) (lf 1253527)) (node (lf 12953575599) (lf 900814494748737576) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 882790193923776538) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 693635709696950292) (lf 3375385) (lf 3375385))) (node (node (lf 1302685) (lf 117661167083606) (lf 1302685) (lf 1302685)) (node (lf 14027399305) (lf 1144024268058640428) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538181550126) (lf 999906875724562483) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3490133) (lf 990876586591256602) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617319431) (lf 1116976279800709144) (lf 936856480001851440) (lf 2617319431)) (node (lf 35737416622121) (lf 702645111196188696) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 1080990367291850816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 108860778528776) (lf 17114833147) (lf 17114833147))) (node (node (lf 46732801155093) (lf 1035935127954047016) (lf 9445732873716808532038) (lf 46732801155093)) (node (lf 9150449853405299277976) (lf 9298023790048298139676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 990866690986631176) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 9529950222) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 102815008792731) (lf 131953476067380) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788228421268288241712) (lf 1035937876733116456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 197918938923048) (lf 13288128563) (lf 197918938923048) (lf 197918938923048)) (node (lf 3260721) (lf 130851816718356) (lf 3260721) (lf 3260721))) (node (node (lf 12148121763) (lf 963886881576763476) (lf 12148121763) (lf 12148121763)) (node (lf 1053962173263921290) (lf 1135039059036438572) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 132507124990160) (lf 1112518863621029958) (lf 132507124990160) (lf 132507124990160)) (node (lf 3490145) (lf 7674737332057157451802) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7305658333200028598407) (lf 963877533110681628) (lf 1071977664975962160) (lf 7305658333200028598407)) (node (lf 11363716799950966136882) (lf 1134990677303361560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295834777) (lf 139651399532640) (lf 14295834777) (lf 14295834777)) (node (lf 68726792364093) (lf 7305793433487435923464) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822122132367603810436) (lf 109964250415148) (lf 9445732885811436437596) (lf 7822122132367603810436)) (node (lf 33539064504349) (lf 1144000075715575836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 936847138313863182) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9482770506747171700928) (lf 882783596854083598) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 6241361947) (lf 107214866743354) (lf 6241361947) (lf 6241361947)) (node (lf 1459212463387459588) (lf 9298275998224501112872) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639370194860933164) (lf 4026949680) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522875) (lf 8707745989688981749780) (lf 3522875) (lf 3522875))) (node (node (lf 1026919682631024772) (lf 1035945571368353878) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 6375989263) (lf 7084387492795500675124) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 1153035865829670992) (lf 2056419) (lf 2056419)) (node (lf 3309935) (lf 8781650062872800903194) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 114362363281476) (lf 1597573)) (node (lf 11342766217) (lf 139647305891936) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 864793389479493690) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 7674485120582419595272) (lf 16712114357) (lf 16712114357))) (node (node (lf 147337511141380) (lf 963877533244899358) (lf 8191246189211708604484) (lf 147337511141380)) (node (lf 1466519) (lf 7822194192156302082076) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 138554572243040) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 8781641045777941495816) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1080962877219045406) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 990873288056397844) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 8707800029585975410702) (lf 3195149) (lf 3195149))) (node (node (lf 10671579279) (lf 1035933476740448320) (lf 10671579279) (lf 10671579279)) (node (lf 963880284776317062) (lf 864785692898099244) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298240007368016167084) (lf 108863664209980) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162443) (lf 10335158298) (lf 3162443) (lf 3162443)))) (node (node (node (lf 172037) (lf 109961364463640) (lf 140751448047696) (lf 172037)) (node (lf 11142328850567662002214) (lf 138554572365948) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 1117002671636545600) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 9445399573259522048008) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 864783496760524840) (lf 8781713136357328388164) (lf 1812127763)) (node (lf 8120639529) (lf 1080962877084827676) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 806225706286743560) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099734106302) (lf 9445399576558056931342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094446217) (lf 878304193998700596) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 783718700582027304) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 936847139119169562) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522841) (lf 7674539170375017906196) (lf 3522841) (lf 3522841))) (node (node (lf 1581215) (lf 125357748936804) (lf 1581215) (lf 1581215)) (node (lf 876623) (lf 963864884700430380) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 1062957276212330564) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424599) (lf 891797393312808986) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 1143997877564981272) (lf 1071964470836232240) (lf 4764852231)) (node (lf 1369129474381430824) (lf 1080958478769815576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038151) (lf 9298276011418640646208) (lf 14967038151) (lf 14967038151)) (node (lf 17114816747) (lf 129751499767816) (lf 17114816747) (lf 17114816747))) (node (node (lf 83418980840616371454885892) (lf 1116999921246863400) (lf 8191345275000580702288) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 131954818383900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 9529876494) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14167680481138641207360) (lf 120955809267726) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 120409073901723) (lf 1135006071473012788) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248559289) (lf 1144024267790204968) (lf 17248559289) (lf 17248559289)) (node (lf 7449960547) (lf 13960110160) (lf 7449960547) (lf 7449960547)) (node (lf 3391797) (lf 936830091722620948) (lf 3391797) (lf 3391797))) (node (node (lf 11611218053) (lf 1035944471856726100) (lf 11611218053) (lf 11611218053)) (node (lf 14832738501) (lf 9372080991117006307372) (lf 14832738501) (lf 14832738501)) (node (lf 1007733) (lf 1153057307581481030) (lf 1007733) (lf 1007733)) (node (lf 3309929) (lf 8781541976481743814682) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188972292462395396) (lf 131951865454620) (lf 1071986461069115440) (lf 1188972292462395396)) (node (lf 16443187381) (lf 9371657643955939688476) (lf 16443187381) (lf 16443187381)) (node (lf 117661972889752) (lf 1144039663100477540) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852675792889672121417788) (lf 8707745983091911983112) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7822230220957885309060) (lf 963877534184423468) (lf 9445804944504986124382) (lf 7822230220957885309060)) (node (lf 68723570860061) (lf 1080990364875931676) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 1062947927880466446) (lf 70925010313297) (lf 70925010313297)) (node (lf 1157563659344281792) (lf 1071934784022216718) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51131384569877) (lf 1116994971498381370) (lf 51131384569877) (lf 51131384569877)) (node (lf 125908377215173) (lf 1080959579623637036) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104396091627) (lf 108856349188144) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 8191246162823429537812) (lf 3375425) (lf 3375425))) (node (node (lf 6912548903) (lf 1117010364661170262) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 9297996781644673400884) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 1062970470351863900) (lf 1859763) (lf 1859763)) (node (lf 3424627) (lf 13288128560) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 130855037943876) (lf 1597575)) (node (lf 4094042157) (lf 1117018065000661092) (lf 4094042157) (lf 4094042157)) (node (lf 64327672045589) (lf 131954818629690) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 9445372551661757775880) (lf 16443547861) (lf 16443547861))) (node (node (lf 1216014783430770703) (lf 1116979578335592478) (lf 8117504248913009967172) (lf 1216014783430770703)) (node (lf 1368215) (lf 9150359765465805717532) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 1144052852273938528) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 9445732839631948070920) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1261021641035644936) (lf 954870335063883822) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523358271) (lf 1080969474288910366) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1062947928283119636) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8707854072781503954958) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1116998270033264704) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 9298023798844391161900) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007367613317292) (lf 135805658841148) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178833) (lf 120956614574106) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122437) (lf 963877532842246168) (lf 140752253354076) (lf 1122437)) (node (lf 104465350049934) (lf 1135043454868357240) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443416725) (lf 1080980471687053376) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 7231817306008113594376) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403111059) (lf 954855489308098600) (lf 8781587036667273412678) (lf 10403111059)) (node (lf 12416622745) (lf 900822190524940316) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 12013600776) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 7231817309306648477710) (lf 2105473) (lf 2105473))) (node (node (lf 1515673) (lf 109964250480692) (lf 1515673) (lf 1515673)) (node (lf 17114325151) (lf 9371729708147047514152) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 1153006175592538138) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408159) (lf 9932505108) (lf 3408159) (lf 3408159))) (node (node (lf 1581209) (lf 16107765955) (lf 1581209) (lf 1581209)) (node (lf 1794253) (lf 1035922479141093420) (lf 1794253) (lf 1794253)) (node (lf 1144046262788374702) (lf 1112519962998456388) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3277149) (lf 1071941381091983386) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10134560903) (lf 774704907143184412) (lf 1062958370958917680) (lf 10134560903)) (node (lf 483379) (lf 9150395792063801491480) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 131955624050772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 891787497708060680) (lf 16846119099) (lf 16846119099))) (node (node (lf 117110136283283) (lf 1144021519011135528) (lf 8707863116264642429008) (lf 117110136283283)) (node (lf 1126004372998078618) (lf 1080980469271134236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 135799215980558) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358969585) (lf 140747018862606) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8043618172539944263818) (lf 864793392365174842) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 680003) (lf 1116985074618466344) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 14898937907) (lf 15906726115) (lf 15906726115)) (node (lf 3408183) (lf 1071938082557001748) (lf 3408183) (lf 3408183))) (node (node (lf 12148121733) (lf 1117009265149542484) (lf 12148121733) (lf 12148121733)) (node (lf 5436465223) (lf 1035937877135769646) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 999913472794427443) (lf 1007667) (lf 1007667)) (node (lf 3195245) (lf 8707800036183045177370) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11342520455) (lf 1134992877333479452) (lf 1071964470836232252) (lf 11342520455)) (node (lf 466967) (lf 7822176177757792567324) (lf 466967) (lf 466967)) (node (lf 136353670561944) (lf 136355549610104) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224768221) (lf 8117459179931387346952) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 5838675991) (lf 1035922481624170540) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 1144046257217454108) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088905808) (lf 12013699092) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3252619) (lf 8191237152325639897102) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 1144016569262653498) (lf 121506572230805) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 7822230229749414133804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639725) (lf 135803645329456) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 8117504222524730900500) (lf 3547567) (lf 3547567))) (node (node (lf 15503532199) (lf 1144031962425442390) (lf 15503532199) (lf 15503532199)) (node (lf 16174948557) (lf 954873084245606452) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 1112518865231642718) (lf 8121131109) (lf 8121131109)) (node (lf 3408249) (lf 15838576688) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 13959299132) (lf 155655)) (node (lf 15503515783) (lf 126456924258400) (lf 15503515783) (lf 15503515783)) (node (lf 14698586323) (lf 1080980470881746996) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 1112519965682810988) (lf 8389566517) (lf 8389566517))) (node (node (lf 13490266249) (lf 774706006654812190) (lf 999920069864292412) (lf 13490266249)) (node (lf 1515699) (lf 9150341751067296202780) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 131955623198804) (lf 6376087579) (lf 6376087579)) (node (lf 139104664527069) (lf 8117504215927661133832) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429659287) (lf 1116999921515298860) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 7084324430306089467934) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 81367887405076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8117459183229922230286) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 954870336271843392) (lf 34636696870927) (lf 34636696870927)) (node (lf 12027736550504854511682) (lf 7084387488397454164012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091565) (lf 122057803939888) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 8191345242015231868948) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 756688309610414104) (lf 129755660517446) (lf 1597587)) (node (lf 1933485) (lf 1117019160754192486) (lf 1933485) (lf 1933485)) (node (lf 12544308438262509764628) (lf 1144016568389992506) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1040503) (lf 7231790284410349322248) (lf 1040503) (lf 1040503))) (node (node (lf 1171593) (lf 1144021518340046878) (lf 8191345268403510935620) (lf 1171593)) (node (lf 3825639465) (lf 783712103512260636) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 1135043461646352504) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887647) (lf 7231790287708884205582) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893333) (lf 131953073414190) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 1134993975838244894) (lf 8523341871) (lf 8523341871)) (node (lf 7449927779) (lf 98416625844250) (lf 7449927779) (lf 7449927779)) (node (lf 3326223) (lf 9445732842930482954254) (lf 3326223) (lf 3326223))) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 14027399365) (lf 131954818514988) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538450182222) (lf 936856486645727300) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3342673) (lf 882790193923751962) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 1035935126880305176) (lf 107756703416368) (lf 1105927)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232641470535) (lf 1135012667535917120) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523833435) (lf 9127198728) (lf 8523833435) (lf 8523833435))) (node (node (lf 15944596496403) (lf 1026913083346157608) (lf 9445723866517553774662) (lf 15944596496403)) (node (lf 12416524441) (lf 900825489059872796) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 1112497968739041288) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023808577) (lf 8781343811501069385742) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10404369013426501156891) (lf 1026919680415924276) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 70922862567473) (lf 9371810772940340330536) (lf 70922862567473) (lf 70922862567473)) (node (lf 8120999977) (lf 1466428) (lf 8120999977) (lf 8120999977)) (node (lf 3457327) (lf 120956211920916) (lf 3457327) (lf 3457327))) (node (node (lf 11611218083) (lf 139651399639166) (lf 11611218083) (lf 11611218083)) (node (lf 1925339) (lf 8486529189186280128556) (lf 1925339) (lf 1925339)) (node (lf 141303419363537) (lf 1112510067527876678) (lf 141303419363537) (lf 141303419363537)) (node (lf 3318163) (lf 8707745992987516633114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 109961632899100) (lf 1071971067906097200) (lf 13355835527)) (node (lf 1466531) (lf 131954818351128) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 16107765856) (lf 14430052505) (lf 14430052505)) (node (lf 70926889492541) (lf 882780298319200264) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 117108525670533) (lf 878304193461829676) (lf 9445804936808404729936) (lf 117108525670533)) (node (lf 35738222026781) (lf 131951865102364) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610177982622) (lf 891811142040076302) (lf 122610177982622) (lf 122610177982622)) (node (lf 141304224686273) (lf 999877188910448654) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 33537051025429) (lf 963872584167505978) (lf 33537051025429) (lf 33537051025429)) (node (lf 1859779) (lf 1117024660258488360) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 15972884590) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682631073954) (lf 1144030866671910996) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7449731143) (lf 1144009971320225838) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1071971072536854608) (lf 2007219) (lf 2007219)) (node (lf 3162479) (lf 8781641055673546145818) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 15972810812) (lf 1138821)) (node (lf 2751782921) (lf 136352529055840) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 1117024661063794740) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 639585917903945736) (lf 16980582645) (lf 16980582645))) (node (node (lf 17985404932) (lf 109961767116830) (lf 1071978764487606332) (lf 17985404932)) (node (lf 2023609) (lf 6862963500321660567580) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 131956696973408) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606910172) (lf 9445669789237164769288) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429708439) (lf 1144021519279570988) (lf 14429708439) (lf 14429708439)) (node (lf 95509714830349899919687708) (lf 9297933719155262193694) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7315693637) (lf 936830091722645524) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9445624756539425865742) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777399830) (lf 107215269396544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217821735768159698950) (lf 9297996777246626889772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497500845) (lf 107764152565820) (lf 130307497500845) (lf 130307497500845)) (node (lf 3227975) (lf 8781650059574266019860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73733) (lf 878304192119652376) (lf 122059750096976) (lf 73733)) (node (lf 34637904994319) (lf 1144040762276560998) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 954873085050912832) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089207) (lf 8191020976244990836744) (lf 2089207) (lf 2089207))) (node (node (lf 13959807112) (lf 810740301231980584) (lf 8707863109667572662340) (lf 13959807112)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 114361222750288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140204578824383) (lf 8191020979543525720078) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10268876937) (lf 1135002772938129454) (lf 10268876937) (lf 10268876937)) (node (lf 12953575583) (lf 774711501327269928) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 882790197346467866) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 693635710502256660) (lf 3408153) (lf 3408153))) (node (node (lf 12953313437) (lf 117661167542358) (lf 12953313437) (lf 12953313437)) (node (lf 936859236700815496) (lf 954857685445673004) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203907735787) (lf 999906881429028932) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539285) (lf 1062934181702926362) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 1116999920173121560) (lf 990899676335603760) (lf 4764803079)) (node (lf 35737416605737) (lf 1080949682676662296) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 1117024661869101120) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 114358336749576) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 131952670761000) (lf 8781713137456840015942) (lf 46732801187861)) (node (lf 1531963) (lf 954873082634993692) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 999873890375589896) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889394241) (lf 107761669537806) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 102814874558611) (lf 131954483036212) (lf 102814874558611) (lf 102814874558611)) (node (lf 11806492703664705601592) (lf 131954818482216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 197920146898984) (lf 13289021510) (lf 197920146898984) (lf 197920146898984)) (node (lf 3309873) (lf 81367887380500) (lf 3309873) (lf 3309873))) (node (node (lf 15369347235) (lf 116557561462868) (lf 15369347235) (lf 15369347235)) (node (lf 14027432133) (lf 1144046258291195948) (lf 14027432133) (lf 14027432133)) (node (lf 1153054011731837136) (lf 1071965570347876403) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3514795) (lf 8117459189826991996954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 85771235885084) (lf 1062971565098647600) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852185) (lf 1035953272043389028) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419804) (lf 7674728314962298044424) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7822230220957885309074) (lf 954857688331354156) (lf 9445795936206219739228) (lf 7822230220957885309074)) (node (lf 68723570860085) (lf 8486529180390187106332) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 936826795805245454) (lf 53332690051153) (lf 53332690051153)) (node (lf 1157564759124410560) (lf 891790796243042318) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 51131384569883) (lf 1035935129162006586) (lf 51131384569883) (lf 51131384569883)) (node (lf 1459221259480481796) (lf 9372080988917983051816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517228) (lf 12012978224) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3277117) (lf 8781532965983954173972) (lf 3277117) (lf 3277117))) (node (node (lf 1026919682631073924) (lf 1035945575126450262) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 7449731087) (lf 900822192135553076) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 1153057308252569680) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 9445732849527552720922) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 120959433146436) (lf 1138823)) (node (lf 12416524425) (lf 139651063988320) (lf 12416524425) (lf 12416524425)) (node (lf 46734814781461) (lf 1080969476167958586) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 8190993954647226564616) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 86870747512862) (lf 8707755023276515573828) (lf 1171471)) (node (lf 1564839) (lf 774704904257503260) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 139654083887200) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726687) (lf 9445723832432693313544) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 13745439023113) (lf 109962840858670) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592315) (lf 837756398552432670) (lf 4362592315) (lf 4362592315)) (node (lf 15906676963) (lf 990890334245060628) (lf 15906676963) (lf 15906676963)) (node (lf 3244301) (lf 8781587005880947834894) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1035935129564659776) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 8486367059599694495788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855504637150434525356) (lf 120952453562419) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195211) (lf 10335256602) (lf 3195211) (lf 3195211)))) (node (node (node (lf 565253) (lf 109964250251288) (lf 122060555403356) (lf 565253)) (node (lf 11142328850567594819598) (lf 138554572824700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832803989) (lf 1135017070146060352) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515448) (lf 84671522357256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 878307491728326696) (lf 8117504250012521594950) (lf 10134659219)) (node (lf 8120639513) (lf 9150395794262824747036) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 666607519627640840) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099733975230) (lf 84671925010446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268876937) (lf 864790093830291508) (lf 10268876937) (lf 10268876937)) (node (lf 17114325179) (lf 8486285992607378423848) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 990876586591281178) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162395) (lf 8117261028144852451348) (lf 3162395) (lf 3162395))) (node (node (lf 1286297) (lf 126457260105830) (lf 1286297) (lf 1286297)) (node (lf 876635) (lf 1080981569856520236) (lf 876635) (lf 876635)) (node (lf 140203773452463) (lf 1112518863486812228) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490135) (lf 990876586591354906) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764917767) (lf 1144021517937393688) (lf 936857579513495600) (lf 4764917767)) (node (lf 1369129474381414440) (lf 9297933715856727310360) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967038103) (lf 9372062987713613070400) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 130851011411976) (lf 17114816731) (lf 17114816731))) (node (node (lf 99516071190675) (lf 1134999474403246120) (lf 8707854109065387671632) (lf 99516071190675)) (node (lf 138001528610971) (lf 1117002669220626460) (lf 138001528610971) (lf 138001528610971)) (node (lf 105784551419033653416149022) (lf 12013649934) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002361) (lf 122055320911886) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 120409073868947) (lf 1135014320561684532) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750441922744) (lf 954855486422417448) (lf 140750441922744) (lf 140750441922744)) (node (lf 8255299691) (lf 13959618640) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 990873288056373268) (lf 3506485) (lf 3506485))) (node (node (lf 15369347241) (lf 1035944475614822484) (lf 15369347241) (lf 15369347241)) (node (lf 15906480325) (lf 864786792409727022) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 990906273405468723) (lf 958547) (lf 958547)) (node (lf 3441003) (lf 9445624763136495632410) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188972293469052934) (lf 131954482839580) (lf 891820483057057852) (lf 1188972293469052934)) (node (lf 16443154581) (lf 6346436651858344083484) (lf 16443154581) (lf 16443154581)) (node (lf 136353804877976) (lf 131956832010342) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852565098911132447113276) (lf 8781532959386884407304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 94567328907308) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 9150620974244193681436) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585320401457348688) (lf 1071955127135223822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 6241624093) (lf 1116999922454822970) (lf 6241624093) (lf 6241624093)) (node (lf 125908377247941) (lf 6862999537914772619308) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057873069) (lf 108863664209968) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408193) (lf 8707754996888236507156) (lf 3408193) (lf 3408193))) (node (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 22549241934) (lf 864790090944610356) (lf 22549241934) (lf 22549241934)) (node (lf 9224480056518695862450) (lf 1062971565098647603) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3539315) (lf 13959299120) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 140750642741316) (lf 1204363)) (node (lf 59927477755949) (lf 1135032459752079460) (lf 59927477755949) (lf 59927477755949)) (node (lf 12544308438262509879364) (lf 1135017069743407162) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547829) (lf 5682263782215928414216) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671480967) (lf 1116999920575774750) (lf 8191291225207982391364) (lf 10671480967)) (node (lf 2023591) (lf 9297933718055750565916) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 1080990369707769956) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634616894) (lf 9445795890026731372552) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261038683667218452) (lf 963865987097739310) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228341807) (lf 109961766764574) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 1153002877057654804) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 8781641049076476379150) (lf 3162383) (lf 3162383))) (node (node (lf 12819095695) (lf 1116999922857476160) (lf 12819095695) (lf 12819095695)) (node (lf 110514274869385) (lf 9371810775139363586092) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 891820483057057843) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 122056126218266) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 83572212629528) (lf 129757271130206) (lf 13221568645)) (node (lf 130854635823270) (lf 1135043458626453624) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206597) (lf 1026926274868412480) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 7305604282303086018568) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 954870334661230632) (lf 9445669823322025230406) (lf 14161207443)) (node (lf 16711622837) (lf 837755299040804892) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 74770817638408) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70927023841401) (lf 7305604285601620901902) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12416393353) (lf 954870335466537012) (lf 12416393353) (lf 12416393353)) (node (lf 9371810785588751483038) (lf 900825489865179176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 417840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440927) (lf 9932603412) (lf 3440927) (lf 3440927))) (node (node (lf 105563720745112) (lf 136352864755832) (lf 105563720745112) (lf 105563720745112)) (node (lf 1925325) (lf 131952938844204) (lf 1925325) (lf 1925325)) (node (lf 1144046262788341934) (lf 936857586157355078) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3293533) (lf 7305793443383040573466) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11208302727) (lf 878296495806578716) (lf 1071965570347876400) (lf 11208302727)) (node (lf 417827) (lf 900825488791437336) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 1135023667752697940) (lf 14430150857) (lf 14430150857)) (node (lf 9372081034554964132026) (lf 936823494652854280) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99516339658901) (lf 783720902490964012) (lf 8781650092559614853200) (lf 99516339658901)) (node (lf 137451504287898) (lf 963856088607408156) (lf 137451504287898) (lf 137451504287898)) (node (lf 122610245099679) (lf 882783596854009870) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358969537) (lf 882783596853985294) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 811075) (lf 1134999473396383784) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 14899634270) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 882786895388966932) (lf 3424567) (lf 3424567))) (node (node (lf 15369412781) (lf 1117009268907638868) (lf 15369412781) (lf 15369412781)) (node (lf 6376005711) (lf 1117002670428586030) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 999913478498795600) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3244397) (lf 8781587012478017601562) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13490004103) (lf 1135014318951071772) (lf 990900775847247932) (lf 13490004103)) (node (lf 516147) (lf 756690505747988508) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 138554572865660) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 8191246156226359771144) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2080563219) (lf 1035935128222482476) (lf 2080563219) (lf 2080563219)) (node (lf 68723839311917) (lf 9298275991627431346204) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 16577101844) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 8707745986390446866446) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 1144021520219095098) (lf 14832345237) (lf 14832345237)) (node (lf 8412634141899923931268) (lf 810742497369554988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 120952453488688) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 8191291198819703324692) (lf 3178821) (lf 3178821))) (node (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 16174948553) (lf 109963243159604) (lf 16174948553) (lf 16174948553)) (node (lf 8121131093) (lf 1071978769118249054) (lf 8121131093) (lf 8121131093)) (node (lf 3424633) (lf 15972810800) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p39995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1114011801f079220d42358411059618ec1628287104e0a9c31683cb0042005c48f839912c221148ba883f10931b2442488550c9a17dc283857f0d1521161448287054e096c315808d01fa259c4e7884511b61b2409189e50e5a193438482e10eb625944b8c3170509259e07e825b0c560234201860d019a0484396872f0e121c043d887550f56441c137842305c613c48ae896a92c318ac4c2898d1062100c30680cd01fa0484396872f0e121c043d887ab220e13c4211491f906a18ec162828b04d618b4010800f123e07aa4a0c8bd0e5d249e4f2860d019a1cca48fc021001e246c280839d0a4607942c68583146a461c4cc491785160a2435a85ed0a7120d616582c505120a1c123862b0c5a209c41a80fd122d246e280853a922f0a9c12d808d130226c436786c9138626ec4e3864d05c21ad44b085b10b6a0c5c17189b7122e07d4126828522ae0d2a465c777117b203c3aa488f8cb21ada422c1f503e6275448d919f13b120ee153825b041e447413847058e121d6c14242478c5a232c31f824705060a0415f82cb058a0a8c1448827108a11ac23289cb1282262441d89e90c1a033445e86cf0d920b8c4fc89f113fa09bc32687550d6a1c042da87770e09211631688cb0c7e091c42289b10c5a18fc1658475058a0a34144891f0c5a18fc16289810c5a18fc14486c9111e0b2c41a488f81f2271c32686b709c6223a48fc08d011645d407c891f1342228436481a909c6291248fc6cf1301236e4f086cf1309234e4aa86cf126d232e0108615001e22e630881ea915f008400b86b50d6e16d42d884572311091e123846b108b11844d64705908a247a123c705048e272c23289a8908b09341a54705857e2504232893a848f007c00782bf059603c41628827002e18341238629108a03343828465011232dc1098d048e0b096c15189890e0a22f2442c7550e021cbc08f4247858a0a2c1448827011622e44578989117a22140f9891f048e16cc4f848af858a119445789809183148c2c181e4915f119441388b9115e2114066860d05460a2c31688c10bda14e44d886cf118e19342d88a34918f1b3c36487330ca6291245cc8af117123061448287011a0b8441388af108a033430682a30516022c460873312d6221450481f3124216cc123473384b61b244be8705823e0b8c399826f0e0a1d5a460c289050e0234170862d104e1ad42d885b712e2249c0f98884908b0b2c16282890c5a20c442288b3907e45d4364884910aa19342d886b4915f07d44578885116622f61448287011a259c17086590ca627f436189f8917327b423289b691670a24143808d08ca26c44b086c905c219644e348af858a26242328980910b183412d82a3062e0b8c142875b0e121d4c1364827811a234c31688cf1186231c45a91770d92183c46d863f0c9a0a1c14482a305960afc35b86b505c2209c45784c50b6a16c4459825b115a232c18b862903ee22e4460846109c622f444280cd01f2468608f911b850a446c39648b98c5203f414287630e0a1edc88388bd08d622e2463c8c3119e18b40468021002e0b1431f85e10bce17e4308860f0c26185446388d7117a22bc360825b11b60cc435b86b505c213142da85b11166232c10486450c5213fc15080f708ae2304890c4032242441a8cfc2050b6614f28cec73110021de28cdc60f0c7d46660468881114a24344be919782820bc47cb51958be20a828c9c01f002e115c0ce8112a32319342fb518f879206cc273518d827602228c5c1130541462610482a0a30f1b3c50451858e0a1cca8c1ca3d22be25d28c0c4e3035145fe233917d941a0f244ce8c1b0d9e18bc51e864d0d661ad419e84e6a2f7099431786590bed45e623084e6a2ef235c45a86cf118545d641f88510d9e20c28b9c137011145c651e8a410d8626728b7c2231fe145b632282d384ba0b4a8b5c021001e07a28b4c08b22cf04ec0575165902e1ec2121c64d0d690906120829704851cae3f5872aa2c7123c0ad5161832e064c0af826505b617a415046938d261784347515f84ca194c16f515d84ca0b628adc6190d21456618c8351050a455e88d8774a2ab18c410085050a712d165a38b410d8a2d128a9cc4f194e1b0c65451519e3605dc779514f82fe110425d514d8c3a148a8a5c2c704311f5622a83948dff1bfc3ea47df8fbe1e0e3fc8782a2930b0410c829706ad1d163a2914790021d7a8a2c363072d306e5208a0d0d9226723f7c319063e0c9c60d47478fde1d1a8a1c2050a0214e247ec8fd0a8a22a28a0c091227f094489ec71510121d2a89dc3590a1e00cc1b746fd81221c5c37e878306dd44e6287856ca26f1c6489ac7eb0f7944ce20385f6a263156c1e6512f825e03aa896c4910bed44ae2e2855b0b2d44a6119809aa24f12541e65125809e01d2891c44b2243177c3d9911f901e1fca3c5c8070f15447614287532237205c3ad511980aa026a88bc713222b201c38f412b82560a82889c8070e6d444639c88090e41443e3f187c70e35443613e8283069d442e25186050ce51f363e787cca2130c5c12e82e505a5441e201844aa20b18c40fe82a0a2070cdc1705101866e43fe32c82dca1fb072c0ed802a994b0c6c1a8453f840a14fa5b3cca50a862d9a87dc1fd0a71041e22e810708f943e60fe83910a7543de0e381d50055297615282af14b9) (ReplayFast.packedGroup 6 0x14da4e3c9bf142a1afc50849bf8d961b1452249b7811625724d6c16d1f29261601080170b6216d4104498194121b2c51a497d90de1b1444049618436258436586c512fa0084007898106620d5c15c81e49303086c010800f148a2614349497d87960f0451c8a350d2619342cb89658c2e1a324b0c1bb12ca25ac046886f05e225f415c885586ae0cbc44b81411f2d083e0fa885507820f2425c84bb041e06ec4c0896111ed2606010800f0e0220fe30d861703d5083e0fa863510aa11dc1e083c90976083c0dd8970841f02341e083c90972457c25d86251302230c41f8a1512d60ad4398825d112e03e419089ad131a093c172820e935b0f041e481bb097526a60918989a30a200a4c0c6d1130219340dd89a49303086c010800f130206ec4cc89858afe07a24c0c68b0c3625f610d8021001e079242ac1f5086e10d442a49718d8a1b1c4c6496787fe174a4aec5b504812156010800f10aa086c4ae883b03c9259604688c784ca231a4aec08d0e0612dc8af895d0d8a1b444d288b513321934345857f0a8e26424aec08d11862634437896b049e0b947a781651f49215642a88f712ba1c0c4b0c8c114112576010800f1076089c0f58583141121561e483c10d961b14380883b10aa058c25f8021001e2554326868b03ca0084007858d03d5255651c88c1121920ee13182b904f11c0641d870090ab215425b887510ba23062c3822690ab00840078909146a089c426c58303d520ee36286d1134a23a44cc864d0b0e1a2a413c8c30d96235a3aac8bd0ff91c0e3808a110d9a2632380c6cb0da22682123c5450a8e091c3658a01141223045024247946a287c4608a2a83eb209c12381f512a21c0c41d81b7141a213438080cd13ba12dc3aa4701941a1c043aaca3d0d9e06ec4ce4701909a0a9c12d84b713ba11dc3068855113a03e408f872f0e021d54138483b8e06091c0fa83c9078221e44aa84bf107621344a880c9011a457c4ba82ed1e7d20ee38183c1079212ec123883a92ab007c0078947886e03ca460c5010042003c4604703848e1c0c4a38467137d253630b857f0a4617b434449478e0604ec1238a0d0046005c0de899d183645f43678a31147a16c43268399107611cc49586890c2e089c8b5492b8782008c007857f0b8a0e0c1d74703848e07d43818879141a023400f800f125606ec4ce86cf147a19340c0868d087a03c2495c1bb183521560d788548e07058c381485598361cc619e88548e0721e44a8808d0e060c1c17691828e0721e44a8808d003e003c42680eb01920d2e797816d1ec507d6123808d125621e44a38181128e091c0fa826307920f04010800f0972186c13c82b9183628c432688b90d15083e1a587750ef21c24381875b0e620a141078122928f091c495887902fe091c49588790376251a4a4c61b0d19251e506899d18361b3c51e861b0c9a1a3249dc7070ef524ae0fa801f001e058c4958937826603b2495c16303ea0f241e084bb048e07d44ee892b094a2832495c247137e07d44ee82630042005c495884d057a119c0968937036645fc60d8a310c5e0cf42d885b5231124de4fa8a0d0792023444e84e709963e1c0b28fe29257032c7a34927947a1b3c506491f8a02148a46dd19d0245234e4008730918f0cac16c41f5848e07d44fa845f137d2156046808b021e46020fac2471462091c506862104c6209c010800f03ea0ae442a8a410d8228f413c84370d2622e62bf858703d122ce062811e90ab0cc4422c2b906ad07d62228a0d04c6267460d917d0d9e28f40fa884d107711b44df41f58b6a24ac18c85b1144e07d43268445055a18ac046811501fa11ec41d81230e5a1c243ad9103050a09744ba483b811601bc170c3ff015d091e1708831048e11ac49d424790620b84123862d104e250c41d86110c7e0b1449b88d30d9225344ac857f0c9a1a2a41dc83112861114011801f0792104431683cb0042251c41d863f050e0a24162893711a61b244a689590c9a17dc35a85b10a0d20ee31685e10c1e234c4aa86c1129a256419886b50b62150c4a448358c5a184448d828b0c7d20c63168615057e18fa170c02104d6003c31682e1117218fa3f8c0cd023d1136407872e85c3209c153826b048e18ac316801f001e0a1c14482c50c760b2c41a846b01e221142268985131a20c430680cd01fa0b844ae87f1134a20ec32686b7098a441c3d8c7b10e122126396811e907726144c683c9078212e44d084a31e8d1fc6315832310750b8604682e10ca619644d086c1134911362228023003e0f242088289050e18ac42480fd089a273c30680cd10aa17b43f8896b0ca645ec50886c314291fc6306862b0fe1215604682e112d61fc618b883a8e671c243f885de889b03f41458289050e0a9c3158445011a1b2442a844d05c21ccc4ec89e50b62245a399c0fd0c561834066811f0e661cb435b8709098a1ec4883444d81fa18ac2f688db0a76100c0668385023e11348b2872c90ab1b24011801f0792104415388550bda236c30680cd116645ec46348db91b619344f248b38d9e0a9c12d860d019a047c399872d0c9a1c2451589790eb607d44b848558d920f24153808d05c2215427386b7124d2156367885512f2236c18b860d019a20ea42ac3c907821a340d684ba9093008c00f83c908220f2c0109175107e22cc4244845848e)) (q (ReplayFast.packedGroup 6 0x2eaa8c1c47d027a04ec15083530de616cc05791819e5e02928bfc6a30d5217dc1508639027a11f28bec3bf078218f415086a9047602942de83bf077a1b8c31e8639054217dc19a865ea28300bc1099140a2ef1bd42da86eea2070f7c80c50ff87be0f5c80c917707ae0f741f183bf077a43fc88185c30d4e13a42de80a308aa3bda8bbc3d907ae0f741ef83e3077a45c48ba8efb1f72424a8bac3dd07c60ef427a8f031f72426a8b8d0b309ea429a8abc63d08ed451e3e3874ea2070f741f08455213143fe1eb83e107c60ef427384e50d4e06847804fb988aa3e960d084e6932300dc4c84f4f80860f54220837c9e5f066c0cf82a0996f00d404a910f0ad9306e3e387e2948b01141c04a41878e139a51ec5af0799223e3178337111d1ade31786b6947300fc1d58380934b0b2410c49a184c6037c15e827885b3099416c499da2e226744d086bf1349267636386cd14891c263848a30924f01cc38fc71f100e1c2a381c99d0e06249a51ac28d051206a23cdc79b077128ae3c0879e944f00dc50fc09114230fd4506c71d0ee61e9a16cc33505b1281641880ea94031c5c03a870f8ff21c3a440c8090fb9083e35e820e90df21bc360888093f31b7423d49f588f611d436e89f18c26253216ac25d02820b524f6c25d05a927963ba89e1902e2052465c8cb06992676381899c93bb121c0c4814493b302cc0a249cf930a02423c0c8090f01271e0a289c3a2261c4a4c8c991011d26fe21b84ba93230db44c2c71d0ee61e224c0c78f0ff21c8a4bec7c3100e1e724bcc3f1015d1dee3bd877d102525d604380ae92e303341374767902e1d9a4b5c339047925860fe853a926f007c007893690f30cb443c4885910a09ba4acc62d2335255622a84e6928704ec0df492b875a0862482c4290bed22be30b857f0d1121e60fd823c841f083c41881f5041e098c15d861b04f20f241e088790c9a24ac3464879841e07d413182bb0c36074c13c808d22be0f24161835702660a6414d832f09d221e4074817f128622762f7868c90f30f24274808d2332227443c897d0d8a23dc8cb8896913b25d4362896a90f302344828a0d113a21e417888ae928711f423b845d074a4522495c43711fb05fc25d420f83ea083c461c62d0592466a39fc33b0b75083e0fa820f048e0b04518875912a1091e5048a310da22662107c1f5041e1cfc123863f852e0a2410c42478c7e193410783c90782008400788c309761a343498617048d230e31f864d0c5e1ad435b81f5041e1cfc0db847d08ee115449589668e7f04ec380c08708f918fe10781f50042003c161863f037211f48a483ad0e02174a31fc2c3011a457c1e483c1097623f4461869285870b0c60d420f8042003c30c820f096e1a3434985e90c9a18fc39f894292a328243628a388c7f18fc0fa49438042003c4aa420f8c3202348af81f50042003c10789430c9a1a2c4a889558e0228c24a8c62f0c7d250e0fa894318362536316863f859218fa4a1c1f5058223f448dc62d0c7d23f616083c9011a28344ba895110f229041768357065e227427488af899a05047dc4855826603aa107c619041e1a34349864d1185083e0fa8619041e0b04046915f115e193433f897d11fa246c4b582ed10a9246e16086c506ae089c1979198915f1864107868b115e230a47ec9430d8a2562461c021001e1cfe39f86c50e0228e239fc021001e1cfa457c1f5104f0b043acc33106ad083e161864d0d160084007820f0e7f2824380c57f048f161c0f6420f8042003c36887011332086c2bf81ec83eb091c0fa820f0586193439f88c3141218bc2a28547140a273c500473f83ea1b44107824705862664326899088cf0a148a3873e858725c44a6420f837a083a123c20f03ea1c0c4138981138e0b0c317833108ce04b40d98759115e0a841318246915f07d44c089c7041e1c0c19881b3136e18bc1e48021002e08244c286b90d6a139c2f684550a6d119e198862f058604b4233918f0d6e1ae42f889850541119e1e08023001e118c233837c8eb318bc1e485e10bce1adc45784e68d1f0cdc34747078e0e1d62137c25b04dd235e317864d0d65233e3fe88a1901e1eaa428c9890241213613182b90c3609e23adc63112351c2651a86cd13311a3e046837584ca43fa170c2270042003c426420f83ea0084007820f06ea0b8447b87090d1e1c0c4c08331044e0d5c2c182b903d51a3e47b87090c9a28242c3868e8e13271c3848a0885c30dd410781f50d961b143ad82e112aa26fa3adc8d71152233c384c5870d250b864b0833103ea1b2c312808d056a23f44c08851136e24bc0f988a105c2270c091872d0e121d6c142831f22ba25e24e1c08d04b2097416c897885c3022c03782e11385228607e80f913f21cc445048fd86ea083c010800f0c9a23f448086930d1a163430d81ea9397186434648fd92c20cc4317864d0d6a16c41ba820f03ea1a4c2c388fc932b033c25281411e6d25860fa86d10d8a0dd4107870311d226644d285870c9a1a3a1bac1f512c225c41ba894d934a1b4450a437583ea2584381820f0c6a26544618a090a8e272c4d88a0108ee0dd44a649d58ef21ffe40087fe932b07d4381864d0da226644c8c8b50c5e15142a389951322273e2d885010a720a5c35a4961841e25840fa49cb8c5e15142a389b1140a28042d885010722) (q (ReplayFast.packedGroup 6 0x1c54404870d0e26201c39b871d0ee61e9c0d083130cce13141ea83c10cc20d1417483431ba202940238dcf230e46da701c22703d1373e0178dcf041a01d26e8c0930e26201c39b871d0ee61e9c38d87c70e9e0684262822904a208346e791872055373e1f083e3077a0ecc6e78dd101fe3f541fd817b1c0546f61b0803f07560dfa8ddc1eb04e60a828dcc7ab217a0fac85c47ab87c20f7c865444d889a1eaa8dbd139213546d638d87c70fc644e2189d005043a0c4a8d9c11501d9466635884e886270c4c8cc80ad204e421c72651b18d4e16f2432c859036a21928d7c227153546b63078690a3330ed485d91991d861a840b58171006e42dc7e68f732122123c8a7c3d5229d46ae32982daa3530d9c2fb49d98e6e27628d3c4f1095d469622080eca3470b041ab519d826a0a824ecc3b313b1466e0b58fd0a3330ed41cb90ba8edf1fac3b751978ee61c72189c31307c63b428c1c43309750c4e18983df034240923ddc8090f75420621b8f3286270f8c1f0918307be0c4c8408f0d1e163c247878eef230e3c1c1da86a0a103460c8cb9081014e421c734519787c2460c18983df076a029c8cb8e811d061a8473e5197a306421c813518f842601d28c4c48909d13a0e73f8e831d0a461e244908ea307401410f9026a2eb13d41fd50f38c321a2a189c3b5062615bc3f187c70e360f8c8798eef1d86024c350816b006a058c7838ebf1d5245c604690fea1e70ed4189856f0fc61f1c38d808b21e6029c7348ec301261a840b5803502c639f471f8e2921ff02e48b150f38626421e0178ec286270f8c7859081068e022c840908710121d2c12982570452082c0528019001a006c02d8e81005e024438d87c70ee20c4c0b1817702d6430c8b18fd286270c4c135822703c9421e0539086a11b02e424a815aa10f1c543ee83b50ade3a04842c02f012141ce1fd82571e57451c3d24ec3876a1efa701c3b1097e12f41bc8413132137c61de8cf38c6618bc2724cf1852617d429c4467811e1c4c38a880710121cdc3868145000e01d21bcc3791e560f547018ec307c20f8c1de83bb20e642346788cf308aa0e746f884e709ca0e4c03580690346119c2d882a1027a06b423a8ad508760594756507386f23cac76180671be30eec7dc43799e560f547018ec306f243fc1ef83e307e20eec1e08f1b21d237c4033839d0ba60e54834845108b208840538ba71d22450410990849e57380c761837921fe0f7c1f083e307e2406479580671d9d3cae1ed83bd0776115427384e5073206740d081a30c5e423467086ad0a6214d4150813d1e56148c2fb8429082211dc008802510620b240f54f2b886a18ec23b4e039d860de487f83df07c20f8c1f8849d09ea380c8ba91709c07380c7954fb9873a1f52701c06707760f047dc8e0321e60e741ca845108b2029c83985d31d3a08841098ba7228242165a7822903ae029452290f7032a10ec0614fb9877a3ee2795c3bd07763cac7938455073a139c2728393033216c4764816d035a2b52761c37921fe0f741da8ec309ea434435090849d87421c1bc90ff07ba0f7c1da83c11d86425c84a909b0342460c05280a70452412c7368221005e024438d87c70fc61d3c2b786cf04a5460e02d8e6d209600bc11080910e361f1c3f1856f0cce41da8bfc02f00e9421e1bc83dd07c63bdc78783d509ea3c1a1bcc379210e0f741f083e320520ef435384e903423b42761c3d507ba408a233c1a103323b0a07fc147029203fc2338190a11f1a9c274508786f243fc1f083e3210e423a8bec03f01114546030839f2289440e11e85c0a11f0ef422a84e709ca1a9c0d0908d9e020f5478f508787c20f8c1f883bd077612741ed8455073a13941c983950c5e1a9c355820700ce01a467b82a1027a3abe31e847a9d37081411f47ef84421efe3f7809086f343fc1ee83df07c20f8c1da83b307e2440c1ea8379003200340239025073a01840338e171e463c6c01787bf1d36058c0b98eaf02663bce21d80ec9d370eec047871b0e3a1f1c3b987e30f8215ac258850908260e023dfc02f07aa3c6c253808f0e2a2024386807504263b9a1bcc37920491a86336822302ee0e5e2b7910f01250de61ea83bb073a0e541cb863308a2116474d841306f2118421d8439211e14c429a8f8d0bee1a8c82486ef0de619842d986a11de645447918f1b1dce087c258856f18361efa350c6a30782029c0528195035a1a82824c35306aa0a827c6c3bb078237ce134826700551a8633086bd07760f042f88653018600ac350906920de398c7ac9049005e05cc1118815811e1fbe887856e8d433e348748df309f23e1c74890871fc608843e481672282205c56d87ef102a1a827c6d17d1f1a3a6484681730426087453d81c7152545f6110856f0fc21f8c3f587c70f7a1c6c258809102e600bc717508fa1d643c47c7803502e6023c38e87730f8212c4336908e9d370eec1ce83950c660e5c1ea917d1e4a43ac878917f03fa029c74d90710b9a084c5a7517f9bfe0f048bf847d0c7a3cbc05280a704523a6c8388221228145fe0998f8f006a05cc0db808f20e22b3c38d822109461f1c3f1856ea2fb0eec1ce839508b21144319839707aa0f04298853522fa09a41338045005545f61e0917f230645f47918f1b230e3b9c1138221174d461e79186e31dce088477982270cda) (ReplayFast.packedGroup 6 0x209a8b1c08d22c5450e318914282bb02340ae4159811a05620afc08d02bd0586046816087330d8c1cc439386c60e4a052c08b01491ace31786b294bb0ac452e42df84ca0b7a35dc62f0d751ad631786b482b702340ad441186ca10421bec36106f91ae631786b8818709a4061427984c609e229dc6310a7514fe318853e8a6f18c429b50fb8c6243ea29cc6310a7114f6318853c872b0d8c1ca450786ce141a1bdc36106f50e0e1b0838287030d841c0437f86c20dfa87cc63321f11176319845c99e30d8490445eb8bd633c2908c6e3118507d635e81f4a41f104c25d49c782ca02cc4e38094a41b0a84098827301d5482e3c0870ca41301141ea843f0a420e0a8f5c48d23d5481e105850903d13d3e1b1839d1e9d460e1ea9182a1ff022c87f47ed8f8e1fb2902c3d506c210cc1c152038d2e16aa900c03f07aa0d8421983ab06f947fe02081e8a3fb017402f82a0a3f714242b951f98912139a8fbc02f23e91c463b98710a3eb0fdc8f9c79f23e31c5404751ef86c20f54219804506f947b633684aea23f013c8bf41ef850a177c88f875c83cf07bc00981e6a3d7122c2fb51b9a3720f941f390de8ecb0a143be8764a35b1bc48d686f28e73202439c51e9804a03c28f3c361079e0df28f2c21300ed478e386871590121c528f0c3650799477e110900ca3bb0d84022837ea3b700bc8e851d98e2a013c01788090e1a463a880c2652201475e4c789a70d8a267a3dec7bd0fd61e128eac48909753f8e0b581771fc543fe0ca90fea3a7195c35b51c78cda15ba8dbc02f0426024489e825688cf00bc2334b6d96da2d7c3628b6ea11b44f41294bcd844e2f32720c6a9047616f23f1d1ab097d0b76132833505b91d3e2f685630a7617023a2c26505b9083621b84b881ff084c019912480f301e41ee900700f20fa41ee8ed300f20f941ee80ff034240ba07fc07901fe022c1f283dd014e1d140b1874f041a05ac0b88e4121fe38aa3a7c74f02ee43523a7c16302d605c40bb908c841b058c045820d02d605c47ed90ff1efd083604587e3230e08343a747e382c605ac0b88fdd21fe3e02106c20d0cce421a3a8c7730ea11d3e0b1816b02e2471a3a2c0a700f20f7407f820d07ca0ed43a28e891d161d3c3508e868e9f029c1da91871d1e199c1cb474580f20f74106802f0e6f024c394c71510121c348e8420d843e40c207fc08b07ce0f941ee83b521c6437c0d086a121b203fc0b1816b02e21d1207fc3b507ba0f9c871821f07ca437c0d080a71d1a00bc048871b0f8e1f8c2b685090e2e1fe4394871510121c3438988070e6e1d3c84386a121b2022c8db83e507ce0f740278de51bd20fa41d98341068a0ba41a182fb23a603fc0a4820d016601c47c1811502fe06fa8e9cfdf02f6458c0df87450162045406851d1842644923f9c7f30bbd42367ec908d1ef9473e00d81e8a39b006c0f247418f9e1d028e3cf8521fe3f823a2cfdf21fe3e0a11bc2850e8a08da8e0c5090ad946d601b850f0df901e603c9004a33700741e65081895a1f763dd879e87631f74404879e86270f548e3407986260ec4840407780f2000403b471d845245021d8d1c10e3a0c4c10e91b507623c2c1f690c887630f4433086670762466c0b1816b02e212fc261848f08823cca8cdd1cd07a2466c1f68f0f2393171c8e5519b9e12024c38a80ad101239fc386802f219f01248c743b18762123c867919b02d60fb475f50cfa3920fb48678ef6a39b47341f683eb1e19473678483ef21950ec61e884bf0972058c20983b1239a0fb44c88ef6a39b0ec44c89094a38f0d848e384b8a3970e9c20051c9a19e42528e3c43f085e3a0a8e0d1b506261c7410e90270cc20f4424484b908660f443308489097e06b424483d10cc212fc333817f02c60ed48e0909b238e3dea8e0c3b5211e47048e483ef238e3bda8e4c3b52132471e2878cb6a38b03548e1c7f90e51470675483ef1ef11ed640087b4a37f07ec11f51b581561c7216dc26505b5433e049871b0f8e1f8c1da9138a103409c3369022a04b122425f4e83879a37462b185610bed1c761da871d20461a8481349d98342423a38ec3130e3a276481083df2049276610e86610766122425f84b902c605fc0bd841313b23dcc6e88fcc93b3122410e83e307c23a0c7858f0d1d7e3aa433380931e1e1c4c847880703062762741c3e1043a0ecc74186671eee3f4c6e8c093006a02cc3898717100e1fe439b87291ba13a0e0d080a7098a0ecc7418093005e1c4c38b88070ff21cdc39490cf230e3dec8408fd6a19f0ecc7bc8fd5210302cc6e8c14905de035238ec21d07aa1c748408dd12175420610e83b507be432484090948e3b0f5410e83b50e3a42ec8489081806e373a6e8d091006e0ed46e7d1b501211c761f083e307aa0f0410e83b11b9e3c2c8679097034200dc8c3809121a21c6c38e83470f8e1dcc3a7878904a6095c1b78229041614246e84dcf87c20f8c1de83130cc2199c6e78f0d1e1e423c35381ad036a139425e84610ddd373e189866707c213141de83c1043a19840d080a71d0600bc6e7809102c60c040b581710e3612f43e3874f04a608a4052801902b642026e7c3e1098a0c4c33381a11d060f0410e83b501261c6c3e387e30e9e15b42848dcf236f094c12b822904163746052800d0036380a6e7c3b5043a024c38d87c70fc6)))) (q (q (ReplayFast.packedGroup 6 0x123c25d535d878e12ea9adc429086a4aa2096c13d025a0a829acd2450e154d5e0b6848309594d5689a84aaa6a705e40cc9216a54f16742cb864f254d4d4637d8716887f157c2ae843f085f10bc2fb47a78e4e1e9a1dcd2190aa60ee29a7c7110f4d4d3635384eaa6734ce41c5534b8d0a12e29a4c7ab02c11e3e3c787a0a68f00bc2b6910f01214d16017934390024d065068090a67f120c3b1533d834213a299dc03501214ce62a191248e9344543a44e8386c63a0a99bd115263d4cd600c8088a667156c2de53318efe46ca997c7270f354cb610b821521ee4cae05b82a0a653194c3a253278e2201d2992c01901e14c8e28085f6a6431d94402531f80aa0fa404c43b98f1e0ee298ec459072946ce019836d00e6104c8d9531b906211da97dc43b25f54c66119809ca58b057c962815aa62f01841b183a50fa944a61f79128a62b08cc88c93138e461e3c90c5311853a08fa987c4bf0976186432785f6a61b196419b86b4a6170cd40af5273807249ca984c06b0a720e4a983c499092e4c1628a851b0bed4c0e38593018f16486297fc88125f14bf621992fb873a0df297cc5530ad94bde1f58760a5eb10442fb42bd857a09e2979d2ad01294bc611c823b05414bbe1e6815f0cb60b6a976c48909714bae386871524294ba638b878322754b9e0e8802aa5cb070c15052e380c6019415052e1808a0ef424c849724460e0a3d9c4030896108c45087b2a5bf0f5c91c52dd87ae10ec1be52dba446482296cc01b03d51d1e6e89126846b1d1c11a52d786c644c28b0c13722c145ce01d9172a5ab04a415052d380d60a82968c0b9259f00ec21b813701d94b3619a82daa597113c20852c98132445c04752c78ab6449e0469126a58b0cd43d552c38a3e484a960c04900e54afe01b850f257b4ab404752bb930a487a95cc18910114aae9559118a56f023405c80eb039200aa95ac0eb0c4203b2959c65305b94ac62928398a55f0f9c2958386a55b26141b752ab8e421c5404852a98abe4a9e2ae85f6a52f0f6494b52a58b320f34330847f09614a8e059816513b94a860f281e90a3a09e294fc38b045214942dd529d817617da94dd1eb0bee157c1e6529986c20f5c1e652978b2e166c34285d0a52b0fb48da4ef380863bca8ffc3d723fd48161f69204a52700940f451ff8a3e47724c0d1ff04f103d61c58981223103be07a801101dd4a4684291e322fd4a3e10d8090a5070f6428e851725054a3633f85f6a51706540525289892e17da8f0c6870cfe47ac8f085f6a50f06549175285808207a401280eca50747ac25f84bb0cfe2412940c3330f5549fe8ed91e3210949f60b9841b132148160c480988f2b011428f92048ee71dcc3ca527b8d0217da93cc3d924ef1a142c9527587ae0e7c28f9208a4e7106c1b652718e421c54049526f857609e2936c713012949ae022851f070549a637a86f324cf193435d5265835a0292931c3370cb21aea930c7e70e5d497e2808538a4bb1b5c346521987ce486292dc43b070548ce1f79232a4b3084c03a920b06d9495e21584390bed04e62418148825704e40955255a32e023a929c78b0efd494622c8112a49f1e2c1c55239807e10ec91c51f1a3e21e32926c4090185492e35384e4a49302cc0b48144a48f197416e410d821204340155245a22a0262921c19724831f8c0af523f8c3a110a91ec6650ae515a62b484b0a47714241bf523987560df291bc061005547068e0837ea46b11541c95233809244a2918c16d012548be0bc9216871f17042758525088a0e3a916c4810f3548ae0e1802aa45305cc01a8094a44f010c1c1522582f24582911c5190a4217da910c495211d487e20d8370a41b0104906521d8906486e0598148a43314ac1c5476d8eda0b4a90bc0b902b54856017808ea4270f540218441070547de2438808a373012404c413184424212093c12702620a828dac049013546ae3bd8672a303019c0525161817203b2883c48b091a14642fb50ff8122000404d508789d2271e32c833705b5245e1199118904706244ee80070131208601280ea8b57154c11985aa902f0124389911501351f8e13287e2901f02348b0480d811646023a7c5e90e9d1bf601b86fc820f18cc0834809806a271a403c3dd23ed20061ee83f68ff30d648da47f78442421a3fac62f122d0db61ac836c86e30d641b8436b86b20daa1b7c35906dd112e315844a8fe718ac88346378c4a18da34fc6270d3d1a6e313869a8d3b189c34e438f86b60e3a1c3c35b070d0e361ad838c87170d6c1c547eb8a8231f2136c25b04d909c612d827087130d6c1c447cf82f243fa3d5c26523551e5e8dc877d87ba1eaa3b6c77d0ed91cd63be87348ee720043cb475d90021d72393c7730e4d1d8e40487628017202400547b78f9e1eda3d6c7cf0f591f9e40787f28fb3203c406473b902e1cea3e3c7c710451dc63e387708faf1fac41046fb8ff21bea3c7c7f90f1d1d8640387608def201c37b47c3900e1f9a3ccc8070f85177e3fb85de8f2f1fd42ef45598fb215623cac7d70ab10ee63cc83b88ec71e5c1dc47618f2a0ee2142c76305091d7e3b082848ebb1d7c14246f98eba0a12005c6f900151bee37d800a8def1bdc005511987d24462904c03f06fd28e61b08a3892c318c44b042438c5e090a522c3611489467e318919ea32704b48c948278dc2) (q (ReplayFast.packedGroup 6 0x4bac03a54bd8a124af2a5dc05100a61d7207dc2bf04f102d607d80b4a53f0fa494f54b9812a1dbe188876f0e3102d607c80b507660262a5bc62101d220eaa5ac3c9078212ea449c4c9099a224a3acc2c50dbe1d62a59c257227b44f404954b18d56068c27454af8c222532a56d317212d4dce9b98800a95709441568252a0f7087483d54a9843a05dc049548b87c60124109948a816b02d407c8144a94f019c01554a588b214d415054a3a46608cc3a4541b87da506a3a4c74904a152862fb8dd106ce4deaa4fc3c50b815236027948d100151d603387a528ea1fb41db85a6a87b1154a1e549d80aa48623eec7dd095d50ee8da81f300920264017807301f20c94a1d549b878a00aaa4cc115037d30d63648c34a39f00348e75497803645548a254958746524e0309144a923140429b548f87c601241fb948da69e01d2a45c3f7269e45fa981c801269e447a892c04f26064492a44c233290f44fc04954858e2a4e72a41c0bd0326056aa40c21503860792a3fc0b7025203c2a3ec16d028951ee89b8092a8f3147428b85f68a9318d4418854f0a92082c28481e6a8ef28449ce54758f4a1e743f6879909b213540c18445014a0e6411485250b5951ce0d08455014a0e6427582290a4a1a542d6547189de0f7c1fc546f87c20f7c8585361877a4d82a36c03f070151ae3368553102951a60e1920ca67300cc3cf879d0f421e043c5870f26720dbaa33c3e107f14eae1f493aaa3bb0f3c8ee546590361a7aa31d3e727fd4a7e02a91150f164a7c04d546180660db2a2fc03706d94eae3c5911500aa4eac04c8445277551761e88400a8b70f641e3857509815166027838aa8af0884048520f82c6483aa2ac2211d85514e88e8970a4ab12bc92a87c09f730d8c7dc545180ce513e1b187d4a89b12249a5c3d92695109e1f08f4c8843109c2eb84208fe30aa43f8427d82021fca092c4a30c0a109a08ec12504fa0472a25c6430d3551261558636a5a701a49695447806a023ca22ca0d1001510e14e8218a883208c389543f834a0582a1ec48909c950ee15991a0a87305ac4115437826e11f2a1ac10708e550ce012801301e147a602091e903d91e8e3d183f4a51f1c5494754319422023aa17c363079908de0268236a85b019c1ca542b873a0deaa14c00d25b11d563aa8270a84f0f541c152cd82be4b340ad5425808203c4a11c02503d550861f493aaa83f08cc128541d87c60fd2a0dc189237150660b8808ea82f17fc31b54158c4a0adc07c875ca827070c1e183c9007a017c0155411a4464d66022838296f30bf418182f117d92dde5bb82ed151a0b8c54842ed96ee0b9c1768b78971f01249ac8074928f098c1348946970f098c5c7941117060bd45464b77951e2ddc17c8b86a8232e3c17782ed153d2e3e1328263171e2ddc1838a8ea81f08748b78ffca81b50345ce8b8305c62e3aa06d40d170e0bbc5bc540d85d20bec5bb47b389961ecaa05c17f0882010c0795409806601caa03c8091a21501601b8090a8070f8c04d49278092249c04d4823a22644541f68822a8031c543cf83f6a7ff143c1b753fd8b864e02905d20b22494af601b92bca7f7042c01553f9878e4fde318862f0b814fd638385dea7e713243f953f193c21f229f7c03d015d4fb612681f322b1307e18382ed183d4fae10e93dea7d30f8c1fb53e794560fda9f2cab3157e0bbc57553e3878e0ef42e18592a7c31c1c4094af58a8a2bd29efc037139e0db29eec3c727b718c431785b8a7b3012403a53d782d6024a9eac74b0e2a4cea9e9c04101d54f461ac81711321496601b92588dfb0d6437e4c298ff23b7a606cca318520bbc60649dda22227729e7c04101de03b4131932aa79b47f404453cb969e31c42a38c7ca7931c4c04853c788ba0e4423e53c58b8e10029e1c55307c21d829e0c049248b491438953bf8306111426d53bd844215ba9ddc18309cd4ee60b6848302894ede38a9398a76b05cc9ce913709594ece24083df0ec54ec62308394a75f1c5c3c1836d275b104c25e44c380aa0e2a25ec4bd077a130a9cfc715222a4e7c047516382f6458a9d5c05507114ea624a819909cd4e9e90e80d505de12c2924c48324911ef63de84b0a74b0db49d1c7bd0959490e921815aa7431c6c3928091273f000404c539d806a05cc047539b809e0e229ccc16d272f00dc047456986b200dc20d8173011e1c4c38b87190ec21e0c89a856906e14e5613889410241167641881e48b2b16541df859ca72716cc1028538a7231cd43e8538f892a05720ffc02b1be607fc150538d81f2048a9c5c64f0ca20f3296ec043073a4b7234ec3270d394e26006801b03d948261b083d5079925c630282af05f625c24c4c5ff023e262431b4c798d8631ce18e834e98df16c435c4b5186360d3a5a6c3cf24110b760a682dc969731bc5a88b4d0a822d2a637cc730a8e15146374c7398f2150c639538787be0fcc4be84d4a70b0c6c4eac6cd056218dc4ea834ea7070f8c1fb87a701354e062ad8598a6ff193435b537d87a610028d3c481234d4cbe0c48487265e02629bdc48907994de68f5867f09714dde1da856ca6eb0f841fb43b986b60ee29b9c7a722314dc627783f2a6df013c9b6d2190f1e20029b5c33d0d754da627a83f2a6cf10449535365948213949b1c33d0d694c2e9859216a6c30f1c2cb535f82f6) (ReplayFast.packedGroup 6 0x345638a8cc91b091f569b085950cc21f5468a81392a1650746b48d07250e34a26b4c25d04b600dc6b4541d9a4a4a1c6804d69843a05dca5c47d58b2a198412e825b006e1a14a0c80910e361dc469f8d450faa35a2a0ccd3f043a351268ac25d04b600dc6cb8d7f043a024438d8771062205c40b58d15250e34da9f6d135234d4f9e00a802903c94f5e05c8160a72b18cc08782a0a4070fac9014cbb806e32ec400538586de28aca38537181a23352998d3751a6513661da84d88ef71b0c3bd532f844651aa97dc2ad27d94b461549394a5970fb499750ff87c643fa95cc16d28f92de636694cc85db2de417652b7890e4ae24c4c2b7131149f62fd9384a44300e4a0c521f84464f5a90ec22122dd481e1ac927ca2e300e490f4dc5807651fa6bac03d290128c618e94c689870fa42614323864628c26a6c491259534e602192fa999f06649104cad82d248720d3c1a7067602924d0c61b13411bee2848cb8861f32ec1fb40d19a8a00dc1ac826104be34fc10e80910e261bdc6568d3f1a8a00dc10e809101a21bec6a683d9061e348c046848f25ae358c38a879f26ea333a4c0c98103cd1f561a3830c81a3351418787d5006e0d64130825f1a6e35fc10e80910e261bdc02a80491b8a33344c880d0998b1c4c3bf920e997728ac1b746fb9a8a0c3c01b835904c2097c02a83e90df64d44391816302e2026467d818322e2348a3b7c17d25a10c3e187816b1a890c3e130825d272e1c4c8898823028605240c1847f061e25546ae430f84c209749cb87132226052423f814303061c6c3b8835926a2012402a87d504b6364c6e28cc507b21dbc67d812f02fe06fc25f83410cc20c3a3b7c26104ba4e5c3899113029211fc38d877104b632ec20984b90cc20c4410e8d7484f7086c284859a81a333ec03785670faa00dc140827b04c217742ec825d04b634e43b78d9701a235fa3b7c3d90ede4716247817b097d34e601b828104f609842ee85d904ba096c6928d2901a350640b8821d0e361c5c3b891c306160c440688347024619bc3ec872e8edf00dc12e825b0cc234e46928d29283205c410e876e9a730f64247817b0976104c65d81711a89333e0568d52997700dc130825b238a4e5a65cc36f14564dd2656c0491975270e24084d689b3120427785a328e225f426c499180c20e941b189c28fab04e4a8587d506b226449a8804700aa01246678cc5074209646628cad197232cc1ca808d01721164020922b02f204cc9068d3182f2065ca70832b037d333e05687d4932305dca8589911a0d32fe30f85229323058c09c87d5006e0d64130825f015a010465f8cb90092264437b80250e261c2c3bf809100ea0dbc10d9206997f02e40b18037197626461ac826104be012437b870b26611f564c881391aa632fc66792b71a620d8c03087d51a7251c43cf8715272e05dc69452b7aa164adc67d4ccf87c600dc1ac826104be015437b93510efe1e74667836ca56f32fc6a983e3006e46cea8c9161882634369f3836c997f354c68681392a1632cc65f8cb89a1b0f8c01b835904c2097c02486f726a21dfc3ce9461199f12941fa4cbf9aa60d649a98cbf02ee4d449cb80490e2a333c664c79f28e132fe6a98037197e4d4c1f1835904c2097c37b879d26e235724e1c03b025e05e495b8088827305b49cc89c3027126464c88cc902ee05b40b98163006e0d64130825f1aa646cca2f8413094a50743cf800b00aa3434a8b803b22c146ce130825f0efe1bdc02a83a51b2533260bb816d02e6058c01b835904c2097c65f86f70e161dfc3ce945f094a50746878d33199202e402091b2997f012465f499186b226449a893972a1601243898715199232cc889879f28e204e4667935319712646a8a835913224e5ca8584130e26444c09c95172a3234361d28d0caa3300ec0979224aa2f0e94698413984c2097409c551586b201549a8c26104be00dc9a893968e7f1cfc2dc55138a0243eaa88c26104b600d40b980d4aa1f0e948b9550b806e098412d939d0836542a95dc03725764e72a86c12727a5542e0b991c5a38a1c5a907d45f241e4e5aa84c3591321541e0be9170969b0ea45a65505891a4c12a04c04f2811540e24093b48f831f048cb939ca62b015498a5501930a48a2a7fd117283553f606b802aa9f7104c9ef52e980664ba2a7cc2210ff146a61b291a8a5d34ba404854f78a865162a7ac213264e44ea52dc0cf14b553ce94f870aa9e314248ee54ef80ce3ee2a76c02f23b6478ca2b54eb8a120dea92dc04324b54d4e24a9352a9d3123c0bd9182a9cf120425847a3895a0f7c89a87a2a4d70f5c93552fd807e0e7c1be524787aa4bf20aac155248d539622a8474a9c70fb404c5327a64e1e2297bc48125ed538605c8158a4570d8c035922aa9bf05cc0b88e6aa9bb115c273437786ee148c1ec84428ef7190c3bd8c78a9b7191433954d9899609f2072c62101ca0af2a6bc2b7282d535608781a891b703e415788db16a1534e0b68f2ca9a30ccc11e54cf8c0e09baa66c2b10bf60ba4322834f0ef71dec33854498c025122a65c08d01163b240b28eb4a9930cec35c54c78d865316321869ea9870ccc2de53c1a7824852a60c6370ce61f643fe49d58bf62752a3ec48328fa270c04954bf898214242098370a34b003c00f91a49463192434f495192a228c2975c02f0092))) (q (ReplayFast.packedGroup 6 0x4cae139932aab4b06540b055a382ee05ac7ec4dcf8aa6373aac7c1792b1d56861d09144ab3f0f7c66a4985a45226148b8559d833225529f6d3ed0e31566e41881eaa8b7516c38d42bd8c3e0af2accd1350961565e1e884be8ad7154c2b555958c5e16fa255c4810955564e76081651d5556461f193e90f4e02727c5c17102ee3e2aac7c0b92419563624493aaab17088c7665589817254c2ac3c17101295616316862f0de5560e1f18ccca94b1bd4378863d0d524b4c1ca94a522895606969944eaaff198437a5463806e0f8ca31557d88d61bd2abdc041244955e668a8160aaef1eac4e386f0904304cc410532f82ee4cbaabac16d25d5483e38a8781241d55ce25c8905886a2412ab8c037097212fc20981631a5155be31386290b4d08361e8820caadb35646e3556b87a24bb2ab4c165011d559e1f08cccaacb07ec4d251398aa644e2ab0c03727fd37de6fb95611fed558e0bd8dd683df0c5c0f75561806e37dc053903128ae1c5c3c1913b1c9d557e21b84bcaabb0cac3d5555b82f6123c6a25559816e1172a98c133086e54c240ac1730cca2052aabc24d15210a061f28280aaab084c892555386ce0714015555184c603c2242c557090a1d82578c54715e1553e102853caa9b101422e554b8d3e4fc427c513fa27e515a7f5c137086e11f26fbcdf71ffa552c7f583e11ffd552e01b947d1fea518c1ef952d1ff53fae6fb95411ff937dea7c80a72a9639546fb8dfb843a40326fbc0370122335438b83b307be1c3c0338213236e45048bf807706320abc114804b009a54f48c08dfb1bee060c0ca87051fd61cb4404811eaa97029c72a92e7204d552615c82a0aa8f110c23c554587be43c2aa1c63508f9550601b9462a8fb00dca3e528f806e32ec40085090f3e4a3c0f4553f89124662a9ec1a1014954ee08b8764a41700cc89d8213241554e613980eeaa6f18cc31784eaaa6b087c3368572aa5b019ca965533909a07aaa98c17f01d954be11d880caa5b11540d084eb073216dc052552ba09206faa94c6db0485549e30f827887630ec42b95525865a0d5aa91c62d08f554862a992f6aa3f198425e551d8aa60f9c3b051238832105489154f786621ae2a50c42d29ed1a0e33e86832941546e3bf913aaa2f50cc0f255158cb60b7aa85c4b908c21baaa80c535073153de05d8d4ca99b071428352e787ba4b9aa63c06708aa0e62a5cc5530add5206356865ea5a303e4968547f804a07b2a3ec3dd28c54ce620181eea5cf013c99c8800826b04d4973531185324c42a2dcc1b0ae5506605e802aa7af098c13381eaa75f0f741ef905aa7471a9c3794f2b9e5609429b8c26304ce179c2fa852303d54d4601d8129016e03b29a0c217042a0a82186c3470cce0c32998c24f04962cd2973c27327a5493e3ce8001249d4a6e2958c76a52704a405b8112a513138c3774e1f807a085c70f51c7804a07927f3c23b23013ef610f91c69d3b02f40b04e1f84e607926ebc48f02b9366e24a93d69b2f35ec34191ea9af712fc25e843523d535b60f192e69ad300449494d2ba26e0252684c16305da34240b28d2a89db18bc31981a109d935761de83c70b313566318863300ce0e626a2c19502b934f669e816b02ee3f9a69ecfbd02da422a69dc3d90b2a516c2cd4d3788364e8c9394d3382d605c470f4d29812a34964c2836c9a470f841ef90ea9a3f13bc27a8e9c9a1f13cc81b4d0787ba0f7c73f4cfbaa0249ca66ac037199b4d041fb47d589c611da2eec63107310c461ec929a86170f642c983c709710a06243876084ff1c5c38787130f160f94a7b911e82870f841ee90c48273120c2408fda821309a4132815e820b042408293d281a34dc469f87d5043600dc048871b0ee204e40688d450d0a198412e825b1a0e0c441868171068e1f3c68f40d18faa086c01b809104c21c4c889871b0ee204e41ec849d01a20a042ee827f0bb2097412d8567199a3514188830b068e19bc405873b238a348c0a48143090e0642666c0370faa086c04881391967058c9d743f589e60fd209cc0ab0faa086c12e825b006e024438d87711966375c80381392a1605dc6998d0f061604cc0ca8179068206fa659c7d504363564666950b006e024438a879f19f64d4c6ae47d581a233540558cb30fa9345624c9288999b348c09c8d589967142401b836f0f12465c65947d59aa61f5469f83d9006e33346a2821d01221c6c38a87710f3e341c2cd855b26ea358a683c21d04ba096c330868506220c340b583471a7933363ea848f02f60f6401b8ccd0e2e1e0c25d8d0188260db2666c0371967506404847d58faa35ec8038dd71ad204e4a8586611a66343ca3592868fab1f5401b8d01199a04e46598d29043a35a404886690e2a34f43cf85c3266234ea659d50b06b2065468a8d07043a05dc9a88047014a029c11491411965345601b928702f24d4c05c83bd078e166c3308d691b3613bca3e8413026601040764ccd81a20a0413085dd04fe176412e825b0ace00dc6cb821d01221c6c38987712226333469b816b02860524188830b090e0d1c0c8866f0fb21cf2666c03706b2097c1308d97043a024438986f7008e065405380a50e3a3332680c0371ada35fc6928d0102ee4d4c68a808ea8fb0db4515ca2b07f53406680950b1afd349669281391afd51ae1de941d878e166a6aed4711ab9) (q (ReplayFast.packedGroup 6 0x402a07ac0550d4e16f42dc82290a4a03d2a8ec35b2a3951461d09450ace71c543cf83faace34874806566f806e4d0ab36c6a90de159ae0e285310a0d4d3e3428d5d2c754b061fb934f258159a6017960eaccf0e748ff56658e7e08f2b31c5b90e7e474ab30c3ad2cbd4ef62a993bcacbf17249be563f808658fa98cc3ef2631322e2d99142893f143c2a9835911021e043b1849f0ad532266448c3d0d86322ab2ed1950d6d596e1108ffaacb314ac2a983e70b51595e7d3905103123b7ab2ac5b506761ad2b29c53f040a17d4150564fa2a65934b27565186720912b26c6c72c99593e35f8c50ac9b1b34655564b86724e52b24c6c11889591e35f86c5188d591616095248e931d2404d56438656468ab1fc3a72c7d590603a91a1258158fe21d91e6ac7b01ac980563b8d0a12fab1cc22302e232dab1bcdf7015d58d622095beaa170034035925f06fd3ef62a98fbc8d07122492586a7089e1a0ca8556339f72003492341a5834a13a2b18c13329c94c8e2488493078e1a9c2e193fd0b2e16e43409322ac5f05b490a562d805e0252282c2010a0a14eab14c6e9123509c615480cd04e12dde1e983ff0b312aee57e8af90d8a2b9a176cb7705da2aec55682e5155d2aee17b82eb1575141e2ae8506a76311ac9d852d9807a4b64044434d849e0d32b0ec51f008a07a2b0dc03d03d20aec9a091fd283156de1ec868527f92c866338b21099a3202a71c16d011d52360b5821d01294a3e206810b0185466e02494e29bff156c80e4d95877e0ef4198832b0cbd361e2098a449b03019c8a24d0382fe04cc6814d6f8076098c134812f2b6d1bee37d961d1a95351e045919b0149349e131826910a9342613495309a0710dc0774cb5892a0994134961a8df7351c6b0961d196a1bea66dc26704c601040f54cb592f20a4c143821907e2099c1328263008207940f594a70b0616341d78c01183a31fc177928f1b291bee6a386fa94f3084ca4746fb94f232d4149828704321becb148ccd2b0637fc1f08cf68df7098c10d81e70df6359253cccb514f2340c66d95832c4e35ba53cccbd1a4e0a4c14382192916084c67e8cb5197a52346a78cd704c646040ca81ad036a342438b870f0f0601dc1b680cb019a29e2693ccb505260a44114823d1a0658b465e4d0384ca340c9038d812ab6349c0b2808f288e1c546bb879f07ee54b41ef8d86ac5b58548a0562ba6ea1e9c9194dff996a0a4c1488067047e4604a9e81b5032a342438a879f07ee4dd41ef8dfe9a1309941318091011e086c6844cb5806600e465a5629806e4d0c6a75627843a3502a53c08b04ce09a41b194a69a8f00f46a355f982f657e2b12c55b07b24dea6a3cd47014e335a6a3c26304d2351c09780eb2aa2588e0b184132a11351e67e80392c4605c46a35623811e1c543cf93e8ac3b3584022961f008a5872b10c53b0b7558768ff80872c39587e14982870432587613382630a3e07aab08c293050e099cb08561b83320582a81c4ef2a053ede6a5808b1f6d43fe3cf879d0e2a445487f56199aca08cc66b56178a761702659c037257a32cc0485615843a351ab09c3df07ed5846131821903c9583e109948cac1b0bec1748bf2ac170edc25856098f3e2002b03c02f19994e7e3cf939f0f39519e3ce9466a66f4cdc389560587b24b5ab01c6a70de1580601a9430a46f099c1348363246d57fe21b95fa9f6f016c7db55fd959a0bbc55d55fb807604dcaa855f9891e0422afbd10f25f157d600493c2abe700dc04a871b183644e22b8c2230ae157c60229246a603140c29c461f8c3e17da6e7d19701251e466e7913900024c043ed45a78b4e1e429d9c51f07ae496a664d3b3199157be92995e0abdb113c9b255eb889e110aaf4c02f00e6478c99d55e7892a069427355e58f3e1e8438a87810e1e4854a3080cb2811578e34283d926b70c2c9ad8592aa0b122ca8255e1809e4862aefc4830773013c1f383b89f6f0d8401f8df29793060c8fb4bc78bde1a2a26dc97d09b5127e24f836a96632f1c59885451791381e0b28fb69c0b381470382a0913b179444e4f378c6611da1a5c34b02d605dc79b4d3b806e1c543c0808f06de0db40b18d3a8b4f1fb42d355dd886e4d2aaedc2db02c157665648aeb0d862bb28cac5e92329422617d8a9e930b26146884431886202ec0764e3b98fa31dc2a28b4e91fb0f6447e4d339a6638ec0b28e24930345544c04fbb9f7605ac0bb8fe49f773eec0b69088abaf00dcac14cc587a2563466245498a9211f2aeac48912a9574e1d0944ea3eb00dc8fa55d187a2123c4df55cf874253921d1c06107460e5269dc509082634eaae6c1ff04060a82ae5c68506155726012815aab8f0f642ca8d5d297a12faae2d31721a1570e065836cab8305b4411536780c20e94044894d08f946861598049236a02640f991a09d2f02e40bc815e9a3f347c74884f31d2d203e407815a802700940099433036e03ca953d2a701764d9aadfc48911f934ae01b81771a5656f633491a699d3339c67485f6ab770f8479251a181f20c948d054bd82c652f2adcc0b92b6f05e40755367a6c24d9aadad317218d28ae515836eab6744548da550f80c2543aad8c3310b7955461349550ab5f060c98f55ad82be03042fb51bb80824f5c00d8063237556ae1d0945cab530e84200554984c65522ad3c9e10d3d) (ReplayFast.packedGroup 6 0x1e443f28ce70ea2507a6e5cb4d05260a4414382951c0a1fe46dd474984660fbc3a44cd799c2335c6d047c399ea335c6e54647a3c6447a04ec3e10aa61f6c3e1956f0fca1d4488a82330b5644a404e825329560c74afa84d12976191ca32537787c2154cab79115046616ac894809d04a652ac321831d2bea1344a5d94649ad700f49eb4d5f92fa355437d85670b9933f6a8e871299af01541f482330e912d762b38fb692fb25f466b8b5d1aaa35046b58cfd07c61becaa088011a96353c90093171ab651c46af4cfd8df6098c134879f0e2a515c049933b005a058c8978cfc9ad72d747db8b5d1aaa25f46a082870526086465e8131005e522c38d8ccd2db2306c9bb4d618ada14245a64b5d815a171c2e28d411ac20a1c14982192dae32f414385e71236084c6b58131236e1c6c60d85730d9a1b3c5ae56d58a12143cb6a8cc0adb3142428796d519c15b5e284850f1a965b5602293d692fb35044be85670b8a3ede37d8d5492fb02ac6fb8fb7011617d42f3897d0a460d840228df3008e32f46d7c213252125f61438293043237dc9eb802d008a369cb6a8cc1199a45041ef82292ce236ba26bc3df09e60fe44be84d6a87f0994134847f090650fc69a56d59982369c9a28da0aa3f1c6c4e78c1b0826547c2b944e389c60cf408786b70bde1172b69c32501f21c1255dcabb14de42cab68c4dd23a55b3e64a96cd8d7e325ab65c2211fe5273e01b89cf06e15b261b28361077612fc22156b795ce5adc57c56c78cbe46a2b57c3310d6d4b0656e8ae709462bea62fc2211ff1316e32b912c96b3429c0b98f6a96af00f4b574acf959e2d5c25484a518d52d5e62f84a718b52a561f192c0951337dc8294a7f952a29fcb638bc294ff12a42538bae94fb2a2453f84a7094629f2544cb5916be12945444a7f96ae29fab63c4a51765526e1e5949aad8b0f241e1802aad5f0854b53554ba51e030c2048472a83b0f041e5859a95e70eec1e2859a87070f5c1c14aefad7a50742744aa582ba4a3a543c643099a0ca4aa542d586420b52541c4cd06525312434ca7b2d5e2a9454982491fe1219e433886900552a065408a8715e52a065778a810a822a0a577c5450a8e2bba913c3d7244d2b0e5618aff05e62a72b61c9e1064531c636586c116012b5e29d8b4a95a72b5c56947eb8fd631c2b60c1711ead390e721816b1cd55afe0bb8ff096af2d5c2548b5ead7b0ef427456bb9fc6402ab5cd011201613cc8034203865a080caa44b038d8a2c0a575cae915d61afc576550180d65402b5bc6cb15f55a9e0e181e89c0f0eec1e184ba86975a9c1a581731c0d5ad683c81731ebd09f6269827cad6718b431786ea959f2b3c56c84a315a15ac61b08522ad5f2b6455e82f315252bd657c8af515095ab61b0857f0a455aae31783312a915aa61b1853a8fd71fac63b4b6796ce28cab53c17106952b5e53d854715ad2bde0b88f6895332a742a08a98950f2bdc2a18a8696cf151c4684b6396c62d9c65056a58952129c4e84ae398e22d3c2a18c7695bf088c3368a9e94eb0cac16d4a6f94de29d456f84d315d929d626684cb15c529be5388a6f099229d2b51c5530d4141ee110907aa9fb0874111906e952b2a5c54f84a31529038e07194fcaca307ec0519650a87700cc1f692eb240e023c38b870f0e264454a1d56a182e6201ab4fc8010f1e50824fac9f509c95a7624084ef27695a6e2b183ccad3312549d556978cca469a9ddd1150ec2026423f93baa4cf01549339218ad2b4e5c13f92bcad270fa4a1080f5088a0f1c9254cc589123312b48c48f285d4ab601992ad21095a3e32a86b2ac470f642448685289a588c25f568d8b9256a2a1bc43b286d4ed620d93b4ad1713c49da56898b8a4df2b43c03702ee4bca898c08b22615a1634284bcad071aac19c84e8a6bb0efc9ae564f98160b8c6234c9f8be617b424d4b63993e2d8c2a08b64993f151c2a28c9ea9eb012401994f4ac970f748fa5087886e56fa6cdc495210e366ab00c19d03464d028f8c02f23e2130aa33c5bd0b72081429d53c3a786519aacec83108f94d46681843702fe4d44218845d2635499e3c793e8a2234a8c888941aa2db1254ace4bf582e613bc1ef960094b74eac1e3929e8fc7558c0df832b0fc5292e52580cb14b5292e52580cd156115a624083ed0ad12fb621a92ec977308ec0524bb5a9c605b4a20467983f6592a33ac6750baa19e2588c26305760a8250ac33b24cd27f6190916c93d31b5c46b48a58dba5952181c77911a60474062827885e30bc4175830506062b12178c2f1155a0c245fa42f185e60bc455c4897860a0bcc5f647e3836a06ec3f1815c9127224c50a89e909a6225a449c89313fa132c4524b0996122ed458584d317892c265dc8b0909922c425dcc4cb099a2ee2b26c2e505fe0bdc5fa5153ac9e454cb268c52ace3019ca9e563587aa58d21cfc03f073e0184044540fa81e59c2b27c6952c9d591e3639646ac770f64b1d561f808a587ab40c2af16a155a601a956885030d6c1404b79862e2de22d5c3ef0b5559ae28b966aac530b14b14530b81724c2a138c60d04e154fe0d1953eaabf05fcaaf529380ba4a4a6f1c6fb1bc54bbe04692eea8eb0faca3a530f878e4c3ab3fc655079959f61d391eeacf71c4c9cb5679809249629cfc189273e51c2b3bc043026610ec91256758996))))) (q (q (q (ReplayFast.packedGroup 6 0xc6412692fb03be0d4407e8bad0eea318c3b3840522125b842fb56e998720ac463686d1282e039463056e5990630e4b728c6cadcf2d440d88b22adcb5b9430086d1056251243fe88bd04d95b9636882f705f20bec1718bad15b63214610865328921ff445e8c810b0e06dc534827118c212dc8ad56d785fe5b5c64256e381fa2502b70c65318415b5e17282fd18422b6c0a6c14d2565357e0ef854718e91ed608084cb0da2357c15887790ffe1ed4b6b56298c2258a2b6fc3ab22f95b76a008092adb706ec0da8a6eadaf112c2eb863685c303e415482e0ada74b4c1cc54cf8c26353a971c01f001e03aa170c2e10e5a048a906d2e30149173e8c2811e831f0aa4a6741418282063a1fec0cf019620b2170c62903ee5b4a0c7c0f9031d020619886e1104e211417083570102195c32a864d0bc206ec0de828d0eb24834b6b83fd0b9d5b5e1e68027002a03acb64847d07fe1742906c64d0caa195c2f085ef2dae1ab41e6942f004e005422e80eb2d9211da6a3c5471431173e2c485ce81030cc43708845104e06ec17081bd036a1ad4b6b85af0b621adc1ab828b051a1d643178751044e160c04091a9147a533462d40818d6e271cb2a86b52dae161c2c185c50b5e16c43a88623204a4e3c3178d4709ba11eca1480a5015e02040f58025241a5b661a58a809a8f139c6a3845f25b202bab6bc589044d5b56318820505415b0e2dc82050b79596e1eb851f0b2d59666198c7f05d23072b0cc3d706f95746282853b06ce00aa0bec17d2ba126fe1e889beabeb57d47f955f7ad861f22afac2332039572e1778a8cab8f00fc8f34bd3acb640fa5e8cbd117a55696274845c93e311d44f8847aaa4718cca91514f8ab60f649ed91a923d644c2883d213229e33c4883551d806e515a260c48d27161302a82c1a1037d287e1f18a1ea9e7324c64a86cd188553ae1d28531292553062d886ee94232844a2b54bb82e205947cb4b7388262dca525c0c50826292c07d847ca94744542a98761001244a22d3c52b0b4e5782a4dc6330c620e4aa32d50528d53276a2b91172251326e0b981651f39312664d8c9d0d9a3122a1fc0cf04dd507e16382c908f52f562bc858b07992f465e88b9d0d7e2e6a5e8c6c70d862f425e9cbd5173e1b345e9528daaa247ac1ec8431251a13029fdc49728f14e9e15c82c103d543ce33d8681235127b630d82788ed702cc241841b24e61dfc3c291130e5644d49d34741a71643ca0c7c32113da063c3a0876aa7930c644ea5371879e0dea9aac66520111e8e27784810f454bfe20994ea8fcb08843f24cb389de51da5b8c6852b8e086c9ef8b7119651e9e98f87a710010d36156834c85ab191416a527987fa0f324aec0a312b946c62fb80c12af146ae24883cc9603102ca3c4aed874e47fa574caed16021b245744aed8d8e1b4457651399a761e7a895c39b23fd43f601e80889b9700dc6e550818426528a702c3ed04661a5c2d64df587a644aa6efc06b0a6a45121f9d08107e5372e94f93c89b1b142493c4d8980924f6438f91288fc3120491e866509e24d543f04d77809e53cc03a4d7181764f4a6b2c5c323612a1e25186c1150d358615b85fb2981357e1588b509a9f0b1448d4d1d8662474a67cc4a7235631e266bc60705f609b24a0c27112821fc2669c49309c9176e2ea85db08452fae07e81228f6f134c194827d298a1edc40e411b855e1cbc3bb910d023503ee30a80fa97d3053416c411182224fea090c0fd02412f7e20480db029e030a339c60504de1d5c38387ad1026108c2ed867297bb5a3c46b859897b70f849b44b738a12273a5b8c4130a12572a3cdc55307de1e6a5b6c41314712cf624084ef24a92cee88b919a966f1a9c8d64b35837631424bec26504d2569214ad43f0902377a133c293050e08649b8406d8ea217d41498267052a09a429d806d293616ea3a8c7512c2a350240bc1a123111fa640b90848ea3357c05587508fb72d145b686c30d9a1b3c64d47c3805e5552323c02f0c8e02423a8cd4105260a444be82451abe179c143829517b658643ed875117be38123a8c7db12fa357c3a88bdb0f8652543f4961905260a441228d4f0bce0a1c2958b3716e62cd42e4858312362fa42a38bea966b00f49b891190e424804b1f87151bea4e7468e47db92fa357c3a887c30fd235942b385f50bce1f6c59a85231ad52cd62a98d608fd3357c5ed87c3292a1d44149829112fa0914673961912fa33dc2958b731ad614242c18cf52cb24bfc3f447c38ea20a4c148897d048a357c2f885e7050e2f745b88cf51962172410986b5123633e43e18b3d16761b1459a4b7197ba2f6c149829112fa09146af85e7050e0a54669821300921d2470285c912361f0c5b84cd397ba2f6c149829112fa09146af85e7050e334c668823317bf172448d8b7187fe2dc25eec75112fa2f745ef8cd32daa1f962a9856d0fb71f6c3f29115232e44a4000809097bf58648a04bdd99ee32c4b6c95f721092f6e4be85ea8f8758646a047519abe25f42f58293052209142f387510b9225343e18d412c322dc65ee8b7117be160c2a08bda8f870ffc6af475192fa0a1c1498219052209142fa85e70ea2148c1b08d4103ae25f4134961911be01f487e475192fa357c1058287052608642f59495169a1d446c68d711b121e446bb4751969a372c66b87c32272) (q (ReplayFast.packedGroup 6 0x1bec59e8041005a14241b787830f4251c440092bb1eea346c4654b3d910a15e42bf8c850b711f0615383e5008200b4006851f0afe198428487c1169e2cf41b787830f4251c495d88011f1e513c7bc4b3d9ede5a840b99099167a513c8584b4fa6de32e49ba8c670f3e13bc38a939d1ed6513c7b247c1854e0f94020803d005a147c28487c119724dd471394850f3d1f0673b92bb1c650f9615389d5008200f40ed802d001a147c2bf850907ca1f04a278b4f1ce232e474a4b4f9a462d3c109830f209d1f06284814329221f045aa90c51972424a5aacc770a563e2485595e507ed1f0673e929b1d290f962b382a70df6221428b85790afe16e431888cb2d8614ea153c8850af215fc3e085b90f820a9c4ea803d005a147c2c5857f0a12149431884011bb242747438c8506de43543bf878b119642dc1f294589197003c2bc858b16aa50bc32894788f830a9c4ea803d005a147c2c5857f0f8256a481647c18a121f04200909c8f83100474390d90f8242da153c2a70b1615fc20080411e891f06af7836e854f27540208015001e147c2bc858b0c2e0a9c221840707991ef63e08173096110763de9170854f22140f181db0b1a185c2bf8c6718ba10742528ca518022e9c5a78c8118660a9c12786c905ee0c74465826c997b13c492a4ca5835611f40dc8ad4990b18c4641c015001e15e42c583cd271631ee248947898eb124ca3c4c6389e6319a630d479120a35324eac9d5002a003c2bc858b0afe51741e68b5d0966145c30b892d23d6316e3168472987318b471d4b45a13e39cc403909494d3404410e900093ab2754284851f008229a47f84b01836e11da56dcbcb179e1b145df4a699fe63cf40b892bc93ab162c2bc800f002a275424783cc93ab0044284851f007a27545a28b0122be0a6c56d8a68968b19fc28b86170c5a11aca3c91eb08ca1042580c67f0e8a142428f803d13aa1a145348357051e2b6e0dd928294d316342bf803d03c61a1444281db15b640445348b01049e2c8e6278c430d8a314a580cbcb17321b445df4a6994d22d1256dc21d15b52bd61098b4295b72b6c72c8b8d04262ca41718b2a95b70d1c5cc48858a3e142444289e9807a27566a089d5197922164f4864d0c5e078c020803d03b60054016800f001a145c28f85790b16163430b857f0a1251e45808885079a125c56d91d30e7e0a5c19e8bb90eb600f41d080ae95b7198434286db03020d2c88082ed20162b6c7af8fb320f2399c8888b3d1dda02ac8034adb86964af2442c64d0c5e01040088be111ae4dac35d92630d0a55e4442818106962bd24f4c1db0a2e15fc56d8b230db61b5c4f48c3924d127a6591803d0a3e162c2848567278a26a42c58adb0c9a18bc0ed85170af2185c2bf89e896472b6c326862f03b6145c2bc858b0c2e15fc35b829113d327a4a3c4adb807a145c28f85790b16185c284856715b61ac43539689164626a637d8da7199626a46a04adb8af2162c0ed85170c2e15fc56d8e3b17c31b5c4ac828904852b6e3178015001e17ac56d49e98c9a2f844f488d70d7630e64428e3a97c3010400a800f16aa2f8434283cd092e30860c0834b15a92f865918297051214ec4ac8e3a975b0a5c29d873e96ab003c006839508164b5a591d37f002a003c580c62f15b7316c1e64a6996d61b245ad49d59a9626a6b0a92ac925b18cc3288b009167455492f81ea910b0a5c35485388f730184103853a8e9308843a48233000244fa3d9c64d0c1e1b5c3454283899227848b294c505064fca3d6c4b71395027604e94b88d23194c34847778c22148a3abc9310d9a24b233bce1f004a04d22edc5fb13aa18dc14189a8889b023402e9418834b12540d2426f81920be41378757117a46143bb910d023d109607c831b0e0904862018121089a10922ecc5fb0d9618da2eac2a90192181c183888483571b946a740cf8c2a30143098c610c1e32142f080cf14d2176c177830718422b6c16e8b230bb22502067c6390c2a30143098c610c1e32142348c6d18c606ac59194d90f7224ec0678c39054a0c6c17d85d5069d033e3098c610c2a30140d58b230c1e321463684a308d2318c2fc85d90f66033c0dc8ada835706ac0d98c388357184c63086770c1e321430a8c050bf20a9417d943f03562b6a33bc46918c6100c3078c8518da128c2fc87570e0e1eb4409841f0c72184463a8615180a183c64281b318720bec2ea850f0ce9176e30a8c050c2231d4642860514d20334154826f0eae1c1c3d6881318da128c09285db0a1e19da2ecc0f9020229a42348c628bab0b2c4ac8c6d0d9e32121a8c351175a5b946028c8303a6357c5aa43518baa320cb728c0506a2201449d8c3918da1b4415896e705fe0bf464289a115b5175664196e5180a0d44402893b187231b436882b10baa2d542ec88b3175a093cb6b8ca5164522ce2ea8b5519065b946af8c048bb331b461c8c832dca30141a8880512761b44158834f06320c5c5f08c2125021bbc80845d598da30e45348c832dca30141a888051276200c8c282630da20ac415d81d3175a17541a7968106322c8c5f0867908f5175615882ff2dae3214591861b01f222cc13c4351987231b436882b1282e3184b748a690c6e17f463a835103b22d521a8c2b10c6e17f463a85fb190a17642ea862104c618942a28c8118f618c4645850117c2) (ReplayFast.packedGroup 6 0xd8c512853b05160a5c7b58d1b06ae266a289c5131abe491471985132112357c9228fb30ace0d8450d899b058226f48698ea105261bec4958da6a1a70f141dd81d70b3142261e293db21a53a861e2836106c63a84b2283e5147642244944fb39f6628ca922cf6b058a266a6afc5130e6e49144188d5f27ce234450d858d251b28dc3678a0a91a3150c46852458a26346a719c5411465346e68d8a329abf0b247b54d1b8e6e1b445054af38c5e19348d445139abe38cc2898af3118643bc3e9c3ff23e11c1e4cf85411325144e6af87370b0e49147198d5f1a36144c8f890ee8a274a342c38d5f0e6e144c51086cf1405144e719894d0bf24a3468d81d30b0e159c27f85130fa61c1c8f889c5127a335e1528cd6a51b14947198d1b0ba24a6c0e98d5f133e264c27f928ca5375914413949ea51b159c1e2894d0bf2184c28987d30e0e4a343ac96450b814a3649c8983130e09c423888329a3738cc39b85c522ce44fc1a38d1b130602b48a44d1b875a452468d52458a82280c3658a209c67357c01480151c66150c2a2959b143938ce014801511921504acd88d49abf160c6af91090afe1cdc9228e330ba104860668120a48b0ffc73c88d911aa1b2c4624e798a8a2702719c5830a4a357c88488ff0afe1d4439b836106ca39e4a4f862f28f249147198757250309247f952458d5e21149f35173894621c273ccd5f0b064f9c884857f0e6e16d473c82b92a4939e67198545147e39e45214d5f8afe1cdca57910d0b8a45cc8f888271abd45ce39b91f122e5490651f8a430d82283a8f8c36106c6021c1d751739382271435f89c89b7b0d841b18da50a5636f23abc7571229459e1b0836320aa14ac8254907a2ce241a719ce3311b1459e51f82ff133d44fe1b0836320ee14ac83e510d86c20d8c809852b2039442601480150b3943be4da85411381434e1b183670a6e0d846d28dbd0a562892844c5a52039407e5198a251f6715144684f6b878a0eec4ac891b0c22164a79dc2870bce246a750c3c507760d9c01191e10c9a259247fc90711fe15144554e798d86267a719c8b70d9a23526ccca2d147e151446c4d738d9e283a6afc98313821b344e24d4d941628dc3658a329a9704cc0784927805e249a68dc3ff130534664b088b691d723ac17282e9121523ae47582f31345238e47188eb05d624e2471c2e505c6238a685c63105360a7c3179102994b4bac8f8854325791cde68587371a36346465283c3077600540138d211a46058c20980ed202212ec7c54d2387d200dc6864d2187d247d239bcd19012e1cdc8b34d1b9a320d8c39b90bf07c6329401b8a69199934666858edd06c640ac65280a725ce3962685d0350e6f40040558ca50e6e02b41b180371a16346c68c9001042629a43234d1b9d0a387498a8ea09a333c3c8698d1784263622685d0011a2e346401b83631356346c4d98d210e1a342a690c03707860eec38a920f28ae4e5c25290ee9a3300dc1e2836307fe346c68c870d0e161c54a2b90d1253e3ca268dd4f91d3d345e8008d170e1a396468cc03706c6342e1098d0a9a2f00dc38a8781280a0dbc10d85091be9342e9ec911f1e1d1dae0b3876a994b0d8480f4737882640446858ca52a12404465287369a17058c2098737006e29a46944737815a0d841b1909b1cf200bc8008a690e6d330e89b84b08ed700e43b54cb98c2e148a652c3c306c2009c1b1817102d605dc0558ca51972056c0c18cc3215a431c02a83e9200200dc10e92450121330e01383c302e205ac0bb8cb902be04241dd80152b2e194c25d8619235254c46904cb9802a009c7f495311e7532961e183bb004e3c8475a8ec926164902641c08b09265a6a63bc1cd03ba00aa428c0fd056e214431b4ac5abfa0b8c17d8ac4951b2a348448a9098bb0f54219942a987302342479604978f17945e34b5d89f22d669c8811c96531f0496649e9a95e16724eac133086e05fc946492d80664e12465d32522e51f0613480c128f115e60c98e9c854f106cb3c41db801e15e400a858b0a3e00f415381db079a11fc62e8c390cf627540f18041005a00442c6866101560ebc5ae88cb1ab251e44968b59080e1f040c0915f24aa27a4176900709de402a4f4c6e5110b06f423b41db98ee27a462e89d503c601040ed8015005a003c28f85790b1616342bf8ca502ee023c38b87190e1e44d49528b291a8235cc641888520a12ca6109821d25d601dc59480cd1d4d3296b5a8eed1fe2321610992ea98ef27a44ea8041007a147c71394df007a147c7338cc31982320c4428e7293d331749038509257a142428f89d513d23174020801102c605dc1a58d0b16b24b1262ecc390cf6275402080110a3e142462e8d191a2e3da4a3c87c1257931764ea851f202e142495e85090a3e27544f48c390cf6010400881711b321f04a3c4885801e15e400a858b079a30e433d89d5110a078c020858d28f2125c205915f03025b6c1764c3993aa185c2c58015001e4e2c3464b598ca24fea5a7c17302ee3d7a1fac3df07e92d169109006967b3e142788f7e9197147c01e82a716ba0ebc0068455190a0e623e0c1630696125c96243e5ad861d6c2dc42a78ace0a9c37d87c111962cf41f289d5008200f428f857f169e0fc45a284ef18cd2d165ac8b4496ab18c461c48cb801e15e42c5857f285e4f744654b4f8ace))) (q (ReplayFast.packedGroup 6 0xac42a0863711921ff465f88bd1162353413652f3898a133426488a3237627ea946d0570a56419a944c8d50a822322920c3c50776164c0ef85988c0300dc97942ab8c020aaa6a6cd4d11b147561e280150046007401383632d8657442dc461f86ce0d94131861e946718b431786ec941f28cc512854114351d561b396a88baf3fdc1198ed2889703f4396873522ca201422585d7223919ce146944285570aac3aa9448854b24c435e8a0f13be254c25182a505f619ca8ddc36506c6043c22e51ab86ce0d842fc85fb0c06148c50e511d856e18da88dc2b7055e267a719c9310d7a263c4c384a305061f2427c469d8b4a1a724fbce33131627dc5bc89689c672fac419882f16f2213a169c645062e0ba41694d978fe20d941b1810f251211723f8c7f11262268a6afc4cb13fd353645882fb116d218e245886298df0f1c9b247f386621fca141c6c105052a0e1b291aa94870eaca1b4a0387a65a3244bc2ff112d25fe01b836e92e31b0454142d585ea0b524adc3d123a906ae30781aa87530ea4ae34945866254a2498c661028124ae131961a92475614a5248f980ce51ca07ac3e901e923161de8d96913f0ef499148638bde57b240ac0351029217e03291ba8ea70efc987448587b24d3a1bbc6312ca50bce1f5848484e318741bb41f786ce0d8c4b04141828220c43f8814103ee09c4238898284e324e44198271130e260c23296e3131509c6235898283ef050413883c306ca0d8c0fb829905220cc4197832b0fe6285c4bf88a709d2185422e895b13fe0bbcb3a41f782820b141ab41b987860eec00a802701e212e40c0418f831e217c17a88e6831f0c24179886282831cdc0c786cb0fe2263c39b818f0d960f0c01385d502c649046a68331010206d40de88f91132056c4208309037225b412e864506420b540a08769098a5054a7b8c6f0b6a281c0fb89228bab06ec43841b3865621120c7c2710fe2267c5218331108a254c3f8899f031e0c1c3a9418f8fe2267c4a981b30baa213c0c780c90ea706ec43d45d58fe206f44cf41b986620dd20d9c7f1133e09c452183310786009c3a987670baa213c0d981b9113e056c43d82d506ea25da2eac27114860d8c2ea80f901fa227c27189f68bab1fc44cf89530376175443d42718e6e1a5413892408fe70f141e1829b06565b1a3d8c547144109c639b8271146e1b04505427184e22314238846b10a61194509883113c627ec4ab84c901fa033415487b10fe523164e28271a2121cdc3608a030c861cdc36086270a26180c462847108d62104232883113a227ac1388944918b1cdc36089b284e3100c12d850b27ea09c23f8c73706821fc434a8e328fe324ac46287f1221228da3f8c737251a23145238f6b145a18a4418895704b60a944e2846b13c625c44a6846508e217844fd8853114a03f449887f1063207dc88d49719442150c46c48c58e6e1b3c49589711abe4a34b2a85e1129a23124b8c92b12e21cdc367836706c6357c49184e3063227ac315911d106225344b089450c26281c12d82a513a207dc4d98471108203f4a29511d8e6e4a344628d5e92e324ac39b86cf1abe4a34491889912e223164628a0322131ddc88448c5918a3dac2a18a0692e30c6439b86cf06ce0d8c418894d12c225143098a0704b60a944e8862903ee26cc238884112e203e488e5109a95e44223bbc5830eed434e1b3836321a50ff61fe893f019220e2719cd5f1c654c96992899a9e6352ec7af816b1e614dae79d8af2a3af4dac8eb492b92561cda65fc36706c232fa3bbc36706c21dda9c8ca0b0da228ca9b5d36b142e1b1c507536b8da21b24521532594761b2450552fb86ce5ac2966c6c5146520fe0148015107d4b1619695b0a54b06f4044529b865a08f2823c0f9128123ee43f887b0d9621c2455c8ab0a8e23ea7b5c36706c63daa289d0470a26089a823c51306c24a6c80d896711da41ec823529b8a260d849408902a08f088c8234b6796ce286a940d6cb203549069209281142e1afc50952818d8a1b2c5234141913221c44b681411081491607c85d49ae71864221453f86ce0d8c2d9853e9abf357c52386c9142524ae4958a3f0da2284a661c4831985090e19e82429a3757d47674a238df6369a495c6cd1ae51d5e0da80a48a27144c4958d1b0eae161c2bf8a231d41434e4dc896111753a861b38029002a0d8c514896103d1288e49587570afe161c3a88513078a0eec1b38029002a008c51185471d4218bc32691e1129207b27b5c5b10a6d3a8639b8ea10d8e1b1468c8a0706ce0d8c844853a9d430d9c1b18a2f12c2237268cc36706c634644cb4a238afe1cdc1b38363143214dc29d85b105160a5c51183570d8e264a3abcd1b1256144c39b836706c63a847b585370b621d5c869854714421afc51150d3a4821cda3abc36306ce144c4958d1b1d423dac29b85b30b0614ec2d8873706c242243ab928117a1422614b828b06ad3dae7b587369d43346c49585130e6e3a847b5ca29145a1b2c5034ea186ce0d8c29b836706c625842d888d511b21afc46e4d1b86ce00a400a83631062346c4b0883503d538ce4d189a70d82263a6afc6cf0d86285a68dc92b0052005468d85870afe230c0f44d1b8a261cdc5168d1b145e1b045034d1b8a2628b449583c50776346c4cb96290102166a68dc7370d9e281a495c51306ce) (q (ReplayFast.packedGroup 6 0x11bc2e488c90776100450c883f21e60a1c40c483f94320eec200828f1033407c3ffc087043111be19487370ffe03841ff846e8fff1cdc19480e107fe20fa194c029002a206444583290e6e475c99292112212566a194c88b103203843ff83292b0a222444885670d0a43cc37d8dd908d657ec9038d109123206444587ff0652038444480870c1e00a400a92fb1c05219e132865310591ffe3ff88190786219c0d684e890cf03844338df7103200541b28023003a009c1b188911172117414c829d2ba2173411e949e916322c42a38543145122e63ff8819035a0bf2448c0e110ce17646fb80e123e21ffc014801503d222360b1821b111a1fe486e488d86c600dcb2595831e11222e0dd87fe907f06ac99247ff81c21ffc703846b0ffe20fc070888b01c220640438e070c3200a400a8027259e2234147883713da07aa446c3c507760d9c01191e1235219f439b896708dd222e04387f290ab0a3c14d8356907f222407047ff9032038441f87370ffe06f423891d68fff03841b08363075e038440c883f10aa222c0df87370052005404381ab08de50543ff81e891171cdc1e18361004e0d8c0da932523ae1d4448d882d08ca0ebc14682890ca61394053815f0351215640c883f0e6e0f0c30791d7036a13a440c87370c1e475c30c836506c611dc22e828d05320d5a41fc0e123e220fc42a80e110ce50548f88029002a380a433d1f10052005445c485590320f0c446888b0ace19ec3408855065206d4274886721e618cc17e96bb10ed219e00a8d270696219a42ac0150c5a20b417c86fb1a4e21546888dd90696106c435488d8786009c084815f02b6194c0da882d0651222e43b80e12c6e021c04288191432038400a8027203e11ac991488986c20d8c1d748678ea221da41bc61706ce0d8401480150a461634950482d8c5a183c8d4481f91c6257c9f98934821f0d941b18477037e043c3ea845c903318bc32680e123e20c6c3f9883f23511ffe2c385d28fe70054011801d004e0d8c14987512ba2407a18dc60f0dae4daa170c31b0632222a12dc833127224544cb888d04b60b823dac85305f620b23b3c3c30d4a1392303c60719ae4f84338469d921e242c47a88890f6e23c233cc2910fe5187e65f93e68bfb22fc4c3824d1239176630b94148a7f08cc01b92aa88df4b3451d4329a7221bcc39b42fd85fa285c6af88a685fb0bf444c84c911290bf626684d313d50be61b3836527f50b564b08a24829b0f0c0a6427d8c5e187c32c81df11cd053630e96c8820f185c57940e58ea2041a070c9bd0ea20b5407080e5020f1b7498787f081cb0b544de80e1130626cc4e086d105621cdc36c89c5020e05342ec8805127609f44488b5105f6039449e427d85aa26f407081b1020d05364e089c513060ac44d986d11356128ca0b88030f9a26cc1b2836309f21314a1a410788fa260c4d989c10da21cdc36c89c506ce0d9408382fb05d224f44b1862122f5041e4d989c113061b4439b86d9138a49f49e4889112ba2462070c751130626cc1b3836113921b2418e87370652270437782b101c2041c41b847d0c320d3c3bc95230ffe43cc88e85fd0a4626d2083c9b31392041c4d58463135e1ed40d88890820f0ac43649417100a24ec63940e19366272419489c105621b243a883c306ca0d8c23780e11356505c3fd916505f2268449e82e312c605342748891020e09f44d742f987860eec0148015003a009c43384bb05f20bf4173893d11da258c30d85870d2103860148015003a009c07080e510ce0be449e446f86ce00a400a8365003a009c23e86192a4617dc329896305c60b9c49e8d4d10cd0ca636487370052005400e80270dc62714194830105f60ba4433893d12c603ec07489ab150e2fa444843298d921cdc37189c50652207c49d88190fb2190c88589ab18f20abc2378836865328c44b884c5099222448dd89ae85ab0b5419481bd137a1d4457986190c1e11f2194c2d5136627244de86e70e6e1b140d589c085ab271449883290dbe27042fd86bd037a20dc88e87fb0ece0f0c0148015003a009c0da81bb1122219c0ad82d52202258a194c9c512620ca445d853f0cf226e229fc69d138a24c44c989c9136626bc26489c50c8624c435e89c10dd60ad429f85d912321fec19395a68d3b27144e4864312621af44d9869d1372264c4e086eb056a14fc2ec89190ff60c9c4f0869f12e213148dd889093271ba450c469d938a24c433cce790dd226f2194c9c51392190c49886bd1366082c16089bd0ea21ba486989c10bf60ca44c987fb13c21a744b889190cf222424c9d11d037a20da194c9c112621af44d784c90652206c3ff944921de076449e43298c8624c435e869d0652512c48c88910b3e5942194c32909a65312383c99f0e0e264c2a38d18a82b0d9cb5653fb84c64fd630d85f6a7e70bdc4734f378c5a3cda92ec64d0c1e497249fc9df13ae15044e945ffa89218dc2ff893e9a9b03a46a65391a722266a9b2c98b0992269a9a7c015004e21ac991c0ed069521561b0801506ca009c42a8442a59b4b34505530f8c1e2bca070c0e10c3235328d5c2eb201535361b08365096e110a50ec36706ca407c5b386311432185c8c84a1986ce0d8c8ea8536928328ec2d28a2491930a7c14990f2917b254c4a0884e916328742a28a1884db22dc46c88d52356) (ReplayFast.packedGroup 6 0x82413e8a17142627ac3db8898841301b40a087f106ce0d8c07b80e502460f0c070846509ca06b4104825b0a7607c49c982fd031e1af44f388bf130e27342fe891d0c4e0ab407e8d8522b109f603681410fe20d9c1b180f701ca048c1e183bb09720c6c1b080e1075e119427287510c5a18e48d481ad0412096c29b859f27260bf4320806f031e1af413e869b134e291c46e893309460934834427d9036207446987cd023a106c27c425b913628b451789d7150e281a104c06d063603841b0836301ee11940a087f101ca0f0c1dd84b9075e0f143a8862d0c7246a432f81ad05fa009c00e8123022a044c320806f0c7a063c35e80290a4a029c12d85c304820824150831505ae0604062811d0e5a27848b2869f13ce27fc50b94d9114d096e1b0836300da0c6c07083af01ee11940a087f10786039427281ad05fa029c35e8bd3111a1a720c7c7d301c1048e03681410fe203dc072810f0d7a0384238846508d6214c4208857108620f441c860509460a0c321880b0a1e19ba07bc10f06c20d8c07083ff23e20ebc042825b0282043c38380e107fe47c40a0806d0fe21bbc7b580f701c2043c091845f127d048e0a0911b01c20d841b183af00de02140c7806d0fe21bbc13e810f024509f603681410fe21af433c85db10060ba4180918517d64e344b4886d112a196416e418f821e01b40c740f781c20d841b183af010a050403687f10dde104c40c847700de043c35e827d223603dc40194d7024722c446a40f78f9a461403681410fe21af41b283630246047407b80f90836117444c84c509f109f6070836106c60ebc042810f04b7213c42185471051063e46c87b1147d05360198a94821f01b40a087f106c20d941b1814d01c209f40c7875107fe043c1d780851e6e1bbc35386a528f217320c7c27d00da050437a87f0821f03841b0836307fe0ebc042806f23e201b40a087f104fa05340148015021e159c28e85c30b060adca4881e511fe190403681410fe21af41b3836506c61bbc23b881922f611740c7828d2622096c2fd86790ffa1f6433888eb05fe257a12dc06d02821fc435e899f11aa213c483830305c20d32087c10f01c20d841b183ff075e0214037806d02821fc413e814d0d7a0d942e68cbf035a1bbc23b91771ed6117412d82e101ee297433a85ff117a277a33ac06d02821fc435e8803100a461449d81230f6a0d3a15bc75106ca3cdca3c410f81c20d841b183ff075e021413e814d00da05043f8810f0ddd09f6070814d005200540138471056e47c413e877703ca52f407680fa84fb0384238806d02821fc431c92fb029a0f0c1dd84b9078a0d9c1b280270de209f42cc42b781c211c403681410fe218e497d814d07860eec25c83c506ce0d9401383ff16ee1bc413ec1df22f609f40dcc1b9035a058213ec027002a03c41e1815f069621da0a6c36106ce453403681410fe20534b2f85c92af905361b08367229a159c30e84130a1201b40a087f10d7a00a400a836506c6038423691f1075e11ac22f806f0dde1bd43f9862f1ed645ec2e185832352079432086a50f2e05340748443093a063c15b827d12be20bc4bb82ff1ac10ade03681410fe21af447586751022234c15b467980da05043f886bd0bf6447431b82b110650ade4fb911b109e2de4419418f80da36620a6c06d02820dac3c187a107ee401c0c788eb12f505060dd836106c619e4498814d0dd203841ff83af0282117c23686e100da0f0c1dd84bf056d112e2fd8850856f0f0c272806f0d7a009c0da82fd02b65aec436887b104a0adc2258bea829b06ec0a080e108da01b41b38361002a009c42c814d01d649048a6485981c213fc23581408cf305040368679147e20fe23580e08cf301b40a080e1106e0ffc8f888d9107e1ec41ff91f107860d9c1b08029002a0d941b1914d0b0618741d786790886117c70f81e501d20d5c43f86e1036a48bc27282fd2d7520fe0a083c300da0eec25f94b701c220dc1ff91f111b20d9c1b084350a8e2884291858327cd20de0368a36905b21ac1fe8825019a218240cc4770faa46ea3d9c61f09fd1cde0fd85ba86530ca44f1887f094a284a194d6a522e621aa0a0c1bb0786009c0da815b002a06f4076806d077612e41948141069623ec39b86e110ed05060dd83c3004e06d40ad9101002a06f407686df01f605041e1802702b60eec25c89e310fe25ec50988a3132a255a2eac085075d041e1a083c3004e06ec0da815b06964d3c2ea810710c9192600a802701f606ec076432980da0f0c1dd84b90786005401381bd037606d4076815b06964d3c42c8871020f220c543887e80db041c19480e107fe01b423784ff86ce0d8c507896116cd11be1b383611971041e0d5810686370ffc070410790ce183c036832907761ecc08386e308024bec235846508e228ec50c8627141625cc50d89db109627cc512825d0c92182427f80fd09924482083c06d0e6e1ecc99292112212041c014801503d5041e0368693002a009ca9880fa80db11bc18d88190e6e11bc19480e107fe4e44198894500da041c8d18b6680db00541b18293015602b411e806c903311bc317832907761b6436b88c921e610041d68015004e007401183632ba20a1c10c901e88df0ca41dd801508de172433d8401119220644168287075a11ac23889a52aa220dc9eb48198652)))) (q (q (ReplayFast.packedGroup 6 0x321482a4121940e25b4297852903dd041e070801d08d61194066862b06ce0d8c29b83c3077612e4238806d06c2289429585270a5a367c84a90930652058c083896d1082274418b80fd2671041e070806d06c20d8c2779091075a02ac7368ef7190a459a066c36706c614dc1e183bb097201b41b089fb139a27ac4f784a3212614ac85540238046033400e80e108ca27ca011c341003a0384036851306c20d8c011806f075e0ffc23584710c7203261b3836500da144c378917b01e6009c1e181b8804700740708029002a008c3e980c927cd03ce013801501e20f0c1dd84b900da0d8413e40cd81c21f4c9f380e1003a1f4c014801501931ddc0f54023803a0384235847100da212c4a7812113b500760648023003a01b428986f51ed61bba064c023003a0334070806d0a261af41b08363145228b44cb85fb05621bd41ff83af0c6e01bc0428803108e46149c68beb1136365c4f74023803a0824066825d0046265c064826304ca252c171896e819303340118a07041201b4289868107860d848798af30c6633cc51789ef099236ca011c20900da144c4648754803b0824036851306c6007437388c9004607dc3ad8b66804701b4289801d0dce0334512401d841201b428983c50776032437085990b260adc06483bb041201b428986e1248218bc1e1836706c20054011801d004e0d8c29b95d10d460a4c8d482a5097206ec19480f31ed206f413640c981c20d841b182d50baa0824036851306ce0d8c06485370b862862064c125020e0334423894b019206ec439412586c60824066806d0a261af41b392410b8614dc5148a2d145e211c50385fb223a1fec4f08971036a226a083c209019a01b428986bd06ce0d8c08392410b8614dc1708a29145a211c4eb8a070bf644744678124820f041c170c2d504120334070806d0a261af41b3836106c60ebc037845f0dd6170c29b8a29145a211c22589ee820f005401380f1020d0b56070806d0a260ffc375410787860eec25c810684fb09b41948f688413089c16a8209002a009c00e80e100460d8cae880cd0fa60b8413e88ab1d410b8607087d3002a086c13e96a6856b029c76f420980da0d8416a80e107fe03341b182e1056a412c82683dd04110ad60668a29060628b42fd82d505c203843e988cd056a1894036836107fe144c35e83c307760d8c18483410dc2281c51781bb10e612fc2539093213a36a41ee83f70f4a1e748a3878b04a60e2c31b81f3064e015c9904309819a0c0c16a80e10fa623341ff8997049a249418485b50b990c2603686ef0a250c0e16a80cd145203843e988cd0bb2351a170c0e10fa600a400a821b04fa07a216ec3c50b7201b41b0810f20390b5616e87b3019a0d9c1b182d485bb0d941b182dd143201b428983670a6e1a9c00a8027003a008cae8829d08ba0a4c1b081f709fe28748a688850de90b7650782b783ae407a12dc3dd2db90826400924f268507c60178a012c5903360f8806d06c2033480d41f184b607c429280e104121f4c2c188fe8413096c15b820881e7038400a802701e611b407542a5878a0eec30c861d0b2509b61fe882c819b0b7412d80e10bb201b4289856706c20d9c8a68027197e00541b183ff075e021407882e10fa61af41368545147e267c4a989df109e033415242e180da144c1e183bb01c20d841b183ff09720ebc04286e1020d0b7612d81f112060ade0eb8fb2850700bc6bb41f183e2096e29280e1141e22c43e9928883e307c412d83bb043601b428993fd22ce087489f425b84b6082c2ec8fb284fb03843e9861e84bb01b428983611b1e3644879425b8436038403685130d7a0d841b181f104121d441ff87d30bb2170c1d788d911aa36f404285fb105244743fe87d90ace01b428986bd06ca51e4320867105fe0c2445b81bb10b508260368513078a0eec1b3836106ca3ecc2cc861703b208249ed91d521e61b6c8bd881f1b1d08260368513119203846de90f3050e1ffa0f8c21b0a4a03840368513078a11bc30f87d3010e1bd4160821903f616ec886418f9a3644620a0d14704a9048e3198c5a821f250449440e580da144c35191d480db043c036808701c101b6070810f01ca01b40a087f10dea2224235846504120d9c37883650c7245ec1f884710d7a096c4ed84a31096063c15789a509fa07c44f9812312e61f4431580fd04ba1d9212dc0e5106d08260728a0a831f03940a0899a82470d9c1b2831d062e28ec8bd897282371e3c1c5410f80da05043f880e51466043c1b383630dea1bc431c80f70a7614dc14986a3235103de50d88d11449039607b883f031e050407b80e50c5a1d44087806d0fe21af431c91a90c82082408d812313ce274c45f89e3130e21ac30182ad0505048e0a081230412046c0138115002a03b403687f101ee0ca43a8862d01c218e48d486410786039423284e5077612e435e827d0c0a096c4c589ff10da0abc141c30119f109f6523887f25e6032c7c3425b823608243a880f70c5a01b40a087f1063603841b083630c7246a432083af00de119409180e50d7a096c4d393651c65096e1578beb0e5a1cbc14187d911060c04885411b80da05043f880f704120ca41b08363063603841d7806f08ca048c35e898f13a2284c4f588710c0a100c18080cb0846228408d420980da050407b80e50fe2038423286bd035a) (q (ReplayFast.packedGroup 6 0x92c2a087c70716170c80484a509521b545344811814e3bfa402c8051017029c7674805814e00dc1ee88011a1a1e7c20987151daa4e649038ea32a323ada3fecb430fe7151c62747f18d5a1d3a313c6270c564e1a1b5c51108320daa3b9d2570d5a334a30bd34103e90b461ec85c30c2d059e20b816724360b443b947ddaabe340c21b86850d0e09cc48d84768fb34eac38591d0885f33c40229427299a10ba257c163095e19a480644ab89de12aa3e9c163037d17f62fe95348f9b126494347b78022508a322c55f0c891d1e2ae94cc8e73043cae8469994a2021c533464b84621a642d64529888e083c976432187ae46f20a4c3dd02da052410e96dc863b1d1c403414990021e7c39c871507ba0d6c0b68483267e538c000800301e64ee40a485290c960c8418e47b58a1225fa3d9c4372d091ec67d38f511cb61dbc82747a9a60a496a3c7c12b23151dde2848a388edb02cc1b24767abd611f23aacd1b01351d1ea7494ba8e8319b4b0586a08e5f0f74396c02f0dcd1c1e389939c8def156c6b246e988765462373c221199918762799050818f187478e400b818e002a372c0c102c11a7e24084ef0fba51c234ec70b28111a6e2b0890489c31384812468395123ba233ecdd1076119e630f8b3686370c6ca38436580aa0d9233ac4312ab119c6a9c93ce8cdf25240774649a906563a322c4930761190e1248bd68c6300cca474629938e170230fc4930ac60ec230ecdf72151185e2ad92768c23117423a46098d0a5accaf146078aba0c42302c3af08e9180e3438bec8bff113415045fd8a122db22fdc4572525176e11e85be8bb3406c6fb8ed8870f18a4315838687fb02e498583fc8bab4f74679455980224cd229bc41f0a5f4f6c296d12d0761149e1d586a7211e5af4249849125b5144e20f849a802b005463b444d802a113227fc015190513f600a8bd48983005426044e1802a1d02253c01524f1043600a810c88e30054ae64111802a0442071c01501c511be00a9130889700549634449802a24aa223c0152c49109600a8d6c862300541884423802a37ca20fc0152715100e00a937a83ff00540ff43fd802a4bba1e6c01526590f1600a87468787005489343bb802a28f21d8c01507990ea600a90f68057005401543a3875647fa1cfc4e1020d0e4e1c9821b2cdd0e4e69d96088717156c400929f0f390d9e28285c086cb277490243639af6231433e8361920a12ea1a6c23327050ca6243921a864f0d1c5ca431d8eda156218dc8230f390c5e336850f07620fda18ac65d05bd0c26318959486070cc436d937e85fb1a9c1f242f987960efc34142e18912492a16ec34704ad0b560bb91ec856f179424d42ad8cf649ea152c71504fb1e7c9ba426d83d2079c0e286210bed09862db8a1484bf05e4a70425d84be098437b41fd83fa1d6a104c3c71b1908060c483ed02da4b220fbc621107507be04684991d0506e61d19495169a0ea4a898463073d04966fb8ee682435384917849914e9046e00a930d2c4a223a087c0150402081c0154107802a474cb3f86b681ef0abc212884881e70f7408d880081cb184421c946c81c34f2c3ad8e3a819b00d4a5d80948193104c9b8406d879e4722014d4c10de9009e1e7839b072a542c1c94023977a2eec2a18b2e803b0bec3034015802a00a4036851301c2007401187d30dc61b7423580cd0eee009c0f24023804617e4064856725f603cc50d40cd80460334510860913c5033601186050c06274a064c01d00da144c06680c90dae4752064c0cd004617e400e862d00da0f141dd83610192164c6da80e52351033600e862d00da144c1e283bb06c2033485a8dbb21e603242c940cd819a007403685130dae0d9c1b18537021e048406480e1075a559407b40cd8192008c00e80e100da0f141dd836706c20d8c2c9909708d614dc2958a2d0c0a275a064c01d019a008c2fc80e125f6041c23592410191033600e806d0a261b940664121804617e400e862d01c201b42898361144646a40798a1b25f619ec2358a370c0a276a079c023003a0384304846b13b5032607981bb0191008e00e806d0a26008c09086e50dc6266a090c01d01c2041c090846b0c9206ec07941218046268c090801d0c5a0384036851307860eec1b3836106ca0d8c235863908ca12e44c3898f0de2262c20184a322f618ac20f90931b5636a44af87a92352191439980e50a5214dc4cb4121803a0384036851307860eec1b086e90dba263c4d1846b08ca12e44c3936509ca128c8534107803a11c40704023803a038401182ad055e041c3e984711095041e00e80e108e220a2011c341003a0384036851306c2008c36b86e3019a28648ea8107024236ea083c0230682041c0368513003a18b48798226824303dc08780872ac9041e00e806d0a261b5c3718a19019a0384014801503d2021cab282dc819b007430788670c5a01b428992fb0cf609742c682f9103d008e00e806d0a26008c06686dd004f0f0c00e80e108ca11ac23883c504c618b430a91a90cbe005401380fb01da0f0c272806d06c22fa417e9018819b008c131801d0c5a18548d4864106820384036851306ce0d9423286f10ece03948bd80e1003a11ac23280cd0c560d9c1b1853707860eec25c806d06c2041c85590991b7242c419484470892058c09084ef21460eb40558e771e02) (ReplayFast.packedGroup 6 0x393a41bc00b1067029c769482f96ae1d44271833d105a04ac98d81e6905b021c04189f090532f441278c552c92315a412c9cb24d5202e05d80b90935201e04680b90055200629d87cdacca16ea3d3c1c123a50ade20f82b70d191d8e046930707610f76b62806507b91d0e59f8b53060229ea39fc407081611ca397c1c50082022c42f955303d6038c06c80dd0ce11286045841f1292272c34685e30c1e11c431f89610b7616e411c96d1229611da238c1eb088314145b143dd8eb602842dd436f80560c7620780c285672ea42a08ba4846b11bc27f8c7a844b00cc993836e83830a5c3ad873e801708949a2822500161cbc8b7400b8df608d400581c103e705fc099804507aa110421891a51e6e1304a0841c18f4e07040f9906a838311c4005c7a703e60894017804f046a0f74981880707ee3334105879f0f42086c38780730016070418e906a838300bc250400b86b61e54b0e8f570382002a0f9c22507ba07cc3a182250ec61cbc403817702da08d46a082b28ec71d8c3a147a7acd20892159cecd1a920acc7cb41f3a88a07ca3b1c23527661d8c0bb900c8ec7201c1124743844a00bc40381732c1e3cf2250d60f1eb511c69d9823485674a1c3e683bd25c2101c911925a844b511411a8045044a0f74159847102c6487499d84a10e8633c422092132306251c09985191e6e47aa3afce3702da390a3a1ce4902ee3942250c235044a34cc712817729d238b2238c0f322de024a1c3c16d1c6d0dae1108e46864b128472342b3844a395411a822505664e743ca8e508567147c1eb925b1c410976b659084846b51141b5847107ba07ce1fb9085005e013c1ee835b0f3a1e8488a878b04ba1c3c88c931f070e45fc039824903e603e419282b30ebe4dbc11a436b87ba50041b5473dacc611ba1b5c471242a1cf41b587431dbe3fc40b581711f4e1f3c7a8474388e242141c5873da5ce11c2325c40d08b911c632584708dd30104ac4464b844a391c11283dd19aa128610e8e4888e30894725436b844a0f741b58471209e41e4738821d2c0d11c61b58471044a05dc73396691fe111c6403836b044a396c4128e6686d74b9cb25822506d63984735821d2cdd0dae0bb8e4884b711c490642258942096c0b1812f07ba01bc02b80c5044a3fc40bb816b09b255043d8425b80ae08947f8822304b50896250836b02c604bc26c84a10c96015c3d3818310021e7c38a8225044259bc80b95072006487c7cc464b8c96480402b82212cde202a325c225014e3b522fec1371fd6557c0bf81ab037d0896250812f06d6058c11284d9875610ec779881f147207642ac422580ae088424e966f0449128625082b100ae136401a817324020f7462f8ccc89b30ac49008f47094205dc79f44a186d60ac490084a1288e3d5a250c36b288a4e7479e43938442024c38c91350e36306c2fe874086d7015c1ee80f28563015c158836b1ea200d41ee96cb19990dae02b83dd06d600d4373436b9e820ac6a3e805681e70884b6e405780ae03cc1ee936d0002503c666405785623fc402c805725863fcc1ee80372c9605ac8b0862885630f74079805900ae4b0c37d82b120064db410e800119990ac69ba879d0f160f741ec859f07e200dc1c9966f1a1a32ec34286870436087420985090ba235249538445255d015e1d1882900ae089680b81772005015e11280f300ae3fe2112c0f307ba00dc66680570291016602c80f3044a0ac41b586e9087f05c47f8436b806a49ac28f80f30b3e1bec1ee83f126ea33343ce821b222a4a5c48b843f014e3362158c22524d6147c02c80f30b3e1bec1ee83f126da0004666821b252e33fc21f422580b220a4112817105623fc407993750f3a445448b880a856352ec24783d907ba0fdc907879e844b3d0479e803707ba33340c6c21d1e7d01661d1882901e601640b980a724ce3b5202cc82901e6499c02c80a71d5901667a0805782ee05b41ee93750f3a1e2c1c392af0f4a1bfc3f691470f3e1e049b68001199a015c02c92670a560d6c0688d0d12fe0dac25084150a161d8c2ab91230fce1ccc39e8743044a192c0c686f909b2084412a82b10a9d20a607986e9a6da4dd400091f281e703cc900882901e60e8c41686e91f7520b641480f307463d2c0b99038905303cc1d1940f04b5209610e825a903f10ec09b80ee9033166c10d96dc8fc72ba4564438b843a400a0a4c21d201103ce079901b01e605247f983d910021e7488a878b07160154b4f931f088a060c8fc9019240a3e6409d848f02f61f8a1c5c819071604bc1ee881f199a00041c484450fb9207e10e881d814e3bb240cd44702e2400a402c08d091e0ec21c5c0a71d4d03ce0a4838b01e6348440c900d02e205ac7d7876f1eb503ce37d8d21006e0f7407988051fe103ce1c9868707b201541ee880119aa32ec079879f043a142429287471a9247ac907438b806e0f741c58ff12c962016686817102d6104c79e8629aa323e521c5c3dd19aa08740538ecc82930e2c80d838b100a3fcc02a88011bfe4dcc079879f0f3a08a42928715222a4c7c80e9017030605249ce8f991e8218a412f438b900a0e2c40c8d2110375afc835481987ba12a66fd8cd4871734841c584a92d7e41b2254c3dd19aa129610e900e87170e2c7fc96bf1a410e2e690805507ba348c4008cd526e632ec07987a5043a))) (q (ReplayFast.packedGroup 6 0x2bc9328477065a16e49e390f929c90cb68ae855b27b659ac19685b7298e4dfc4b390071fee255c81a4967926a259c60642ad85260ab217bd6c3047a16f2172c2f705ca2fca4b7c935200d25b60d680d692d34f1c23b4957981a0d1c4ab496792ae258eb068c1105c630b24abcc4f0a82313249ac93520150cb637a86a324f50ab6143821919b504a64d294292761035e2ad93db2cd60ab4131827702520ce44ab80bb01ae17dc35785bd065a06fa4afd00302d605dc7e14957855a156c4ab806100822576a8781c903a600ac1e0859692af04a42ad894186723f9c0574129855a156c9ed89410252543a4a9d5a3200d04a6139826325a601040e4934103a604a42cb83c1016e04349284941855a09cc13180af127b156c9ed88e7016e0a8497885350b75239e045804124563cbc47347378ce61cdc10c42ad808259ac49e8291055924f62ad93db026a2504339893d200e0104b3585671a4e04ccadc92e327a603bcad18019004a02ec9d8915d03da24cc49485910c32107c2fb49418082208209ac041026a085410b8925054209a4897492580c2249209ac04127ae07ac01281c301d604d496a493d808259ac2b386fb127a0ab64a0812f27a6009405d81eb010e0ab24a7c3532a4a0cc499942ad825e0ab4077494ba2a6251e808893912510ab62ad833905120a649ed82ad087a17dc4a186af2a4a16f24a0c289052e010410c8821904207aa19cc33d067216f249fc0250386543249ec5670df6156c9ed8041026656e49e980ef22ba006401280b7017607ac9a08933126324c40df493b92724042498d3b1126124ce9ed91a306aa412439bd1050e6d24c62b386fb0ab64f6cb3580af036a028c0d0933312621bd449596bb126a24cc49cc17702d63fa249ac6f5202224ce27994f2926318648c8492b8dea5adc8088929958a2adc5578ab916f22ab2492c0b708b204a40828112923b436c7c292bb214924660bb81711ef924560c08163200e06ec0d6957905fe55dc487d2bd213a427c27890a4921734540ad4907817610b40784903885a51e247fc58b03b6259420f802103c923ee1788a9f2b962a3a47ac1ad24a1226e7f7889b21d923c664b8c930d8e310a476ca8515e22be2475cabf152e0b9456447e3a016404427987e291cf010491582a125a61164093811291c72364a06889717f60bac60c430591c653cc95e90b3215a2fd47b842ff91ce0bfc60582f7188d0bfe18282ff17ed239e5bf8bc305f62e52471c8e309e613bc95e90ac91c740dc27a8f91257642ca46ed4331b8a467246cc3412c9a503246ad39525a60e52458c8b11f351c7e02483ed27b21c7c04d48d1a28a233e22f8398919b197416d44ab895651c2464c1ad09d523164e394c305b522fe0d186b109d522f636782e9202122ee37b896b269922de45b8b409173345496b48b191623b4a45bcb5f0d862d82458c823205d22ae033928a914f1c5c38793d8914713cc83948a188a21164156489b82da120c2334899888a135244ad305244d22460ba95bc82df05bc411488d82ee3d82445c44511130e941ca4885874a524a441d3171df921fe0b59441272d21ee80090611a56418a20ec41b083909ee01b83e32bae09ec187487789024ed2439c16d10e351049cc486d843a3352435c17728610ab6a4d8ddf0b864124156892290cf14942a748659ef65a748664861a0b6540c7a9431b82da0c6a42dc3df07c63c2242cc7c1078514a61ec852889571e7c3dd84aa87e712040ba83f28bf705dc0b68eba833b06742fd4857a3fa02fc01543c387b205ec1e148398b221f7620f89488d3316549b093488a930f64247846e852b376414a94071a690f0e247924286cb106c755400386ca208c001926c85030f648434167812e02ba080d4bb02d63cd2065c0cb007a0f0c41c869902020f6400583850b3e480409d86750fba3be4789816726be104c9f5900682cf002c6778ceb1d56159c76095930a92121c9cb95090a22142c38991130502059c80347dd870a032c08083c3007a04ec33a92010d320f64005885726be104c803821d27be405233ac17f2a6219d43ee485787861a640058851205e3e6c95b8f4490a700d4ac34851843a401a30bc3d90b262dcc25c43c390721a6406581010016401c10e855b07b254fc20192012326421c80a848919e6156c1ec83c30806002ca0287132756152430b850905a1185e67686171e3120e605380ca8a93002cac992bc871b0f64237848d05a2170c28b851d229d032e00588391cbe21448268385075e04043d48f550196086cadb8b450e361c5c37f870f0f06447ca04945f12fe045420985430a91032e02794050c8e4f7caf4871308260454065878b08ea4af42228543071921463ca8100909f557c6818133086e1a14ace484b9a2634442fb4849a3b6478ca4647a987b210dcaaf8d03026623f479b867f0d0a098c245883108fa1ea41d74847832a06fa421c19504bd21060d191988a5f187c297483d8196517a41bc9c726651a660058ff68203002c0808ff689870ebc549410182024ecc1d1883c8203002c81688370016401c10e817724fe024c38d8713228e44543c59119263e08ac72790151aae354c90396872842130c7a28543020204dc16e8257206a03dc2e18698907f036400a483d80163d14727902d23b24e7241bc8371073002c803821d24fe) (q (ReplayFast.packedGroup 6 0x27265369047164d2716b5c8c94937326e44e0d6b918861dec64b49bda00240444da89b313722da464a82131a3d26e617d8c5318862c745438c3c936726cc60849b5a14a436c67d8f8493672c546038c13150e30224d7ca5f1632411c61749ab980630145898bff150e2ff24d3c2cd24a25b52175c2950ab6164c1de80af00260bac0da914923021edca92815b058a0d2c47642eb815e06fc0d0819506960b64175899fad722b9a175cac515690a562ad8593077a02bc03380131c820a540c081bb035a499437a95772aca1edc0b042958ab602bc720859500ce022c14a83a90ce6075413489571266269437a4295802602bc2ca855b0b260ef41eb821b1ab2019c2b38295036a0d548c087b702b623ac175499795b22af41778ab091d71bec5118d351a22401c3b58dd8852b156c0578d590ace1bd40df8183014606542dd8535052a239e31e8f2e852b1bec14a4135958a2ab455c82e9155d004e099801281af02bc0d88fe68027035c00981350b0a170c4a4841f011609dc2f785e90ea207bc2c38041015e239c074936691cf083c808893914d2217209ac0d70b86004c1398277008204d406c80e926ce0b92197cbc317821b345ca42e5835a1d4405780671ab20b9209ac0d7002604d419782730ea201842ee8b5728d6156c2cd82770b860104b3588eb037e0d5c6ca88e691d709cc3a880610bba203c13b80412cd6156c44d82d90cbe239e2fb80bb085a03b2407c0b9101d226e2d88884865f04d4197801289b7309c58b84d318450cbe0e9950e826b02bc6ac80670116004c13980d70ea2010409a80dd245654bc473413581ae004c09a946b250e156c6ac85c3106209cc13b8751008259ac0768477250a02dc05d8445041618fc8a492f10bee45740df96710cbe060c34a832f2d72136cad18ac3206a1b443658acc89b7347c26d96bb09e624ea26dcac309b626843658a9e89b7226c534832c865f136c4758953065e5aea26dd00720160cbe1fd83df09b504d66ac80670116170c418827304ee1d44b35855b0b12005423780b70176037497885f708ee59c432b93c70b8104165e18b7f05de2e2a009c32f02c604d408282990082004c09795b9014e018406b85c3010e06ec0d694930b6616c419f831522be0b7c27485e1129a4d9c2098bdf133e265c4ae8a691342401c4d1d02d09e2087483149a189e613d40a4906892bb25dc4ae499797a2265a4cfc21b07520b0c4cbd0350f47024c38a879f27d23c9c3d18f2089af00dc694432f8082004c09795b90ab64b8c06b93d3004a07b42c4942f062a11fc2c3821b01de104c09a820b020a029c03092750b8603142b3808729260e542d985b1088a11843f18341065e135a4a3c8f515d5135e0379317128e254cb5d83df127613cc26b83f90f4a451c12b93df2cad251e41088f514e22acc5268ae50c164b4247acc7116062bfa410d4b320011f8e4a3833f03461f8a09ad50f00250416009855b01be035c3a881352a1e4d0405b812f00c223d2009c8210c7e50a406b8041020a004c0f5498b808207ac0128d4a8027262c009499389265202410c993020a05e48ae80d7015e06dc03392650b662084057806724ca55942da85b30452170c8a4820b02c6086c2c394c7132e25dc4cd90071fee44f416e499b89e613d468f914120d1265e8009011206a25c44cad1411a3d264e08280410ab6037c06b875103d650a40e18127131650924c7c5b12da20e624c5c0af24ca16cc4674821919e47a2082c041020a18fc4104105820a156c02080df01ae170c3a8893f03d6452405789878ea2460411c8127037d0416082819f015d0416082855b0082037c06b85c30ea225ec8ae898303da07ac2c48587229224a44a68133087a03ba494c751020a25ec2e18567128e02bc04581a1020e1f8e4bb87e312a613ccb5d47e392521f8a4c1c02528d125ee020808d017248acac749779892591c64c86c31889177631985dc92bb0bfc80847e38fc6401a155c3a511a9037e6ac8d0a81af037c2ad806101ae01044ae80df00c225dc04383951306101423080d701b6156c4bd833927b60a44062966b262e10f42fb86af0b7a0ccc4dd83a905562c8460091ab18390aae5c08bcb15b60aaa4c1c0df12ee021c4bd8289129e04bc1488061072a59ac2ad9317114211f44a688c30bc223144c1461d8c3a40024c1d659200e402c631901092bb03644ae478f80c24f6c3e683910f1d25ee020855b27b6037c0308977042a085c043839508b20a844dd923692ef543c06f49739fe2402c3d1814892e325c4b278c2492e325c417d82ef182925c65f882e917ed25b66078ca705de30aa4a0d00720160cb61ef96dc81bf156c4a080de82530b5c46240df855a035c2ad93db12da04a413980d901be4b4c19649678b2616541e08014865b156c9ed80af05cb0bac9324129855a156c020813312ae0b944d2812928490b9602082ad01ae05e48ae813312da0cb406d82e492af0a2c0e1873703d50b96209855b27b602bc0dd808b00ce499401588cf0b6e255c0e385972d7a0b924abc067059a0bae92892f085cb1bcc2ca866105ca401c7fb9035043a2b6a172c6f312ae259c1728bf905d6305a4b3cb81171a0b8c5cc49579fe2402c80884ab02922b6a467c067119e3602196c04101ae05e4156813301e2509400c80b70176156c39b82c12cd6) (ReplayFast.packedGroup 6 0x22c23781bf0342065415b42ab82520d2418e8217010e0aac475c94f06ad0aae01e8013042e08542ad93db15aa0d2c04692370555211e0bb904e863b02f409483491186004c2ad8567015e18fc339914900ce1eac423834b063a596c475873705760bb48088acb15f21b1ca96937f15f9211e8a488468ef72b2c56082e3156917e67f88f2b0ef50d260948349010e00f403083952cd626ec91b88a0869302f433d86810ab64f6c09480132cd6159c057863f0ce6019c3d5834906960c74b2d936111d627642fb873705760b0417688cf059217e2467d00712e6250218ec08b0b220c741d44349869206541348158825302f409485c30b0e16140f3894922d6107a094c15f02510d262ad93db0d0219ec68a88c52b5904a62ad93db017a004cb3580af0cbe1eac094834b069216440f380fb11d91dee1fd90068bf311442098476889322841ca4349815e02f42ad834924ba06ac2de80a3037d0d26045841f0ab650bc009966b27b6197c3d58129052a54b415b42958ace1a0414a961f226649aa14ac8eb0bee055e205840708ed04a60ca8d4502b2125c328826927ea1eda05ec0130ace0a5403085dd0252170c0ab8181037606b40af808729260e542d985b1017a2bbc22488cf129a11842fc89c914d20d244b482fe86933fc4b5c834917ee2c6c61d904714c10d26125834917ca1dec5f349cd9862092c5ec49c993460becb5c8a5316fe2c2c8238bae85f70bfc17d8b0717262a1c5cf49a39706295c5d99047161d0bee17d8b85160a2a1c5be4449811a00f40e484490056053c19f48cf92ba5ae44678a6912d326844d148cf97222dec17d8baa8f1f0544a174157852a004c0ab878f02be018401e81d30392021ca0e839510fb4a3c015478f8026055c07d81290b86156c3c781b503ee0ae441d81b306ae54942f2938f05320cc4437c9690b811e3e0ab81290ea20a5403085dd0f1e0aec043821505570aac0df41578252170c14a80610026055c1a589c9036a1e3c0438827118e0e5494788cf10de0ea457788fb2d722b42437c86f10f92726009815706960a5409485c30ea201842ee815f042e021c10a94930b6206fc16c88d5026a068c80896b92bb1055e14a80a70252170c3a880610bba49d4009815f0416085c0438215292616cc2d882ab02ae0d048d1832b02ba4e3ca35821b119e24ccb5c899710f62464a59499789ea13cc78d95d7214d25f64cb8c1f17de0bd4601493397fe2c7c5688c6b248a2992467d0111f16265a155c19711a9055e01e80bd28d657240f640bd811a1d4403085dd0b120ea496b8157017a0cfc9a04129852a018401e80130ab6164c2ca83c1077a3e3415580a7025206040d6883712fa060405e814f037601842ee87b7010e4d041ca9199119e11844dc89332d7126e66438c09164a411c535493392c630f458e8a63208e2fe2467c8cf137231fa467d659202120de9158161138e23142de82d7047904a62ca829500c200f44be8295014e165401e80610ab6164c7c683bd0782004c09489c90f1f0a540afc03d00c2233a094c0610bba00f42ad948302be1edc9a08339025205720afc15b02be48ac4b588368cbf0ce47f342ab852a00f4030855b0b263e341de85dd00260aac0c081bb035a1bd437880fb0d52271c35195db0af2197a155c595052a00f4030855b0b263e341de83c100260aac1a9835512fa06d4053806112661e3c4e4c3a9010e4a3c1ca478f80c200f404487b724561e3a499d48302b624cc3db42ab80260aac07d86f4936b2b2c542824d15510aae14a9603014e00f4030855b0b263e341de85dd136a1bc40df86a9035228d414e82aa937b271ca61915c936b01842ee94830de21aa44e393410f6e057a4bec1d3119f0e94044465fa6821eda14ad667015e0a542e187511ab2019c009966b0cbe03ec4d388cf030206b49328bb9045216cc2da82390732531c22c92f1162209d468a846f0b1225f45e8899512ed25f6534897d0045269e15c81b52a4a4602467c01301f602bc14a85c300ce159c0df81a1033e06540cd834b05b2269c4678a6911ea1adc4da85e124dd23d647a95d8936b16c454049a78116162400a831d863a11ba467ca9f151e2a745bc8a908cbf02bc14a85c30ea2356403380132cd6197c0c081bb24ca08a42d985b51b020e64a6388cf08ca114431185f703de16244ae897d17a226564d09015205a481c59e497da00229a44ca89b48cbf02bc14a85c30ea23564009966b05d606d48a4918103ce16cca928589119e0b1423786231a2a5b62175c08b037e06840cf80a3032a0d2c16c81351fe24044b5c95d9154e2b24083824b0b122a5a14ac0af1ab2019c04580132cd6156c2c98595077a0a5413180fb002a074c4be82eb0302499405e814f01824bc413a85f70cbe16dc5b142eb81f60bacb5b834b032a35140d981be92fb03ec37a86eb037607dc0da89c7154a11da175d0111f1623b214ac5950436156c2c983d7015e019c0458013052a0bac0b18181037606b4932822912fa082c1d49565029e269c8a985b7298e26e44e289711336024c38d914705ba21ee43d904c937353ccb5c86cb12d9269e1148163290e40024bec06724ca2ee42ad8593077a004c0c0897d0b2a086c1eb85670f6e0584aed89c70bde17842dc81a50886269c48d82a3137a32244d9860d1372272465586c918a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1842ee808d246e1e3a071c1d72a1d035e009851d2cd6156c09487510b02035c06f878f03020d2c071883b0b8658a4b35851d0b021d443c7857f0b0602bc0da806708de08d45dc898f22ba23ec80896b915d5038e06b80130252160428e80e304f207440f1828d015e022c033836f08dd038e06b8013025215fc2e180af02a60baa06bc1290b86035c00985830376452405781bd134e0adc9e940d7802604a406b857f0b02160c2e18751015e05e40338d5924ca11bc11a83150b6616d46c0839908ca1164978827311c65ae44ae40d7802604a42c085c30ea2156c057808b00ce3564237823501ae009405d80b71016195c0a782731062038c06e92f110dd053e00981290ea21604057846f01ae59ac28e8d590f1e0c542bf85830b860adc31f94af1252261a06bc0af1ab2019c0458041084a5b149e980d7127d04a609481bb029d057e4e382f6829f04a40b1855b27b6004c28e851f0a1259ac057808b00ce499411c82f50556060468a84fd054603ec212815f029e1f044c98305123a243ca7942a3802602bc045966b0ab64f6c17a82ab0a3a04a40c08d1509fa1e3c32f81b7035a0af428f850905460bfc18e814f138e2314abb96bd0bde245413889c9134229a218ec8d9281a225c62842a3802602bc045966b0ab64f6c17a82ab0a3a04a40c08d1509fa1e3c32f806724ca06b415e81630ace401c18e89c7118a55dcb5e85ef0f5a233c138891b13662714151860d13810c7628e8d150ab655e42bc87c1056e4bc44c982c912690bd60578067011604a400982f501b2109217ac55b015e04a40bc89bd057a0104b08808b036e004c18e88e305e90c76020855b27b61474b35858b09fa14dc20f880b120603c217ad0070ab602bc0948179137a0af402096110cbe06dc9ed801305ea50cc07881e501761cdc1649479132624d217ac0130ab604a40bc89bd057a0104b08816327b6104c4818993119d0af609481bb025259ac009851d0ab64f6c2b385090a3e086c380858f0f1e26f40c0858d03c2077c0e781d7015e06b40db808b00ce49942378235005608a440580db0cae1bc415e8971059a0bd41a38c8918a62c745438c5085eb0b3481a8d1f12c62bd2166cff71336400215ed6b913710ade00891c682b718fc160873682530b34009851d015e022c03382f50556056c09480fb04f20af4212828d251e030c14ac40908ed04a617a8013059a02bc155815b0696156c4de808b27b61474b358129037a0c742c584fd0a6e06ac20f8295056d0c762ad93db0a3a357447d831d2022353cb5b431d836a460411c806713b241248058459073216dcb6d412985ea004c16680af0556056c1a5855b137a197c04593db2cd6159c1768ad52a5a04a42c584fd083e0adca3c84512a0204b414a88e7037d04a6057952d133e02bc094892b037e18f423295011e5d056e045855b27b61474b358d15032a351427e948302b6271c18e8011004a136c07d883b22a61bb432c8a691535136e0f282c90582454c376865914d22a3480842f58ab602bc32f8067059a4f6c0208d27127a04cc14682732b7203ac0778983137a02ec0f282c105da24c480342cd8ab659ac009851d27b6163c2b385090a3e086c380878f137a16340f081df039e075c057808b00ce197c23782350056103c24d8657059a4a3c061923f051a0bd448d835712950bd61a5851f0a121bc4b6d8601214e39cc828821314f90b36057855b0026163c23781cf01160784033802b081e59ac28e93db0ace142428f821b0e021e3c11a849b0cae16f405182290b725b0c32f89bd0b1a077c0eb893d026619c420993b1059a0d543d6897d07221f74b5b89532d76266c26d82f519291f7649d84d715751eb680896b9138a5b34649478f811a22e2380c6fb14464ab466546e59232401a32ccf8b202117e62c384498b0a1f740f3431d918a196416b96c323290bbe0ad815d03661eda0d7cc1717f20bbc628415f8dea1bac0d789c702c23a741349048817b377c46a4013817a004c09d81538ea202bc06b81b11ab2054a009c0bd0276156c9ed8013017a02bc06b82ab0362054e8c08239025904a605781b100ce460437886f50b6e11a41cc40bd8026156c05e86610252058c0c081bb011a0c740af85870b0a112ca17841f08fe054c4a487ad0d1a079c935860f04161c0405788ab045211242fc8a69132a1b9481690151a6e3d12372c3fb0f3e1c5490a83248bf317e43728e4f228221ea372cd1f13361a668a090008bf32e2c5bf82e3172911268038ff120165ae42fc869f0291057e0098129030202340d680bd0ab6112401e8061014e057c372821726c227b40f68025106d11262ad93db063a004c09481ad030202f405788ab00ce197c11c87ab089219cc58886e50d320044a3f46e5811a156c2c8878f0751112600982ab0ab64f6c046966b0892186c41c8d692af1112600982ab0ab64f6cb3581e70f6e1644abc81610896179430c860f2cc611dc22c93c6863b004c0948181011a06b40dd80bd2cd6170cac286810cf60c7401e80610dca021c91b84488dcb59ac2ad8d6b1a2a17dc46286e4863b06ec2e19585035a0604b35855b015e197cabb91b10557159cb0f86fb144634449038dd8825302f400981290556170c2c3858524220c7401e8217010e27b40f68021083e0d264e5847c863b16142e180af2292) (ReplayFast.packedGroup 6 0x2b3c85b90c109e6431a11dc671015e20c4166863b23a618fc11d833d2852029231dc63b0ab602bc009846f0b121dac2f085e3175a1ada3b5c63b0ab602bc23785890436223c00980cb12360a2c14486b70bda14ec2dd82292cb21cf231dc831057a079c2f0863f0d6d0b362ad86710026032c31d821b059a0cb685f90c7219a40440bb832c859b156c33880af0f1e18ec418801302aa19742c4846f0436032c16685e50bc2184c067876b09351e3e16482648ed702bc0ca94290f6e4a2c0ac8229036e26ac39e89710d9226ba39ecff1228239a2166c55b0ce202bc31d88310026055432e858908de2534a1482cd299a327c8cf928a859b246c165828b129a156c33880af0c7620c400981550cba1624237821b0c5a032c29d8d150b8208a405181bf02c60604a128413119e25c4166899b068e46dc73d465d8ab602bc31680130b2616e4b6185bd077a14ec4d280a304761cbc3db81611841055639e858908de19740aa82db0c7e50a45dc463b90620af40f3863b04c91cf62ad85b92d8614ec2f688c48ddb0d4439f9647186919c637685810196004c284851f0ed619c41d780af08de1cf468e82390e7f31b463586bf18d11cf62ad80130a2e02bc376858108de147406585090a3e007468a873d0b061dac33883af0cee076415586570e7e51e23b5d0bf218e3a1484d892d21991cf6447865d0e8a0a5c11d9616803b36946e18dc7003a372238fc23912ed1bb6009851f0ce20ebc2ad86ed02b61c0684480e08ddb004c2ad83e5111e032c28f83af0a12596406f467791c6037a338c6710b06160428e862d0026147c28b8509019602bc2378d15062a1902338c013106a156c338858f0e7a02ba338c51d0026147c28480cb0ab60f9444786418652037a25dc11108b90ca64188d4f11c5037e803907f201641dc00ec0372709004e009931701bd004e2b38fb701be01842ee801307b259ac2ad801d06521a1c33f91e123d617dc0108061007a0f640dd81bd097610c4202884d072a021c0f5858d03c912fe0dd84be8653004c1ec80df00c2177400e966b037635ea00ec0df00c21774009801d0d0e59ac33f86710d0a00f48b4890526cd007606f801d0b860e94491401d8ce2037c0098c3907b2156c00e859b0b26086c1e4808b00c200f41d2860d2abe524c6ef8395097e12e410b85b10b6615e40b181ad08c2267419f82cf06523f848708f19256e3e12194c09301161c4c38a91130f3e4fa47938ec906523ad200ec51d0ce2037c009966b0ace01842ee803d027618349b393b10e0607640eb890514d22384320801c8ce3037c03085dd00260f642ad966b23c250bc246848b28f2166c61c86590752021c1ca955f251d093ea02809302d63f2a125c671049e22a412588ac849f093c12688de8ce323a445a824912250ab69d3953f06ad0a8e96282f681bf004c1ec80df055a0a2414882991872156c338966b0cee179434385932abe35ec06182a2855b037c00983d905a2156c61c85670dda0a1c14987510df60ab479d82190b26401c0808701096a23b2380c3d905e11bb600980df1872156c33883d92cd619dc34384350b26557c6bd86ed25a602bc93282a30b664a3cb6946ed8c7609d431146778cee19c614d871e81bf147428f850900260f64b35855b0ace1bb410d870101be19c2376c6ed00260a6cb35851d052247acb028021001e0a244ea863f25411bb6376871f8ab60a7c6ac823d27ed1bb628f85090026159c4d4851d0cef0f64b358671a3d60bc211cc239205e197e278902c8cb300f4306c061074a46322bcc0610bba0e940a7453780c217746ef812b0111136eb678c9286df124463a431d9bbe0c16a4d814e85eb0b0413242f188de02ba172c00f004227a438142bd906225340f342ab97a225dc3ed81e31052093cb2386cb18b10a8e0db82e484cb18fc3398219220a07ec2e0423989ea343a0f1c1e309e213d483141e3a0d213cc8304153992e32543618c42829f4b4c98e82a08253238c7f890112d720cbc4ae85b5139904167cf90371e921dac80c40e384261c7a06bcb9116f60b8c5c4401381ae04ec07180d700c200f4009851d0a3e1424b3583a5072a114491f810511424d9a082c5670df635045118dd92c2a2612071c0d70026053c07180d7007a004c28e851f2cd6054c2e185830b0215fc0dd8129025e029c0da88c7262e0e940f182f111f604144a989971271078eb5c893282a7038c06b80610bba156c96281bd037624949e9950f04d24d02071c0e301ae004c0a7c1d92a1d038e06b803d00261474b35855b0ace038c0a785c30b0215fc09481e302a6238c4e3831505be50bc32082c314d2238400ec8e9003a24220f1d4af2a1d054e44d895d262e5ae20a7c0e3029e035c009812f02f2054c0f1858b11fe2594a57841f048e29a448041e381ae00f4009851d0ab626f44718061262e4d9c9d8896e82a7035c09780610bba004c2b381530cf6078c7db947883c700f4483415381ae04bc07180610bba00f400993810de21bd47c686a328f202ec9d880f081c7035c0718012829f035c009851d029e170c2c185810afe19dc48d892500c217743a886771aea0a84b35878f0b86159c09792e311364b5c1d28315292616cc3f1414f8026035c2b380e31aea19dc0a782650df60bb4803414f924a01842ee855b05420ce409781be8253)) (q (ReplayFast.packedGroup 6 0x5d49f245458196004c10d86710c86114c2a2888f0e02150238fd05720964ebc51345418026032c2ad94f30b1216c41018347188230fc2a08c448e0320c44b845458196004c10d867108a6156c2a285890406190c34c89768dab05dc32090b68d8705dc84946af8f6e4f4a0bac1750c821b9234cc3470c6a19dc10582dd0e9a451c3eb87a50daa19a41fd90b68cef20c401e81eb0a0a22dc6208543187d190e83b90070c83216c66a4175a1263d940ba90768a8b156c8a985b905ee5b0c29d82890bc6246a083c0cf014e041a197cbc5172a1b0c5e1410780f6156c2cd83d70b2a033c00980cb020e223c1978331104e21140f34367a9763d0a197d41d007a0cbc03e836708f3238c83b90071dde06ccaeb432f865a079c41881b3065e114e4cb96b92172424469590b6880f4cc4321415da0ae218482c41078196004c067807b065a2d5ca0e803d020e057403e833306cf072434c802a8667156c0f6887906cd05762ad8d69239e1ce494d85c0820f033c01e807b16ae041c041815d0e3d06ce138900482bb032c009855b0b360f5c41882bd03da184c28291e90b8208f411c833311c641dc83f900b10ee3d82083c0130196079c418871f205501ee28f85170026032c2ad81b300f6086c0ef858f0b0605740458bad020d057628480df0ce2223c1018347035e06ec0da8d1d0eb242240ae96b712da1d6c4a9899720e6092e2a28c90835f0d1c0d7407b819e029c06580130a12147c28e81b3111e190431780cf0ab601ec68e83312d5e06f42f791a3080e01fc12593810b3a07d41dd424b8a2e00f41e0840b053a070c6ba845d049600aa205c75b08a5101e01e93cd01120ae48e6407b8196004c284851f0a3a06cc447862f0a2e033c01e855b0cee076403d807f010a101c9c0859d03ea041c1dd842505321abc68a840f1016030a203c0cb0026147c284888f0cee074428e86410a2e156c1e085810382109435b85db0bde092e125847684e308747fa424b81ba09c203dc0cb0026147c28481b3111e033c28e86410cee07440ec862f0a2e00f42ad840b2702080c2da824b020e0eec35785f7081e00ac03d84068817145c01e918d00be1ee422944078c5e195c2fb840b080e11e2229c55b0b021f320d9c0130ab6114c0d942eba1121d6c155d29b0b7d06ce06780a705d6032c00985090a3e06cc00e80cf010a021c03f813f0a3a145c01e855b0b3a0aac0fa81bb036a1c040e884250bb611dc06e8409247d1c064a382b727a6242c1a542ab8ab6032c009851f027e167417581b3019e021c155459da17e426c13d8f0e85d7004c2ad82eb08a7160c1f242eb8196004c284851f0a3a246c145828903660074418846b019e021c01e859d11ba1d0c6a780df04720bfa101d057209609ec77041b38026033c06581290366147c10d858303ae19c438091528367004c06781290a3e00f406581b30396076404184530dda0cb20d9c0cb0026142428f801d019e04a428e8517007a0bac3ed81bb036a06f40d98559011255e402e820310d20cb44a996bb09e61cfa3edc0cb0026033c09482ab065b29a41964743a18e426c95d8f7a88a706ec4f8847d2a9a27c423e811108a64b8c91f4699905a176e20684ba8a933efc0b5907685d700f40f2801b231904fe2ad858107c904a628e803d106a20c4a57891b05160a2409f80890036016c0f285830bb5033e00981290f2a0ebc1ec855b05d6164c05780cf011611bc31785b1020e122ca6682970c7e0cf45dc831115ae1854a1440cf8ab604a40098795075e0bac1ec859b015e152423783150196086c06781bb097a104c437897d0f5207da067c55b0252004c3ca83af05d60f642cd80cb043619c406786ec8ce342fc84d959f2199033e2ad83d90b36004c3ca83af015e152423783150916022c10d80cb10621e3ca14867124ca08a406786991d0919c625e84130e85033e31683d90b36086c2c98795075e08a48cf873d299a25c418880cf0d821b2461b42eb802604a406580af0a3a145c1ec823b88de35448f54129802604a41d7926b08da19c42ad83d70b36164c2158439276608ec057846f05d618bc2d88657299a17da175c0af0196004c10d832d05d607dc8a481bb036a05543db89470c7705641a542eb84360cb405789772d72078c1a3863b04261f6c12b81d30e960bac38a81632c5918ee68f8e7a89c70cc431785950b6a029490682c1239d04a60948671037a06d4057808b0476004c8a4908916964f2c56b8505233e17cc23d80a5001a12ea094c23b0ce218ec09484e303a62d2c2d893ca89c7156c057808b0026138c03280a1285218fc08386b70b1217b4b1044e3911e02bc04584e30b1216d4083833d0149138eb2c896e825318ec447862f0ce202bc11d80130b2a16c42da8129169618fc15d920d09c606c44f8463b8ab619c4057823b0026032c31d88650fba20da3a1c86f0e864f7c7368213209521be9ef907690cb0aec1324837811647fc00980cb1ad2473c41b80412d4e554c56b48378dda42fc8638865213520a68cf8b4a8c7708ec00980cb0c761f7610d86ed06591dae803900b2b3e41da31dc55b0ce202bc8ff823b0026032ca3581e70c7e19cc13282c70c76238c802463ba2ba0b6c94385ef0bc21174aa3423b802608ec1d782cd88d649aa11dc8310026032c11d8d4f037606d40de86131266) (q (ReplayFast.packedGroup 6 0x18fc2ad946b09da0e3443282bb0b6a48321c6d46b271254f42da933c85e301ec11d80af02aa0bc42c4844b09fe0b7c23791ff0116111c00980cb03420e3441888292a7a4fe41e6885f05d10f36358833e85d3060405d834b157a2b641748ac6871b02bc03d81a104760554178858908de124422584ff05be086c2ad808b088e004c06594292a7a08a48cf95370e7a53344be85f7036e0604a12861316950bc600981e7239e20c4414953c8477156c0aa807b015e004c06585930b2a0ef410d823b041618fc0e9873703aa255c16487eb0a7617b416d933d0b6e54f40239659252239a211dd3cb1062032c009855b0b2a068410d8593077a50a405282290e7a190c99e4155a3fe01ec057808b088e004c065850902aa160411ac235198e36946e1956d1baa00cc27a8a2a82bf10342734155815e156c28b808b00f61474297858f0026032c1e140cf8516038205dd07f20ee481c7b0407b82aa029c03d80bb019e055411d801302be021c1784363a8520782178c55b0b86164c96282f70dbe4f6c1e0803d06aa04ec8fe81e1039a259c2ed847701ba07da0f0c7b703d61ce40e187cc82bf033c03d855b0b8608ec05d8593258a0bdc36f93db0782055401e81e1042a071c9a0812b022211ea067c155014e01ec2e1855b0176164c9ed83c127c6055401e966d05ee033c351957d02761bd423286390c7a47f40af82d1010e1eda168c0fb016e489406c81a9037d057eaa992f4819f032c009823b043601ec2e1855b0176164c1eb876b27b60f041688155007a057c0678217038e074c9a091fd089a0f340e7c181069604d2067c03d2796033c0bac0fb057e04bc9e640cfa5b206dc4be40bb82aa00f411d807b0b86004c2ad85170a3a073c2c780bb0116016c1c6846f00564f6c06783e4817701ec11d81550a2e147c0eb80bb0196004c2c781df0a12086c2e181e102765acc0dd836302ea1a8c36f947902ae2ca46b882f082eb1bac23580ef02ea4b0408341e18b862d541aa8353007a06f49e640bb8476163c0e7851d0a2e055401e807b0b86004c2ad8a330176022c02d838d08de0f9401580cf8cae3454207849a817701ec2e18a330476073c28f850902aa00f400980cb019e55f437a86f108ca18f435486a323fa51e40f0840f0f8202ec9a582f1869619d20f0d6c50821033e0658013047601ec2e18a330436147c3b581d703be055401e86f10d52271c4be81b7019d055603d85c30ab6055431f815b0e6e0b2437a4155802608ec10d807b0b86032c2ad815503c2164c1eb83af0ed602bc2ad85c3258a4f6c9f18355037606d490680a125e2520c8ae897d12ce02dc07d93ca83c30554009823b00f6170c2ad85170a3e14740f0858f075e02bc045838d08de4f6c1f286571a2a126c20786df1c76043c070415580f6170c11d82f1015e055437a85c30ab63904519861501f60afc378885f07ba1a8c94e896682ab170c37a80cb0026086c2e1855b0b260f5c3b583af015e0b440aa8643938e59621eed4cd0a6616dc40641558026156c2c983d7075e055432e42f18476163c178807b0b8628cc009855b07ca1a8ca3c823b03c2073c20783dd015d08ee03d85c30026156c2ca93fd27b60704321823b078204fc35194790a3a029c1aa840b23fa20ec05d8424847701ec2e1859527fa0f042ad93db0026070409f86a328f2190c053840b04761bd2205cd7508151a6601e82170396215c9a04675a57a424484990951eca216c65940cf819e1bd2321c01300f6170c2ad965b01960ebc1e1c1b3174d0c1e05d92a0847703ec15f80bb23fa1092067c63d279901ee03d80a7019d04a682b84f320b501ee03d87950196004c094821b0c86156c03d83d9060e08ec067803d037612fc0de91c5091a122c68e8d0b28f20f0c4a38675080d0c1e3ca8670847701ec1ec8307238a032c00981292d72156c11d821b2abe1a6239fc13b08f51a6620380930d321c4c85c85419e0a208c7e643c387b220c4aaf85410f6e0f0c20390210d33216c40c4541807a01f40e3894d105a1794309845d02165b1425c430780f61e54183440782d605c4799430780f60f642ad80cb002604a411d821b0406190c1a383070a8225da183c07b019e004c4188971111e20c44b88c4717ee263418384072bb217840bd82de880f20c401e855b129a246ca1487b705160a2439c91028477086c1ec851f0a3a077c2c181d70ce2080c11d8271ad720d1c0d78c51111e1b04629423b8ce253cc48d828b05122d6c621823d049a2f8a094c07b07b2004c065855b0b36145c28e823b00f604a41ec855b0b36147428b84bf1a1647aa094c55b0196004c03d83d90b36147c101859d019e101c17281292d720d1c1388b9d0d962e6a094c3d90ab6166c28e8517270218b48f584b9077611ac09444078ab6032c009807b07b2166c28f859d0a3a145c9c080cf080e1a6213dcce91b4a09ec6e146998e0625dc31791eb0775101e2ad80cb00260f642cd851f0406167428e8517270218b441894af23d635d423c81f507765344197c32f080e22da03dc0cf014e01ea2a2c8310d32223c4b84107a16e1904849407b820e01ec06783210a8918ee35787b70c751c06b5f90588a8b032c009821b007a19c422986430a8a06ec0de87010daa0cc40408845234611c236ac9470daa1b0a380c8311a9e17843098a7501de) (ReplayFast.packedGroup 6 0x29c11dc3af279508d60e781c10026032c0578203043619c43b5813f068e1ff46254203807a156c2cb8d69239e0f045ab87390f99073e0e085670196004c040807b1062256430781e70f6e50a4146828b05120b2c10d859126fe19c410781cf08de029c20f83af0d1a122c2598610839f004c11e85bf27de1ce20e0c5670196004c040807b0ab6145c28e857f0b160284297808b038207f42dd81fb0f9907062b380cb0026020403d81db0b1a156c2bf858b0a2e1474050852f00420794418808b0a3e06cc12382f081af06cc06b876a819f0d4406788f08143032c0098567010201ec2bf855b038215fc2ad80a082bf1a64a3c413f82521c7a089c55b08de1e9c1f240cf8d9230ca050d37f07c9020637d8dbe80f7004c2ad807b014202042e186a7258a0f949f189d905ed020606781130642073c0678087014204fc2ad81130b3601ec00980cf0196029c2ce815f0b26112c0fa8447043606ec040894712a607dc36181772bae3c1a0fbcfb502da41fa0e7c0cb0026156c089813f019e01ec050859b014e057c844821b0b26112c01e91ff0b3a07dc0e381d3234621e441382992a7e170429d85f3108206ec0de807d2d8a030c0e780ee83ef156c0658013027e044c067807b0142166c05391ff0b3a057c844821b007a4a9400b805d2852111c0de96ab037611f40e7c413040621ba089c0cf014e147c09f80cf014201ec00980cb0ab608ec2ce8d0b0a3a145c009855b03ea08540fe88790fe217043588112827f033c053813f0782033c01e80a100f6004c0fb8589077a37c442082352c02073a11acb5703ce55240da94dc83ef156c962884523460d8a0e7d4dd268104fe1e080cf014201ec009851d027e163c6a7862f0d621ab4a3c81cf014e102a0e7c2b9037a47f42128409081a11da067c013014201ec065855b019e112c057808b09fe111c0e785930b3645240af81a12a6e08d41d7926b008a4ecc92b81f7038a07aa11ad149043647fc0dd81bd010211f4209886f040624ec5694203928e4f7c36141cf8116111c00980cb0a12147c11a415fa112353c3ac82c50bc65494b0b40cf814201ec2ad80af02be0b0406785810b1209940d084e282bf02bc1de80a100f6057c2c085890342138c99e415f815e004c1eb83af014201ec2ad92c502be0d5c16293ca82bf156c9ed8013077a0f94356947902ab113c7d240cf8ab6056a050c07b0142170cb0140a184f602840af80870ab601ec06781550b36342c0af821b0196004c8ff820308960284b00820b027627c40df845702c64d048cc8315079a08a4a434113822617da0aac1550142057c03d83bd027637c442089f508ae4d020afc0cf01420c840af80cf0142032c009855b02aa01ec136844b0b3616740fa844703ea0ec418a813b039e01fc09d81f504ea068c45f81bf08be060441f942484eb04ec0fa83b10922187c68582750b620e7c26e94cd037e11dc2fb843d030109d609d81f504ea1edc17288f512860d2c26f80dd08ed0b9606c818084eb00f439c94132205073e418846b284a073c05d426d8026028401e80cf02aa16248e783c11ad21ce4aa981e710622d5c1ec83bd0ab601ec68580cb108208f43f885c1036609b4a50844f01764ea40c08b31080e2a62136c1e716ae00f413685f7105e09d4a6e82a082bf004c05080cf0ab647fc14a8d0b01960b9410d82f100f607d422391ff019e02840af86b10dd90b9601e91cf23190a56418813b25b1055605080a7019e16542ad859307b20f5c1de83c100f64f6c05081550d620b9404380cb0026156c067859307ae165410d82f100f602849ed83c1077a0f640aa86b105ca00f41b1883100fe02144b382e9089e0a52178d0bf1e1e575c84d42e980f6165410d855b0b260f641eb801301962d8c174838d04ee188417880ba871b1ab4358855b27b6004c06585f70a664cac05d844305e30bc43ea87d301250bc638d8715228e1e7c17883470fe60b72178d05722ea4162174cca318961b3465042e5807a057c0e39341021a0444273415f807a04ec9e692d904e609d441887670e7d05562ad8593077a5b0c2de82f712d64662067c0a1014e147c00980cf0142032c2ad81550b0208ec2ce808703e90556050807b0026156c9ed83e503821ab4a3c815f00f6145c28e851f0026032c2ad82e50b1e055429742e580f6156c9ed801307ca1ab4a3c836f019e02849c083c10026113c2ad83e50276102c27388310faa102403f8424819f033c13dc0a70141033e06785830b02147c00980cb0ab61674172823b8a3a147c28b807b0026032c2ad83b10c3e124413d836e82bf075c34c83c12701033e03d855b27b6004c1f286ad28f2070405080cf0227085c10a93412c0247f4095845b017e044a067c0cb0026028403d855b27b60dbc28f80cf0b1e0ec40aac1f50b39033e2ad93db07ca1ab4a3c836f03824e0420583c11062033c01e91fd279a10940d8815e814301ec00980af0116111c05083af07ae49ac9d9844b08da0604a8240a184760bc431f815500f602bc1c68589014211bc0d0862f0b6a1374a0f920c8143032c009807b015e022c22391ff0ab6055411d82f1071a162422584ff0c7e1d14174846f0922086c10582650f1e0a3c050953d008e1bb49488e848143074c10d808b0452467c050873d299a0ea44be85f701b6188a1c6c07b0342)))) (q (q (ReplayFast.packedGroup 6 0x6fc01e8203011211ac06c87b706720b4206cc0ed02be03ec11a405d801e170c00981b7035a03640ab805f00ba01fca148ae301f603a429d84750be611720abc0cb0026159c040807b001e156c2e1803d0366080c36b808908ca055c0af40d98f6e036407d415f802a07820abc893025342e432090948143159c0658013010201ec00786d70c5a156c2e1801d0d0a19840578e412d8616e499981b30f56141429d82290e7a1cbc07d81e70f6e07ac2c8804508de0ebc05081a5022706041a58abd15620b8c56340a18452327c051815902c6028484880cfa16e481c7b940a1814239f48a0905881431a7c84a92071ee900762ad8013001e170c17e85670196020403d858d0a3e19ec00e81d90142022c72093db0f56057c1d780d68143004c00e81fd001e170c0578215010b156c3e6401d819e156c009800f0b860bf42b380cb010201ec28f85090cf61a1400e9479022602842c681b3010a055c48084fc8143170c2ad80a08227032c0098567010201ec00785c30b1a0f0a067c55b0026003c2e185670196020403d81db0b1a147c33d83af015e022c09480a18dae0f92011c17724a9003e2b380cb0026020403d800f07ae49ac132800f0f2a032c009800f0a3e033c2b3808100f6008c2c383210a3e01149d9884d03ce07b416082b90ce618fc9724023904a17b432690890a760aaa007c5670196004c040807b019e06ac011800f0116111c0d980a10226161c05383af22922ea45d185471659044e00985670196020403d800f0046022c22380a1019e06ac2ad80a700430ebc089400f8046033c0e08447001e00841568447003e159c0658013010201ec33f855b0a2e15fc9ed8c608383159c0658013010201ec011867f019e5abc0e0908903d2161c057826d05821ffc00985670196020403d8587015e09b401e827484f704ec482847c84eb159c0658013010201ec199884f109909b60f38d69109a06ec96741e98ace032c009808100f6008c067867f2d5e156c15141c18ace032c009808100f6008c33f80cf2d5e15fc175412996aa038471d94790516070c183810e8047008c05385670196004c040807b0046022c09481c1019e06ac2ad83af0226161c2c285f908de13fc15c86730c7e0acc248827a8253008c05380130ace032c040807b00460284067808b0356156c1d781130b0a11bc68e82f50bf1044e0ad93ca814315fc2c581128047033c2b380cb0026020403d8023015e00f40f48129042a02842c39645104e1d3c4a48332825307a401e81290b0e16141364235804207aa0f4c55b0afe0f9435689648383156c28b851d0afe162c29740238ace032c009808100f6033c05780230142161c043832d0366114c5d040a1858223aa011c0a10196004c2b3808100f6033c057803d205604a42c381e90a0a06cc2298022825300f40d5908916c611c429d85ed1291033e06785670196004c040807b02520f5c0e0808b09fe111c41241c1846a04a606785670196004c040807b0252111c0d9808b041e0bc2094c129014e0702123cb6308e2141441c81e8838304a401e80cf0382159c0658013010201ec12385870b0a09b404385670196004c040807b0382033c094803d048e161c2c2826d118609d453482f084eb083c2c285670196004c040803d0b0e09b42c2864501060d22136c55b03ce07a430d8d0b00420714322852c848f04a42b380cb0026020403d855b04da085412387cc84db159c0658013010201ec0e08129007a080c10d82f103ea156c41c83628253033c0e085670196004c040807b0ab60ebc057808b025209b42c385850c8a0ec424882750ce618fc15c827b0567161c2f1896103660acc5d142b9851e0a7c10c427b8bee5334299919f16224e24a9e4275875e2d2c8e7919f2a7909b62b380cb0026020403d81c1019e04a49e587eb048f258409fc5e30bda1a32094c8311186183c0f3868d0b2213fa067c0cf0f2a033c8ff926b07ae159c0658013010201ec09f89cb0ca211bc4ba40cf8ace032c009808100f604fc46181c104ea091c81581290b0e029c46183af0c7e4dfc06741298196004c0d98128848f159c0658013010201ec09f826d0b0e02bc461821b0ce2091c0ea81c700fa021c1d485db0e7d09b60658013038209d42b3808100f604fc46181b30ce204a61ec855b0b2e159c0658013010201ec3b5827b025209b41a3862f0b6223a4a6691e084f70c9c38f42758ace032c009808100f604fc0e0855b04ea086c2c3859103aa09ec23780a7094109ee338876b08a602bc38f8347010e30ca13ac27b014e159c0658013010201ec815813f118618fc9bf83af047209d213dc0cb002604fc05781b30ce21dac229871f068e021c5c8427598d230c43638350839f156c0f685050f9904fe0e085670196004c040807b0ab6073c2c381e7027e587428282750cfe484c217828f13d909d62b380cb0026020403d81cf0b0e04fcb0e80210382112211ac1c1046909b61a38b9b0d8a2e7a09fc13f0382159c0658013010201ec0e7858703ce20c40d98671014e0ebc5d08ba90da22e4209fc1c10ace032c009808100f6073c2c381e7106202bc01e81e90a0a06cc338876b166209b41a3813e84db2e5c2a18b2a839f073c0e085670196004c040807b07ae49ac11a8265811611bc20f84b3104908d619080ae839f070400981cf046a) (q (ReplayFast.packedGroup 6 0x904041935b0c5a0f6428b851d03ae15ec8f581f50761020e007813707b216542cc851d0106032a06fc00f02ae02ba041c55f05b6545414d885880b3557c8e284b92a2a2414471828f04f1006e00d8083001e53dc05781b5037606f406f81050a3e0f5c8ff8593010e0f1c02c82ef0241041600794f70f5a044c4a3812102161b9400581b30da9037e057800f29ee0b144188d4f02560d5c2f2851d0c260a64195845d0b2a03bc23a821b010e04f43db863b02b229bc0824059a0020cb400590e7262a3c6200dc01b0106003c02c86b92d1e1acc14b82890bc2195c29e891b015e044c38483b10b1e2d8c04387ea80b302bc041811b003602bc01e821b010618b4418812b022604a406f813b00b2071c10b8215129a021c2f28613027a11d44b8845d0532057209ed00700161daa02cc12b106202bc14a846b284a016409e82b10cee0d1c43d413d815e151438f40598ace401c02c876a81bf04ac41885670a12163c2bd851d03ae037c48d81f505120ec446689708037020c057801b001e165428e851f027a1ae4931833d0d660a6414485ef08ba06a413c812f037e03a458040df82be037a0d4c56711c611e40afc057200d04f604180af0036046e8a981138ace40ac02b90348037165428e891b027a003c2ca851d12360a2435c828b295e20c415b851f0a12159c0578245007a079400d808908d603c40898129065e0bfc7f840cba95e0ca48088ff12d720cba041c083015e06a40af9089001e086c93a8061023653dc1a081bb037a1eb432c820b0582468c065829929260e5487d93010be6178c2c993c7077a110c4078121127220820afc15f035302bc00780830b2a422492f88848243251c4a996bb09e6136a08dc8311a9e178c28e81572112452429c94290235020e0078121048202bc0d48659042a085c0e9800f02ae00f493a80610ace021c041949321f64c042f985e30bda164c35983c1075215e49b3844301b6264416f87e2835304840afc151015d05762ff915c82b723348ae808d0761055e32c894d074a178c87d949282a300f40eb860c826f1ae435982890bc2246a095c2cd23fd04a613881e28243003c2ca8517015e196487d888482370e64232914482271d0c02b891c822354544de410d843e0c32085c1790241041e1f385a6802300442ed40e5826e1362065c2c10ffd03061ec8602817f1a3c08d40b787560392050c5170e8d02061ec91e080f718ac891405d855209ba02dc17715bd008614f829b047a0c2200ec10d0351004e0bb81f6801f159c06580130102156c03d800f0b86007436d8021008a147c2dc83a3276614140ad95328043016c0538013001e159c065808100f6007436d855b0b860f940d5802080b7032c009855b001e170c2b3808100f6007436d82a2803b028400785c32b0a017410b85670196004c040805b0de61aa48fe9341003a085401e812b010e26ec23d87eb02161ce202dc05d0142085401e85670196004c040807b001e1a0434285c30ab618b436b83a30182022c720805b0b724d0409587390a0a02fc08880b70886021c23a40c18ace032c009808100f6003c050805d0dae18d43168215007a082c2ad85c30d0a06cc06086f711760bdc2dc822908d21184b4185250a0a227c24a81d3020e03bc0b180930e361bfc2a74107a51e0d2cb62804702ad030606580130ace020400785c300f60074050805d042a06cc34083a30dae00f4342876b0252041c0a881cf018204dcadc81370cc2044c209808701ad044e255909112a65422060c13b007a021c03e80c122be044a060c1c7011a03041d441518ab6074c0e4859707820bdc5d683390be612ec58440d788ea371432580f0818302342ed80c1088611d2050c05d0416156c00785c3003a159c0658013010201ec33d8685057218fc05080af01161cdc0d982c701ae49ac9d992990826495c37994cd0d4e16dc64f815d032a4a2c0df804702c6057c0f88e7a81af01742b380cb0026020400785c300f602849d18013075e01742ad863f0ace032c040800f0b8602bc39b82c7057601ec00e867b118a0284340868501ae16440ea81c708de0ebc04587eb12c217cc64f84bb075e56e4aa340a18c7e19cc36b82c9134a44140fd85be80bb028405380cb0026159c040807b001e156c2e1801d014206cc33d88c527b6022c02e86850cc2054493593b32532104c92b86f3299a1a9c2db8c9f02ba4a2c0ca8019008e05640b1815f1cf642e485b962d226e539a0afd6dd1b5e341a0a8c013001e170c00e805d0475028600e80af02a20c840504151801e170c02e93a28143159c0658013010201ec00785c3003a02bc1018591043600f42ad805d0d0a1dac9e5812908e201fc083817711da028404683b102a20052050c21b05ca00540498713141213bc2a0405d803a159c0658013010201ec00785c30ab618b436b80a1007a017472096c30b72141429d81eb0e5e03ea02ec01d014200f42b380cb0026020403d800f0dae156c2e183a300ba1bdcb6185b9045222ec282846508d211840f58559011203ec02380ed02c6055e0d9902101b21c4c04940d9a22a500c768405d8196004c2b3808100f6198400786850b860074050803d03661dac316805d027606fc06c801900fe50a40ba80fb032e03b42098ad52b463f8c255810681b3156c00785c3003a028402e80130276) (ReplayFast.packedGroup 6 0x22ca130c6f504c21bca0f6c181069608848d7414f873a34e421d81331bbe0efc23e8e410c7a053a066d03104da07b41448e4f200e087c21981310e2e1c3c67883d5008a509c284851923b60332144d5f103db09b41449007043e07b47438177052a024a0f6c23b04da084c1449007043e46dc098914106821c4c1149113053202bc8038067230222ac932818303da254c7ec8a9b150a051c0e982cf0ef50a6609882958e3244d438d8c1b073a09ea144c28904da393a144d4ed204109ee0bb827a84eb05dca3d82d4819b36fc6e191eb220e4d7c25c8f730cc2516c066427196662dd41268b9884db08841d5827484cb1ee44b0917c847b2c342668bce80230094008423b9ff640bc11d827104ca42bc11e8e9884cb08ec057902f001609c4136823b1bee019c8598e73044200bc0988213236e45049488ccd1d861c6c1a08229000e198437f91811156499437a81831f8a099495c84bd214d09c6138903e84f754d43a085091b0d09c6817823b044209c41ce8275844e2e9a138c00b1cfe00bc03c86e684df3f444048f7484cb019c31a854f08c24ac211dd03f04ca08ea136d4f92129099681f9201206e402c125c1770725091e9d886f4847b37dc0198a791e4508eea7c9018847359cc098423584161832101c55304660fbc3f287490a8616a20fec76905a507a61208b74835f00dc110945b28ad04ae10f866d1799037e08d879502561a5c06f800f0cbe06ba095c1c101bf003c27986bd01be235c08d81fd24021af409581e91926048428a9149191e151c5ad41fd801e046c27980df0d7a235c2b386fb027e07a400dc0a7003507a635e812b1926048484491490a72092c5ad41ab873a319a06fc4f30236003c1eb86bd192a06bc0d586bf0d2a06d464980df299e353c232851b06f506be35e81ae83571af40d5815283cf0a949cb41e5ad1e1acc32b83b083ab0f6401b9405272e086c0b185951aba52fa0e3c0670d2e0f7c279879d03ca51d43cc82290a4a46049df8398835f325ca7b88d7035704dca79411b823640bc0d581af038e1f3c007955b0236402c247817b03aa0d1c10e81e707c2335480c41e787b23e3c0b88acb2aba12fa0eac6bd261a402c0bd83d91eb205c457e91c515ce19fc3648a751595071e08d81ab001e402c7fd8347043a002c80c94050e36451c129822902523fb4865816b00ce1d5c9328aca835f046c817811b2032402c81b8037035e0f8408941af801e410208dc1af0406071c08d869703561af4007817b0f9e556c9868afd200e05c47a241af83ce0d6410181c703d2046c1f58697006e003c35e83d9200e08740ea83471f36121c0b580950e261d842a881fd24c653dc46b81af03be164a0fed0071f3605ac0fe420383d2046c0f39007043a34ac81641fd95fa06ec62941ed8272121c7ec41e982363fda0f3c11b2029079603384f307d61a5c3d2879d28ea1fb43cc852524060e641db8898823707940e384f303561af4007811b0d72235ca6480a7033e46040f383eb00660c3c28485950436289a0f3c00b1c9907960d586bd001e046c35c94c9033e46040f0c00b2025046e0e384f30235076e005904a83ab2f745e741cfa8ee3d420e3c1c1038e06ac00783df09e6073c1fc879f0e2a1294a0241cfa0fa08741fc879f0e2a42140538e76838f003c7ff41ab8356071a0aec21d02b9071e35e8d5500350706007903283571af40d4c5670df6006a0afc0490ea90576846940482af09045544151801641b482f899110e63ec209ecb3b210904a61f08cd482371a5c64b40238cd2008a089c4f510d5032e07c80f68107436420d8f828037006c089868707b2020c057803d0276032c1d293672a4612cc21492a913760ec2089c083015e006c094811b14d204bc089903513220e9423e893b08261e8a094c01b015e020c44e811b074604ec0898d73074a11f208dc03d1186183408940df992e2c942698c8c810f293c5398add208e2ad2041c0af0106046c06f8087109d037e041811b02fe02bc01e812f0862006c343867f001e037c8448855255251e42fb94cd007a183429e40df810604a400d8687129a20c406f411b8036020c33f80af001e235c08d813d010e01f4090955d037606d442a91a31bae254414c803d04f6552caa9413d8106006c343867f07b202bc01e800f027a06ec8448855109a22cc05091eb06c104f6041811b0253003c00d88d7024323c459186d10d9232a208dc01b01f6230c06fc0af003618b4343803d001e2564145820f116602848f5808109fa15f415e4083815e006c007811b037606f409481ab0106021c46b80de8107003c46b81ab12a206ac00781210d5e20e413980828253046c0de801b015e22740d5813d010e47fc094413d8356003c46b8951007a183412381218b16107c4b2411b8036046c09041299ae611f2090c00f11ae08e4478411b8036183c107868d0ca2107c27e85910579042e7aa920720c1041630782bc81bf31f464086c518cd020e0f38b630c36260202cc4f509e6429a00dc01b07b2016442a84bf07b20f1c246848b28f2164a02cc0830196037c041901100360f64057806100b205442c985dd0abe15741d2827a80b30f642ca8d5d0b32145c28e855f00b1037e04180df019740ac00590348107006c007808322a61c2431786b30bde17842f683108107006c1ec800f0c5a))) (q (ReplayFast.packedGroup 6 0x1c4c8a380570bae094202bcf171fbe43640b790de8007015c001800b2055015e001805700b902260b191f480af015c0ed8057001e1e5c005909520ee08740448f65057600d4a1884ef21260f6434291c51f7e4adc06740898016369484a80891f7e152404987131046033e0538ef680af2dc40678ff1001e1e5c0fc805720b63d4c82c84ef08360fca0fcc0d1006e033c1ac813b001e01bc062805720b635e482c905f0e0213bc2408cc914d64e9408e85550aae106420a926080af159c02b40cf801e1e5c2b3803700ae05640fc80cf041213bc11dc86d20150826a189477111907e60ac801323e90566436907e819f003c3cb91b280070174001801b9bda006a001c003202a3fdc80383d90d0a4714aaf8101043a1a141ec957104121802001c003019e4052085d04d122e3be2067c00f019d020e3728083200d040e929949c819f1b9480380a70107042c10e80cf272e1c4c88a84d70206245c041410386ca3c42001c00f0f2e05640019063213e437c86a8fdb0272401c0b6803706b242e46ee821d012a1c4c3c587610aaa155c03dd219255e135c081807a80070564053800f200e254c0fc904d21223f0477c821d000507e64a98ed3272e1c4c88a88231f563f3448b8fde82b305e404486330c5e376c8038177056e3782044cd6f027634c4a8c80b9007656e4046800f02b206d40c99269057e11ac8fe82a1011207e401541599a6202e40bc8159119a485a0d5d3370125017602e8005047606ac832800b20ba57c4832868320a658dc829800b20ba3fc416f887f1f5d0b7e1d2813b132205ec7ad8ff114964f420d5c23b000a017416f906520d613bc00581ab20b90b7e832868320a658dc8359053090213bc9da8f5b001641744c8831b1f5d0b4e030888885a3002c7fa42cb98be581a02ec0050476017416882cb1fee0b4caf8921d00160f7cb038e5c85a70f7c72d921d2c0d0b461659201014e0b2c7f88edf059a3e9c0bd921d00de12747f887b102e246ba165cff707be3fc490e81ed2c0e39840538ee51fe207b41668fad243a002c82c83df13223d5c01a8ccc847b547ca02405d800a08ec02e8ff683db487424084ef04e901761ef95408043002c7f890590e0219b434f400580ba0b2c80d800500420174165907b05a208ec1ef822701e6127479894bb086e04cc5d88a5508421ebc39a960702390086010823b0596001402e848f02f635140ca907b044e271c11e81ec857741dc0b88f64856753fc0984021804202ba0f4c7ed0405065e110933a82234d0429b402180ba0b2c16880050476029c0058021032e41ec113890100c200f4037813b074a183452a81e929d60e540888451171a0acc798928f153600ac0d681bb03922c345cc8b8105c6236a159c13b2a4605fc2fe81b50575065e77b9077059a3efa010d07b007a57e40bd848f2906089c1598b0d032e06d45cc81e900424d04599824d16ea25ac145805f038635d45ab88072a4d07a668d81e885a301741659014859b50e4389921e859708ec15694f9058f0f7c25442bb92865354148875306710ae609d817b22c6558c4a196430ab10ade5738ae109922bf2159c1832ac60acc4478bcf099a2efa159c1832ac6458c0bd95f9011a2efc26584cd176e2f3c008833724c6250c1d2835506390ab6a7c9030855737dc7694295842a05ec2479483268241240cb8942800b017411d8005052a42a415582ac85634a0484242ada142378c73a84ef07f61e7c38a82130016425c6db8b5b0ce618fc5fa962f1eda25ec7e342aba14220440059097215213bc1ef83f928ee1e747b695c113223f1a14ac23b052a0f7c00284a8854b52a446d4295800a40c2138c6f506621baa002c295000a017411d94f90442002c84984ef090209d483b4005a9f20a9414a823b00ba405c11083df09de1204a388a110f3e0014138871527861544a5480a720fa1e743cc806107be3b3c87f82290b7a1a5444584d4854b58dc11d829500ba08841ef82a52c0e39c2152c3df09de284414fc02f1c95053e0a794a2852b0174a7c9014819b0884a02871b1836143ca9a900680bb0a5402e80cd0533002c8134295abe2033402e823b207213bc1ef83f905131e7c38a94a9201909c60028cc8829f16ac268931880bb08ec066805d029d09b61ef83f90f3e1c5400594a92009091e0058f4280bb08841ef805d048e0fe4508879f006a1c540498163001603947a1424780ba480400584ef20450176110803f07be1834105824707f21e7c3d28715228e024c12b813b177e29ac0eb81d3191e3024305805c848f13bc01f860d2402088410a82171ab6091c521843b016e28e48a8894d04da497a123d201207a48046ad803f0c1a085c10580a72402088413682470e9240ea123c061240208847568f1f267600d42a9871b0f7e306c8a3866125f2095c2848341048e28e2136c3ab24020c741a986a9124646b4113864f179e0ce42668b0c829f053c066823b1cb20f7c3964261a61619220f6c221044e2efa0a7c23b019a053c02281ed29d2098468481f284c30f7c1fb879f0e2a08848428d33012507b61ef800b03da1cb473e41ed801613bc11c8e4c829f02bc0229247073a356403394a71b0207b40a7813308762914a8991430eae499407781df044209c20f6cd81285a1164a538d5903da22ac102904904c218f44d280fb25e2) (q (ReplayFast.packedGroup 6 0x40aa079d4f91df50276001805b013a404407996350256002cada412b8016092cae240f3813a000c02d818701e604aa0c3c00b2b8904ae04e805b00064d4c09784c500de4c5c808821f049e1c543cf800b018a3f5c03c90c702d60fe40bf8b5d149d03ce02d8003013a002cae2849d0d2604ac808409d80b6000c04e800b01e6378c0c340f381e6016c0058003013a58d40539317016e10ec78382bf218903ce02d809d000603cc6f1800b030f04bc01d9317075648e40ce8a431b9a0ef431e94b126824f32079c05b0016000c04e824b2c6a4d4c98b81f700f203ca04ec00300b60274806800b262e53e483b409d80b6002c00180a7262e027484b81519e1604761f184a8813b000c053805b26a6002c04e931702a204bc06284c500de01e490f816b0e361c543f6879f07f213e43e588d3023a293c0bf83db1e0e061c10190c4813b12741ed805b0016000c9a980a7262e061c04e900d20ee3bbc7da908306b24e6424191970f35061e05386a7039e06a41e583c70cf206d4847409d843a01e4005809d19aa425a04ec00b0cda0c5c6cf8ef7013a42620a8cebf1f7e518c7e94083872a525c43e407b8a1e107202dcff700b6000c03d816301061224803963b03f1020e03d823b000501ee02d800300f640d490080a707b21a148e284892c7605fc803944d043a12240079317018210a415b8151006a1a14b59821d001e523438991150216185c6aa92a880f7016c001807b07464c5c803821d001e029c0a888530e264454041810a80f7401c10e805b25be000c98b80c500b6003c05381ab00f649c4085407ba62e029c06881c1030e01ec26b4187a16e14fc788407b814e4c5c0c38037012a1c4c3c591150e36451c1ac84830832105403d8760830f0fbc1f38f0480f74c5c05384c50aaa155c0c3807b1e09061e2ab8555046614fc89493191b82014c02881870fce52ac37c423b92a64d4c37241f982d605c47f093531f0906ae15b935302a1042e851810b21210616287860082af143c0d7405b80064c5c02d818502ae4194833906120ae4804826921d0f21055e0c2805b200e08740019317014e06ac0ab8f152176435c29f92012141055e00180a7262e401c10e81ab027613140ab8f111e0a48043c88ef882af08740ab8163012605be0f4871a82af08cc0b7817102ad05be037816f02d607e448b8f731f9a1dbc85b41f98466087439087251102451c9de830104a506ae87190d924021fe4851418580b6000c0c2900702ee06aa0c2c05b0006401c0539317281e05dc0c2885303f240ca0d5d06720ca401c0d58f55042300d499741aba43a4c5c82b835b014e3b8c9a98fab0906373c3cd4185843a4c5c053823b043a4c5c05384c51bca438c6f490bd1e2e3e0c9a9809303563f7c38d8713030e06142419147222a09d488c84fb04561f2c3ae83450422095a15fc7770fc905be573816f149d0ade7ef8fcd1d8214fc7e041aba17a06ac78b423b812607e638991150e36306c7de8f15122e42ea0a8cf831ee63aac29f8f6680b7000c05385d500b640d46aa86a7205a54fc17c82f680b7000c81a8ccf02a2031424e8181044e401c24e800303f24394349805a83f3089c803849d0baa029c35381a90ac615840fc83bf007e0eac1be925722b6589c5c341f9814e1a9c0d483c7211e0f2c24e83db036a19e20d4c2f705460ce44a141519e8a12740019353016e06a48328fab209a05b495f40b780764c5c09d83ab247210ec5218381077e054405b82fd123506a6001903507b64d4c09d84c500de254c8038227039e08740d441cf835a06ec84783c90cf106a654b8a4902df2d6427d415180760afc16488ca80370f8cadd400380ba0e8c001805d0036029c0d4400380ba159c001816f0df60e9409d952303f205441ec8685109e18248e280a70a1208ec2098429086a4aa42cc821b139e41447a88edf256e3e9a0a8c16f001e3fc40a8946f108e414482784ef15ce073c0538991035a595c59241519fe205bc0078151056e0b7c8348f5902ee106ca8442df874a4dd4633879f09de1c549108f56856f3d74838969d20d9054601b83a50276543c053820b02a20f849ba8d0d0f4a104c37f847d29260a9631a886682a33bac0a8907083f30174001816f0ace1bec1d2813b2a46003c0fc83d90d0a213c30491c5014e142411d8413085210d495485990436273c79880930e2a1e7c9ba8f0121623dbc95b8fc884771a141ec83a52a4612e423e83c9091618e4a498501062107e602e800302de029c00183a500c204ec02e800f03f20a9415b82e304763bf416f900a85c72d3c57b9078847704ec037823b20f23bec16fc21d2912082c87e42b7a8de42c47b78cb321550a9609d806f2a1e2644105820912be0adc77e82a520150ade11d90791df60a9610e9488847713bca388a6b15ce1e7c0dd81ad0e2a310c1528b24841351bc7808fc9216242ac69e939e83f30e940078209056e0f8411d83e1074a07e215bc2b721d6481c7c742b787be319c66a84ef043a422a104c3a51322076c1f0823b07c207e66338cd509de05220edc0371a7a023c38a879f2c264fa4792416f9fee40541d2805707b21a1442791c5200e029c0808037043a0254067c8b10e25015e80380570dca029c10e800f206600f4306820b29123b4a02bd007043a00dc007950f014e264410580910e36) (ReplayFast.packedGroup 6 0x1774097803b0ea2264430683a5262e53ac1698217042a524c2288459063a41242d985b10bba1d44089843d2762042c2fb80292016107c27788f6822711f4371863914fe148c8f482e5039200ac47788f709462422085c5dd087a4ec42fb80290ca6107c19f88e911ca06b4173885c80b3015c00581b302164d4ca8c876b08260162086d0490ddd042e03c810b2a824032085c21d001601e400996dc819b1af405dc5d3001e174202bd015014e02ec066931700ad0406a02871b228e09442eb9032819b21447699021001e14fc81940bba02a02eca7c90d681770334818405982ee135a001c00300b249d405d40038176016400193170235033e1a3815c817702ec1688ff7017701641d18059001e000c08d81010176029c0058ed1019e08cc0058281200a0d1c10e815d04a64f547b240cf8016420c84c8347019e0572080c00301760164053800f0016040477b8f071e1a00dc1f081131ddd040602c800f0006046c05d800b0202408c1f1800b09ea51dc7a1410187c604040059353204608cc1f1800b09ea2f6c3ce90ff222a0874894800103ee50c2080c00b2132431401b81132105033e1199028817720cc02c81c100bf4c54810405980b24804001805f0176419483584f5020219a47f840bb80b2480400180bb00b2033c02f9317020a029c0858f1d1e460f7ca38848128ee1e7c75887bb095e0392085c03f0c1a082c98b810507c60fe43d29147201a087416e410589ea13cc87440cf80b2480400180bb00be029c0058f0b21860f8c1449368817740c402fc0592402000c05d80a700be033c98b81e30202199c7f841018d7a03863498c94819f002c82c8ee109ea0f8c1fc879f0e2a1c0490e80928177017c7fb409d8016408a02fc00300be199c9aa405f80061af434982211799016602f800300b20274005905d262e0e94631906e813b016404e805f00061af415a806f07c6002c825931720a218741fc879f0f3a1c5488a96cb01224cec04980012d7e48143d8409d80b2017c00194631bee00dc9ff87830f420fd4092931700163b8202cc0592036016402f811d0bb101f627a8c6680b353e402c881d00b2017ca7c907b00060d1c01e807d262e1834053820b11463bf203ec07900f9016602f800b29f241ec00186bd07c6016483b93172d72287c1fc80350f3e3d7c38a8991013a257c049405980be0f8ca7c907b00061af41a3803d00fa4c5c1d2860d0416095c3a591470e2a1e949d0921f07f2060c02c84f305723f1203ec667068e002c83d86bd00fa5b742a486e9057501f634986c300f902de0b986652452205438c83b72b31017e02f8ff6813b0e94a87955f1a063fac0ec81d30209017e02f82ab2029017e8188003200e199c1a3809d00be4c5c35e810d017602dc06740bb82ae3d9a05bc171016d027602f899100060e9435e90070cce027468188311fd5017e818800300be0384803821f0cce025c05d810101261c6c3898c1b222a15cc287909114b6042a05dc003200e199c35e80e1068e02ec086c6930dca01f2070c05f26a600ec00186bd200e0d1c10f8667013a57fc843955f1a0637c430d868b0c9a334c8c481a3108a04845cc81d308ca05d204ec003200e0d1c35e869312a601f202fd031013a017c067d00701c2025c0cb8101019d03867bf82cd1e69017e02f902d017740540bd82210a1e08f205bc17b0d7a2b9c05b8afb0d9e1b045658afd036a223c6eb40b7a00e05ec1a38acb036a55746eb409d80be000c35e80b721ae000c35e809d016f00ec09d9350813b00ec02f813b0006427485b90d5006e515c02a871b0e261dc488a9205263e3f640c195b904be09ac80382cf021901fe240968a80bf127400186bd200e1a4c334834700fe017c48c807c80ff401c1a38669093a1af434995a300fb2cd457d405f800604ec01d95b90172023435e883100be07440e4844080bf00ac03f805f00fa038202dc2332075000e02d80030256016c04e85670df6000c05d80b681ab4e7482740b780b6002c05b809d001e000c98b905f20964dd4b11879f0e2a1c049cb40b78006016c04e85670df602dc05dc3ab07ae00fc1bf85152c3204eca9192570d4a19ec37586f108c206d427540b780064c5c02d800b013a000c05380b7048e02ec77b92072c463c1a05dc3e30016091c01a8ccd27d208743cf80bb20ee1c543c0868503a902de001935300b6027400780a7016e034e0058ef71e1a3afcb1193751e0e4edc3cf40b780164fa43cf8715016e08cc1a690ff0002086c10e808f02c612140fb40b7801642647ea8b712732431204ec09d00b6000c00593171fe9027602d8003013a002c98b9026813b016c0a8809d0006002c0539317240202dc783824b1ddd02de98b800b2056480498b800b20464c5c1258187273a1c6c3898c1b228e1fb405b819c8167120c0599249195a12c406980d513fa0aa43b488d3271906a620984a323f628e20cec2210016420c6c99377277902de9008221016d061e98b824682a3016c0018187001652b400580a7262e05420c3c05b0016000c98b94f9202502de6678181069646ba04ec05b000602740c39635016e002c98b9058816f0274001805b033a0274001805b030e3fc40059317016e5a8c82f4187813a016c0018187033b002c98b905c830f0274001805b0016029c98b8ee128c6412a095c00b262e))))) (q (q (q (ReplayFast.packedGroup 6 0xe643558e9a82873fc44bc81a100160fc409d800f00ae350490381772a124af4209850902a20f84213905f02661154b388955148213ac23b8493114a050a0a8c0571fe205260bb91f482870684a9b806708aa59c44aa84eb07320ef435582050b2604b492e847682831c04a1d413b80ae04be1f8963682570f841ef90f482530f641f8800f0912483c3cf93751db5049612192ec81a743ac00790e880af391c02b8ff28107034c041405785a257c402b83f10252003c835812520d20f7c165412980ae002c82c81292cce41aa094c05720da0f84165412580ae002c82c811da9de25e2089c3d90116122432283b10aba1154482944d18dd04461a0949882170f84aa2410187c250c2079c1992ac5038628a851b08660f5c09193792609015e02b8e4680fb0114a08922308be0dfa02bc2d11fe625e4070839d285a53bc03e83f1030611140078ff101ae1e7c3e2805720de53f401783f70cda3b0a03ec0e1073a3604a7783f1001e46042d9807d00b9039624e8c9b29a5038607294ef07e2159c2e6805d0d7a13d4332849d01c10396b33907526ea1e7c06bc7152d7e485200ec339003900fe01f80d681a7526c1eb851b01a5036616d865b02b5035e1ce8fb908aa48d4a4d800d00d6497c29c837f0bda0ef44aa84e503461ad4ac0812d1d5d034e9548762818f088c048405787be13bc4e140539ace1d72028c00b205100fe01f839d293500fe1ce8ddf08aa48d445f8531025a1dcca72403d9e1a003c785403b801e406a010d4910a7a1ce41c1829d2499000e053803b0042000c01e92750b9900f600180bb0076008401e800f1fe2503c02b4021804200ec00183a30b99008601d9201007a000c05d800f007600fc0108ccf00a63fc41a5800b20ba41647d4921d09060142029c03f1fe2418483289191f56120c7f8803b243a0142010c003017600fc0108ff1007641848329063123248742408050807f04ec01d83ab2a4600fc0018751247210ec52183bd1472546436e805303b205d407294b102c6031c010c00b20ba008482d40c79fe200ec8309065243a04e402840918d420edc13a40798e4e56ba030c16f032d00f601d83a3007a00ec03c800301761734900931700be015c805806120120f7c27794771e7d018698b900b240203940b180930e2a1e7ca38900880af00fc30682170ea20b4c22c83ab00ae45442d985b10276548c6ef904908a201849008091044e031c51c92fd08fa07640e5922307821b8c01588e305ae4a3a063c43908c209e40148691067e06b41764091827610ec52180e514721b8c0d681d903ae0bec4d1407980760e8c01e80030ea200ec05d800b240201e402f85cd0122035c06380d320fe13bc13640d780160eac09d95232402333c293834b0306580404996df0e26011c88a911301323afc78392491d51034e0059201018e408c00581ed09de51dc7bb40c78016480480590c904964302048c00b075604ec91c843b14860efc51c86dd00a6076407285192dbe058c132804701261704389822901b1014e21d9239075604ec01f881f01ae06b4b5e403d80760e8c00180bb00764804001803d0dca401c10e80930e3244d438d8c1b075640c413d902c80a3024c38c91350e36306c3a081a905a900f6803821d075604eca919201007e1d4491c843b14860ef451c95190dba18f44a980930e2622c4a5896bd279a06b40ec881e8077029c01e803b1fe500f601e803b1fe200dc76583e327d234343cf84130e2a48840478f3d02d618a201ecff70077029c029803b000602ec028803d0b9a0f6434291c51d9e0e2caaf8f31018d00f601d800301760144007901b012201842ee803d0ea24c5c30682951d9e400c80c82cd1f31024602881e100a74054028c0a701220144029803701a603cc07bc21d1d9903ce98b801b99aa0f7c00d40d380163c3404ec1b32acd024602880530076000c05d85cd0d0a575c10d84a522724dd2028c053001e02440058051262e53e41638f228123014c007940f2bad017e10e91de80af01842ee803d0221014e769805300ae00f4803821d046a040202bc05300be40ca029c00f055900ee053803b202e015c01d800b00a602747808ef707c20244753947709de220a048c091043a3bb204ec03b00ae02740f083e3262e3d046599018813b014c01d8057013a0782063c3e32db9027698b89912a1e082c104895f07165222048c00b1dee4c5c4c88efd1d7a51c4506923080a700ec007805700a6406c11081e1262e0b8c04987150f3e51c480c40538006015c01d800f07b602ec80d822103c2089c085403b80ae00ec00180bb0d7a014c76a803d013a0f8c037813b074a1834105824100b633541fb8a592b2208743d288db0281014e01d8057001e014c1f1886d02390166110816f012100ee02b803b00b2481c751405987c63354903818c80a703cc0634051a9f23c2a01dc057001600ec02c800f00a2050c0ac405193224c5c0ed8149025100ee02c800f025e00ec062805701a626443069317074a082c01b80d103b60f84094821d201613bca38848128621e943ce85fb228e44541a6862714ca08cc12a931900a6014407b40d3800602ec005800f036600dca0287150f3e044c9a9958301a5044e3be83f680b30164089411da01a518c7784113a9f240e202cd40f044e000c2e680bb07b6015c02c810b80c2) (q (ReplayFast.packedGroup 6 0x146be4215800a435a104c0051bb1080e00290da83f3001486a41f7800a3a220f6c0051cdd079e00290a083c7001484841e1800a42720edc005214907660028ef883af00146d341d5800a3d120e9c0051efd07460028f82839f00147be41cb800a38aa0e4c0051f09071e0028d128383001485141ab800a437a0d4c0051d19067600290d8831b00148734187800a3cd20bac0051f3505be0028fdc82bb00147ef415b800a34d20acc0051fb1055e0028fe082a30014727414f800a3fda0a6c0052059052e00290208293001480a4143800a40ba09dc005206904be00290328257001485e4129800a42e208ec0051ee5044e00290b68223001482b410b800a370a082c005217d02f60028e8e8123001472f4089800a33aa02bc0051e0900f60028e148053001478a4021800a3b8a00dc24309c9002e3308028800f5af40444005800a0fc40014005800a006c0038e4a800b001c0058e4d2be200841ef83b5000e001408e8e910d42402a010c007001639341ce91ef0042047405e40218036015c003800514220fe401a803d2cee38b4002801b00ae08840488020807b006c02b800504421e7c38a80071c6e48c401e40619c2e0184717408989d213ac248808881ef173402e40d3a22a053a05ec0071ca613bc728403d800e3942010ce49000f001400d80570016008400382210426581ca45914125220f7c77b8229008e54f484a40078042006c02b8005044200bc09887170e2a1c3c3cf8007042646dca459141231e4dd403b82af19c6337c18c804b046d001e002801b00ae04c438b870f0e26444c38d8c1b005e08840108213236e581c11c9141231e01dc15783b3076a0f7c76182290632001c025804d0ada1b3c8c09671115614340c18dad1b623f14233814b0eca4ee4180881329b5008600d80570016008401e948b1da10226249807c807b008400d80570016001410982210262581c11c914125221c6c1d983b507be0de41148047183615b405285090306496c0d0928b04dd008600d8057000a0e7402282210262581c11c871b076a0de460d91c0800b002c01080051c990086002829900421e54044402187e2003c00280210f2e02249d9800b07ee1e7c38a8f43273a408a010c08923fe49ac02283d707e2003c00d80570016001437d80bd218a374c01793b329163de422f803d273a022caf387170c8a1c3c92b918f0142011c01040bd811247fc935801b00ae00149d9845f07c2002c1fb879f0f3a1c5488a921524660d9caf38ed08113001400d81e0810712541d840058106001472a4083800a599c00d8e4a8063084c018400592f20224af8808900ce03dc04180d31ab20fc41ce8d81285a377c22c80050c7e0864588914b134a0b0405e80bb0b6600a4932847d0c321a44806822705d902f61f8805d020a319a002c089073a50b422c80f71bbe360403380d30106356437d801b00ae0fc40888005017616cc824918124ca22ac0cf81b1017a042c113940f06962a2caab8a7682230e7408282131691042e022843b04e6089ca8b40f78106034c04495f107e2173402e810b020a0fe482281c7207d020e04483f1001e1bec022839d285a114496e83d700ce022c041837e81a753bc044409d8b120ec2044c01b2036006c1f8800f203a0f8400d80570716581a028d3531f3100c60188d88803704bc1f8800f0036395c00d8037064a559a00dc01b01120fc400780508113002c019809c803702241f8800f01a6044c07b81110066560c1f8800f0252006a07bc0332c5603dcab34113811204ec08983f1001e1292089c0d30112159c37d8d5907e2003c08993df0826019c1b48cd50292050c0954149ad0a1c74932413b9ab2034c04480330ace1bec1f8800f26ea559c3cf821b043a34ec3428a69038e044c80540d387e2034c05741119db60f8c9f486310f3a0924ad940d381120fc4007813b0222034c252959e81a703441f8800f0ace402c0698e01295208749038213236e1c5c948834506861c3c026804b050a173c8f2411180ce00cc9ba95670f3e1e943d0821d0e2a451c387900b242a058c0a48195251608a410991e5022209520a4d3750f3e1c5490a81c70f421c3c3d286ff07c200cc6869567043a1e7403394bb0426463c8f2804b1312153c2928399088a40241ac92f709de12042d093868277019c1f8800f2ce2068422a84eb0732069c74d41018d4e50f2044c3f100ae58dc09d810100ae0fc400783690112050c800408987e2003c0a8803322c20fc4007815101125a12092c48907b250f4aea95dd086e049209dc10109120f641f8800f0016015c7f8813b02923d7482f962302e2542420984b90cfe50f49b195d48293040424483d900ae483c13e413b9fe20f641f8800f2b7e4d4c20994610f061e849ba8fb102d65422080c05707e204ec08096372002015c1b483f1001e050e2e8811a8203015c1f8800b020241640a1906d001e54b483594631dc9050e005905922da3eb46c18d7f07c24dd43cf87a50f3a1c543f691152ad223e4772814d234218c2080c13b2002015c1f8963707e2003c0578057006606847f884f50016008c0bb847f0202255482f413b9fe2015c09d897902860fc4007814920da079c0b58fad2d8204cc94388431a6223320a4c14902a30f841ef9070828725e40d0800b07e204ec007814320b2019c22a967109d6) (ReplayFast.packedGroup 6 0x4cc0bf8d03086e557cb428937137e20c4040848b08ee071402084ba84bb097411e4307847a02b4007425d8ab60cca11ec23d202608f480d825d047a0ca417fd4ed1c95097604b8079047a0ca4057801d20a6413c8258e5b05fe414452d871304b90bfe240830f0e260afa11ec079065208f417f82ef06060ba472a4303812e3994652881b003b064c00e42ff85fe0c06a7c83071cb90bfea7c95610efe44543c58a5b061e4c7ca1084cf1ff50bbe740905d05d3084c18442bbaa3a4e5c15d940484c357dc12541df8742513c00680190266115423d8955249606b450241cd842635020c9c17f086e256a012c2c70ab64f6c0208179017234c413095b9256a036417481df1a2a097c0e685070a66064cac7401d808204cc0bf8d03086e0f440be955f2a6209dc9ae94b509821a2c01285c7060600740df4261a7b6098474b89c72d850936001823d801e08f4188815082cb00cc867906a81ab0d64916407985fe09340b2800f07a60b1c2ad95a905de0594007832707a60b1cad482cb05fe0934a5d807901aa3214825407982ca003c1e982c7064e56a417f824d0ab6404c180958d00f20a0c389820b2c5a07d4534432785fe09340b2800f07a60b1c2ad95a9065a0c9c177cf5105de3d92193c2ff049a059400783d30ab64444193880501aa424c82581731909035617f824d02ca0b1c2ad8283253e084c38980d4865b059400782c707a656a417f824d0ab641441779094864f0bfc1268165058e156c7df82ef1f4d0bfe0b282ff0596093400783d3058e156c20095a9075a39b47138e3d253e1c4c72d8035291a399a17fc24d02ca003c17f80ad1c4d0bfe1268165001e0f4c163855b015a56a473682ff253e1c1c73842ff900a56ac1968e3d297639b43b68e72849b0594193824d05fe0b2c00783d3058e156cad482f7253e0d9c6428f5285ef1c4c3bf82f721090bfe0b2824d064e0b2ca5d93970ab6003c1638713253e0f4cad4920725d6542420982ff0426416217fc00f07a60b1cad496230a5240aa126c24d064e059400783d3058e156cad482ff1eb20bbc7ba42ff85fe156c163833704260a0c7a1433781a23d5c68296bf28750bfe00783d3058e156c40282ff04264bac14184071ec10bfe7968f531fe205ac652424d864e059400783d3058e0934ad4920720460b1c2ad929f066e1dfc41e8ca4849b003c1e982c70ab62014ad5824d29764e5c97587132226084c17f4337858e156c19b4327864e059400783d3058e156c05695a91c520cce6e5929f04361dfc3da82d0865b0eb4a2e432782ca003c1e982c70ab60c9c1658401015a52ec90393970e264a7c19683a11cf90cb600782c70ab64e5c389929f2a12104c0569623001e0f4c16395a90a523a12193c165064e003c05692071ca10c9e00783d3058e156ca2e8805015a52ec9cb8713253e0e8473f88231c7d093600783d3058e156c40294bb253e59ea0b2c165049a406a18dd0132d9642149d5871285fb032c038424d865a059417e8ff282cb0cfc7a58333049a0cfc19680330092481c18d906b042601d4975870b297605948b6832721850c6e18d8343198a0594642905c86670cfc7a5824d067e0cb41a48df91bfa41bc903821321d24bac19994ba86934444903903906870f441a18345842659e4975841326be52ea1a1cd411b160ccc7d7424d867e08f204dc3ed006601243c3877f0f121f1c88a878b0e22466c04d942127b2132c269824d0da50cfe1968307a2760c1c3c44339a9ea41a219bd29f0d390cce1e8808d238a4d7c402841f0d350cb61948e4b065a0cbe1948e54865b53e4195ce47065302b40014327ad323f92190c63d08f90c6e1d0944f002e0f44ad5943d09120eea18bc5ed0c9a519a181c30305450c56001815086230524a7a814e861f0fa41ad87610aa24a7a0fbc00303ed0c3601794e302623e9a184c033009201d4386871500be4212183d197057d0c061e8840285ff3ea47a992a320b501e62e3807885fb00bc0988213114d01e6353807885f74874b438ff085f3023417484fc85ef25fc178c21b05e10bd628983b085e3142416842ef84260a0a07ac08d2d2101e607a9693078e1e4c03c84e885d700dc04842e9892e1264a3c936085cf488c8ee42e581d2238a171c2331ff50b7e10e962c85af0a6401a8e2684a708cc2a985ab0ade52ac1298c7913ca28c216acff9198a3fd2059c169016501f6319807c81a70fbc06941ef8bde07ba06fc4c501bd0556248815485a70aa49c04011803e0042168cdf5001d0b3eb44800e85970aa422542c78b8a003a130c17904c107be2f481ee8027127400942bfa43a421215dc9ad18bd0ae6110823c856f0ef420042b5879e10044d88c6b083e22bc344861926e10ab673080591d250246048805904910aae29f8e4c8533396c02c8e7480c3515c38d87130fda44541f785ab01a64c6434a829900c1088e111809485530f4c00742998306462214ac4e112b5006e00d84e6800b00144a94289800a1b9209cc00502710a16002884a85030014946427d800a13da13cc005195d09d600290e284e70014803426f800a36fa136c0051a2109ae0028d5484cb00146f34255800a37ba127c0051bd5092e00284fa849300147454247800a42ea11ec005206108ee00290dc847300147c04237800a419211ac0052099087e0029066842f))) (q (ReplayFast.packedGroup 6 0xd4072859f0121039606280c9803a04ba062c01d01ca03141f78013006a02b46688e75079e0e9c0d481411cca05cc119939d0e361c4c38c87ed222a44d448b912926323a04023803f2b52568474c8525090216b42668bd9095a322c06440c5802600d406280ad05ae0e9c0d48187028106a600980c523de0b5a0c3c0c500260b5c1b58553028f05cca788cb682830ab400e8e9481a7007472b401386560ca40098035018a025c0a0856728ae088438d871300c2306c8a387ed055a034c7de82528283004c1198329065e05040a88a03019f39640678e488283004c19482ab06520c92081c1032ac103be28787e4802703bc0568369002604ba077c3690026395a072c0ad1cad02460018091035102e61d391dc816f05cc0b6818680ff022c12d401d8026007c1d3804523ce10ac8ee85190a4200741e784010ea20b3c056806d1caa00bc03f803f013217dc30f84930d5a13a427281b508c20b0c86887d9200101fe009801f2c7e01b41d382cf003a02dc02291e7082601fc02f8013003e58fc03683a7059e007405b804523ce104c03f80ad079e100472a842b23ba146429087510172526c2fb81ef1e9640fc8888fa0817349fc813407fa0de400403f8f5a816f007400f8013074e0b3cb3e90388133548c0d89536803b0074009801f079e0e9c200875123ba148402291e708560264209967d007e02b4036963f017202dc1108f3d20023e54072939d0cca330a05bc013003e0e9c03680ad079e10048ee8509003a1d44290804523ce10ac04c803f2cfa02e40778049210a02dc9a3871b0e2608a41da8551183644543c593f7237215cc17381830cca1ab41c7902a81df0e1c1b580930e36306c91e8e588173394481194ed1ff102de9a383b50fd1007600f8013074e02b4036963f01de007401780b704423cf480080b91ff502de009801f074e58fc03680ad01de00748ee8509210a1c6c60d85730cca19b4808401d86d601148f3841323ba142400e80b71cb1007600e8e2e81df004c00f83a7008a479c21591dd0a321484284967d079e10043a880ad012e317c7288049210a4d1c38987170aa244543878d0b1ff240dc90291db0bee3e740f790228197053ca76814a817312040b98665197902d6390919b0f1a0fa49cd84cb18cd026624a8cf3078901e60c193c0803b1f8471a401380f2004c099801d294211540a0824c803b02640098079012e09341d082cf003a03bc024802f016a42bc854820101723f1a05ac0ef005e012404b8079049a004c1d082cf003a026406281b3038a36b46d88fc520a2429c0b6848329c6088438d87130e2e084c8a3911522261c3c128807104ae08bc11580b501960abc9e081470eba07f4a2a41c5836603bc0178049012e01e4126801307420b3c00e8099018a071418682010e361c4c38b8fa71a5a34bc8a391150e1e088494a919b0456084c03880cb04ad071682782b31f8506ce03c824d0172004a077c24d015a392c04cc0790266004c07794a108aa02640a0c3a103be526cb18923508f60ef4249843d0a624f1479d85f681e34c5c020826708aa04ccb18923508f6560421e891f0c7a089c15e40ef802601e404c80ad07420b3c07780b901e205040248037004a08040b68c8520dd00960128fae8283025c1d082cf003a43a47f2941b0e461c3c0b240f181de53d407881098a1e0bea078c0790026026404b83a1059e007407780b901e2547438991150672506c7ce40f180f2004c04c809707420b3c00e80b91f5a41a41668ff081df025c03c809900260e84167801d015a02e40778e991d2639141c3887081df01e40098099015a394c05c80ad0742025c167801d01e203bca8e87132b8238da078c0ad1ca103be7318e3910e6398205cc1331a620e840bc80ef293602e2077c751056e042205cc31d051a25ea04cc00f0103000cb1b4023858e406a009c079018a025c00982c70046406c04085c7015a007405c8e6d1b46367c825909b2126012401782130262088433287130e2e46dc8a087f7222a1c3c11582fd013102e60098081004602b4163901b05fe3fca040c1490047004c1638023049a02b418082ee8047004c126807900464d4c04b82c7003a02b40408303017200940b68ca51ca9020603c93532ac21e248cb82ba8047025c163801d015a171c040830301720ba401b8e991d3e12042788023201902e61748e92810348743fc402585d2391200fc097002b000c0574013847a156c1838013002a368466081cd05050056009901300260c1c11e855b001e01e494f87130e16005416581931c9600bc01294e323a23e9a00ac23d001e156c1838013253e1c4c03c93db0102005400f8282804b4744827401f84263fca00ace5b1ce252a47334013847a156c04b8013052617d4400401384ba08f42ad800f27b60f4c03c809702660b3c00994a1032601040d9940527be1c5c209878312fe14242c98317002a1a042fb86f70d4e028429982a312d61bcc232934c802b0c5c09f89490d1a519c078860f003e11dc26e83b0802708f400780790266097406883070ab64f6c0408141004a004c00a81c48027004c0bb8e692cf2104cabd4015a72e542495e871308261424ae082d1190a38fc046817901724894077800d0029009600783d31cfa430483f82f7287200947e741c5990a39fa0a0d05b1af241640a08e5c8103) (q (ReplayFast.packedGroup 6 0x16407180f5018a01640168031005e031e9978ff0818b031402c8ffc818b01640b38011018a58fc79e40c580b23fec0b380c5018e038c0be805901ca3fe207ac17d1ff1039602c8ff101c6031c0bc835900b2059c016803107de167c0bb939727821c4c38c8183222a4bdc89a825f236a168cade92632002172457e40e380b20152067c02f0092004438687212c81031e02c80b51f2903167f980598062016401640b5805a00bc01880b52016031491991172919031605a900b02d6059c016803107de00447ac963f20a24e5c389911505c646d205ac031005a059c05a941b0e421c540178bb500220314063967d07164202063d67d1fe5031601780c5291a3fe2062d0792c7e3d8a05ad41b0e421c5415f87250fda1e040178bb500920d6484293972596058c0b58551201a40241e98ff10436004405a87510b9229a47028525018a166c34380a11e7e35248f589be818b14242bf93ad06e102d61e987b50b2d01660178d1680ab004479e402d82a2015472680591caa00b40188a031c8e08cc06740598022388472980310aa600b401b80592abe19843f78e4680b3154c2b3803707de050406a9197243a5012016c0b5018a00c40088e27079e0e9c71180590fca00b491d40c580aa004405a8e311c4e44ac71440b5ac7e392a02ac05500624c4c01889171c8d02660088e208063007404c903b003a04bc00e904101a60074018817d016a04f40c48fa2816b403c10e8ffe8133034c05a83ed013200740628d631ace50ec0bb900e818b025c82a8d1b20fa08743f440b5816a05dc80540b581a6007404c90b100924e5c38b870f22fe084c838409981a6007401780490022026405a82011f1e58fc0d540b5803a02d4b1f826503e6067205ac01103a259f47c44099802202640ae963f1e710266b3b803180223d3200bd44f002e00c2048d309072901e629280472b41016e60d857080a70f3c8e5403581824aa2009c5c90c110046009801100de059a018d235289e58f42014011802600740088079012200c401a939d0e26445402992952081014e0628013002201e4048803100a600d49ce8717012e00743c191ff24e6346a01ac01d006a43ac02d80e280a70244018801d208a004c04c83ed003a024404b82210fd2014c05a85691a3502d604c801301220fb411087e9003a004402d40538026026404883ed04421fa4008801d00b60264009809102621c4c88a919b03160fb411087e9045608bc38c913502e65a5c048801302621c5c3878221003a00c46b180c5009200d410991b700e2046405a834f00a61de205ac1310e3244d438d8c1b04f5026600e80910062358c03c8011018a004c024803521d63804878939d04421c5c387821329ea45048db8071216208bc115811702320f3c3b2870508021f443ba85cb0d7a092c063834e812300747ff817b00264e7438c91350e2a01e40628ffb01223fc41088ffd0b92280c05a8ff4812340044488ff080f3004c07283ef01ea01e404880c523fe031404883cf08021d4404c815f0926061a0afc091003a03141e784010b961d4404c84e90d4a061a041c3cf08021d4401f8099011a4ea424a8083089e115cad28655030d03d6072817100623fc2048c0e501ea007404b8d1b0121039607a801d203a007406283cf08021d4401f9029002600d400880e502be1ca49ce4187808a0b9c21591e682bf007481d40f581ea00c4008815e82f700447fc415fa40e3fe207ac011003a03d4903906c81eb004400e903b054e004a048c01100260fbc8da87210e2a4e74018904e80374154a769098802303140af84892cfa51741e880f50122004400e8013012e05ec21a84290482346c00d9025097e06b48c489c7030e597c18d901a830f1d4467985cb2552129c4978913122222f4490401b8912127425b818f0db2061c231801a831f13a42728199036a4acc23094bb15462a845558aa715d20c8c9f8827c830f1b644a28243037d05ee1e8895b25da06b40db918917c211f20afd67d0122004400e9051006242c207ac0c5003a0f44ad4949b02f6024400880f5006259f485840f5acfa4142048c3d102be031400e80f507a256a4a4d817b0022004c83883ef05c602420bdc7512baa48d4a1e809b03461fd4ac040f5802203d47fa8cc51ff503d6008801d006203d4662904081eb0074814409babaa50f422a81b113f1004607a8011013653a47f940f580220f4404d935f08264f447f840e5803a3ffa008c09b2bf200c4008409b8026444400e809b00623e8a04dc01322223e52008c4c507a200740098035238a05ec9af94e90cc2104c21a8429031e061c342867f0d66026c0b880e50e2644548cd818322c60044537409b87a2367483e9011255203d4841809b06d9063e1e8935f02f64714262801d0026065c38991152336060cab1916324c6194c0088a6f02e2403a008c01907a218cc0088905100a140cad04187803a4112018c0310025057e1a28012818b031400983ef02be024411983a1087e32947fa415f818a0e841d383ef003a004c04b8031209652743c9872702bd03960b882de818b0e841d3801d002600d404b80c5213241548e8870b222a063a062c01d0026031482f843f1949031606284a524fd0316841821302e24baa048c035236a249c39087150f02570c9cb4013862a02b40098e4b01222bb418a4091818a) (ReplayFast.packedGroup 6 0x31e0638127054e1994b1f871b0e32038c60d913502e620541db824e828f53b408b410987420e9c084404d84ce0132084c147024901360568109024601341d083a7028f0974093404d84421af49e2804d026253b4025871b01d607a403bcc1b29e24be2026c2210466049c2a9963f028e038a025c221005e04c41099141236e1c6c38b83190dfe1c3c8e1807500ee011c026804b022a0abcad085250a9a153c28686350c4a18dc23e87fb1006104c38291852a22047a084d4f902110aae3e18122854f02b409382012c7e0884151d22901c5062e056818a846702b4119424f89624bfc2b942178f86052a085c10b042e55541274299968e2dbc3678b60851b06a41a380d2850702b400a4225809e089213dd23f1ae6164a09fc43d085a51e42fb813f0b25099e056800101a24ba412fc3cf03310976110927f01d5096e6ac810a84af022c20140018002562a129c0010bf5093600094ca849700046144249800233d2121c00119c909060008cdc847b000470c42338002386a117c0011e390646000819084570004785421180023bfa106c0011dd108060008e0c83b300040ec41fd800233820f7c0011d6107b60008ea483d3000478641df80023bd20e8c0011d7907360008eb68397000476341c580023ae20d9c0011de106a60008ecc83330004767419780023aa20c7c00119cd062e0008e1283130004707418780023b120bec0011d4d05ee0008eb282f30004775416780023b6a0b2c0011e3d057e0008eee82bb0004776414180023c0a09ec0011e01049e0008e10824b000476f412380023b2a08bc0011da1041e0008ea28207000477340f580023b5a078c0011df903be0008ee081d7000477b40e580023c3a071c0011c11034e0008edc81a3000470540cf80023ca2064c0011db1031e0008e1c818b000465840af8002337a044c0010111015e0008056807b000401e4029800200a204cc00119ed00860008020812f14841b9867c812717943db82770185020e110809280e74874af9406b80023b52028c051076100b6287935f238a104c33083710fbe00b2030c3c70aba157c2ba957280b7218c54140178742005a02ac553020d014663784e5092619541d840498d2e13c45b0402d8a1e15aa00fc04523cd006e1d38199010500461d0923480030ca4016801b003e016c01780552c7e004402492330e421c5400094e300a10006008801f00aa58fc0008329005a0f4c84390168093004400f80552c7e3fca008c329005a015400f800107a600449cb8163009212541fe40498022016c00d8061003e01540178001065200b42cf806b1ff2049416a401180360fbc02d8713222a00bc02487170e1e01cc04b8061000203440088d432341025e00f8329005a016c9758163009245fc386878128be104c4ad801b07de1c540178b8f0306018402a8d9b1ff201aea718f9480ab0154030c05b005e345c00d405b865202640008329005a007c00d859f00b60e8422a8a03289e48d4b1881330032003421e80eb08f5016e02d80c5003d016e02d8037065200b400d93530ebe0c9404a87130f165274064405b803e58fc069403188762252000c05b006208dc02d803100020ca4016801107a2421c7ad405b8002016c0308329005a12244df8163041a198490e801b0aa60e5a02dc32902a2006c0358329005a00042a98061005e052421b848907aa484c8c192ed0a12058c330808f04e6016c38d406b865200b400080311a82018400d809700d6040c0a5406b886e048c2448455289e2554a1e847500d60cf4093409786d20d64024801b0aa60fbc194802d075e11549dd951a80c30154018c00100360fbc1948011012e08cc01882210fd202bc0e5967d00c200dc16b40af8062006c1f7823304421fa43f28509065200b40008489242602bc17581ec815f08844df820d02c61984049c093221e4ef2018c001065200b400880310492064c71840318036017c84040258f86091a000c01b0652025c0008049005e00c40639233193a1c8c38780af2c7e00940b290a8804b00c404b8329005a006c00080c7005e012464e92330e421c54057963f29c64d4c01282b0818f053c018963f00023fe47fe801b07de3fcc69f8d43018d00c600880311e79031e24f80ce80630004017801b00920044018400180360ca40088315000238c471187e501de142405c82d680030c5400d83292c7e031c0718001006e44a473a81e90e49038e06383152c7e006c194829901de3952063c3152c7e0ca400d8e5b1cca398401b80c681a70ca472540c98652393200ed4e302e9006e00e801a804f1154013401b8652034c07180c9065200b4008801b01ca2bb47b740e5819258fc80e401b80363e4cb1f90b48037006c1d08455289e48d4048949b004e01ac2f585011ede04cc072847a8037006cb1f8f5d29da3de2071c0e300223d34194802d01920e84a27800d003248d422a81332c6211ec21e80f1140603ae418891b01d61fd446440f1865200b406483a1289e01ac91a8455026611ec92f949b06d217ac072c9a500d31154099847b2c62513c034806b01e250a40d180e92a5620c2071c0111e9a038c0728329005a40ec07a93531f4503d60b68ca481cb0ca401690c520be4d4c10995751fa9038e06480c58652064c01640b5843a053a02cc2b9029d00c664e8f4a805b016405a8f9502ce)))) (q (q (ReplayFast.packedGroup 6 0x122402883b100b615942f1868b0089016e1e8841f008b117cab5403b8b96100201ac037053d00c62448cf300610096003801901910076056823c8033006400381a9001a048c10e802501e607340b580d3068e122401a81bb11d22664460956b0e06184c056801c806b565c43a858710b900c64ad84050ea50066006848919e6111c00c402587a202fc06c8335231100760fa820f129a45243814019818201341e884890762016c303400d802a001e055803b025e053c0538151042e00ec00680070342019c0d386b509262552006c0070176053c01d8817034213ac22a933d09260f1cb5e953702aa029c0a88245000e00340ce812b00fa07046fb836f0b26165c10d864719f6272c4a4820b13160752006c019102e4cf424981a109d60554b5e824500fa0f1ca9b8007003a0dbc01285930d1a183c0dd800c804b009400c8817267a124c0d084eb02aa5af4122807d078e54dc003836f04f6164c0a4868d1292183c04381bd0242080c90381c8804b006440b933d0926068427581552d7a091403e83c72a6e001c099801d06de04fc3378592803b37dc0f081db03ce19940414019902e0694002400d824204ea003c0ab004a00c400c800d003a118c0038405034254dc01d808b08ae118401a844304d60104022867b0bee028403f950501b6043c29e407f86a60d541bb920c808b00ec00e800d00321014018846104d6115c0d09537008a1bac37a82710d4a0d542fb920d06ee0282022c00d0032001c018840508c200d42218273034254dc01d826b2552118c0208457008a0d4c1aa81bb0dc2260c906807f267a46fc06e836f03d501169a9808b2a0a1bbc07484dd220202744714035834254dc24483d90d0a095c25f80350ea21bd2018c0250032001c20980c1087a0a240189509046900c600c801d004a030421e8289014e001c0a88413007654240e087c303c5009600e8007014e37dc725816503cd007622a800c800f00642198019001a00ec22f91ff087211540538151080a0684a9b8031000e1a94355807d244617dc1df94cd2a9e14f4145920c803300340d095370076029c00c926b02aa11542e6801d02a200c400386950d4a488c5228465008a08dc0128274808b011409581110aa600bc11091b70f7e0d04abf404580aa53b410f4031996a09940ad820904de577c6f1401d803206840aa804524d654dc0458489231233c4a139635241209cc35285090a32488c14285512c72378a00cc1df289a029c01880670032024c0a48151003a0532049c1a1092a06944e38160803b053c019801d0e2e1c3c07f814a806305246fb944d006208cc1044031801a00ec0a48df7289a115c22a81552a7a0684a9b80a701260ef4b5e94b10d4a02dc018823e816f0684a9b81491bee055404996bd0d4a51e4a9e83bd034248bcb5e86a5296200ec8df82251ad21edc2c4859101f60b6c05b4093801a00ec0a48df7289a115c22a81552a7a0684a9b80a701161914a3c8093092a0ec4a5892a9237e089431c86811ad215dc06c80b78dea06ec9c74093806208fc19d853d014217dc31c8681021900c6a3c808b03f608140e180a10bee18e434080930c4600ac139800503ba09dc05a8181098500360d095370076029c9d491f909ce13ac1de849309221aac018824528220034a9e80ab0186010405b823f040a0e641d7847508e606dc4528ad481870684053953709ce0ef427586ab00624ea412284910926504400680ab2a7a022c127829d051608140ff8399018604cc302424f80760684a9b84eb0d5600c4122800d047e54f2006c019001a0194031807f025a455a122c0ab04d508ce0458423008a01040eb920704d900c611980310156029ca9e822902a209cc120c21d228108ce055814e8063068427586ab275254dc8fc84e709260dd4055806300ca09cc1359049025a00c4a82822722b60b940c04031834247e427384eb0d56018c03280670922124c9d49537014e4124150812d2a0a18f40c0847b00620eba112c4952bb5077e6fb814882cb08d4a7681e2816f52ec05b81ce807702ac0078df7014e54b40b2803b03c6392ca76823482cb02ac00780590156003c053815129de032c070c24724fe08da05ec0030179031605580d0815310cc070837a810b00dc04280c50152059a062d4f9058e0322042d4f9009a0214062816702ca08f402f927e8367084c93f82f1044905960b2821b24fe03420b2c55b27b60b4c168850905f2094c95e40c5806e02a2042c037010a02a6aaa80d0810b01340429397280a058c10e821b0366017c12081df25060b42042c7170e1e476c0684079a9f2084c02791db0f8649fc11292590e1a086c28484130e2a4e5c0b1895b00f2094c9039353020d01e60b282d1045d013614985f50ea2014c054804d2b5214ec6a080ab018a07f40c782130066482c8928249010a0262026cd4107a61d44029807905260a1c05482190bce0f4c2fa8751009a014c29183bd28a214ec3a88b6315c611947d240a98ea20eb4054840126fa099c124407983fa53e4124404d8ea2014c6a0804d0ea217d414980ab03fa53e4124855b055256a4400404d9a8202ac1488293048a02642f886bb0ea20a1c05680c50bd608641098b6b16ca169459c404b809a02b409181090442031c09887170e1e1c6c37f802f0442084c8db814700961b4403a80790a9d) (q (ReplayFast.packedGroup 6 0xe1400f8015074e01b405682cf001a00a4106401f890200541d3806d08260e1405682cf001a051c067968b03dd007600a8013015a00340048167002a0e9c1c28aed23ba08bca48852b077201542638c64803300541d3801e8027004cb3e801480270664009801d041a006412540278042005200ec013003a006400a850f004b4ab4010c0ad0019007600c8015003a00dc00a9085042649fc38d871727be08ac37f870f0826479403a8115008e0e8423e82a52289006e1ac9085255a46dc8a087130e2e144428593df063208b4179870f082e47942ef81192a75006600c822101910066000820c8027048c1418013010a0052009c013043a06a2009c283002600540068a03051a46da009c00d031e421438d9147002a084c95685090026039416e815e80230e7429a8305025a0c82004c0090021005e12f84008013059c00b8553001a00bc1f580190262088435087bf0e361c4c38b91970cd6198c3328c1b0fda4bdc38780d50ada55bc1af800906ba142400d8089017202ba00dc02f0e661dd41099141236e01c411882af069d00660068167002e00640108125074e006c38d8c1b23ba142400092f880370084b1f81ed000248a200cc3592a42546a00bc00d02ce032400a8019001a059c0648011002a131400b863f0d72006c1d080d309e21a5c636401787a6131406981f503ca005c091401b8556045a00cc1230f86280c08b401784260122008c00701e900360628150800f001c00b800d003600940138019006200bc109802d01d645b41d08a03289e115400881d1059e05040238091090605b4a7185e30e2e1c64387913500e20454a72847b13e2104ca67891b26ae12c43fa8038805b001c012800d00360064018802f004e005caaa91db027a1c34165871529c6074200cc007004a009c006802d058e00641e980852b52045a016c007003200d400b802d01c64d4c1c393970e2e1e0c01b8027001a02140c583a11a0258c201cc6610d820a6201ac019005a001c01b8027001a005c01a817b26a6072c9cc87170e1e084c0428075007207a201ac02d000e041c0038027042600dc006801726a6094c9cb87170e1e01d401a8039808e574a01ac007004e1f0c08b402da40e005a013c007024500960128007041a005c00d8125004e0714000816d030a0832013c017000e0094106801b024a4d4c0f6841b0072009c6929228804f001c0004025800e00949a9801b001a005c056916d004e088401a802d0f12465c09882a2806b0974018402d8a1e44ec8b880e2804b009400381cc804b00d4003800d004a00b4037801b007607f41218133021253b40758455002258c4a27847b087a081c4d2891f00d100eea7c802c806b001c006802d0442005c0b6801b030a00c60568126805b001c00d8211002e0034012816d005a104c00e813300f2573c115402daa120842012c007004a005c00d80278422481c0f74025804a009c00b806f0906006c006800729da04c4110914110121c5c0c18783227603ac08484550022255427583bd080216c468d4027800e041a012c00d000e009405680e2804b005c241801b001a05a40568e4b083600e403d850f0cda0dc43bf878522261cac89a80b2803700340568007018a006c01280270f86059a013c00d000e013401f8116804b006c0068007004a009c0774025800e003400d8179015a031400b95e101ae1e3200dc00d00360b1c029401b801a0f3c0568369002e001c00d8025009a0e9c01f806d0052080411080c680530f3c1b4849d028e4004332804b0569009600680ad000e0924106823d004a00bc04787170e1e476c01f822a8037001c00d80c8804b005c003816d02e6061c9a981ee8037009400d800702f2026401f94ed03d1006e012800d003600bc00b800d000e013401f8029038a03bc2418cfd29c500a61d38221026201dc38d4025801a02b400380d0803302b40064017804a00640038017001a0f440148031024a00b40bc82e1278a00ec22f895a805b00dc7f8802d00e605ac0e24031801a59f40124029802e001c018820c802f001c01a8029002e007401480ad002e00d4012802900be001c0c481932cfa038c72581710309005e01a8025003200a41e8805f000e00f493f822b0202005a01ec025005259f4a7c806f004a00a400c8007021253b4a2e809b01d500ee0128019035a461a014c007006a00a4001803d004a04c438b878329da44ec02b963303b100d600380150063009400c84892c761a14a2685c9037606b48bc86f4804b001c0354019800e01ac00c800d000e00c4244802509ce06b401d4025801a01140068007004a00040568031006a083c084824d030900d60038025000200341e896352b7e104c9ef81988033006411380348077565c10780d2806b001c012800d000200c42448035036206dc2738463296900d647b83d108021314415827d0f961f24469873b006a1a3c4db88e511be0c7c0288887036a00ec15788e880a303e40c8403b811a1cc40d688f310ba03f4a5d811e806b023424484c52312068c0d681b52b2e4ca447b890d11ca23a43648260806300341e88489076200ec2b0803508021d442d7918909ca06b4018403580a200341e88489076200ec30f88410aa2009400c800700020a5411382db037602b41ff80350f7e2e645c688bd177d0146b3e800c807700341e880190076) (ReplayFast.packedGroup 6 0x1b40044015803a004c35e80bb0012001c00680170029007600986bd005d005e164894d00ce178414b86b680130024000801300b1002600986bd0176002400a81bb2d6d002600481b50002002400e8013029e1af40d68025000a02ec4da400980261af40048007002e003c09b4017a81e003403786bd0026001c00480310176005c016802b058a0cc4b2e4017804e005c0064009806a0024000801300b206ec014803580260332017c0bb001100a65738afb0d822bf2013c06b16b5007e0b98042803700040a640098012054c36786c9195500260a98c530d823142000c00300260004af88008800300040244009801a004c000800900a6052a004c013003609ac00f86bd01760024147829b0c5a18bc1ab8120801310cc1ea93590a3247bc678801f0d7a00048f58035178e002200fc0010026007c0038050803f004c000800701ee000400d8013000e01743a88433004e00ec1ce803f0023004400f8044804f004c139800d0196006ca748013001a000c000824702de00bc424401b80e20006006801b005e0004163801300c5006e009801b004e05240a78273043a006c00080bb29f65a12013c00108665a1405d401b801a009c0a482730036053c10e8163272e4ab40a7821d04fe016c11480370032052a013c027096a058c0a7800d091600043a8806528ca084c1ce821b03e2013c0a5402780021d4403083d90051000600080130037001c0a1400180261e540a78273043a009c00085090dfa0522000c0df001e0f642c9830b0abe157421484350002006c2fb860904a9006e12c81d704f2099400d800c804f004c342814f001e09cc02580bd004e063453481712c5a1c6c8a3801700ae041412880190452001c01e803120862f240ab404b829e037c0258273068e1a1c34280731a9e230c00b8b4280e7003c342867f00e6048400386b280e7053c139821d01be003c4a28adb000e163408d81ab18ba015c094407180260122037c22900b501b6160806680d72d0c3678b6880d3171c070406780de0862006c3290019006e00d800280cb0f5c0544061877e0182031c03b0215017e8db800280b74504001400180020a1202cc0010511015e3e1800280ab53b4001404b800e07da023c0010471010e00081d4808300040e940338002073a013c0010391008e000811c804300040e340178426000e009814e8003012c0a58001009210ec021839d0702142401f852502660164001800d029e4214109871b0dfe550c2a54001a766012c0a58003001a00041398019006e08a4120814e8003053c02a81330002000c00681490066001c02080ed244a09cc0588017000a08740478713222605d40a2818300b5000600780010826012c0b180e701b60084a8481e2804300640109155004d008600c88d08003053c02a805700960004216843d04d64aa4099800700b6007c01081b5004600940208983004e09cc00282d901ba0bb409a8591008d016e001800d037e0d048db4057843a09ca02ac055009609bc02b808103e6078a02bc0030f5101567a7843702920204025800102fe04cc681955f109e5a1447e82631062186c8f5847707220282029c7c329da09d2026c00f00b1012e025804d27660522026c0590099014605d805c809b000c006927f029d012e099804b06d202040038385001e1e5c001800d006601040278273009a489400283af08ea111405a83890f1a1c5404a404d8102001c1c2800f0f2e000c0068033009e104c1b6877f0f1651640408003001a003c92c8280809705fc025814901021ecc026404b809607ca026c003001a0da40408033001e000c00680070176046c80095550319012e13482632815012604081488003096c00040098012025a023c00905e901167f38000807f3604000403da516000201dcd59000100e68c08000806f4994000403580120c4a018c0a5000100b603280008057018c000402980120ec2013c009005500960ca80008047066c0004021813e000200fc19f0001007605180008033019c0004017827207e42438158802b53cc00a86cf0d96313a00acc510da2329a009c0ab000100260458001802a007400480210192004c00f8037003a199428780171fe200040bb945b0445005e287801d0cca06ba009c01f0042005c00980152c7e033c800801904420092010c2c7002a0f4cad48023002a0b3c1d680208047008c00980152c7e02b40134023802a0b1c1e995a8802f004c00a963f002e008c1088a032cc2009e00680eb024a49fc10e815c801302b400440238046005c0644023802a280cb308021801a0074003802101de040c7f881772d29008600a8085022d007e00a80132c7e066200bc015015a005400e80090b8e003400090850e2e1e0c00b801f0029005e89d8016803f1fe40844013800e004a00cc0cf0a1e0502009c01903320054010801d0046004c00c9207032e07b40d9801e804700541d0801d00260b3c01380150026171c00e8019003e05cc9ce87170e321e0c89a927301e2008cb4b8140803f007c0be4027802a0e8400b9207003f07b4a7c81ee8027004c03582830011006607a8019002a007400f8027005a0e9c03682cf005208aa016c019003a007c0138015079e0e6c9e280d3090213c40838015005e0e6c167817324aa1994064401f802a002403781b903150076009806a8033004c035801d0032))) (q (ReplayFast.packedGroup 3 0x539a00fc003029e00341a08007001e017405d801d0ea2009c11d822100aa016c09482290032007c01e8138804f000c0068007001e017405d8341003a1d44240801f0176003ca0780cb00d1007e00c803b073a00fc00884132762002c3de401d801e012200ac001002a053400bc043273a1c5c3c1927302910056001800701ee003400a96670295005602b812e801304bc02b814a80070004009814d000e004c00a80090cc2003400182210286421438c9135003e469a00ac0010026005400380090cc20854023823b02e64fb49ce40158d7a001c00981430176037a004c015036a002400b802d03f600c200bc015001a) (q (ReplayFast.packedGroup 2 0x503c02f800c8003004c0008015001e01340018215000a001c08980550019001e01c822900b60032002c0010066001c0fc8183004a47dc0ac4003802a000c0008341000e003c02e80bb003a1d440a7800d003e011c0208021044204c402a805b0e32008c114913500320e7401e803f000a004420993b10016) (ReplayFast.packedGroup 0 0x13001a000400b801a800300048ff839d0002003c00440018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39995 : (runProg 6 (evenMask 217) (s39995,get4 s39995 0) p39995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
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
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h88 h94 h103 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s39995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R (R (R Z7577 u21 21) u85 85) u88 88),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z4650 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2058 u103 103) u112 112),(R (R Z5613 u36 36) u56 56),(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,⟨(R u57 Z2950 57),Z6683,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z180 72),Z4186,(R Z7702 u94 94),(R u72 Z180 72)⟩,⟨(R u27 Z1369 27),Z5082,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2278 37),(R (R Z5785 u36 36) u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3195,Z6853,Z3195,Z3195⟩⟩,⟨⟨(R u27 Z531 27),(R Z4354 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R Z6185 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3331,Z7135,Z3331,Z3331⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4514 u36 36),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1762,(R Z5439 u56 56),Z1762,Z1762⟩,⟨Z2791,(R Z6470 u88 88),Z2791,Z2791⟩,⟨Z3633,Z7269,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3890,(R (R Z7597 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R u6 Z1111 6),Z4688,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z2139 u44 44),(R Z5671 u36 36),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z6751 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4246,Z7745,(R u72 Z332 72)⟩,⟨(R u91 Z1393 91),Z5103,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z5857 u56 56),Z2336,Z2336⟩,⟨Z3236,Z6883,Z3236,Z3236⟩⟩,⟨⟨(R Z589 u44 44),(R Z4394 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1565 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2587 82),Z6232,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3384,Z7162,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z759 80),Z4546,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u108 Z1849 108),(R (R Z5466 u36 36) u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2817,Z6534,Z2817,Z2817⟩,⟨Z3691,(R (R Z7329 u21 21) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4096 u112 112),(R (R Z7625 u21 21) u85 85),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4726,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2161,(R Z5733 u112 112),Z2161,Z2161⟩,⟨Z3105,Z6771,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z450 65),Z4282,Z7782,(R u65 Z450 65)⟩,⟨(R u91 Z1425 91),(R Z5134 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z5990,Z2380,Z2380⟩,⟨Z3267,Z7060,Z3267,Z3267⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨Z1606,(R Z5366 u112 112),Z1606,Z1606⟩,⟨(R u52 Z2649 52),(R (R (R Z6402 u21 21) u85 85) u88 88),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3465,(R (R Z7217 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨(R u101 Z1893 101),(R Z5491 u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2858 u103 103),Z6571,(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3749,Z7354,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R Z7661 u88 88),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5005 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),(R Z5760 u36 36),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3158,(R Z6823 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z498,Z4318,Z7811,Z498⟩,⟨(R Z1499 u85 85),(R Z5168 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2424,Z6130,Z2424,Z2424⟩,⟨Z3299,(R Z7109 u88 88),Z3299,Z3299⟩⟩,⟨⟨Z670,(R Z4474 u36 36),Z670,Z670⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5402 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3577,(R Z7239 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u82 Z928 82),Z4614,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u37 Z1961 37),(R Z5550 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2931 121),Z6612,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3814,Z7376,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R (R (R Z7582 u21 21) u85 85) u94 94),(R u1 Z11 1)⟩,⟨Z985,(R (R Z4658 u56 56) u112 112),Z985,Z985⟩,⟨(R u121 Z2100 121),(R (R Z5634 u56 56) u112 112),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2954 57),Z6731,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z191,Z4196,(R Z7720 u94 94),Z191⟩,⟨(R u91 Z1379 91),Z5086,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R Z5812 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3205,Z6858,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z550 91),Z4362,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1520,Z5214,Z1520,Z1520⟩,⟨Z2541,(R Z6190 u94 94),Z2541,Z2541⟩,⟨Z3341,Z7140,Z3341,Z3341⟩⟩,⟨⟨Z739,Z4522,Z739,Z739⟩,⟨(R Z1787 u36 36),(R Z5444 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2795,(R Z6482 u88 88),Z2795,Z2795⟩,⟨Z3641,Z7281,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4060,(R (R Z7603 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u108 Z2144 108),(R Z5694 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6755,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z386 72),Z4254,Z7756,(R u72 Z386 72)⟩,⟨(R u27 Z1397 27),(R Z5111 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,(R Z5870 u56 56),Z2348,Z2348⟩,⟨Z3246,Z7044,Z3246,Z3246⟩⟩,⟨⟨Z593,(R Z4408 u56 56),Z593,Z593⟩,⟨(R u27 Z1572 27),Z5314,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2597 52),(R Z6249 u94 94),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3415,Z7171,Z3415,Z3415⟩⟩,⟨⟨Z776,(R Z4554 u36 36),Z776,Z776⟩,⟨Z1857,(R Z5470 u36 36),Z1857,Z1857⟩,⟨(R Z2829 u56 56),Z6545,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3707,(R Z7334 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4106 u56 56),(R (R Z7638 u88 88) u94 94),(R u1 Z89 1)⟩,⟨Z1202,Z4906,Z1202,Z1202⟩,⟨Z2188,(R Z5737 u112 112),Z2188,Z2188⟩,⟨(R u57 Z3118 57),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z471,Z4292,Z7788,Z471⟩,⟨(R u91 Z1429 91),(R Z5141 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z5997,Z2388,Z2388⟩,⟨Z3274,Z7067,Z3274,Z3274⟩⟩,⟨⟨(R Z643 u5 5),Z4450,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1624,(R (R Z5375 u36 36) u112 112),Z1624,Z1624⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R (R Z6408 u21 21) u85 85) u94 94),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3545,(R (R Z7222 u21 21) u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u82 Z911 82),(R Z4588 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1902 101),Z5496,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2899,Z6584,Z2899,Z2899⟩,⟨Z3758,Z7360,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4152 u36 36),(R Z7673 u88 88),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5020 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z5771 u36 36) u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3174,(R Z6830 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z504,Z4326,Z7834,Z504⟩,⟨Z1504,(R Z5175 u112 112),Z1504,Z1504⟩,⟨(R (R Z2432 u103 103) u112 112),Z6136,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3308,(R Z7115 u88 88),Z3308,Z3308⟩⟩,⟨⟨Z678,Z4484,Z678,Z678⟩,⟨Z1712,(R Z5413 u56 56),Z1712,Z1712⟩,⟨Z2758,(R (R Z6445 u21 21) u85 85),Z2758,Z2758⟩,⟨Z3593,Z7251,Z3593,Z3593⟩⟩,⟨⟨(R u82 Z932 82),(R Z4622 u112 112),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1971 37),Z5572,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2935 121),Z6623,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3820,Z7387,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R (R (R Z7587 u21 21) u85 85) u94 94),(R u65 Z21 65)⟩,⟨(R u52 Z1007 52),(R Z4666 u112 112),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z2112,(R Z5648 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2974 121),Z6738,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R Z4216 u36 36),Z7733,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z5091,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R (R Z5843 u56 56) u112 112),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3209 u94 94),Z6869,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u91 Z558 91),Z4374,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1525,Z5221,Z1525,Z1525⟩,⟨(R u52 Z2555 52),Z6202,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R Z749 u16 16),Z4530,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1799,(R Z5454 u36 36),Z1799,Z1799⟩,⟨Z2799,(R Z6496 u94 94),Z2799,Z2799⟩,⟨Z3649,Z7286,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4078,(R (R Z7609 u21 21) u85 85),(R u1 Z37 1)⟩,⟨Z1157,(R Z4710 u56 56),Z1157,Z1157⟩,⟨Z2150,(R (R Z5710 u36 36) u112 112),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6761,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z406,Z4264,Z7761,Z406⟩,⟨(R u27 Z1401 27),(R Z5117 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),Z5958,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3257,Z7050,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z603 80),Z4416,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1586 91),Z5321,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6257,Z2632,Z2632⟩,⟨Z3434,Z7178,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4562 u36 36) u112 112),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1878 37),(R Z5477 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2837,Z6551,Z2837,Z2837⟩,⟨Z3716,(R Z7341 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R Z7647 u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4948 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R Z5748 u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),(R (R Z6812 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z480,(R Z4300 u56 56),Z7795,Z480⟩,⟨Z1457,(R (R Z5150 u36 36) u112 112),Z1457,Z1457⟩,⟨Z2398,Z6018,Z2398,Z2398⟩,⟨Z3283,(R (R Z7098 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z651,Z4458,Z651,Z651⟩,⟨(R Z1631 u16 16),(R Z5379 u36 36),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2700,(R (R Z6416 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3551,(R Z7228 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u82 Z918 82),(R Z4596 u112 112),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1933 101),Z5506,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6595,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3764,Z7365,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4164 u112 112),(R Z7680 u88 88),(R Z162 u8 8)⟩,⟨(R Z1331 u18 18),(R Z5066 u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2269 108),(R (R Z5775 u36 36) u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,Z6842,Z3180,Z3180⟩⟩,⟨⟨Z509,Z4336,Z7846,Z509⟩,⟨Z1508,(R Z5179 u56 56),Z1508,Z1508⟩,⟨Z2438,Z6146,Z2438,Z2438⟩,⟨(R Z3314 u112 112),(R Z7122 u94 94),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4498 u56 56),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1737 u38 38),(R Z5421 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R Z6454 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3603,Z7256,Z3603,Z3603⟩⟩,⟨⟨Z936,(R Z4634 u56 56),Z936,Z936⟩,⟨Z2011,(R Z5591 u112 112),Z2011,Z2011⟩,⟨(R u121 Z2941 121),Z6654,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3833,(R (R (R (R Z7567 u21 21) u85 85) u88 88) u94 94),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R (R Z7592 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4676,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2134,Z5661,Z2134,Z2134⟩,⟨(R u121 Z2978 121),Z6745,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4228 u112 112),Z7739,(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),Z5097,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R Z5850 u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3231,Z6875,Z3231,Z3231⟩⟩,⟨⟨Z579,(R Z4384 u36 36),Z579,Z579⟩,⟨(R u27 Z1558 27),(R Z5258 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2577 82),Z6212,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z754 80),(R Z4538 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1817 u103 103),(R Z5460 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2803,(R Z6512 u94 94),Z2803,Z2803⟩,⟨Z3665,(R (R Z7322 u21 21) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R (R Z7620 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z1193,(R Z4718 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2157 108),(R Z5716 u36 36),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3090 108),(R Z6767 u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4274 u36 36),Z7771,(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),Z5125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u112 112),Z5965,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3262,(R Z7056 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R u80 Z608 80),Z4428,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1596 91),(R Z5336 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),Z6273,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3443,Z7186,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z815 80),(R Z4572 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5487,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2853 u103 103),Z6561,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3724,(R Z7348 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R Z7654 u88 88),(R u1 Z104 1)⟩,⟨Z1254,(R Z4969 u36 36),Z1254,Z1254⟩,⟨(R u108 Z2205 108),Z5752,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),(R (R Z6817 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z491,Z4308,Z7806,Z491⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5155 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2406,(R (R Z6120 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3292,(R (R Z7104 u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨Z665,Z4466,Z665,Z665⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5388,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2722 u21 21),(R (R Z6425 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3570,(R Z7233 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u82 Z924 82),(R Z4606 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1939 101),(R (R Z5544 u36 36) u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3809,Z7371,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4178,(R Z7691 u94 94),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1356 u94 94),Z5075,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2273 108),(R Z5780 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3184,Z6847,Z3184,Z3184⟩⟩,⟨⟨(R u27 Z518 27),(R Z4344 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1512,(R Z5187 u56 56),Z1512,Z1512⟩,⟨(R (R Z2458 u16 16) u44 44),Z6166,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z698 80),Z4506,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨Z2784,(R Z6459 u88 88),Z2784,Z2784⟩,⟨Z3616,Z7263,Z3616,Z3616⟩⟩,⟨⟨(R u91 Z964 91),Z4642,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5604 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2946,Z6678,Z2946,Z2946⟩,⟨Z3854,(R (R (R Z7572 u21 21) u85 85) u88 88),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R (R (R Z7578 u21 21) u85 85) u94 94),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),(R Z4652 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R Z5615 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),Z6686,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z184 72),Z4188,(R Z7703 u94 94),(R u72 Z184 72)⟩,⟨(R u27 Z1372 27),Z5083,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),(R Z5787 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3196,Z6854,Z3196,Z3196⟩⟩,⟨⟨(R u27 Z532 27),(R Z4356 u56 56),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1517,Z5192,Z1517,Z1517⟩,⟨(R u121 Z2525 121),(R Z6186 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3333,Z7136,Z3333,Z3333⟩⟩,⟨⟨Z724,(R Z4516 u36 36),Z724,Z724⟩,⟨Z1763,Z5441,Z1763,Z1763⟩,⟨Z2792,(R Z6471 u88 88),Z2792,Z2792⟩,⟨Z3635,Z7270,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3891,(R (R Z7599 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R u6 Z1115 6),Z4692,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z2140 u44 44),(R Z5680 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2998,(R Z6752 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z334 72),Z4248,Z7746,(R u72 Z334 72)⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨Z2341,(R Z5858 u56 56),Z2341,Z2341⟩,⟨Z3239,(R (R Z7040 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4396 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1566 27),(R Z5276 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u116 116),(R (R Z6241 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z760 80),Z4548,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1851,(R Z5467 u36 36),Z1851,Z1851⟩,⟨Z2821,Z6535,Z2821,Z2821⟩,⟨Z3692,(R (R Z7330 u21 21) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R (R Z7626 u21 21) u85 85),(R u65 Z70 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4728,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2168,(R (R Z5734 u56 56) u112 112),Z2168,Z2168⟩,⟨(R u57 Z3106 57),Z6773,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z455,(R Z4286 u112 112),Z7784,Z455⟩,⟨(R u91 Z1426 91),Z5135,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u112 112),Z5992,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3268,Z7062,Z3268,Z3268⟩⟩,⟨⟨(R Z639 u5 5),(R Z4442 u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1608,(R Z5369 u56 56),Z1608,Z1608⟩,⟨(R u52 Z2651 52),(R (R (R Z6403 u21 21) u85 85) u88 88),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3527,(R (R Z7218 u21 21) u85 85),Z3527,Z3527⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4582 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1898 101),(R Z5492 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2887,Z6572,Z2887,Z2887⟩,⟨Z3750,Z7356,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R Z7662 u88 88),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5008 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),(R Z5767 u36 36),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3166,(R Z6824 u88 88),Z3166,Z3166⟩⟩,⟨⟨Z499,Z4320,Z7815,Z499⟩,⟨Z1501,Z5171,Z1501,Z1501⟩,⟨Z2427,Z6131,Z2427,Z2427⟩,⟨Z3301,(R Z7110 u88 88),Z3301,Z3301⟩⟩,⟨⟨Z671,(R Z4476 u36 36),Z671,Z671⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5404 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6441 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3578,(R Z7242 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u82 Z929 82),Z4616,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1962 37),(R (R Z5568 u56 56) u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2932 121),Z6618,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3816,Z7383,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R (R Z7583 u21 21) u85 85) u94 94),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,(R (R Z4660 u56 56) u112 112),Z989,Z989⟩,⟨(R u121 Z2102 121),(R Z5636 u112 112),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4200,(R Z7721 u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),Z5088,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R Z5813 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3206 u94 94),Z6860,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z554 91),Z4364,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1521,(R Z5215 u112 112),Z1521,Z1521⟩,⟨(R u52 Z2544 52),(R Z6192 u94 94),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3351,Z7142,Z3351,Z3351⟩⟩,⟨⟨Z742,Z4524,Z742,Z742⟩,⟨(R Z1788 u36 36),(R Z5447 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,(R Z6484 u88 88),Z2796,Z2796⟩,⟨Z3642,Z7282,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R (R Z7604 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z1154,Z4702,Z1154,Z1154⟩,⟨(R u108 Z2145 108),(R Z5702 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6756,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4256,Z7757,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1398 27),Z5114,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),(R Z5871 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3247,Z7045,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z596 80),Z4410,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1580 91),Z5316,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),(R Z6250 u94 94),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3417,Z7172,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z804 80),(R Z4556 u36 36),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u108 Z1859 108),(R Z5471 u36 36),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2830 u56 56),Z6546,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3708,(R Z7335 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4108 u56 56),(R Z7643 u88 88),(R u1 Z90 1)⟩,⟨Z1203,(R Z4911 u36 36),Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R Z5739 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3123 57),(R (R Z6808 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z472,Z4294,Z7789,Z472⟩,⟨(R u91 Z1430 91),(R Z5144 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z5998,Z2389,Z2389⟩,⟨Z3276,(R (R (R Z7095 u21 21) u85 85) u88 88),Z3276,Z3276⟩⟩,⟨⟨(R Z644 u5 5),Z4452,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1627 u16 16),(R Z5376 u36 36),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6410 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3546,(R (R Z7224 u21 21) u85 85),Z3546,Z3546⟩⟩,⟨⟨(R u82 Z913 82),Z4590,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1903 101),(R Z5503 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6590,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3760,Z7361,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R Z7675 u88 88),(R u65 Z130 65)⟩,⟨Z1307,(R (R Z5038 u56 56) u112 112),Z1307,Z1307⟩,⟨(R u108 Z2263 108),(R (R Z5772 u36 36) u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3175,(R Z6833 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z506,Z4328,Z7835,Z506⟩,⟨Z1505,(R Z5176 u112 112),Z1505,Z1505⟩,⟨(R (R Z2433 u103 103) u112 112),Z6137,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R Z3311 u112 112),(R Z7116 u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4486 u112 112),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5414 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6446 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3595,Z7252,Z3595,Z3595⟩⟩,⟨⟨(R u82 Z933 82),(R Z4624 u112 112),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 Z1972 37),Z5578,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z6624,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3823,Z7389,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R (R Z7588 u21 21) u85 85),(R u65 Z22 65)⟩,⟨(R u52 Z1008 52),(R Z4668 u112 112),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2117,(R Z5649 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2975 121),Z6739,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4222,Z7735,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5092 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R (R Z5847 u56 56) u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3210 u94 94),Z6871,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z560,Z4378,Z560,Z560⟩,⟨Z1526,(R Z5237 u36 36),Z1526,Z1526⟩,⟨(R Z2566 u18 18),Z6204,(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3372,Z7147,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z751 80),Z4532,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1812 u103 103),Z5455,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2800,(R Z6497 u94 94),Z2800,Z2800⟩,⟨Z3651,Z7290,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R (R Z7610 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1158,(R Z4712 u56 56),Z1158,Z1158⟩,⟨(R u108 Z2154 108),(R (R Z5713 u36 36) u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6762,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4266,Z7762,(R u1 Z411 1)⟩,⟨(R u27 Z1402 27),(R Z5120 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,Z5961,Z2361,Z2361⟩,⟨Z3258,Z7051,Z3258,Z3258⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4420,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1590 91),(R Z5323 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2633,Z6261,Z2633,Z2633⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4564 u36 36) u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1879 37),Z5479,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,Z6552,Z2839,Z2839⟩,⟨Z3718,(R Z7343 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R Z7649 u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4959 u112 112),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2200 108),(R Z5749 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3138 121),(R (R Z6813 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z481,Z4302,Z7796,Z481⟩,⟨(R Z1469 u21 21),(R Z5151 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨(R Z3288 u56 56),(R (R Z7099 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z654,Z4460,Z654,Z654⟩,⟨(R u80 Z1642 80),(R Z5380 u36 36),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 Z2703 37),(R (R Z6417 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,(R Z7229 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u82 Z920 82),Z4600,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1934 101),Z5507,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6596,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3783,Z7367,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4172,(R Z7681 u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1347 82),(R Z5069 u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5776 u36 36),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3181,Z6843,Z3181,Z3181⟩⟩,⟨⟨Z510,Z4338,Z7847,Z510⟩,⟨Z1509,Z5180,Z1509,Z1509⟩,⟨Z2443,Z6148,Z2443,Z2443⟩,⟨(R Z3315 u112 112),(R Z7123 u94 94),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4500 u56 56),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1750,Z5426,Z1750,Z1750⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6456 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3613,Z7257,Z3613,Z3613⟩⟩,⟨⟨(R u27 Z941 27),(R Z4636 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5594 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z6655,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3835,(R (R (R Z7568 u21 21) u85 85) u88 88),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R (R Z7594 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1095,(R Z4680 u56 56),Z1095,Z1095⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨(R u121 Z2979 121),Z6746,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4236,Z7740,(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),(R Z5098 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,(R Z5851 u112 112),Z2325,Z2325⟩,⟨Z3232,Z6876,Z3232,Z3232⟩⟩,⟨⟨(R Z586 u16 16),Z4386,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1559 27),(R Z5261 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,Z6216,Z2584,Z2584⟩,⟨Z3378,Z7158,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z755 80),(R Z4540 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1845,Z5461,Z1845,Z1845⟩,⟨Z2804,(R Z6513 u94 94),Z2804,Z2804⟩,⟨Z3670,(R (R Z7324 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R (R Z7621 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z1194,(R Z4720 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2158 108),(R Z5718 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3094 108),(R Z6768 u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4276 u36 36),Z7773,(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),Z5127,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u112 112),(R (R Z5977 u21 21) u85 85),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3263,(R Z7057 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4430 u36 36),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1597 91),Z5337,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),Z6285,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3460,Z7187,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4574 u36 36) u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1890 101),(R Z5488 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2855 u103 103),Z6562,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3743,(R Z7350 u94 94),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R Z7655 u88 88),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4981 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,(R (R Z5754 u36 36) u112 112),Z2209,Z2209⟩,⟨(R u121 Z3149 121),(R Z6819 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z492,Z4310,Z7807,Z492⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5156 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2407,(R Z6122 u88 88),Z2407,Z2407⟩,⟨Z3294,(R (R Z7105 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z666,Z4468,Z666,Z666⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5399 u56 56) u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z6426 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3572,(R Z7235 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u82 Z925 82),(R Z4608 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1957 u70 70),(R Z5545 u36 36),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u57 Z2924 57),Z6608,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3810,Z7372,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4180,(R Z7694 u94 94),(R u72 Z172 72)⟩,⟨(R u27 Z1362 27),(R Z5078 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5782 u36 36),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3186,Z6848,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z520 27),Z4348,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1513,(R Z5188 u56 56),Z1513,Z1513⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6181 u21 21) u85 85),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3321,Z7131,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z701 80),Z4508,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1759,(R Z5433 u36 36),Z1759,Z1759⟩,⟨Z2786,(R Z6461 u88 88),Z2786,Z2786⟩,⟨Z3619,Z7264,Z3619,Z3619⟩⟩,⟨⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5606,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z6679,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3858,(R (R (R Z7573 u21 21) u85 85) u88 88),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R (R (R Z7579 u21 21) u85 85) u94 94),(R u1 Z7 1)⟩,⟨(R u91 Z980 91),(R Z4654 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),(R Z5616 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2952 57),Z6702,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z185 72),Z4190,(R Z7704 u94 94),(R u72 Z185 72)⟩,⟨(R u27 Z1377 27),(R Z5084 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),(R Z5788 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3198,Z6855,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z544 91),Z4358,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,Z5209,Z1518,Z1518⟩,⟨(R u121 Z2529 121),(R Z6187 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3337,Z7137,Z3337,Z3337⟩⟩,⟨⟨Z735,Z4518,Z735,Z735⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨Z2793,(R Z6473 u88 88),Z2793,Z2793⟩,⟨Z3637,Z7271,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4052,(R (R Z7600 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4696 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R Z2141 u44 44),(R Z5691 u112 112),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6753 u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4250,Z7747,(R Z352 u103 103)⟩,⟨(R u27 Z1395 27),(R Z5105 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,(R Z5863 u56 56),Z2342,Z2342⟩,⟨Z3240,(R Z7041 u88 88),Z3240,Z3240⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4404,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1570 27),(R (R Z5294 u56 56) u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z6245 u88 88),Z2594,Z2594⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩,⟨⟨Z765,Z4550,Z765,Z765⟩,⟨(R u108 Z1853 108),(R Z5468 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2824,Z6536,Z2824,Z2824⟩,⟨Z3694,(R (R Z7332 u88 88) u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4102,(R (R Z7630 u21 21) u85 85),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1199 u88 88),Z4730,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,(R Z5735 u112 112),Z2170,Z2170⟩,⟨(R u57 Z3112 57),Z6776,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z459,(R Z4288 u112 112),Z7785,Z459⟩,⟨(R u91 Z1427 91),Z5136,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z5993,Z2382,Z2382⟩,⟨Z3270,Z7065,Z3270,Z3270⟩⟩,⟨⟨(R Z640 u5 5),(R Z4444 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1617,Z5370,Z1617,Z1617⟩,⟨(R u52 Z2656 52),(R (R (R Z6405 u21 21) u85 85) u94 94),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3539,(R (R Z7219 u21 21) u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4584 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1899 101),(R Z5493 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2888,Z6577,Z2888,Z2888⟩,⟨Z3752,Z7357,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R Z7664 u88 88),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5014 u36 36) u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z5769 u36 36) u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3172,(R Z6826 u88 88),Z3172,Z3172⟩⟩,⟨⟨Z501,Z4322,Z7816,Z501⟩,⟨Z1502,(R Z5172 u112 112),Z1502,Z1502⟩,⟨(R (R Z2429 u103 103) u112 112),Z6132,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3303,(R Z7112 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u6 Z676 6),Z4478,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5408 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2748 u85 85),(R (R Z6442 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3579,Z7248,Z3579,Z3579⟩⟩,⟨⟨(R u82 Z930 82),Z4618,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1969 37),(R Z5570 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2933 121),Z6621,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3817,Z7385,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R (R (R Z7585 u21 21) u85 85) u94 94),(R u65 Z19 65)⟩,⟨Z995,(R Z4662 u112 112),Z995,Z995⟩,⟨(R u121 Z2106 121),(R Z5639 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),(R Z6736 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4212,(R Z7724 u94 94),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),Z5089,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R (R Z5819 u56 56) u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3207 u94 94),Z6861,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z555 91),Z4366,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1522,(R Z5218 u56 56),Z1522,Z1522⟩,⟨(R u52 Z2552 52),Z6197,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3352,Z7143,Z3352,Z3352⟩⟩,⟨⟨(R Z745 u16 16),(R Z4526 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1789 u36 36),(R Z5450 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2797,(R Z6486 u88 88),Z2797,Z2797⟩,⟨Z3644,Z7284,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4072,(R (R Z7606 u21 21) u85 85),Z35⟩,⟨Z1155,Z4704,Z1155,Z1155⟩,⟨(R u108 Z2147 108),(R Z5703 u56 56),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6758,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4258,Z7758,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1399 27),Z5115,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z5874,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3251,Z7047,Z3251,Z3251⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4412,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1584 91),(R Z5317 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2601 52),Z6253,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3432,(R Z7176 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4558 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u108 Z1862 108),(R Z5472 u36 36),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2831 u56 56),Z6549,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3713,(R Z7337 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4110,(R Z7644 u88 88),(R u1 Z91 1)⟩,⟨Z1206,(R Z4914 u112 112),Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R Z5743 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z6809 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z475,Z4296,Z7790,Z475⟩,⟨Z1446,Z5146,Z1446,Z1446⟩,⟨Z2392,Z6005,Z2392,Z2392⟩,⟨Z3277,(R (R (R Z7096 u21 21) u85 85) u94 94),Z3277,Z3277⟩⟩,⟨⟨Z647,(R Z4454 u56 56),Z647,Z647⟩,⟨Z1628,(R Z5377 u36 36),Z1628,Z1628⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z6413 u21 21) u85 85),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3548,(R (R Z7225 u21 21) u85 85),Z3548,Z3548⟩⟩,⟨⟨(R u82 Z914 82),Z4592,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5504 u56 56),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6592,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3762,Z7362,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z139,Z4160,(R Z7676 u88 88),Z139⟩,⟨(R Z1329 u18 18),(R Z5040 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2264 108),(R (R Z5773 u36 36) u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3178,Z6839,Z3178,Z3178⟩⟩,⟨⟨Z507,(R Z4332 u36 36),Z7836,Z507⟩,⟨Z1506,(R Z5177 u112 112),Z1506,Z1506⟩,⟨(R Z2434 u103 103),Z6138,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3312,(R Z7118 u94 94),Z3312,Z3312⟩⟩,⟨⟨(R u6 Z680 6),(R Z4488 u112 112),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5415,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6449 u88 88) u94 94),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3596,Z7254,Z3596,Z3596⟩⟩,⟨⟨(R u82 Z934 82),Z4630,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 Z1973 37),Z5587,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z6626,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3824,Z7390,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R (R Z7589 u21 21) u85 85),(R u65 Z23 65)⟩,⟨(R u82 Z1018 82),(R Z4670 u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2122,(R Z5656 u112 112),Z2122,Z2122⟩,⟨(R u121 Z2976 121),Z6740,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4224,Z7736,(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u91 Z1385 91),Z5093,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),(R (R Z5848 u56 56) u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,Z6872,Z3211,Z3211⟩⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨Z1553,(R Z5243 u56 56),Z1553,Z1553⟩,⟨Z2573,Z6209,Z2573,Z2573⟩,⟨Z3373,Z7149,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z752 80),Z4534,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1813 u103 103),(R Z5457 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2801,(R Z6498 u94 94),Z2801,Z2801⟩,⟨Z3661,(R (R (R Z7320 u21 21) u85 85) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4082 u36 36),(R (R Z7611 u21 21) u85 85),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1170 u21 21),(R Z4714 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),(R Z5714 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3052,Z6763,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z417 1),Z4270,Z7766,(R u1 Z417 1)⟩,⟨(R u27 Z1403 27),(R Z5123 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,Z5962,Z2365,Z2365⟩,⟨Z3259,Z7052,Z3259,Z3259⟩⟩,⟨⟨Z605,Z4424,Z605,Z605⟩,⟨(R u91 Z1591 91),(R Z5333 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z6262,Z2639,Z2639⟩,⟨Z3439,Z7180,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4568 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1880 37),(R Z5481 u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,Z6558,Z2841,Z2841⟩,⟨Z3719,(R Z7344 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4118,(R Z7650 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4962 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2201 108),Z5750,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3142 121),(R (R Z6815 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z484,Z4304,Z7803,Z484⟩,⟨Z1470,(R (R Z5153 u36 36) u56 56),Z1470,Z1470⟩,⟨Z2403,(R (R Z6117 u21 21) u85 85),Z2403,Z2403⟩,⟨(R Z3290 u56 56),(R (R Z7101 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z660,Z4462,Z660,Z660⟩,⟨(R u80 Z1651 80),(R Z5381 u36 36),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2712 37),(R (R Z6418 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3564,(R Z7230 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u82 Z921 82),Z4602,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1936 101),Z5508,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2915 57),Z6600,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3799,Z7368,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4174 u56 56),(R Z7685 u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1348 82),Z5072,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5778 u36 36),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3182,Z6845,Z3182,Z3182⟩⟩,⟨⟨Z511,Z4340,Z7848,Z511⟩,⟨Z1510,(R Z5183 u56 56),Z1510,Z1510⟩,⟨Z2449,Z6158,Z2449,Z2449⟩,⟨(R Z3316 u112 112),(R Z7126 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨Z1752,(R Z5427 u56 56),Z1752,Z1752⟩,⟨Z2781,(R Z6457 u88 88),Z2781,Z2781⟩,⟨Z3614,Z7260,Z3614,Z3614⟩⟩,⟨⟨(R u27 Z945 27),Z4638,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5596,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z6662,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3837,(R (R (R Z7569 u21 21) u85 85) u88 88),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R (R Z7595 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R u6 Z1109 6),Z4684,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z2136,(R (R Z5668 u36 36) u56 56),Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z6747,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4242,Z7742,(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z5099,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z5852 u112 112),Z2329,Z2329⟩,⟨Z3233,Z6877,Z3233,Z3233⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4388,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1560 27),(R Z5264 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2585 82),Z6222,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3380,Z7160,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z757 80),Z4542,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u108 Z1846 108),Z5462,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2805,(R Z6528 u94 94),Z2805,Z2805⟩,⟨Z3689,(R (R Z7326 u21 21) u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4092,(R (R Z7622 u21 21) u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4722,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2159 108),(R Z5721 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3097 108),Z6769,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z443 65),Z4278,Z7774,(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),(R Z5128 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u112 112),(R (R Z5978 u21 21) u85 85),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4432 u36 36),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1598 91),Z5339,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),Z6289,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3462,(R (R (R Z7215 u21 21) u85 85) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4576 u36 36) u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1891 101),(R Z5489 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2856 u103 103),Z6564,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3746,(R Z7351 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R Z7657 u88 88),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4988,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,(R (R Z5757 u36 36) u56 56),Z2222,Z2222⟩,⟨(R u121 Z3150 121),(R Z6820 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z495,Z4312,Z7809,Z495⟩,⟨(R Z1496 u94 94),(R Z5161 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2420,(R Z6128 u94 94),Z2420,Z2420⟩,⟨Z3295,(R (R Z7106 u21 21) u85 85),Z3295,Z3295⟩⟩,⟨⟨Z668,Z4470,Z668,Z668⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5400 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6429 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3574,(R Z7236 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u82 Z926 82),Z4610,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u37 Z1959 37),(R Z5546 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2925 57),Z6609,(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3811,Z7374,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4182,(R Z7695 u94 94),(R u72 Z173 72)⟩,⟨(R u27 Z1365 27),Z5079,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z5783 u36 36) u56 56),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3187,Z6850,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z522 27),Z4350,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1514,(R Z5189 u56 56),Z1514,Z1514⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6182 u21 21) u85 85),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3322,Z7132,Z3322,Z3322⟩⟩,⟨⟨Z704,Z4510,Z704,Z704⟩,⟨Z1760,Z5434,Z1760,Z1760⟩,⟨Z2788,(R Z6464 u88 88),Z2788,Z2788⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨(R u91 Z971 91),Z4646,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u72 Z2053 72),(R Z5608 u36 36),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 Z2948 57),Z6680,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3859,(R (R (R Z7575 u21 21) u85 85) u88 88),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R (R (R Z7580 u21 21) u85 85) u94 94),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),(R Z4656 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2096 121),(R Z5621 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),Z6704,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z186 72),Z4194,(R Z7718 u94 94),(R u72 Z186 72)⟩,⟨(R u91 Z1378 91),Z5085,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R (R Z5798 u56 56) u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3201,Z6857,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z548 91),Z4360,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨Z2537,(R Z6189 u94 94),Z2537,Z2537⟩,⟨Z3339,Z7139,Z3339,Z3339⟩⟩,⟨⟨Z738,Z4520,Z738,Z738⟩,⟨(R Z1786 u36 36),Z5443,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2794,(R Z6474 u88 88),Z2794,Z2794⟩,⟨Z3639,Z7278,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R (R Z7602 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1145 u70 70) u85 85) u88 88) u94 94),Z4698,(R (R (R (R Z1145 u70 70) u85 85) u88 88) u94 94),(R (R (R (R Z1145 u70 70) u85 85) u88 88) u94 94)⟩,⟨(R Z2143 u44 44),(R Z5692 u112 112),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6754,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4252,Z7754,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1396 27),(R Z5108 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,(R Z5869 u56 56),Z2345,Z2345⟩,⟨Z3245,Z7043,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z592 80),(R Z4406 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1571 27),(R Z5296 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2595 52),(R Z6246 u88 88),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3390,Z7166,Z3390,Z3390⟩⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R u108 Z1855 108),(R (R Z5469 u36 36) u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2827 u56 56),Z6538,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3696,(R Z7333 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,Z4104,(R (R Z7633 u88 88) u94 94),Z88⟩,⟨(R Z1200 u85 85),Z4732,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2181,(R Z5736 u112 112),Z2181,Z2181⟩,⟨(R u57 Z3117 57),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z460,Z4290,Z7786,Z460⟩,⟨(R u91 Z1428 91),(R Z5138 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,Z5996,Z2385,Z2385⟩,⟨Z3271,Z7066,Z3271,Z3271⟩⟩,⟨⟨(R Z642 u5 5),Z4446,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1621,Z5372,Z1621,Z1621⟩,⟨(R u52 Z2662 52),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3540,(R (R Z7221 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R u82 Z910 82),(R Z4586 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 Z1901 101),Z5494,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2893,Z6580,Z2893,Z2893⟩,⟨Z3756,Z7359,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4150 u36 36),(R Z7665 u88 88),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5017 u36 36) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R (R (R Z5770 u36 36) u56 56) u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3173,(R Z6829 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z503,Z4324,Z7817,Z503⟩,⟨Z1503,(R (R Z5174 u56 56) u112 112),Z1503,Z1503⟩,⟨(R (R Z2430 u103 103) u112 112),Z6134,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3305,(R Z7113 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z677,Z4482,Z677,Z677⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5412 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R (R Z6443 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3589,Z7249,Z3589,Z3589⟩⟩,⟨⟨(R u82 Z931 82),Z4620,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1970 37),(R Z5571 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2934 121),Z6622,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3818,Z7386,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R (R Z7586 u21 21) u85 85) u94 94),(R u65 Z20 65)⟩,⟨(R u52 Z999 52),(R Z4664 u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2109 121),(R Z5647 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z6737 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z4214 u36 36),(R Z7725 u94 94),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z5090,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R (R Z5839 u56 56) u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3208 u94 94),Z6862,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u91 Z557 91),Z4368,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1523,Z5220,Z1523,Z1523⟩,⟨(R u52 Z2553 52),Z6201,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3353,Z7144,Z3353,Z3353⟩⟩,⟨⟨(R Z747 u16 16),(R Z4528 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1791,Z5452,Z1791,Z1791⟩,⟨Z2798,(R Z6494 u94 94),Z2798,Z2798⟩,⟨Z3645,Z7285,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4076,(R (R Z7607 u21 21) u85 85),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1156,Z4708,Z1156,Z1156⟩,⟨Z2148,(R Z5708 u36 36),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6759,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4262,Z7760,(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u27 Z1400 27),Z5116,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z5923,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3252,Z7048,Z3252,Z3252⟩⟩,⟨⟨(R u80 Z602 80),Z4414,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1585 91),(R Z5320 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2604 52),Z6255,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3433,(R Z7177 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z806 80),(R Z4560 u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1867 u116 116),(R Z5474 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2834,Z6550,Z2834,Z2834⟩,⟨Z3715,(R Z7340 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4112,(R Z7646 u88 88),(R u1 Z92 1)⟩,⟨Z1212,(R Z4917 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2197 108),(R Z5747 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),(R (R Z6810 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z478,(R Z4298 u56 56),Z7794,Z478⟩,⟨Z1447,(R Z5148 u36 36),Z1447,Z1447⟩,⟨Z2395,Z6009,Z2395,Z2395⟩,⟨Z3280,(R (R Z7097 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z650,(R Z4456 u56 56),Z650,Z650⟩,⟨(R Z1629 u16 16),(R (R Z5378 u36 36) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R Z6414 u21 21) u85 85),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3550,(R (R Z7227 u88 88) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u82 Z916 82),(R Z4594 u112 112),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u101 Z1932 101),(R Z5505 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2909 u88 88),Z6593,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3763,Z7364,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4162 u112 112),(R Z7679 u88 88),Z141⟩,⟨Z1330,Z5065,Z1330,Z1330⟩,⟨(R u108 Z2265 108),(R Z5774 u36 36),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3179,Z6840,Z3179,Z3179⟩⟩,⟨⟨Z508,Z4334,Z7841,Z508⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨Z2437,Z6139,Z2437,Z2437⟩,⟨(R Z3313 u112 112),(R Z7119 u94 94),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z681,Z4496,Z681,Z681⟩,⟨(R (R Z1735 u36 36) u38 38),Z5417,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6450 u88 88) u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3602,Z7255,Z3602,Z3602⟩⟩,⟨⟨(R u82 Z935 82),Z4632,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 Z1974 37),(R Z5588 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z6628,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3830,Z7391,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R (R Z7591 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R u82 Z1029 82),(R Z4672 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2126,(R Z5659 u56 56),Z2126,Z2126⟩,⟨(R u121 Z2977 121),Z6743,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z300,(R Z4226 u112 112),Z7738,Z300⟩,⟨(R u91 Z1387 91),(R Z5095 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),(R (R Z5849 u56 56) u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3219,Z6873,Z3219,Z3219⟩⟩,⟨⟨Z567,(R Z4382 u36 36),Z567,Z567⟩,⟨(R u27 Z1554 27),(R Z5251 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2574 82),Z6210,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z753 80),Z4536,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1814 u103 103),Z5459,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2802,(R Z6509 u94 94),Z2802,Z2802⟩,⟨Z3663,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4084 u36 36),(R (R Z7618 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1174 u21 21),(R Z4716 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2156 108),(R Z5715 u36 36),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3075 u44 44),(R (R Z6766 u21 21) u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4272,Z7770,(R u65 Z434 65)⟩,⟨(R u27 Z1404 27),Z5124,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z5963,Z2374,Z2374⟩,⟨Z3260,(R (R Z7055 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u108 Z606 108),Z4426,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1592 91),Z5335,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),Z6269,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3441,Z7182,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4570 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1885 37),(R Z5484 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2850,Z6560,Z2850,Z2850⟩,⟨Z3722,(R Z7347 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4120,(R Z7652 u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4964,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),Z5751,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),(R (R Z6816 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z488,Z4306,Z7805,Z488⟩,⟨Z1489,(R Z5154 u36 36),Z1489,Z1489⟩,⟨Z2404,(R (R Z6118 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3291,(R (R Z7102 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z663,Z4464,Z663,Z663⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5383 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u37 Z2714 37),(R (R Z6419 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3569,(R Z7232 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u82 Z922 82),Z4604,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1937 101),(R Z5535 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),Z6605,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3805,Z7369,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4176 u56 56),(R Z7688 u94 94),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1353 82),Z5073,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z5779 u36 36) u56 56),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3183,Z6846,Z3183,Z3183⟩⟩,⟨⟨Z512,(R Z4342 u112 112),Z512,Z512⟩,⟨Z1511,Z5184,Z1511,Z1511⟩,⟨(R (R Z2457 u16 16) u44 44),Z6162,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R u6 Z691 6),Z4504,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨Z2783,(R Z6458 u88 88),Z2783,Z2783⟩,⟨Z3615,Z7262,Z3615,Z3615⟩⟩,⟨⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5601 u112 112),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z6677,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3841,(R (R (R Z7570 u21 21) u85 85) u88 88),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R (R Z7596 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z1110,Z4686,Z1110,Z1110⟩,⟨(R Z2138 u44 44),(R Z5670 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2981 121),Z6748,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4244,Z7743,(R u72 Z331 72)⟩,⟨(R u91 Z1391 91),Z5100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,(R Z5853 u56 56),Z2335,Z2335⟩,⟨Z3234,Z6882,Z3234,Z3234⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4390,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1564 27),(R (R Z5270 u36 36) u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2586 82),Z6229,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3382,Z7161,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z758 80),Z4544,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1848,Z5463,Z1848,Z1848⟩,⟨Z2806,Z6533,Z2806,Z2806⟩,⟨Z3690,(R (R Z7327 u21 21) u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4094 u112 112),(R (R Z7624 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4724,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2160,(R Z5732 u112 112),Z2160,Z2160⟩,⟨(R Z3100 u116 116),Z6770,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4280,Z7775,(R u65 Z447 65)⟩,⟨(R u91 Z1424 91),(R Z5131 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u112 112),(R Z5985 u94 94),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3265,Z7059,Z3265,Z3265⟩⟩,⟨⟨(R u108 Z611 108),Z4436,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1603,(R Z5363 u36 36),Z1603,Z1603⟩,⟨Z2646,(R (R (R Z6401 u21 21) u85 85) u88 88),Z2646,Z2646⟩,⟨Z3463,(R (R (R Z7216 u21 21) u85 85) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4578 u36 36),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1892 101),(R (R Z5490 u56 56) u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2857 u103 103),Z6570,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3747,Z7353,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R Z7658 u88 88),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5002 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),(R Z5759 u36 36),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3155,(R Z6821 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z497,Z4314,Z7810,Z497⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5165 u112 112),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2421,Z6129,Z2421,Z2421⟩,⟨Z3297,(R Z7108 u88 88),Z3297,Z3297⟩⟩,⟨⟨Z669,Z4472,Z669,Z669⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5401 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z6430 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3575,(R Z7238 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u82 Z927 82),Z4612,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1960 37),(R Z5548 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),Z6610,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3813,Z7375,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4184,(R Z7699 u94 94),(R u72 Z174 72)⟩,⟨(R u27 Z1367 27),(R Z5081 u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,(R (R Z5784 u36 36) u56 56),Z2276,Z2276⟩,⟨Z3192,Z6851,Z3192,Z3192⟩⟩,⟨⟨(R u27 Z524 27),Z4352,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1515,Z5190,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z6184 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3326,Z7134,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z710 80),Z4512,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1761,(R Z5436 u112 112),Z1761,Z1761⟩,⟨Z2790,(R Z6469 u88 88),Z2790,Z2790⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩,⟨⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u72 Z2056 72),(R (R Z5610 u36 36) u112 112),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2949 57),Z6682,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3860,(R (R (R Z7576 u21 21) u85 85) u88 88),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39995 ok39995)
