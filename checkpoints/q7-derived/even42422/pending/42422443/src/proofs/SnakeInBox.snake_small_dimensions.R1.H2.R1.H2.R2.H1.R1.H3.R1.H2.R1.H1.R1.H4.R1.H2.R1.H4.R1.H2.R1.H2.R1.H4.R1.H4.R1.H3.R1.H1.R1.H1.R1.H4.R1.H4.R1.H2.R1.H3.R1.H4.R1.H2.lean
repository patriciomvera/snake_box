import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s47825 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178785) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 954870335466537012) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100905971885) (lf 9371783751342576058408) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510223393) (lf 1071971072536854608) (lf 6510223393) (lf 6510223393))) (node (node (lf 106507) (lf 3260747) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 1135039060579942512) (lf 3288702989) (lf 3288702989)) (node (lf 1630403) (lf 8412580091001303466042) (lf 1630403) (lf 1630403)) (node (lf 7181475885) (lf 7231844329804901122060) (lf 7181475885) (lf 7181475885))) (node (node (lf 5704687635) (lf 3416479) (lf 5704687635) (lf 5704687635)) (node (lf 106114751783057) (lf 900822189719748666) (lf 106114751783057) (lf 106114751783057)) (node (lf 876635) (lf 720652909616037900) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 8781532969282489057306) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 878294296917508126) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 8855211860285916020764) (lf 4362543145) (lf 4362543145)) (node (lf 1745107) (lf 1112519960179884058) (lf 1745107) (lf 1745107)) (lf 16980598973))) (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 6778363945) (lf 107214866939962) (lf 6778363945) (lf 6778363945)) (node (lf 8523341883) (lf 810742497369554988) (lf 8523341883) (lf 8523341883)) (node (lf 958565) (lf 7231763262812585050120) (lf 958565) (lf 958565))) (node (node (lf 9961593097067773902854) (lf 3211615) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026184060967) (lf 810733704497758236) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 9372081006510169096264) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 7674737324360576057356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429659287) (lf 107212988088350) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 1080981567977685078) (lf 1466419) (lf 1466419)) (node (lf 1679557) (lf 891789700019830796) (lf 1679557) (lf 1679557)) (node (lf 8389599349) (lf 7674737335355692335136) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214846491) (lf 878300894658461736) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051482) (lf 963856088607408156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14430052505) (lf 1112503467907874848) (lf 14430052505) (lf 14430052505)) (lf 17047716080))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 1080973869248479243) (lf 15503581351) (lf 15503581351)) (node (lf 35738356260897) (lf 900814491527741484) (lf 35738356260897) (lf 35738356260897)) (node (lf 131407143297191) (lf 8781370829800298774536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 114908697059469) (lf 3260781) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403519221903) (lf 1134993977180651550) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535120453641) (lf 720650710592782344) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 6936768483318561112078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 13087408248) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098981675520925874) (lf 6346436649659320827928) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027448463) (lf 1112485874513608718) (lf 14027448463) (lf 14027448463)) (node (lf 991351) (lf 7674737350748855124028) (lf 991351) (lf 991351))) (node (node (lf 87421577519247) (lf 878297596391964716) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 8855211861385427648542) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698569883) (lf 1112503468981616688) (lf 14698569883) (lf 14698569883)) (lf 3227913))) (node (node (node (lf 1188989886728839174) (lf 3260741) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11879653513) (lf 131948912312331) (lf 11879653513) (lf 11879653513)) (node (lf 106115557171361) (lf 8412526041208705155118) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956832010408) (lf 5682236762817187397644) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 114910844690577) (lf 3539315) (lf 114910844690577) (lf 114910844690577)) (node (lf 62125695672361) (lf 94567664648236) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027399365) (lf 891811141637423112) (lf 14027399365) (lf 14027399365)) (node (lf 16175194289) (lf 6936696432321592819738) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776339) (lf 107212585238552) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023609) (lf 7895918118056491204636) (lf 2023609) (lf 2023609)) (node (lf 8855378520966094717072) (lf 720660606197432346) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523833403)) (node (node (lf 53330676293661) (lf 1144021519279570988) (lf 53330676293661) (lf 53330676293661)) (node (lf 95509714830349899516968988) (lf 6641602578033813061672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523620443) (lf 891820490371940420) (lf 8523620443) (lf 8523620443)) (lf 3178773)))) (node (node (node (node (lf 286731) (lf 3326241) (lf 286731) (lf 286731)) (node (lf 864779649745617040) (lf 1080971125033140276) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9298023808194401697964) (lf 9371810772940340330536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6778806307) (lf 5682227753418909384712) (lf 6778806307) (lf 6778806307))) (node (node (lf 147336437276682) (lf 3211601) (lf 147336437276682) (lf 147336437276682)) (node (lf 3288702989) (lf 702645114417414168) (lf 3288702989) (lf 3288702989)) (node (lf 55531042054213) (lf 9371846814931498893376) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389533741) (lf 6936768482219049484300) (lf 8389533741) (lf 8389533741))) (node (node (lf 5704687645) (lf 3383707) (lf 5704687645) (lf 5704687645)) (node (lf 132503030833321) (lf 105562780729408) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794253) (lf 792710503654096908) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 6936768493214165762080) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638235) (lf 900827138461597726) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 7896017197248293535772) (lf 8120639529) (lf 8120639529)) (node (lf 2007253) (lf 1112492472791433248) (lf 2007253) (lf 2007253)) (lf 16980549821))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726691362) (lf 107215269396544) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 12953575611) (lf 810742498980167724) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370116) (lf 5903651732698609958920) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 85771571429404) (lf 61026049777679) (lf 61026049777679)) (node (lf 98531217785703672605851654) (lf 1135039055815114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567834702) (lf 6493947546356924235790) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429708439) (lf 107214061830190) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 9664659552) (lf 417811) (lf 417811)) (node (lf 5436465223) (lf 936825696293617676) (lf 5436465223) (lf 5436465223)) (node (lf 8389566565) (lf 7305757426680649449520) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228128799) (lf 878307491728326696) (lf 4228128799) (lf 4228128799)) (node (lf 12819341499) (lf 9372026939125384740892) (lf 12819341499) (lf 12819341499)) (node (lf 14363033752) (lf 846775148047990832) (lf 14363033752) (lf 14363033752)) (lf 17047617728))) (node (node (node (lf 10134610055) (lf 3277117) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 1135017070347386952) (lf 2751782921) (lf 2751782921)) (node (lf 11806208975238779568176) (lf 963864884700430380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023721) (lf 7674638242969750470664) (lf 15504023721) (lf 15504023721))) (node (node (lf 97317584773263) (lf 3211631) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040583343) (lf 837761899331797032) (lf 16040583343) (lf 16040583343)) (node (lf 1477224663142154248) (lf 792708304630841352) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8855513644349823500462) (lf 8781442890692871716878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278472) (lf 878287699444989976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 8412490000317058220056) (lf 516153) (lf 516153)) (node (lf 1071971074416623758) (lf 882783600276701198) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2089207) (lf 8781541999571487998020) (lf 2089207) (lf 2089207))) (node (node (lf 855771900802187414) (lf 878307491996762156) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977645) (lf 810734800788160542) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980336797) (lf 882808893070671932) (lf 16980336797) (lf 16980336797)) (lf 3178765))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550791341) (lf 138551552344160) (lf 12550791341) (lf 12550791341)) (node (lf 12953559201) (lf 864790090944610356) (lf 12953559201) (lf 12953559201)) (node (lf 876643) (lf 7231763265011608305676) (lf 876643) (lf 876643))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494649641645491191848) (lf 864786795630952494) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13490495625) (lf 936847137911209992) (lf 13490495625) (lf 13490495625)) (node (lf 1974481) (lf 8781370839695903424538) (lf 1974481) (lf 1974481))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 9371657643955939688476) (lf 1564839) (lf 1564839)) (node (lf 5839167571) (lf 806241100657721370) (lf 5839167571) (lf 5839167571)) (lf 16980599003)) (node (node (lf 10625756967207516225564) (lf 954870335063883822) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665309) (lf 8855211866882985787432) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510272543) (lf 936856486645727300) (lf 6510272543) (lf 6510272543)) (lf 3293461)))) (node (node (node (node (lf 9518817198302440800262) (lf 3260709) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 811043) (lf 878307492936286266) (lf 811043) (lf 811043)) (node (lf 9298023808193998979228) (lf 1080956277599633448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789603) (lf 7231754255613330292744) (lf 15369789603) (lf 15369789603))) (node (node (lf 95117487743109) (lf 3342673) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009357) (lf 963853892805378072) (lf 4094009357) (lf 4094009357)) (node (lf 1459221260487139394) (lf 9372026958916594040896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441600843820) (lf 8781442889593360089100) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 1243039680132513810) (lf 3539327) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 1925327) (lf 846753699786547212) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 8781442900588476366880) (lf 2056419) (lf 2056419))) (node (node (lf 12684861595) (lf 1026927928028200990) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 8855247889082935050268) (lf 12416622745) (lf 12416622745)) (node (lf 5839151175) (lf 1112496870838009888) (lf 5839151175) (lf 5839151175)) (lf 17114816751))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 107215269593152) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 7379535393577343860780) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 7305604282303086018568) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 783713206245908614) (lf 3359079) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702695) (lf 774706006990356510) (lf 11879702695) (lf 11879702695)) (node (lf 8486466157489772093634) (lf 806221308240166920) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110621361578709332299202606) (lf 7674539167076483022862) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214797335) (lf 109960827043851) (lf 2214797335) (lf 2214797335)) (node (lf 1466515) (lf 131951059992688) (lf 1466515) (lf 1466515)) (node (lf 647239) (lf 1112519959240359948) (lf 647239) (lf 647239)) (node (lf 112434676557187076642734132) (lf 7674728336952530599984) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 4228112411) (lf 1026927928699289640) (lf 4228112411) (lf 4228112411)) (node (lf 12819325083) (lf 9297915704756752678942) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 882802291974373424) (lf 1794139) (lf 1794139)) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 3825541129) (lf 116561319755860) (lf 3825541129) (lf 3825541129)) (node (lf 11806208974138999439392) (lf 1080958476085887020) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16175112393) (lf 7674692286165279014920) (lf 16175112393) (lf 16175112393))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 810742500590780460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13490512069) (lf 846751500763291656) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 8781496933888400261134) (lf 1974385) (lf 1974385))) (node (node (lf 85231410240267290920763402) (lf 878297595049787416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516135) (lf 8855301930079440338968) (lf 516135) (lf 516135)) (node (lf 12396716473473078771784) (lf 1112497969141694478) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1693419988264583224)) (node (node (lf 1318945) (lf 107213927219244) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 9371756724247253647390) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980222109) (lf 936852081955274803) (lf 16980222109) (lf 16980222109)) (lf 3293453))) (node (node (node (lf 92919001391241) (lf 3408201) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772115119) (lf 125357412778084) (lf 15772115119) (lf 15772115119)) (node (lf 12953460897) (lf 8855401024664405458996) (lf 12953460897) (lf 12953460897)) (node (lf 16040943843) (lf 5903651734897633214476) (lf 16040943843) (lf 16040943843))) (node (node (lf 221203) (lf 3449251) (lf 221203) (lf 221203)) (node (lf 11216124835161333661736) (lf 864790094165835828) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027399305) (lf 1071955126732570632) (lf 14027399305) (lf 14027399305)) (node (lf 1007733) (lf 7674638252865355120666) (lf 1007733) (lf 1007733))) (node (node (lf 2214830107) (lf 954870333855924252) (lf 2214830107) (lf 2214830107)) (node (lf 2023591) (lf 7084306414808068325404) (lf 2023591) (lf 2023591)) (node (lf 14295916691) (lf 882803943590625306) (lf 14295916691) (lf 14295916691)) (lf 16846119099)) (node (node (lf 88521357631633) (lf 1035935128356700206) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100906021021) (lf 810740298346299432) (lf 139100906021021) (lf 139100906021021)) (node (lf 6107619359) (lf 1071964475467087940) (lf 6107619359) (lf 6107619359)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 3557105699) (lf 1026927929907249210) (lf 3557105699) (lf 3557105699)) (node (lf 4362592287) (lf 6862999537914772619308) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 5682236760618164142088) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 1143997877900525592) (lf 103915728511117) (lf 103915728511117)) (node (lf 7822338331541218279556) (lf 1144024264971386952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574827) (lf 8781496932788888633356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838725143) (lf 107212585435160) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320616) (lf 1080973871396290632) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1053962173398220994) (lf 882782500765073420) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1859763) (lf 8781496943784004911136) (lf 1859763) (lf 1859763))) (node (node (lf 12684861581) (lf 1135014319085289502) (lf 12684861581) (lf 12684861581)) (node (lf 864792845361676440) (lf 864776896805077020) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14430036119) (lf 1112497970349654048) (lf 14430036119) (lf 14430036119)) (lf 17114833137))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 963880284506996808) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 864785692898099244) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 6936696422425988169736) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354310790) (lf 3539303) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524477583) (lf 963857191340261406) (lf 97318524477583) (lf 97318524477583)) (node (lf 8486466157489704943750) (lf 806222407751811080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735727) (lf 7231844330904412749838) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428900450345598984) (lf 125357412974692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499765) (lf 6346382606463792283672) (lf 499765) (lf 499765)) (node (lf 647183) (lf 1112477078420455438) (lf 647183) (lf 647183)) (node (lf 16443547861) (lf 8781587024572645507120) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 92367030345768) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 7822194193255813709854) (lf 35738222026805) (lf 35738222026805)) (node (lf 6107586587) (lf 891809491229130800) (lf 6107586587) (lf 6107586587)) (lf 3547567))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879653543) (lf 1135024766928781398) (lf 11879653543) (lf 11879653543)) (node (lf 106115691323553) (lf 1035922480349102124) (lf 106115691323553) (lf 106115691323553)) (node (lf 131956832239816) (lf 8781532959386884407304) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 114910844559501) (lf 3391859) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622121) (lf 94567664451628) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912455614601) (lf 882803942382665736) (lf 114912455614601) (lf 114912455614601)) (node (lf 7583965233) (lf 7674737325460087685134) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957989897410068490) (lf 900827138058944536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515699) (lf 6346391615862070296604) (lf 1515699) (lf 1515699)) (node (lf 1513271053890756680) (lf 1112503466699915278) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615723)) (node (node (lf 53328528793625) (lf 1080958476085649452) (lf 53328528793625) (lf 53328528793625)) (node (lf 95507501207548606221221916) (lf 8855401012569777553438) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 138553096503452) (lf 1071960072789655603) (lf 138553096503452) (lf 138553096503452)) (lf 3244303))) (node (node (node (lf 7379454313395251101828) (lf 3539273) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344107682) (lf 126456924405862) (lf 128655344107682) (lf 128655344107682)) (node (lf 581699) (lf 1135006070466150452) (lf 581699) (lf 581699)) (node (lf 2056427) (lf 7674539165976971395084) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 1035926880006225972) (lf 132503030849709) (lf 132503030849709)) (node (lf 876623) (lf 639588120886624268) (lf 876623) (lf 876623)) (node (lf 1007699) (lf 7674692296060883664922) (lf 1007699) (lf 1007699))) (node (node (lf 4093878299) (lf 1035935127148740636) (lf 4093878299) (lf 4093878299)) (node (lf 4362543157) (lf 6862963500321660567580) (lf 4362543157) (lf 4362543157)) (node (lf 1744981) (lf 936847139119169562) (lf 1744981) (lf 1744981)) (lf 8389566525)) (node (node (lf 106113677910161) (lf 1144021519413788718) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557073053) (lf 7084387486198430908456) (lf 106115557073053) (lf 106115557073053)) (node (lf 12913153246644708950046) (lf 1071965570347876403) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 725166411895472272) (lf 107214464090164) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139100905971869) (lf 864783493874843688) (lf 139100905971869) (lf 139100905971869)) (node (lf 193520556703776) (lf 1071971068510322768) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 122891) (lf 3293515) (lf 122891) (lf 122891)) (node (lf 401453) (lf 1144046259834699888) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 9371846811632964010042) (lf 1728707) (lf 1728707)) (node (lf 8389484589) (lf 7305631306099873546252) (lf 8389484589) (lf 8389484589))) (node (node (lf 3557007385) (lf 3441021) (lf 3557007385) (lf 3557007385)) (node (lf 132503030849681) (lf 102264245846074) (lf 132503030849681) (lf 132503030849681)) (node (lf 12175328519692063621130) (lf 806232303625043980) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056437) (lf 7674737332057157451802) (lf 2056437) (lf 2056437))) (node (node (lf 4093878285) (lf 878297595452440606) (lf 4093878285) (lf 4093878285)) (node (lf 4362543129) (lf 9297933718055750565916) (lf 4362543129) (lf 4362543129)) (node (lf 14295916741) (lf 806241101060374560) (lf 14295916741) (lf 14295916741)) (lf 2072821))) (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 6778429481) (lf 1135014320964337722) (lf 6778429481) (lf 6778429481)) (node (lf 4228243487) (lf 8412526040109193527340) (lf 4228243487) (lf 4228243487)) (node (lf 827461) (lf 7305550239107557474312) (lf 827461) (lf 827461))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 837755302262030364) (lf 34637904994319) (lf 34637904994319)) (node (lf 56630687899719) (lf 1080981565830070358) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 8781541968785162420236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671546515) (lf 107213659177000) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 1144031962760986710) (lf 434227) (lf 434227)) (node (lf 13758931085) (lf 1112497969007476748) (lf 13758931085) (lf 13758931085)) (node (lf 8121131109) (lf 8781541979780278698016) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022421519) (lf 878304193193394216) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091634) (lf 9371909845535072895004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14295834777) (lf 1071944679626792992) (lf 14295834777) (lf 14295834777)) (lf 139654890127552))) (node (node (node (lf 10134560903) (lf 3178813) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1080973869248479299) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356162593) (lf 9371846803936382615596) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 6936768480020026228744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520417992841) (lf 3309933) (lf 88520417992841) (lf 88520417992841)) (node (lf 11745419407) (lf 1144001176435408926) (lf 11745419407) (lf 11745419407)) (node (lf 44535120437257) (lf 806232303356608520) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773255855) (lf 7231916388498450808846) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10805780617) (lf 138551552508028) (lf 10805780617) (lf 10805780617)) (node (lf 134152768102578) (lf 8412471985918548705304) (lf 134152768102578) (lf 134152768102578)) (node (lf 16040714439) (lf 846775145766289422) (lf 16040714439) (lf 16040714439)) (node (lf 1040503) (lf 8781541995173441486908) (lf 1040503) (lf 1040503))) (node (node (lf 105014032031887) (lf 810742495423397932) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504349) (lf 9371720695450234617886) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846119067) (lf 1071953475719815216) (lf 16846119067) (lf 16846119067)) (lf 3260681))) (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524425) (lf 131948912312387) (lf 12416524425) (lf 12416524425)) (node (lf 12953559225) (lf 9371846805035894243374) (lf 12953559225) (lf 12953559225)) (node (lf 131956697792680) (lf 5903597691702104670220) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 6493974569610265067656) (lf 3195253) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62126769446957) (lf 1135001673762045996) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399365) (lf 891787500996575240) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 7231844337501482516506) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073901723) (lf 1135014318682636312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564851) (lf 711654509474201628) (lf 1564851) (lf 1564851)) (node (lf 1080978823360118928) (lf 806232304564568090) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8255266875)) (node (node (lf 53330676293657) (lf 878300895061114926) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510305311) (lf 891820486345408580) (lf 6510305311) (lf 6510305311)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 864779649611399312) (lf 107214464286772) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 9298023808194401697948) (lf 8855337967672552390696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 106993846205060452603936802) (lf 5903588682303826657288) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 147337511018506) (lf 3244369) (lf 147337511018506) (lf 147337511018506)) (node (lf 4094009357) (lf 711652313672171544) (lf 4094009357) (lf 4094009357)) (node (lf 11953940565910847266882) (lf 8855401031261475225664) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8389435437) (lf 7231916387398939181068) (lf 8389435437) (lf 8389435437))) (node (node (lf 1243022086335823890) (lf 3408255) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 106114751766673) (lf 1026926277821235264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1925325) (lf 806241099718197260) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 7231916398394055458848) (lf 2056439) (lf 2056439))) (node (node (lf 10805813403) (lf 954870333990141982) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 810733701276532764) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 882793492458659872) (lf 16443416773) (lf 16443416773)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3260721) (lf 13221568645) (lf 13221568645)) (node (lf 1315106070263595042) (lf 1026927930309902400) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 6493947543058389352456) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585039) (lf 1080949682140479516) (lf 61027123585039) (lf 61027123585039)) (node (lf 98531217821735768159698950) (lf 1144046255204073568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567834670) (lf 6936669404126758780942) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14429642887) (lf 107214464483380) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 138548129792096) (lf 1482931) (lf 1482931)) (node (lf 663631) (lf 1112503466565697548) (lf 663631) (lf 663631)) (node (lf 8389566549) (lf 7674692308155511570480) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 900827139132686376) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107355) (lf 6346436652957855711262) (lf 12685107355) (lf 12685107355)) (node (lf 117661972889752) (lf 1112492473865175088) (lf 117661972889752) (lf 117661972889752)) (lf 16913400000))) (node (node (node (lf 11208351879) (lf 3309885) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568160) (lf 8855401020266358947884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175128777) (lf 8781442887394336833544) (lf 16175128777) (lf 16175128777))) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 16040452239) (lf 864783497096069160) (lf 16040452239) (lf 16040452239)) (node (lf 1477224663142137864) (lf 806241099449761800) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762365821102) (lf 7231970431693979353102) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 878288798956634136) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 8855211858086892765208) (lf 466967) (lf 466967)) (node (lf 1712209) (lf 1112496869630050318) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 8781587035567761784900) (lf 2023655) (lf 2023655))) (node (node (lf 855771900802187406) (lf 900827139401121836) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221977629) (lf 8412526032412612132894) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980287693) (lf 1112496872717058108) (lf 16980287693) (lf 16980287693)) (lf 3195149))) (node (node (node (lf 110512261111943) (lf 3227975) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016813) (lf 139651063988320) (lf 15772016813) (lf 15772016813)) (node (lf 106115288670369) (lf 8412580087702768582708) (lf 106115288670369) (lf 106115288670369)) (node (lf 1007723) (lf 7305550241306580729868) (lf 1007723) (lf 1007723))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124826914795126824) (lf 900815592649981998) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 13490495625) (lf 936823497270362120) (lf 13490495625) (lf 13490495625)) (node (lf 1974449) (lf 6936768489915630878746) (lf 1974449) (lf 1974449))) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 6107603027) (lf 1112485875318915098) (lf 6107603027) (lf 6107603027)) (lf 16980598971)) (node (node (lf 10625756967207516225560) (lf 963877534318641198) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021045) (lf 9297933724652820332584) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523620431) (lf 936856482619195460) (lf 8523620431) (lf 8523620431)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 900827140340645946) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1134999473396580392) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 7305541231908302716936) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3342675) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685025453) (lf 83572548173848) (lf 12685025453) (lf 12685025453)) (node (lf 125908377215173) (lf 9371900862525073948744) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441198141484) (lf 7231970430594467725324) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 1243039680132513816) (lf 109964249595915) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 132503030800529) (lf 954873081829687368) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794243) (lf 846775145632071692) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 7231970441589584003104) (lf 2056403) (lf 2056403))) (node (node (lf 103914654638221) (lf 1080950779504255006) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 810733702887145500) (lf 12953526441) (lf 12953526441)) (node (lf 12618104419007622332438) (lf 891800691847618592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816703))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1006706695) (lf 1006706695)) (node (lf 3154436131) (lf 1135014321366990912) (lf 3154436131) (lf 3154436131)) (node (lf 12819325087) (lf 837764095133827116) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 7674539163777948139528) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927828394321764486) (lf 3408231) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819243183) (lf 810734804009386014) (lf 12819243183) (lf 12819243183)) (node (lf 7896134315035445444742) (lf 630578722608611336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361574202983892762670) (lf 8781343811501069385742) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214797321) (lf 109964250185800) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 1135039057157390448) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 806229005224329230) (lf 7449731143) (lf 7449731143)) (node (lf 16980549861) (lf 8781532981377116962864) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 1035935127954047016) (lf 2080563215) (lf 2080563215)) (node (lf 16845856923) (lf 6641602572536254922782) (lf 16845856923) (lf 16845856923)) (node (lf 745555) (lf 1112496871911751728) (lf 745555) (lf 745555)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1135023667417153620) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421873) (lf 94566053838892) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175112361) (lf 8781496930589865377800) (lf 16175112361) (lf 16175112361))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 837764098355052588) (lf 1450033) (lf 1450033)) (node (lf 110514274869385) (lf 846775145363636232) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211025) (lf 7305793436785970806798) (lf 7584211025) (lf 7584211025))) (node (node (lf 85232590831888008332066826) (lf 878300893584719896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516119) (lf 9371846792941266337816) (lf 516119) (lf 516119)) (node (lf 1513262256791076936) (lf 936826793187762190) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 206716307161144)) (node (node (lf 35736342749213) (lf 1026927928967725100) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311901) (lf 8855301933377975222302) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553096569036) (lf 936852088599216188) (lf 138553096569036) (lf 138553096569036)) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3424585) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266259734690) (lf 1135032463510175844) (lf 102266259734690) (lf 102266259734690)) (node (lf 7121298999747529801888) (lf 1026919677798645812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846282987) (lf 6493947545257412608012) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 900818891184865332) (lf 97318524526761) (lf 97318524526761)) (node (lf 1646729) (lf 1112519958971924488) (lf 1646729) (lf 1646729)) (node (lf 958547) (lf 8781442897289941483546) (lf 958547) (lf 958547))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 8855193845887406506012) (lf 2023575) (lf 2023575)) (node (lf 14698602707) (lf 1112496870435356698) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 106113677910173) (lf 1080971124630487086) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 810740299956912168) (lf 106115557138605) (lf 106115557138605)) (node (lf 8523571231) (lf 1112519962998456388) (lf 8523571231) (lf 8523571231)) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 6778331171) (lf 1035935129162006586) (lf 6778331171) (lf 6778331171)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 6778806341) (lf 5903597689503081414664) (lf 6778806341) (lf 6778806341))) (node (node (lf 918828892453732493) (lf 3408215) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103365905588364) (lf 711654512695427100) (lf 103365905588364) (lf 103365905588364)) (node (lf 8412634141899923931268) (lf 9371972920119112007752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929839) (lf 7305793435686459179020) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893331) (lf 85771571191836) (lf 10268893331) (lf 10268893331)) (node (lf 8855234388183685070992) (lf 1144024266179592264) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432133) (lf 1112496869495832588) (lf 14027432133) (lf 14027432133)) (node (lf 1728691) (lf 7305793446681575456800) (lf 1728691) (lf 1728691))) (node (node (lf 846764701413228684) (lf 1144021518340046878) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1531963) (lf 8412580074508629049372) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 936836688792412192) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114833089))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 11342766215) (lf 109964249792584) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 7231844327605877866504) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221927) (lf 86871083057182) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646665) (lf 639585921863368712) (lf 1646665) (lf 1646665)) (node (lf 140203773485287) (lf 7305631307199385174030) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88520954929289) (lf 126456924602470) (lf 88520954929289) (lf 88520954929289)) (node (lf 958517) (lf 6641530511643681980440) (lf 958517) (lf 958517)) (node (lf 7449731087) (lf 792711603165724686) (lf 7449731087) (lf 7449731087)) (node (lf 16443547829) (lf 7305793462074738245692) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282395) (lf 107213658980392) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 7895981169550786134046) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794259) (lf 1112497971423395888) (lf 1794259) (lf 1794259)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 1144031966183538774) (lf 11342766217) (lf 11342766217)) (node (lf 12953575601) (lf 1080958476622889004) (lf 12953575601) (lf 12953575601)) (node (lf 131956832239784) (lf 7674737322161552801800) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 97317584773257) (lf 3424627) (lf 97317584773257) (lf 97317584773257)) (node (lf 62125695688745) (lf 1026915282704957484) (lf 62125695688745) (lf 62125695688745)) (node (lf 1646791) (lf 882780301741817864) (lf 1646791) (lf 1646791)) (node (lf 1657386792661942320) (lf 8781541969884674048014) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102815008792731) (lf 107212585041944) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 6641539521041959993372) (lf 1564857) (lf 1564857)) (node (lf 132505178546321) (lf 1071934784022142990) (lf 132505178546321) (lf 132505178546321)) (lf 8389615707)) (node (node (lf 53330676293663) (lf 1080971124496269356) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919687724) (lf 1080950779504492574) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1135026967093543068) (lf 1071960077420576828) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3260687))) (node (node (node (lf 7379454317793297612932) (lf 3162443) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 1135033563021803622) (lf 128655344124066) (lf 128655344124066)) (node (lf 680003) (lf 9371972909123995729972) (lf 680003) (lf 680003)) (node (lf 7584178277) (lf 8781343810401557757964) (lf 7584178277) (lf 7584178277))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751783081) (lf 1080962876280012852) (lf 106114751783081) (lf 106114751783081)) (node (lf 647179) (lf 1112467182681440268) (lf 647179) (lf 647179)) (node (lf 1007667) (lf 8781496940485470027802) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025421) (lf 1080971123422527516) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 7084324429206577840156) (lf 3825639465) (lf 3825639465)) (node (lf 5704933445) (lf 1112503467505221658) (lf 5704933445) (lf 5704933445)) (lf 1711436586065756220)) (node (node (lf 88521223381137) (lf 878304193998700596) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472877) (lf 837761896110571560) (lf 139101174472877) (lf 139101174472877)) (node (lf 12913288357932333383710) (lf 1071965574978715718) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3293467))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 286727) (lf 286727)) (node (lf 864779649745649816) (lf 1026927929504596020) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 864783495485456424) (lf 139100905906333) (lf 139100905906333)) (node (lf 1859683) (lf 1112519963803762768) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 33538393350157) (lf 138551552344184) (lf 33538393350157) (lf 33538393350157)) (node (lf 1859779) (lf 1080966172667281466) (lf 1859779) (lf 1859779)) (node (lf 8389533797) (lf 7674566187574735667212) (lf 8389533797) (lf 8389533797))) (node (node (lf 5704491033) (lf 3539325) (lf 5704491033) (lf 5704491033)) (node (lf 106114751766697) (lf 1080966174814896186) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695949) (lf 720652914179440652) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 8781541976481743814682) (lf 2007267) (lf 2007267))) (node (node (lf 10478020867438799962124) (lf 878300893987373086) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120705081) (lf 6641611578635998052380) (lf 8120705081) (lf 8120705081)) (node (lf 14295916741) (lf 1112485875721568288) (lf 14295916741) (lf 14295916741)) (lf 16980549821))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 6778429485) (lf 900827140743299136) (lf 6778429485) (lf 6778429485)) (node (lf 8523341871) (lf 8486313016404165951532) (lf 8523341871) (lf 8523341871)) (node (lf 15369789637) (lf 7674485120582419595272) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961593105864873598986) (lf 3342687) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123601455) (lf 864776900026302492) (lf 61027123601455) (lf 61027123601455)) (node (lf 56629748359175) (lf 1080989262411497568) (lf 56629748359175) (lf 56629748359175)) (node (lf 69826438324271) (lf 8781587004781436207116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642899) (lf 94567664214060) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 126453501706336) (lf 483379) (lf 483379)) (node (lf 1679501) (lf 936825693676134412) (lf 1679501) (lf 1679501)) (node (lf 8121131093) (lf 8781587015776552484896) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214846487) (lf 864783491727163403) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 1080949679992864796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14363033800) (lf 1071955128343183392) (lf 14363033800) (lf 14363033800)) (lf 17047716032))) (node (node (node (lf 11208302727) (lf 3195197) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 8855392013067104190508) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175128805) (lf 7231916385199915925512) (lf 16175128805) (lf 16175128805))) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040452263) (lf 783718703803252776) (lf 16040452263) (lf 16040452263)) (node (lf 1477224663142154308) (lf 720650715156185096) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9372026984762366017742) (lf 7305703364793423233038) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416458905) (lf 139647641436227) (lf 12416458905) (lf 12416458905)) (node (lf 134153036538034) (lf 6641602569237720039448) (lf 134153036538034) (lf 134153036538034)) (node (lf 13893165199) (lf 882783596854009870) (lf 13893165199) (lf 13893165199)) (node (lf 974951) (lf 8781587031169715273788) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 878300894926897196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 6641611579735509680158) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980336853) (lf 1071955129416925232) (lf 16980336853) (lf 16980336853)) (lf 3293449))) (node (node (node (lf 84122371432583) (lf 3342661) (lf 84122371432583) (lf 84122371432583)) (node (lf 828759099802173576) (lf 131954482479200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115557105825) (lf 1026916380605972526) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 6493893502061884063756) (lf 1925227) (lf 1925227))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 62126769446953) (lf 810743600102408238) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912455598217) (lf 1112497968739041288) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194289) (lf 7305631313796454940698) (lf 16175194289) (lf 16175194289))) (node (node (lf 837756402579759250) (lf 878297595318222876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 8412426952121298173980) (lf 1466535) (lf 1466535)) (node (lf 1080978823360086160) (lf 720660610760835098) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17114833147)) (node (node (lf 10625612834976808796184) (lf 878304193596047406) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187741) (lf 7084324435803647606824) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510272591) (lf 1112497972765573188) (lf 6510272591) (lf 6510272591)) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 9371846801737359360040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779))) (node (node (lf 1206988891270258698) (lf 3260753) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 499757) (lf 774702708455473176) (lf 499757) (lf 499757)) (node (lf 1459212463588810818) (lf 1080969471202164800) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1639378441600843876) (lf 7305703363693911605260) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 1243039678521868306) (lf 3441023) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 132504104607917) (lf 1080969473349779520) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695939) (lf 792710508217499660) (lf 1695939) (lf 1695939)) (node (lf 2023651) (lf 7305703374689027883040) (lf 2023651) (lf 2023651))) (node (node (lf 103914386186381) (lf 963877533244899358) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 8412526031313100505116) (lf 12953526453) (lf 12953526453)) (node (lf 16443416773) (lf 882803943993278496) (lf 16443416773) (lf 16443416773)) (lf 8523833455))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263595048) (lf 1035935129564659776) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 12953575583) (lf 9371756731943835041836) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219142) (lf 6936669400828223897608) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 113810124972175) (lf 3228003) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567662002214) (lf 1134992877669023772) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 127008023060679) (lf 114361222750288) (lf 127008023060679) (lf 127008023060679)) (node (lf 110620845065368920025317422) (lf 7231817309306648477710) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 107214867136570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 139647641436256) (lf 1532083) (lf 1532083)) (node (lf 7449747535) (lf 1071933684510515212) (lf 7449747535) (lf 7449747535)) (node (lf 8389566517) (lf 8781496952580097933360) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 954870334661230632) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845873339) (lf 6862945487022662680606) (lf 16845873339) (lf 16845873339)) (node (lf 14362935448) (lf 882802288551682096) (lf 14362935448) (lf 14362935448)) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 3825606697) (lf 116561319559252) (lf 3825606697) (lf 3825606697)) (node (lf 11806208975238779502624) (lf 9371909854331165917228) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175128745) (lf 7231970428395444469768) (lf 16175128745) (lf 16175128745))) (node (node (lf 114910844559503) (lf 3309935) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384938639) (lf 900812294115098664) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 792708309194244104) (lf 114912455614661) (lf 114912455614661)) (node (lf 9372026984762097385646) (lf 7305757407988951777294) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 878294296514854936) (lf 32437673631771) (lf 32437673631771)) (node (lf 516147) (lf 774702706844860440) (lf 516147) (lf 516147)) (node (lf 62127843434569) (lf 891790796242968590) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023639) (lf 8781587036667273412678) (lf 2023639) (lf 2023639))) (node (node (lf 855771900802154638) (lf 954870334929666092) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311925) (lf 8486313008707584557086) (lf 68723839311925) (lf 68723839311925)) (node (lf 14295867549) (lf 891816092325429308) (lf 14295867549) (lf 14295867549)) (lf 3244301))) (node (node (node (lf 92918464454789) (lf 3342663) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550774947) (lf 1035953271707844708) (lf 12550774947) (lf 12550774947)) (node (lf 12953526449) (lf 9371846808334429126708) (lf 12953526449) (lf 12953526449)) (node (lf 7449960547) (lf 7674485122781442850828) (lf 7449960547) (lf 7449960547))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678124) (lf 963865987433283630) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712329) (lf 1112503466297262088) (lf 1712329) (lf 1712329)) (node (lf 16174948529) (lf 7231916395095520575514) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 6641584557038233780252) (lf 2023615) (lf 2023615)) (node (lf 102157552558725185994768402) (lf 846775146571595802) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114816731)) (node (node (lf 10625756967207516209176) (lf 107214061436974) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399599773) (lf 6862999535715749363752) (lf 103916399599773) (lf 103916399599773)) (node (lf 8523620383) (lf 1112503470323793988) (lf 8523620383) (lf 8523620383)) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 954870335869190202) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 1144006672785539112) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907479523460) (lf 3391829) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686285) (lf 1026904287588679704) (lf 11879686285) (lf 11879686285)) (node (lf 125908377182341) (lf 8855401035659521736776) (lf 125908377182341) (lf 125908377182341)) (node (lf 1639378441600794668) (lf 7305757406889440149516) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 1237015) (lf 13087014923) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 109960827240520) (lf 132504104607889) (lf 132504104607889)) (node (lf 1925315) (lf 882782497342382092) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 7305757417884556427296) (lf 2056371) (lf 2056371))) (node (node (lf 10805813389) (lf 1080971123556745246) (lf 10805813389) (lf 10805813389)) (node (lf 12953526425) (lf 9371756723147742019612) (lf 12953526425) (lf 12953526425)) (node (lf 14430134471) (lf 891811143248035872) (lf 14430134471) (lf 14430134471)) (lf 17114718399))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 1144019866924638272) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 8855274919476792344620) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 8781343808202534502408) (lf 16040911075) (lf 16040911075))) (node (node (lf 927837190414786694) (lf 3424615) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702671) (lf 864777999537930270) (lf 11879702671) (lf 11879702671)) (node (lf 8486430125394151096454) (lf 1112466082901360648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735783) (lf 6493974567954688507918) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825475609) (lf 117660831580246) (lf 3825475609) (lf 3825475609)) (node (lf 466997) (lf 5829873772398985314328) (lf 466997) (lf 466997)) (node (lf 5302181903) (lf 1112473779885522958) (lf 5302181903) (lf 5302181903)) (node (lf 16980549845) (lf 7674737344151785357360) (lf 16980549845) (lf 16980549845))) (node (node (lf 4228112399) (lf 1080971124227833896) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029082) (lf 7084324430306089467934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007707) (lf 891809487940640816) (lf 1007707) (lf 1007707)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 117660831187030) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691421857) (lf 1144008871808598060) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369576617) (lf 7305793433487435923464) (lf 15369576617) (lf 15369576617))) (node (node (lf 97317584773261) (lf 3506545) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941189365801) (lf 864785696119324716) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399367) (lf 846751504722788360) (lf 14027399367) (lf 14027399367)) (node (lf 7584210993) (lf 7674728318260832927758) (lf 7584210993) (lf 7584210993))) (node (node (lf 85232590957989897477251082) (lf 878304192119652376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 319511) (lf 1026904285978066968) (lf 319511) (lf 319511)) (node (lf 1513271052884099144) (lf 936847138313863182) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2056315)) (node (node (lf 53328528793629) (lf 1035935128222482476) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810925) (lf 8855337962174994251806) (lf 68723570810925) (lf 68723570810925)) (node (lf 119860996178076) (lf 936852084572684348) (lf 119860996178076) (lf 119860996178076)) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3457353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128654538801314) (lf 1144039662764933220) (lf 128654538801314) (lf 128654538801314)) (node (lf 1597507) (lf 1035926877187604532) (lf 1597507) (lf 1597507)) (node (lf 1958123) (lf 7231817308207136849932) (lf 1958123) (lf 1958123))) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 98965710962740) (lf 106114751783085) (lf 106114751783085)) (node (lf 647235) (lf 639588116323221516) (lf 647235) (lf 647235)) (node (lf 958515) (lf 7231970438291049119770) (lf 958515) (lf 958515))) (node (node (lf 33537319477275) (lf 107212853477404) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134419) (lf 891811142845382682) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 88521357598865) (lf 107214061633582) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557138589) (lf 9297969753449839362088) (lf 106115557138589) (lf 106115557138589)) (node (lf 8523538463) (lf 936857586157355078) (lf 8523538463) (lf 8523538463)) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 6778429475) (lf 1080971125435793466) (lf 6778429475) (lf 6778429475)) (node (lf 4228341807) (lf 7379508371979579588652) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 6493893499862860808200) (lf 827491) (lf 827491))) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 756690508969213980) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 9372026963314640552008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 7674728317161321299980) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671562903) (lf 107212853870620) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320592) (lf 1080980468466057300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712333) (lf 891789696731340812) (lf 1712333) (lf 1712333)) (node (lf 9224480056518695862450) (lf 7674728328156437577760) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 878296496611885096) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 8855301932278463594524) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430150857) (lf 936847139521822752) (lf 14430150857) (lf 14430150857)) (lf 17114734785))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 15503532199) (lf 1026930679290298440) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 7305631303900850290696) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015240155279) (lf 1026907586123563038) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453701) (lf 1112467182413004808) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485231) (lf 7674566188674247294990) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805780631) (lf 131951059927107) (lf 10805780631) (lf 10805780631)) (node (lf 103366442524850) (lf 6346391613663047041048) (lf 103366442524850) (lf 103366442524850)) (node (lf 14027448519) (lf 806241099852414990) (lf 14027448519) (lf 14027448519)) (node (lf 16443416757) (lf 7674728343549600366652) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 774706003769131038) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056411) (lf 936847140595564592) (lf 2056411) (lf 2056411)) (lf 3178761))) (node (node (node (lf 1188972293469052934) (lf 3195205) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101716705222793) (lf 125357412614240) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575585) (lf 9298239971626505338924) (lf 12953575585) (lf 12953575585)) (node (lf 1080990369708572840) (lf 8781541966586139164680) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 114909770817673) (lf 3473779) (lf 114909770817673) (lf 114909770817673)) (node (lf 62126769446959) (lf 1035922481959714860) (lf 62126769446959) (lf 62126769446959)) (node (lf 13490512009) (lf 1112496869227397128) (lf 13490512009) (lf 13490512009)) (node (lf 1974511) (lf 8781587005880947834894) (lf 1974511) (lf 1974511))) (node (node (lf 102814874558611) (lf 1026927927625547800) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 7084261378811794538524) (lf 1515687) (lf 1515687)) (node (lf 1080978823360118984) (lf 1071955127135223822) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389615675)) (node (node (lf 35736342732825) (lf 107213927415852) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 86869472444446) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 138552693850268) (lf 1112519962461585468) (lf 138552693850268) (lf 138552693850268)) (lf 3293455))) (node (node (node (lf 7379454317793767399558) (lf 3195211) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 811075) (lf 8855473082258443518004) (lf 811075) (lf 811075)) (node (lf 8389533803) (lf 6493974566855176880140) (lf 8389533803) (lf 8389533803))) (node (node (lf 1946361875) (lf 3375485) (lf 1946361875) (lf 1946361875)) (node (lf 97318524493969) (lf 1144013271063314484) (lf 97318524493969) (lf 97318524493969)) (node (lf 745539) (lf 806229005090111500) (lf 745539) (lf 745539)) (node (lf 679987) (lf 7305793443383040573466) (lf 679987) (lf 679987))) (node (node (lf 2214830093) (lf 107212853674012) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 7895981168451274506268) (lf 3825639449) (lf 3825639449)) (node (lf 7852433477) (lf 1071941381091909658) (lf 7852433477) (lf 7852433477)) (lf 2072827)) (node (node (lf 106113677893785) (lf 878307492533633076) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 837761897721184296) (lf 139101174472861) (lf 139101174472861)) (node (lf 12913288357932064948254) (lf 1071965570952183878) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3326235))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 1035935128759353396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7084401006900703232156) (lf 9298023796645367906344) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 5239505895649074839560) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 4094042157) (lf 139651063988344) (lf 4094042157) (lf 4094042157)) (node (lf 1613893) (lf 1135009369001033786) (lf 1613893) (lf 1613893)) (node (lf 7584129069) (lf 8781370831999322030092) (lf 7584129069) (lf 7584129069))) (node (node (lf 5704687641) (lf 3359103) (lf 5704687641) (lf 5704687641)) (node (lf 97318390276241) (lf 102264246042682) (lf 97318390276241) (lf 97318390276241)) (node (lf 1679555) (lf 1112477078286237708) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 8781587012478017601562) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 878304192522305566) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 7084360458003596869660) (lf 3825541145) (lf 3825541145)) (node (lf 1745093) (lf 846775146974248992) (lf 1745093) (lf 1745093)) (lf 2072765))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1315079681447624738) (lf 954870336271843392) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 8523341855) (lf 8855247897879028072492) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 8781289765007005958152) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060943) (lf 900805697045331996) (lf 61026184060943) (lf 61026184060943)) (node (lf 98530627489893313900199942) (lf 131949449314400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291503) (lf 5903651735997144842254) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546503) (lf 107213927612460) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 131951059927136) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 936847138179645452) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 7231970450385677025328) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214846479) (lf 864783491928686632) (lf 2214846479) (lf 2214846479)) (node (lf 11585104751532957909018) (lf 1144000075715575836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 117661972889752) (lf 1071944680231256096) (lf 117661972889752) (lf 117661972889752)) (lf 139654890127552))) (node (node (node (lf 13355786375) (lf 3244349) (lf 13355786375) (lf 13355786375)) (node (lf 3288670247) (lf 109964249989192) (lf 3288670247) (lf 3288670247)) (node (lf 35738221944865) (lf 954857687056285740) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023753) (lf 7305703361494888349704) (lf 15504023753) (lf 15504023753))) (node (node (lf 114908697059465) (lf 3162479) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819226767) (lf 810740301567524904) (lf 12819226767) (lf 12819226767)) (node (lf 1477220814650114056) (lf 1112477078017802248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9372026984762366017710) (lf 7674638246268285353998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416393353) (lf 139651064135806) (lf 12416393353) (lf 12416393353)) (node (lf 466995) (lf 6862963498122637312024) (lf 466995) (lf 466995)) (node (lf 16040714383) (lf 882803942785318926) (lf 16040714383) (lf 16040714383)) (node (lf 974935) (lf 7674737355146901635140) (lf 974935) (lf 974935))) (node (node (lf 720663361889681550) (lf 878304193461829676) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 7896017198347805163550) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698586269) (lf 1112519961656279088) (lf 14698586269) (lf 14698586269)) (lf 3326217))) (node (node (node (lf 92918464454791) (lf 3162439) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468579) (lf 13087211616) (lf 11745468579) (lf 11745468579)) (node (lf 12953559217) (lf 837768493180338228) (lf 12953559217) (lf 12953559217)) (node (lf 909419) (lf 6936615359831718608908) (lf 909419) (lf 909419))) (node (node (lf 7674638247921714299016) (lf 3342709) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11215908654132681343016) (lf 837765197866680366) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1646789) (lf 936823494652878856) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 7674566195271317061658) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981871590655615122) (lf 810733699330375708) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 8855148809891132719132) (lf 1466519) (lf 1466519)) (node (lf 1080978823225868432) (lf 1112477079225761818) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16980599019)) (node (node (lf 10625756950164884652056) (lf 900827139535339566) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665325) (lf 774711501327269928) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523620439) (lf 936856480001851443) (lf 8523620439) (lf 8523620439)) (lf 3277077)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 9298010295745849426076) (lf 1134999473396383784) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 6936606350433440595976) (lf 15772459235) (lf 15772459235))) (node (node (lf 1206988891270258698) (lf 3293521) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 368653) (lf 810731505474502680) (lf 368653) (lf 368653)) (node (lf 1459221259681833026) (lf 1135012667535917120) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1639371844128374828) (lf 7674638245168773726220) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 1243039680132481042) (lf 3473791) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 132503030833297) (lf 105562780926016) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794255) (lf 1112485874379390988) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 7674638256163890004000) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 107212987695134) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 8486313007608072929308) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 882793495881351200) (lf 1761367) (lf 1761367)) (lf 14093884496544902529086))) (node (node (node (lf 107761535877253) (lf 3326257) (lf 107761535877253) (lf 107761535877253)) (node (lf 3154452519) (lf 1080971125838446656) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 7231817306008113594376) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 113811198828687) (lf 3342691) (lf 113811198828687) (lf 113811198828687)) (node (lf 11142328850567594819598) (lf 756691608480841758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 127008023109831) (lf 630578718045208584) (lf 127008023109831) (lf 127008023109831)) (node (lf 110621361578709332567638062) (lf 7305604285601620901902) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253401) (lf 107215269789760) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 1080989264559079524) (lf 1466531) (lf 1466531)) (node (lf 5436465167) (lf 1071955127001006092) (lf 5436465167) (lf 5436465167)) (node (lf 7852564565) (lf 7305793455477668479024) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595983) (lf 107213658783784) (lf 2080595983) (lf 2080595983)) (node (lf 138001394393243) (lf 8412471989217083588638) (lf 138001394393243) (lf 138001394393243)) (node (lf 14228717720) (lf 882803945067020336) (lf 14228717720) (lf 14228717720)) (lf 3195139))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 3288670217) (lf 1080980471888609364) (lf 3288670217) (lf 3288670217)) (node (lf 11806208975238511067168) (lf 1026915279752134700) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503794345) (lf 7305757404690416893960) (lf 15503794345) (lf 15503794345))) (node (node (lf 88520417976457) (lf 3342703) (lf 88520417976457) (lf 88520417976457)) (node (lf 131404458745999) (lf 1080956279210246184) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512069) (lf 1112485874110955528) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 7674692289463813898254) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738740763) (lf 878296495538143256) (lf 50031738740763) (lf 50031738740763)) (node (lf 417831) (lf 9297933715856727310360) (lf 417831) (lf 417831)) (node (lf 62128917192777) (lf 891811142040076302) (lf 62128917192777) (lf 62128917192777)) (lf 206716307161204)) (node (node (lf 855771350710796430) (lf 963877534184423468) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221912093) (lf 8855247890182446678046) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980287645) (lf 1112497972228702268) (lf 16980287645) (lf 16980287645)) (lf 3260685))) (node (node (node (lf 92919001325701) (lf 3375433) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115117) (lf 1080989267981631588) (lf 15772115117) (lf 15772115117)) (node (lf 12953526433) (lf 8412679166894570913844) (lf 12953526433) (lf 12953526433)) (node (lf 8255299691) (lf 8781289767206029213708) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678120) (lf 1080959577745129518) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027399305) (lf 1071931485487259656) (lf 14027399305) (lf 14027399305)) (node (lf 16174948529) (lf 7305703371390492999706) (lf 16174948529) (lf 16174948529))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 6862945485923151052828) (lf 1368215) (lf 1368215)) (node (lf 14430150867) (lf 1112492472388780058) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 88521357631641) (lf 1026927929101942830) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 7084360464600666636328) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523571287) (lf 1071964470836232243) (lf 8523571287) (lf 8523571287)) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (node (lf 3020234787) (lf 107214866743354) (lf 3020234787) (lf 3020234787)) (node (lf 4362592303) (lf 9372080988917983051816) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 8781280757807751200776) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095555379332) (lf 3490133) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 1080947483117223960) (lf 12684992653) (lf 12684992653)) (node (lf 8412670172896167502018) (lf 1080973869248675912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 7674692288364302270476) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 83572547936280) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 1026930675867746376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1925339) (lf 882803942651101196) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 7674692299359418548256) (lf 1859795) (lf 1859795))) (node (node (lf 12684894365) (lf 107212987891742) (lf 12684894365) (lf 12684894365)) (node (lf 12416524441) (lf 837755299040804892) (lf 12416524441) (lf 12416524441)) (node (lf 14430134423) (lf 891800695136108576) (lf 14430134423) (lf 14430134423)) (lf 1148555360443678910))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 954873085252239432) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 6493974564656153624584) (lf 15504007367) (lf 15504007367))) (node (node (lf 927837191354318991) (lf 3457383) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040468655) (lf 900806796556959774) (lf 16040468655) (lf 16040468655)) (node (lf 8486466154191170060422) (lf 639585917299965960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 6936696425724523053070) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825410057) (lf 13087408224) (lf 3825410057) (lf 3825410057)) (node (lf 7852204085) (lf 6198808653873847435288) (lf 7852204085) (lf 7852204085)) (node (lf 909391) (lf 806232303759261710) (lf 909391) (lf 909391)) (node (lf 16980549813) (lf 8781541988576371720240) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 92367030124555) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 7379472335485979164702) (lf 1548349) (lf 1548349)) (node (lf 745499) (lf 891811144321777712) (lf 745499) (lf 745499)) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318121824393) (lf 1026938375871692886) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575613) (lf 8855464070661142249516) (lf 12953575613) (lf 12953575613)) (node (lf 16174882985) (lf 7674728314962298044424) (lf 16174882985) (lf 16174882985))) (node (node (lf 114909770817677) (lf 3359091) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695688749) (lf 900814493138354220) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027399367) (lf 882780298319126536) (lf 14027399367) (lf 14027399367)) (node (lf 62129856716849) (lf 8781532962685419290638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957988797898440714) (lf 878307490654584856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 1080947481506611224) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1513271053890756686) (lf 936826795805245454) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523849851)) (node (node (lf 35736342749209) (lf 1080958476085461003) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810909) (lf 9371846796239801221150) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553096568988) (lf 1112503469786923068) (lf 138553096568988) (lf 138553096568988)) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3490121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344124076) (lf 1080990367493259366) (lf 128655344124076) (lf 128655344124076)) (node (lf 565315) (lf 1080962874132398132) (lf 565315) (lf 565315)) (node (lf 1925347) (lf 7305604284502109274124) (lf 1925347) (lf 1925347))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 1026919680751468596) (lf 97318524526737) (lf 97318524526737)) (node (lf 745551) (lf 806222408020246540) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 7305757414586021543962) (lf 1007715) (lf 1007715))) (node (node (lf 1946378253) (lf 1026927927893983260) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 6641602571436743295004) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 936833390257528858) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615677)) (node (node (lf 106113677910169) (lf 1135014320159031342) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 9371756729744811786280) (lf 139101174472885) (lf 139101174472885)) (node (lf 12913288357932333449294) (lf 1112503470458011718) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 3557138473) (lf 102262634995770) (lf 3557138473) (lf 3557138473)) (node (lf 4228341791) (lf 7896017206044386557996) (lf 4228341791) (lf 4228341791)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 774704907478728732) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 1144024264971583560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 8781532961585907662860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893319) (lf 86871082819614) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497287824) (lf 117657408634966) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14027432077) (lf 891811141905858572) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 8781532972581023940640) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 878297596123529256) (lf 18144022454287) (lf 18144022454287)) (node (lf 67624059232283) (lf 9371846795140289593372) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430150809) (lf 936836691409895456) (lf 14430150809) (lf 14430150809)) (lf 16980517057))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 11745419427) (lf 1035937878545055816) (lf 11745419427) (lf 11745419427)) (node (lf 35738356260913) (lf 8412616112101741101100) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458762415) (lf 1080950781652107294) (lf 131404458762415) (lf 131404458762415)) (node (lf 40136939708425) (lf 806229004821676040) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 8781370833098833657870) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893321) (lf 131954482741360) (lf 10268893321) (lf 10268893321)) (node (lf 1098981675520925874) (lf 8855148807692109463576) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16040730831) (lf 792711607729127438) (lf 16040730831) (lf 16040730831)) (node (lf 1135041811574325428) (lf 8781532987974186729532) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 8412490003615593103390) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794203) (lf 936845487502917680) (lf 1794203) (lf 1794203)) (lf 3211529))) (node (node (node (lf 1188989885655097350) (lf 3227973) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416589993) (lf 126456924258400) (lf 12416589993) (lf 12416589993)) (node (lf 106115557171377) (lf 9372026947921477763116) (lf 106115557171377) (lf 106115557171377)) (node (lf 126459139653800) (lf 8781587002582412951560) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 114910844559497) (lf 3506547) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605737) (lf 1080958478233501740) (lf 35737416605737) (lf 35737416605737)) (node (lf 13490512009) (lf 891787497708085256) (lf 13490512009) (lf 13490512009)) (node (lf 16175194321) (lf 6493974574551758274586) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073885339) (lf 1080971123154092056) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515671) (lf 7379409283991684235292) (lf 1515671) (lf 1515671)) (node (lf 941365585509941392) (lf 1112519959374577678) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833451)) (node (node (lf 53328528777241) (lf 1135014320024813612) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714816837451367415836) (lf 9372026940224896368670) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510305367) (lf 891820483057057843) (lf 6510305367) (lf 6510305367)) (lf 3326223))) (node (node (node (lf 7379454317793767399556) (lf 3244363) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4094042157) (lf 131954482544752) (lf 4094042157) (lf 4094042157)) (node (lf 1614019) (lf 864793389479493690) (lf 1614019) (lf 1614019)) (node (lf 7584178221) (lf 6936696424625011425292) (lf 7584178221) (lf 7584178221))) (node (node (lf 5704458259) (lf 3391869) (lf 5704458259) (lf 5704458259)) (node (lf 132503030849705) (lf 864793392700719162) (lf 132503030849705) (lf 132503030849705)) (node (lf 876611) (lf 1112473779751305228) (lf 876611) (lf 876611)) (node (lf 111830139851395718072385586) (lf 7674728324857902694426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911069) (lf 1135014318951071772) (lf 4093911069) (lf 4093911069)) (node (lf 8120639541) (lf 774704904257503260) (lf 8120639541) (lf 8120639541)) (node (lf 1531287650685304900) (lf 1071955127940530202) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980598973)) (node (node (lf 106113677893777) (lf 900827139937992756) (lf 106113677893777) (lf 106113677893777)) (node (lf 103915996946589) (lf 9297996775047603634216) (lf 103915996946589) (lf 103915996946589)) (node (lf 12913288354633530064926) (lf 1071971067906097203) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p47825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f428f8097002602cc05a81b9059605e429b8f04a0fb41a40dc81791e0541de2848166a02741bc81e80bd0a5609fc83b819d0372404c29384fb09f213dc78186910a6e22ec7a688f90fe641f40aa5077a07a41ac83750138a3e149c809506b8a4e41a281ed09320de14ac143903d20ee41ac0dc8537210a032c2939096a10b3a8c0bd8f04a0d741bc295828720d641de8298ea0a07b0a1c83782d309f242140ce81b90a6e40f483b8690a10f007482e507789f6230c83b88a31cee1f44046503d89f613e481e8ea2a10b41bc2958287211a41ae0658527016e14dc165906aa0df14ac842906f1e82030428f853721323d0a837d0850a5641bc0b7817f0a4e3c84060851f0a6e025c791907980264092837c52b210a09fc27c909b088e41e40ce908920de421c84e509f802a05aa84ec51f0182149c41382ed053a158c2b38013012e14dc0c786e31e0941be83c819d04fe13e48378690a113111c13f84f90d2222f4460906f11f6232c7818803109207941ee839b0a4a063c2df816b002a025c0999088a0f3426c223852b20f24212843c8fb117a1a4283cc27f20f213e48438690a13714ac8428f210182147c29b8f232133149c80b5085a10a424e74a828920a542168429092a12f1b8c84ac51d0ac5424e2958287211a149c29b906b21231b8c847c51d1fdd423627d84f9207a3a82845cf2102ea3c0a844c0bb0182396a83cc52720c213e472d80c10d2202dc83c88bca10f22f447d8827049e0bc2842c18302fe3a0a841c8cb1091420642687d2a0ff161c2ea505b89f6416a83ec39b059619d413d801d0169400e27d84f7200541ee36e87910d95201e4658806a0f323ec14e882705d941be27d84f720dd41de27d84f7117623e43f9815505960e6c83ac675053609da839c6750d9541c633a827b004a1462837c8bb11f21fcc801506d8dba1ea2835d0531d4541a605e9059002602ca833c6750a31419605b80b920c701040765061808202ec059505f8082030c059505d8cea09ea82dc1810119416629280bd20af065404b5055a046223a829c4f92081414628585050c721b84364504f832e082a826c0c920970b0405a5049875605a2823c1fb0b5d41160b9902101e23fea3fcc8cb0ff1410e015807a8f0b1dfc3c2871ca08340d4045503f8dba1eaa81ec6911eee023281dc45d08de0dd281cc507206f0cc41978026a06b3ddc3485033849e089a818d01f1ecd40be31c84d1096940b612282f0a0571dd434850299f761eaa813c7ab0d721e92812c2cb0169408e451882ca04302040be8088a03f06f40df83749e9f08c47a7501d811e3ddc347501b9146230a80cc52301390d0619583910681405e3718562a02b1f5447c87bca0271ba42b1501186be0d6c0e74885910a140a807c85d11114036045900b8aa640263e9884d11211f0647487c0a00f1f5c1d2c8fb11790536192814d0749242619283a4920f242448350058b6e06bc0a9500381e2054a800cff501153ffe3eb885d91f621727fec58709313fee0a98ff99ef61f227fbc089091a3fd63e9884d10c93fce43588e90fb13fc63a28f4e90af215c42c89049077242441d4fef89da15727f6c14300ed3fae0a182049fd3160438e4fe788721b2244ac90111293f967418e81097a3a12418c3570ea220c448488ea9fbb0e243a08fdc903b207412a4fe390a623be47888ee9fc304e47efc7b711e90d1619583449fbb09543a8881d903a234c47941cb86560e341a041c7838e0dac0e548d783ce1f2c47d88028f731ee442b47ed8fda04e245bc8d3116d1eee3dd88d70dfd3f6e3dd883106ad3f66429881b91e2206a458c90911611fb63f688f110a5234646988d09faf0e1c12a8139103a234c3f74fd58e760d0a7e9c4f31fa3050c03d47f1897a33823dbc7b70fe13f3e19687490ede1c727e3c7450c0e3f1a19fc32b067d0d0e19583429f9b1d741d1c32507453f2e27980789133242444c4fc99c2a384425e8e129f8f128c31847e791961f9a7e2c5bf02cd0cf6195833c96e32dc45f783c317f13f0e1c2837f17dd3f0620b8f87889e0d5c7c3884e9f7f06547dec02d012d3eee236845b06e93ee645f8fb791d2217a7b2c02d1ec912d624084b49f6b00b429180989f670a040458fb185d63ebe3e588fb104d3eb605980b500f201dc09484371f570e5c7b54fa9856e1b223d9c08b0f9a1ecc42f848e9f4f11dc7d2c623091d3e8e23b848f04563e8643188139146204a7cfc2a701453e762a085609ee73dcc0454f9b8a7e1b7c2b0408b8102022a7cac0d91f293e6612784bf1f2f00d403040a38106028a7cac2951ee93e4e15a80b49f23007400b8f8f84c201e27c6c90111b1219e47c88669f17203447d87be9f131b543474f87921220c27c2c025003a18e425a4f838076028a7c0c53f0ac13dfe3e48f7d91f21f5209dc13b06e93dee47c87f29ef31fd447d87d69eef230c45187d09eeb147c04c4f7384523dc63e6880f91d2203a2b3c541016915962b285050acd3dbe1a5835308953db6395877a915322ac4544f6b8e9608f41ba4f69886a1dbc1da4f678a8e02e27b2c52309353d8e20c81db089d3d863a486c11ebf09043214f5d8d3e08d41564f5b8b3604842d74f59860e3d5e049829a9eab097c12c83749ea7013c25c4f5186f20ee42244f4f8c0e18ba3a7c7410e9d31663a0874518b1) (q (ReplayFast.packedGroup 6 0x451c04080890fa21f4c451884d118621943ea8ef90b7e41fc79e8477051e188c8aac4910d2a15e48aa507f8a4241fa3eac0811ca200cc04487c911f21f540d780a0a28f036c26e9112a22b184401347f383163be4078808101121f2447c87f32009217e79591371d2e44547679145226e3a5c8a3915710bd4566282850f0ba9455e0b78dd71ba605dc8a98ef890bf394479e84bf10bd45563ba85d6a2a703240dc8fc5040e006c07b845908d602c48a8c2b906e9233645188cc90bf44dc74b84790c46217a8a7c12f0b51217e040848f10be23a414787cd011d451e06491371d2e11c48a3816f040e06e48a6c1771df1452e31286270e39451e89b8e970192451a10cc219021545262a382c10d91451e290847f0102139c2c3849709321864009828f203a199c7a2904b8a8e412a88acf2b228a11e47289147222a05bc2508dd70a42139c2c385d50b4a16ec7ad51159ca211e488a91479e7a12fc8a051159e5611c423f852109ce161c375849709321eac30c80170eea445289ac0d50a4a44d28a2c0db228713cc8895141851e188c3d9513f8ed609e289ec0830f7e1f5c02f80a1025e06741015133808644ca89dc2bf063d44e62c385a6a26f03542928195226b0a5404d511981024462891c0cf224544ce0228374a263035482bc52520ad44be33386aea25b13cc728512b8eea186434a4fbf8a4203547df482186ae20d44788821055944a63ba85b10ba5449e24791259f721a3a891c525032a448601480968f8f21343e35119a232445a88fc5211f7d44762c7812f0b4d446e0c58fc4a23322243e58088a22f13042aa5115810602243e887c9114623e446187d50d2a1a347c1827d0cca0a7413a5113828601fe130807d80fa004c03f51118cea0adc13a510f89da16b27c6c3570dfe3e34419510d897616ba166c04b059a02d2885c1c106e944262dd871c9ed33da485150f3897643ca77bc5311ded441e2798076a20b098c1ba51038672044241cc35710b220e2880c12f0b5d1fd647d87f4a1ff0e4c23950778cee41da87ec37500960b0c05c4fab8b5e198c7d58658a1f7198c330860d0c8543e60ff87aa9ffb11fc29084eb00563ff287bc47f0a36126287ac7bf0f9723ec3e550f38af216ba878c13300bd43be1968f68a1db006c05950eb8dc642ea874cfaf05d9439e1638374a1cb1e5416786caa1ab10b486a81cca1c70e54870d0b502910ed6196843307693fbe16586751fdd437e00d90dd85963d9a86dc99d13920b644e050d9865a0ed286bc2cb0cea09d286ac35f08e5434e40381e4a1a31fcc08688f90fc1433e22382eca19b19e438e408d8a62023245ac8f11169432e33a8276905f213441750c98ade1c72863c12f0215236646c86fea18b0a7412282e8a18704bc0f25093859619d48495071833a419282dc2cb20e13fbe05c86cb003a416a046c08d218614dc7f78f42a18702342958f40917b22f447d8888a1830a74176508d8a42423285fc7bf0fc723ec3f150bd825e082285dc4ed0ac942e6374851b217142d61b58472a11b11fc84685d2811b42d404650b989c215727f7c51d0dbe149c7f750b58a3a42d285bc39b07b142d629390b38dd23fba846c58d0b0a4232439c8f110e542c636f855c8fcb23a43f250af91de229a856c7f311f2216a44ec8f1113942ae24286770a3142a633c8848a117010406380b2a0f3085401348498cee1c722f2c6e90ab902364248527011a14ac1438ef70a723b6483c8ef70a4a1dd42f2909d033a3c8422385391db2149c8458f030596429472d81332006429e0f28bb58fe623e440045e58a4a427429385391db23c842238ef71bee422c78181a1059602dc05c80490a4a2ed404985d916c616ec2f2859b16c12ed65da8bbd178217ac3ce8bc2a14b010405d80b4a1470b2c8395079a0b202f483c50a1808200a405d8078a13b063c84dc5bf0bb120264268808a11b20b428c50318dba1e82416c6730ce21c7227dc44703d102361438849105a423477b852b1d4214e476c808d0a2e40c2046c77509f613dc2ec85d302de062c2bc808ca12709ec00e80b8811b3c0c04680f10f921f3447c88e90fe61f940ab83c50221423641688490a163bdc29585391db240c66fa8df70eea149c36e82cb0d9218ec846835f009240c2846d03b0f55416e7b4827a905b0a1c29390930a563a84790905b088e14e43e88ed9114620b417682f1053a423405a8041049e396a846cf211d42416c3e888a309f2230c347861903020b4c076908d213311fc01584e90935425e00e827aa1271484143852b1d423c840c0908d89f613e42958ea11e8e0234844c7d11146230c842c6230d1d3bde29585371e99212677b88490a723b32829c0f10215212613f88489f4b14742af484990923bdc82990850a7213e434888bf11d2217c06b851f0a4e13d47df855f1da612ec7d250859dee14ac29c8ed8a0fb0e6c13c5077842a09ea835c4f10ac9414e77b853920a639aa424c84902fe41aa465c4850e392126143906b088e13e434888c11196212419c83e0a0df04cc02e506b9dee14e475d503d830e41dc04b484591f62112809c39508e53bde295852720de40f405e90131e82147c77b816f012e004c05a82cb0a6e3d0a77bd01320de40f427c906b033a06e477b900305061ff4348884d1189404e837903d017a14ac293901302de) (ReplayFast.packedGroup 6 0x460c06d91858286080a8c1cf7d1ca24606019917f835e02828becf2b0f923df43688471040e032406d8ecf1ca200cc05081af1df216fc0b483b3076245ee3cb87a8a03b08743d64f858066028a3e9c28f1f0a3b3c3e981b9203a3be28bcc51104e9458e2a2804d20491f4e147808b1f0a3b3c3e9828f0c1242048b18f4521bf45e486f8fc4a2f30b2c77c82d3010e02047b3801d009a3d0423c85b7110a19948b651638fa2406c840808103a2199c348868f0eea1ca48bb829d22c63f142df801b0bb2141405c5177919a408c17682eb0d5e106c1c08757089645d642b877aa2c73be414e85b7110a11e47a0914d8a8a013405c4f85851e022c8a6819d0fa60b4c04387c91efa0284052803b053a0a9c7a08f450cea41d48b1808705a641d433a854309023e128b1c54321de458a8a6c28f229a45c63eb91698f96022a8a6c28f011645a414787d30c121f44811914d05da10f47f5514d8f923dec14787d3229a3d141698087053a41d48b991711df145ce1cd81af0b6e02840018158a2e3021c3e982d3053a0a3c8a68f450cea18247e2916f804245b614d8274a2d7050c2d65169851e1f4c8a68f45013e0b4c30480871ba6375c72880e7011600cc10182070f9a028c050812f072a1f0414e81af00ba3be412290751f8a0ec400d802101ee459e1ba91658c76090a8a6d14d01153e160b185190a420a6c79e88e304ea12ec7c251638c721b3a8a6c7c91efa1f4446680810cce0a9c87280a3014a17cc0038834a2830a9c7c15119835e236c88bc0030141439633382a70d5d3fbe7a0804d0c723d4626d84b48fe70a3c80e46098c121b440c5816f051e023c3e487f30daa3d147f78f511d9d41ee31c84b49fdf3be46e9901d0a8e3fba12ec04d10b1095e12b825d06e91fce795816f051e023c3e48f7b03163be407887f31d9e032480e907aa147151402680b2a0f70ad405b80b10a22007413d839b0b6e055a480c0330f923df4051460983163be40b7828f011e1f247bd86090a4e400c0ce890120be3d3a480c16f051e023c3e886090f923dec0c58ef9200606744808f2b011a149c8118e510a723b3c02680b9053a411612782ea8c1305bc147808f0f92062c77c80810c121fcc767901d20be151c2a28f451e8216dc333847910691fce0b787f2a05f03c446d4ff78a424582304c9011e5605bc147808f0f92062c77c8e511ea23b3c3048ff7203b067480bc5b71ff53fde7a0804d0a8a023c3e48f7b0fa22334811901b01e23fdc05c869111e20a74165872905d63d1412586ad0d5e181c318875711664016457877a8c1305bc04787c91ea23b3c7288f7b03163be40788dd11baa18242808ff7033a4532304c08f0fa2020401a87c901e211e43d687cd0fca1f0480d90810d2223c444287290c121d6c2dc8f99043a224c08888970afd3fde280866702ae3d147d6c39b1eb7151c8494f519ef6062c77c80f102de236a480c16f051e023c3e48f7b03163be416987d3200606744808f4f8a723b3a480c527019202dc05982c1009a3d142998f4091ff01047d648fb81023fda47cc085208923c6040901c91d31d347ad48e78a524462472c529222d238e23b914091c314fc80b48df8a8e439246ec67320f5236e042900491a71d147a746318e8a18c2316c7450c5918ce3a286328c5f1d14317448d88ee1232248c4770921122e23b848a891f11dc24743a7864a0e9a1d0c32507411d4e3a087528ea31d043a845938e8e164a3c7c7430f1d12ae23c84aa82b302140ac4151810a05420abc08502ad05560428154895311e42544153810a054a052c0830149029e04180a68143020c05044a788f2129a456c4151ea102260408088811f020404748838a8e428a42cc543205d210642c884090472164411481f90b2207a426c8f1110520ce47888328f6b21343da4815909a20523fec84d0ff91f7e42687de915723ec456487b91f621ea008c8fb0021203647d880c912f22ac44b4877915621da43ac8d310e9236648088d8915f240447f483d920220f2451c8a3115d212e451884a90ff23a443f47b191d21ec2435c8e910d520d647c88348f5b23e43d648c791f2231a44fc8f9113d1cc64738730915f239439848ad91c61cc237fc8e10dfd224e46f86fe9107236c37f488191ba1bfa305c8af0c1521fe456860a8adb224c2b645039102140a43ec87f0a0521ee43e8502906f220c281483590f6140a1abc83706ad20ce41a83568f5f20cc1ab40118f5e00423dac7b500211ec63d880108f5b1eb40084f838a6a020c7c151618056126a7e1c3891f8512e624084b8896312042584f5389023d4a3cbc7490f2d15de2418576893311fc24c40fb866203ea7afc74b1ebd190e3a58642896f120425b44b3890212ca30bc4850c2d125e23f8496893f11fc24f449d88fe127224dc47f09353e162a18f848b371d342cd42cd8a8e0b32845c54121153d9623f8f648fa73cac3e991371d2d217e2bc85d48fa7217c7a08f2b0fa6457e0649155809a15147c94ffb810205dc7fd514d810205bc7fdc0f11ff6023a461c02104da05aa3e9cf2b10be3d0476787d322991f5642e87be8fa71f540b791571e7a11dc2df828f0c46022c3e887d311462134461886522a9457631b871ca2b71bac3d451578b7e41fa8a6cecf1e56217c7a0914d0fa9451e2a18518a21316f488447d58fe6))) (q (ReplayFast.packedGroup 6 0xb3480f905ea45b030c02090258a8e4092826c547209948ae04592299fea123a913c73b06894896078817711b5488e0ce8fc4a44312a414e862b0d91487e8408884a43b0b2c13d521b8b860ecc0b552199eaa198290bd01500b945fe29c917ea42b14e47c252138502093c9008f969fe712a47f98f82a3cb479402f5211811643d4030446b809a151406490a3016a0ae480f846b241f0514105520d84fa022a905c1b9017148262e0871ca40f032412b82c1059a06fc0de901f1eaa11ac18f520582ee46ea8ffd1ff0111480e1408f99240343d404551cf8fae1f643e5885d0f82473c04551ff8f9a1f0402f51fd9e8a47ee2a1907aa3f3163c2d351f78f96023a8e0c02b238147d63e4808e8c1318243d551f3816a07c405c51f1886a1dbc3cb4357916e0d5a8f7c80f0f9a023a8d7c53b235d47b607891eb8fae1fd446d51e98ff2140a8f3c477006a12fc3da8865091947963ea848ca3c716dc44287fd02a5162e2c1858b0e3904ee0a0813aa3c321948408088a3bf1f2404451cf897e3e5c110848e9e9f10c486c423390ce1ef209bc2331d2e04dc7a781370a4e473c76785371e8a0b2c29880b5009a3d028e7c539026d4706269804700ed3d3e05e8f4e826f08cc74b91cf1d9e02f48f08fbd1e7a11dc09b81b91df216dc042819d2246149482c8e510136006413e80f10c460a548ef8f2b0a06221443e824f0ff220547db822d2382054a8f0c233032a3a5a8efc6650cce3d142a382cb0a3202d484b91dd8ee20ed28edc37523b3048c0938026a3af3df405051d58ff21f6c05051d3897e12a28e7c137033a08cc74b9123032a394401991cf1e7a188c8ea80d501423cac3eb87d90506093c8e951d58a4a00cc04d827d052a3cac12780a10fae1f648e9c80d10ba1f041168491020e01728e8c7750d25473e1198e97224639440198525026e06747df802d1e5602843ec87c1049e018425d85870931473612282eaa3971ce431451c9803601da8e3c7170c51471642d8f7b11b546fe14a9110a3731b7436451b78c7212c28bbc20d20b941a624d84990b061ce4312871c9f17436483b47ff845a044430c8579093d0cd60238026830b09d413b820d07361ec43fb8156826f45dc1198e9703a237446ea91231ca241a47678033236e46e406a8f2b050646fc79e8623049e471405180a108460a7c0d781b3030a1ffc4198137066a01747c5822ca38b1f5c406885d238708b48e0c109092146fe1198e97224639448bb90691d9e00cc0ca91c1014206bc8df51c184663a5c292802d237203547958283236e448c728917720d23b3c01987d90f821f5c406824f00ba018425d849b0c32040c11651b9a36e08cc74b91231ca245dc8348ecf00660654292911f0136025c79e827d002a3f1477c8623035e0a54795824f01421f5c3ec880d0f8208b4081805ca36f08cc74b91231ca245dc8348ecf032a14948db80d51e560a0c8dc8f3d2386471477c8fc50b7e47028e2c033035e02843eb87f5101a054c0058623049e08a28e1c5250b6216dc77c8fc52383008c33a85190a86188c7a084bf1f3246f63ea848ea37308cc74b819522ee41a476791231ca200cc8dc91bd237f455c77c51bd835e02843eb87f5237703c40a951b984663a5c0ca85b120fd46de0ca8525012e00547e28ef9035e2a6a834c54720d146d62828096a36712fc2465193828601f28bbc2331d2e45dc76780bd1e8a199c891919320d2447c72882830daa151479e8f4108ee188c25f9126a2ef45dc7a24fbd8a463ef28d8c2951f6945de1198e9703a2448c7289193054e46bc3eb87dd074a0a0c36a86670d221a3c3949176a32708cc74b81951e5603548c951af80663e7a8d6c14309e616ba8d5c58f0b4946a646c88b2a34f17c441a51a581b6098418f51a38a1e0ad405b51a18a8a01348cfc29d017146764208910a337005c13a5199836620e28cbc6dd15bd465609b805ca32711c41035191835e3fea8c7c471207d463646686aca30f03c40ab517b89d601f27f7c62b0f161aa23e9c6ff10820e8a119c2330a4e1f4c76785370a623fbc7a247d38a7208ce11990de8c131df48bd423384661f4c30487c91efa461c7a2918d1d9e06e43f98ef8a31b067436880a501420a7401d8f41231719d48c4c5430c721b228c3c6d11ba6375c36a8f2b08e2461c76780c9037e06f47aa82b5063d461e3e48f7d033a374c6eb918701b60984105831f023a050421b82b106e9461e728918380660282119c23321bd45f616080b6a2e70a2404550df851e022a468c543096508ce84087d30c1208cc36a8f4511a2437c76748d18fa608cc36a8f4505a618243e480871ba6375c4688ef91f8a008407b867522e60a6c13a82c520763faa8b9c09f05a61f343e087c91efa394407380330406028c09782db00b923461698f7b1efa45cc0d780a5053a41d2119c7d30c123cac8be82331d9e095e06482c10a8e02da119c6090fa645f47958dd31bae460c77c8fc50036008407b823301b6080c103814108b20dd412b837b85764592119c6090fa6460c77c8fc50b7e03bc011917d1e561f247be80811ca200cc05080a308460a740d982330cea14642908f3d11c612fc8288f4084671a5c79587cd0fca1f043e48dd11baa14142a185d51e8215e423c87ad08e208cc102812f00ba043c1bd86db11a20d5a8c1cf2b0f92) (q (ReplayFast.packedGroup 6 0x2ec964c525031e025a960c8970a4a225c01d9107252a3cf409b8f17031e16fc92c92b58fae217495a52bf86fe1d42883cef924fa3b3c88392b9810a4a5479e8477026e3c5c29385471e8a4a6c2db87f90cce140a883c27124fa3b3c44b90610176010401492b9023a441a95cc89720c2429421b80bb008200a46e98dd709e6441403c52b1817601040149106a4fb3be409b8f17033e14d401d80a10fae1fd494d427184e24ae400c8013112e14949588e51252a3cf46e98dd7097612fc7a08545096a12cc31b859524fa3be495bc18f0b7e4a369628518a4fb4ae400992951e7a394425f8f41097647ec7a281371e2e11dc042928c84e3225c95c80190026005429292b1252a3cf493e8f410a8a4adc77c818f0b7e05ac28c82710cea02d47a28623017e123c795886325770a0c80d8e96a56f4ac493e8f410a8a225c95c8013026e3c5c728813325361fdc3e092baa4fb225c29281371e2e394494a8f3d006a43c43df885d24fa4ada95ed2c102194ae695892b9009a151424088970a4a374c6eb92bd1df2063c2df8519257e4b1e25d84b5096618dc2ca92c58bb2175439a87670e394b0e26d91faa583000c02f52bfa562225c29292bd1df2063c95c85bf013a15142408519026e3c5c72881332582018c95f80ef04de05aa960c897012e02fc1278f2aa57f225c29287bf0fc6217c08652bda5624ae402681371e2e4afc94d87f70f824af425d91faa57f021409b8f17252a3cf423b8f45251b4a6c3fe928ca57b04dc78b8e5102664ac495c804d0a8a225c95dc063049e3cac15a80bf01694ae67a081371e2e4a5479e8e51097e00d487887bf10ba1fd444b852525364ade77c818f0b7e4ad62ea92b38af21232958ce51256200540098ecf0a723b3c95a8f41112e149401981371e2e04cc6e98dd725663be40c785bf1f8a05ac0ce843323061f643e0805f097617542ec81cd0b0216243b585990e3a18dc25b52b5806604dc78b92951e7a225c29a84bf255243c477c87bd031e3df47e2819d23054ac644b85251ca23b3c29c92b325623be2959c1371e2e03c40cf91eb23054ac644b8137031e4ab604b92ad01392c9658f84a3164945f605f917ca55f1ab446687dca55b0a5407552ab8066400a954c03321e21efc3de87f51efa400a953c19f23054a962c384cf09314a8e14a809c82030404115529981a20a5404c5295912e4a2601685230b0e139c24c527d81e204dc78b87bf0fea4a02927c5370d593a5e3118f88912f3a5c09b8f1702fa3a5c944927d252a4a6495180890fa2406c74b8f2b050204dc44b924f1d9e374c6eb829b0c463e247a28675059609d400b92a49f13199c7c452a5808241940e081c3220a01ec0a3847306ea436c109802702c209ca951d24f1d9e225c94bc041252d4a5694a8f3ca4fb4a5493e8f3ca20b096c88252a1828e04fc1ba529f89e6010403b8079028e04fc12d90e706ea070c058527d9d2e493c76785471e8a143c2828623051e023c3e887cd20363edc248857924f94546059915101694a762448a2aa51304dc78b92891df14a6e0789280a53313cc44b50e78586439a8a8c43722a14a5e0628f92a52b3ff444b52918f960222945c2b504f5492e3688660912f3a5c09b8f1702fa394444b924b1e82493c767804d0a8a12cc2cc84b51d2e4a2c79e80890fa247ec31e901b25223d12949c2450cc54a466e98dd70c460a3c333868f0d261b4436a877520523caa947c77d0f554a3629b85b70cce2212945c481249e3b3c2a28e970a42161c24b861925163be42df851901121f4480d828f24fa19d47a2528b826e3c5c944ce97250f06842db88f8a50b210437f528386b60722940c1a124ff16dc0a9524b9d2e04dc78b924f1d9e374c6eb924b097e3cf423f85210b0e125c0be86190c4e1894147808922121f4480d927d1e8a151c833527d8cce49ee34987750ba5086610c87aca4973a5c09b8f1702fa00d4925524982fa492293cc2cf20c9494e024804b06e9442e0e1910a912f49e49294893912e224a93cce51026e3c5c74b817d1d2e00d425d924aa4e73df49334bb5976a079a40bcfdb102e095292ec6cb0c8a1b3a92bd25903ce201c3ed524f9d2e04dc78b817d1d2e493c92e8f4124ae238c09b8f1724e600c40d38539006600dc01c80031ba2375404487c90f9a1f3c7be87e5100e029426491fb10de3d141558fdb24ef04d40f28379021549d60288374a4e704dc78b9021026e3c5c938c7c924df3df492cc53924b1400e0cf9003014149b6078810ca4af493c79e8e97026e3c5c81092570f923df492e8f410a4204dc78b85870932004c8fd8f450a76496292bc03324ad49ae92687d6a4d304dc78b9267807614d492c5265807614d40cf817324c702847bf8088a4c3199c34f868ea4bf18ac32f525d9d2e00ec29a81371e2e496e81087c91efa49660d380a0a4af3ff4728524f89b63a5c9278f40a4ab04cc544525389b63d02928c03300bd48a69148088a49f00ec92784bb026e3c5c27990f11ca1493e09b8f170f7e49363e59020a49704dc78b92498112491e3e692458f8243c2921c27504f208e421882d0a48309d400b809ca47f00a40678096a47b18e432e523b8fce1f3a91cc5431e8a0a9c9195237842a185a80ed01d022145c68b88f82a46b0ac413a52338a7206bc05252318ed60ed2917c0c30a8e) (ReplayFast.packedGroup 6 0x11bc28b850f0d920b14993859d26e70994330537181220a6a9b7c74b040a11a42df85bd263a4d849b19364a6db03c49b3536b81e24da60bc9367a3d648ca9b2d05d20ee0cbc88453638d821adc3d05361840a145c28785c50f061e6c3cf86c526c216a211fc17916cd04b62898021003a005c096823ea6c31d2c2dd84ad06ce4be631a9108895b166c25685aea12716f42df85090a26143c16592f92126477483a905d002e4162849c205263a424a858c53f21614d7e333852d10694d7636c8556a3af00cc8eb87c8a6b70a2436a8690a22f445c0a953598052033c03b53578af2175a2eec03b0951175e2eb85090bb94aa60b892a8a6ab05cc9a9c289011d4d46285827aa69f049c08e8076a69b1dac988534b80ee01e411c92a0a69315042af534783320a6404d5035a06a023a9a2c03b094d4d0e29b92f2a68340242ab533f8fa2022a99ec50b0a120eac0b5933b804209e299cc035094d4cde807848ca55704cc0b880f1021a1f847be8f7b25554cd6009801b0b7e063c28c816b04de02728dac029236a42927ecc3811fb14cce1d5816aa663151c852532f8e461d3a996c05b1fb908fe0139037047e0dd27ecc2551fb2113a3b4c11703b204e23b3c7670ed21462995c1f501560732994c4250f1d4c9e26f804723f54c9625e8552a64711fc2908518a64314940ca85d48f6711dc26187b2a63f1d84484531d8852436298dc04d0a8a02d298cc7570f1d3f7e7ef8750a62f106c22553158832112a989c51b22c1100e2018340a623056c1da530f88324c361c2875126173f8c225530989f2222c2aa53078db22392982c52f0aaa3d14051530381b2026a980c01309694b7e04181af0b6e4b7c05052ff81aa026a97ec7cd1f6e3e9a8e7d1cf1f094bee16580eaa5f30ad433a8547209a095c28c801d03724bde8ee905c9d9f3b3c47252f588761e5a979c5d50bba16c43ba92f1906a22ec34852078dc2481a8a9c18b22a54bbe0c592ed8b7e1752975c5170ba94ba60248fbaa5cf1d447f18448a5cb3cac2a952e38b7e05aa970c145027a0dd2963c7750bb14a568eb87bca3c71ec43e6512da3ae221a7a2c7df11213cf67be9182902b20544624f2b8f8e224278bc03524913b3e435888a9ca3223c2aa4dd78d1e374e7bb808a912f4024045421d81e2478a09bc8970a4a374c7288dd7008e225c014821d02de04dc78b8097013a034405d827d1e563b3c89684bb252a3cf48fd8f450a761b541538e97117623147be882f014a4ab60e982eca3fb3df4412512d912e374c7288029043a05bc04e809701a23cac13e8dd7008e44b494a8f3d1f4e218c80d8e9723f944b66e9912ca4d314e40d380a4a473001492c512790b63d067be92989df3006c03d4dd79e82375c7678897043a05bc09b8f1702e249a477c87d70a4a16fc42e929524723cf26ebc8971ba63944014821d02de02ec29280969ba7225c29292ad043a05bc09b8f171ba6375c0b88ef90b7e4b84240804d0a8a146496392ad25c21514240821d026e3c5c0b88ef9252a3cf497185bf112e14643328477043a05bc00a816b04de19d404d8f45017e188c7958283224d4b8e9708481026e3c5c10e81711df216fc44b92ad0a8a146433292951e7a11dc0b78097013a02fc13e8f2b0cea3d1431191278daa449a970c21d02de225c94a8f3d1e824b8c04d829525c14b8e95688971e824a5479e80bf25c33e6479552df8fbe2212956cecf026e3c5c02a821d02de05c477c85bf255a00547e2816b08664b7c25d81cd023a04a42d652df826e3c5c937c1330066017c93787bca55b08740b78897026e4ab290ec73b067d463633a921c906f463441b52dd891e218c43288130f8e08a496dc00500c14b660ce81e49f3312fc7cc52d78ed64362967c283259d4b562738f64a5a7139c968c6191ec94b3e33392b91d2d4b367d08228a59702fc14a82b5013202d428592c1803a09d27cccf990c4646f295cd01b106d4ad641c88f6a53300ec29a80a0a4ef16642594dd190760e8a340c4f300f909c61b781cc843b087444b82711bae374c02080290d0212ec05d807900ee04fc8828b5f25724a7c77c4b5fa0c210dc852421d912e149476781371e2e08747a08539034e2d7c7958dd11df209c402386810976225c94a8f3d031e16fc8fd8f45054e02943eb885d2473217c6eac6230921374609b8f1704e2011c041868109764a5479e84771ba23754078819f0a724a6c2db87f71ef61fe43fa85030fca20043ed88a124ee48e4919925909660a9c14f82a3006e163c41c85ff12221d7c3c7527d854e029210ed27d1d9e00ec041889704e200a409b8f171ba6375c0c785bf013a49643eb85d50bb215e42c08589043a03bc0b581670ed610cc0e6871d024e12144618026843b4a5479e84770fc621740088111043a124293ed27d1d9d441e288827896bf225c5db82708d03225c13880291ba6441c7a08b5f0d0202ec7cfc4dd11ff151402384b511fe12ca5afc525112d1a067678b5f0d012ede014929896bf441c7a08481112e09c401481371e2e063c2df809701a23cac29c81a716be02941538f450a86419a5afd295256a3cf255bc53b1f3d1a06767808304e2441c7a092951e7a11dc44b81371e2e3be40cf84dd038e14e494d85b716be1fdc3fc8fb70a06123c55b80930d022eda883c89704e200a488392c11d9e)))) (q (q (ReplayFast.packedGroup 6 0x43e447041158b7e16f40938197032a17241be82d3163a049c0cb85bf0b7a0b2486c816f04da0df4144808f0fa2408c1698f690e3e1c2438081950b920a6c162829d05a64eb48139363087a07fc81d8c5915ba0b9c5588ad3151a2b8408a8231070e0c9420f8830963b2d1c83a426d86fa143c2df85bd024e065c0ca826d0b92171c169816f0dba1eac5a381ff08de41d414e8c470db20cf458e4c47a74e39b25dccb4f110e15525a7cf7b1efa14e488c4afd8ff2223239fc7cb111215521bec37d1ed216fc2de8127032e06542e485c70e7e463c5a39075204e11bc19e437d8a1e16fc2de8127032e065413685c902de463c5a39075053a4da41be81371d8e3bc414891f686fb16fc28785bd024e065c0ca826d0b923da48c78b4720ea0a749b48081204e07fc39d86190b8e05bc2d880890f923df457e86b9163a2d3c2978f850146001c41a867f05360df25a7d18f168e41d481381ff053a4da430c816f1d820a44313937d05361ecc1be4afd81121f2c44487c91ef61f4480d87a10da22d3c7608ea9052203c490281570a561a541e285570bda2bf25a7c52f221a15525a3d0ef263a1e9258ecafb152e041c58e437d8e3e1c2438081d10e764eb4104931d20ea0b1481d811517720df45a28c2907162d321becb4706fa041c6238b4d9fbe04e25a3cb4f169a2d1c1bf8751078a1d7420f8dd111d52ee65d98bb9020e2cf29d6c1f326224e8681390749ed3049c2e393a11ed14eae24793a99f4208b29d3d36d1cf147de91991f70fad4e863a685a8a6cb00cc01d8e129ed3145c0938197032a3da4849827909160adc14d523f8c72136c330516d824a009a849c32f042a4422245c48b26c93da628b85bf0b7a049c0cb81950b920cb487790d9263a1e9c1b682c90dca442410a916c84db0b2c8f9801d20ba0cb436e8f68824f049c8498127025a16ec2df851308d21e1c14b820b040a175c06180a9037a48fc39e858d081603ec017826d004d48fe3c385d7052e0b2c245936504da48fa9c9c6350d914bde31f84b8a47f16ec2df85130b0e03ec0178026a0f31fe43e7808e8917145c287874b0e921b3a096c2cb0b7616fc28b850f04ea09dc00e8215016a3d9c0fc91dd0f0e10442eb873d1f9e1e92093c5bf025a404409392f7024e16fc09690110a2e09e413b936f002e0cbc10a829d056e0b2483c81cf06e60cf48848783204e07e42458a9f151a040c568448b851e0a0c9b44127891616fc0968127247e4e4c3c193a7207d48fe2df812d0916049c8088509002e417416282b704ca48fc036820b25f311a414d4127a022144c8ee843307c609b414981cf04160dbc093812304ca01b4013448b825a16fc289848b25f24e84219826d23b2073a9d0d2f9091604b49d093938b7e144c9c981cf06e6049c091936504ce009a9d3c50903f211a423893a5812e0a6a97cc48b025a16fc28b907923ba09e413b832f042a0b240e78373274541e62df851308d21e1c208840d0bae0cac39e8433039e0dcc093812320f24422245c5bf025a404428b8017091609e497bd1dd08d21e1c20885d71ea71cf41a1448b802e04b42df848b05260adc97b448b9ea604b42df80172732073c094848b08d21e1c10592f90dc61eaa97cd38b01cd122e24592f9025a16fc00b9399039e0dcc1b3851723ba41743609237274744249d0c7830b12175a7a9c48b25f204b42df80172732073c1b983670a2e024414b820b23ba1e6c82e85d726c648dc9ca448ba5f209f409685bf002e4e640e7812906e60d9c80885b10a2e14242878619273644247a9860d0dba1894364829d056e09a49ce829b22460244470820b087a1e6c2eb86610af212ec245539f867205e45c8539d88d21e1c1a1840aa7371e0c39c85d6a5f304b42df80172732073c1b983670a2e143c36e86c50f421e0c97c5399886e10cc82e490b8eae4c643bd88af12154e5e20b82d9045e3f629cac58922114e4e1b6843726c94e4616c822f1f814d8629780a49ea718fc7a9412da6c2175c2c4812ca71f14bc2aa537d9dda03c49be52bf8e4e4afa9c6c83b11f94da67398e6501e24da29c5c4f30b594e26800848ca70f14a42aa53858a2e143c9c1c74b0e921b12096c6dd02594e0601d80331c8d4dd60198060a6df145c284809d002e09e27ffc17b011d117602784b4825b08149b793610b7e16f4234931d08ba11bc10185170a1e1e843648749053a0b149ba812d1ffe09e29b4d3691d113ffe13e87a10e92175c102846908e211bc101850f0536448c06b809104ca3ffc7a984b120761c6432d84930c514dfe36c93049fff145c9bd91091ffe185a9bdc51306ce014c81b4fff8bae081421e8fff097616b27ffc6190af216fc2d885870917122c0788ffea6ef1b64728448b89163ffe9bd93770db23bbc7548eed1baa3ffc7c1537b9e063bc477f8f991c654dde7288eef1c563aa401a930489174ddc9bd848b1ca30bb404690231ca14dee9bb86d909174dec9bf93811f061f5c42e848b02f23c9a9c0c1791d814dfe0bc8f28a6f74df424588610fce4dec8818f28a6f74dec01d80351c394df69b38ec2a6f714a442d8fb71ef6219c4458153094e4de62f48552a6ef04dc0bc93671db23b1c76a8f991c494dd63d087490b7e16f4234931d08e216ec28b851326ea166c1b3812b024a442410a827926e2009a9bac5d708e2) (q (ReplayFast.packedGroup 6 0x420c3e744f789ee0282a29c7c100b921f67db887ca8a324dc01350e1872a07f4870503d8372061c81e809700361414059534b886e4d2a9a7c079269e44127bac0d31ee93ebe1788faf011d513e1cb8374a89b02948fe82eca8974154176533185964cc2a24c2eb07020bb2a1cd4391111511e14b8c18a19f09fc8675445831e0272a21c56f0b355106014943f8a4a0262a1ec33915e950ee03b865700e950e63e59172a86f16fc99954358f065062824c5bf032241227d2c0cb1f4950ce0788150a863093c14082f0a85f0134013542d81964d229f3c27f27cd40560999014a85746bc1539426a85305e48f6d1ed230314e48c05427a3fa0baaa12c0d728470a5c04d4233846643c2a10c035283f1304878541d911615663008558a8370e5c13254198efa1c72a0bc36f04c950561c8833ca827493444452918aae4a4444446cf8cea1b3aa08c26300f91ac6026888f0d62233428086a8a80b5014051519381b6464aa07c04700f150361d88272a81703fc00854098a1609e28cdc2952335068e01b81a301414a5694a805ea80f04bc10254058fba233435754038a76028aa00c04709694ffe139802102d542f60ce90bca7fb14bc01985551e5601829fdc4c111ca3cac7cb45678082159a7bac0291ee94fe60b6802104e53ec67d8808ea09f119482753f78a4a063c89041b781ee06dc0b353f5871e0cf204ac297032602529f9c04d23f51ac62a2888f110e233444f85fb0bee06742c780b909720a7431586b0a7e314ac2ab53ef84624fb63038630a7d714b43698556a7d30eac13b511d8f9a1f043e48867006a14cc02f911d094d4b2e2968554a44300ec7be88672442028a8cdc0bf056a466c04c8013002e45e405a519b856a1414285919b25954f9e22382f0a77b14f49de53e580520a5c7ba53e38302023a9f0c8bd0d1d4f7e261848ca7bb42945afcb5f26954f6e27393d98b0e30da9ebc51b099a125a8d4c6070cd646a47f853d58a3a15729e9c53d09aa157a9e8c03509514f3e3ba868ca79b44242e953cb82de217a9e4c51d21654f1e05982090092012c81d53c5a5c208229e1c6e90ac94f063228560a77f146c2668498a77b147c26c80d30abd4eee0708564a77312e432584b29ff33fe404453b7804203dc9dad399039949d60279274a767148c24c53b1811240249c352ed831e4bb29d7c071072e05229d6cb4f0f914e9e29e859aa29f163c8a753a1867209fc5bb539d82f62d3a24fc02d093d4e16019852f25cb4b9402f537f91d216929bec30104e9402e8058088a6f719d48a3c481228d2cee19c8b3aa6ef05cc0445371809a151425951b78a8646da9b4c4cf092d4d8e2618552a3ef05e419c8aa0a3cb1bb4331510d8a5a1b5c2aa50f98a42127a86cc19f02a1424e29a9344a0f314bc2a9506d8306022261ec28b011d30de2908496985f14940ca809a98571c943a84c198a4a066404e4b8395b2153c56b4b4780664a5403046e381e241e40ab45c5865617143718c2b078e2dda371c5c5078a0f0c5c145c5865a0cac61b8c1907ae2de2245c7830f5504b60cb840c8237046c61e8c2b077230da08dc11b185e0f1460d411b877e0f3460c4115968e1e1c3c1848b0236172408a85bd0b7e145c14d812d0b8a41b4849837306da4e140e786e3040e050c073448b8b7e145c28782b70dca122c87786caa0db436413a45c58f061e1c2de85bf0a2e1e7c98e9385212609e208dcb470f0e16f42df811b263a43bc836411b968e1e0c2e2811509160b1408d874b0d821adc9b187a8823716fc08a8b470f06122c16582c923ca17249b782670b8a145c28790f90dba1b143cd82070122046c88651e5823a073a8c7d1bd1fbd43e636e9384968f171408a85bd0b7e142487c85c723ee463c7a991e5168e4da41008097002e4174162813d20761d248185369a1f2171c8c785bf0b7a47dc7a991e5168e409c2c4848aa3cb11a48f2518fa31e11a481f518f822a463c2df85bd168e4e842e29075058a1b749c29363827a40ea8fbc1450229479614b8410a233208c45c50f98bae065487c411b8a26047c08d8026a21b051454650d9856e0b2414d90d904f143e641881150b7a16fc2eb918f168e07f49d045c5822a050c2e28709065a122c15b832f0a2e09e428490f90b0e4a94418802d053543e62e28709065a122c16582b7065e145c13c836526f600b46e8829a8b8b1c2438c86290b894056127805c9fbf130c02f4add852e04da2e2c709065a122c15b836506b204542e2814304c92b4e29780a291c314ac39f45c58b8a12ec62c45c58b7e142408a832f0a2e0cb413c870909160adc47082cb06ce0d8c0e7814315a609f414e85130a1e2b7401890371ba20a6c9b88195040e10f42e285d70f3e1e6c36286391ed24ddc6654f69806600d46a745c58b8a168c9b1865e9ba31c241ac832d032e4e7256ec509022a0cbc28b832d04f21c2424582b711c20b2c14e8add18b31b7433148e18dc6238410080d70f56311e3c3829a95bb16fc0978c4706ce0d8c0e78add15a5311e6658d3d1ad2017c80a923295bb04bc56e8b1d00be47943e08579111620c426d86d9011a155258ed37f19712b766d7937f1a8d2b4e6748de91aaa35e46de824f035e188c5d74a8d858a0b241ba4831832e0df63c385d684db1e1c20541278c4a18d491b41158a12049c2e481150dc6) (ReplayFast.packedGroup 6 0x34b60878d5a99df3de40ac4c5b988a1552629c5bf228d3116807848e986313cc3314be78b7e062c2ec485f831616fc42f491188560b4237ec6d50d591bee06f8f8e8deb0adc18e44f5856e4fa222ccfe70d890d360dd8459040d043e1a68def08ee13d4696808306520c9c37a80890f921eb401d8df9021e37fc0198cef0f9a1f9426c832906460444085857922011bd60b784f51a5a0d346f7810f1bfe05dc6be851d0b7e17541a7c57928bd0d361a68ffd19dd0d3601984f51a5a0ca4192834f1b460d342d885bf1afa05dc0ab8539035e47521a7c17d23c61f9c3e79020869b13d4696810f1bfe41fc0b781971bb2161c2708c370c320a2c8f7938e821f13d4696828f09ea34b48b4810e868f1dd434a410fa1b2370c297810f111230c41a38def098633bc1a685570c024f2a1a6cdc319de09841a786f50a9e314c7ee8be6868f43646e1810f069a121c37e83470dea1bac62d875311da22542c3857f18890d3661884bb11424364297810f0646153ca62858f069a16c49ed85870a4241fc31385d31842100c2d7434d9b86043c1a386fb069a17dc2fc878f034e24446d187b908e2113c61c54c58b0e1692618c10f068e1bec1a68325298a37bc2738c3118821d4c47589070f1e47c462154c589ea238c69653cba28a368a9c7c327064608aa89ec48d2796022247dc47711f5436629786d921b21f343e58fb711124e3c2ab84bb227a37bc3da8cef0c02368ca41c143288316bc906c5791ba944f627a8d2d21b21f4440982891ffa40cc67750d989ea45cc69647b58a5e11dc0418329064e00cc26185550f6a224227ac4f51bfe14bc1948325241a05bc86c818f032a35f46d1819f23aa054286cd20d21b2200c0198cef005205bc89e8dc309ea37fc0878c19031e06546ec8d7d1b46111c0cf860103d14366906816f06520c943fa818f032a35f486c8da2a41b043c90680332881483627a8dff021e40646f784770a5e44f46e1808306520c9c3d687b10f7a221c3ec80a3241a51066778029277f149404e520d8986520a27ad13d1b86043c0418329064e3dd428f8cef006613d480c809b1bde035c23b8da30f5a04cc12787bd00b913d60878f7519de00cc89e8dc301060ca4192832302de483423b84f508f237bc6fc802d1f6a4efc06b85791b46044495581330fd21f843f38d7d10963df43e1818d014601746ec82d905aa0f6289ec10f010644f46ff8f7501b2147c6778fb5013600cc6f78477241944f6087913d0066510289ec10f227a510667780d1288144f6297810f010644f40b7920d08ee37bc7da80d51b46478c3f08f7d254e063c6be520d86520c9c3d687e1241944f6297810f01060ca419390191bde11dc26187ad00221ef48788da301aa44f280cc02d203148360b791e3032a368a8f1c329064604cc085410f8106043c6e191e319de00cc906827d06520c9c191808b0fa21f2440987ad08ee37bc11593138c324f6a906c2951a5945862699160a3c709f4193832323c61f44409822b0c32188c6f785212131478e0878dc3052a4834696504389ca4c4a087c10f04fa0a5c6ec904319de478c1928327064608ac40890832246368c223817f07b1478e30c86231bde148c84c504381060ca41938033049e40cc4058813101e1eb43e288bf08ee13fc23c80611bde37e425d85231eca186434786d10db237fc29e855c821f09f4696810f19de4cfc13e881320670c9c1919032821f34b413e8329064e0c8ca628dff0a5e45cc36c91e30fa21f343e58df910261f9444480470456089c2aa86190c46091425d8def0056410c24e812f0af2043a8f1c03b08f2020c194832723c5531e1938323044d531613e808306520c9ca628df908f200ec8f154c589b20c9c191808b0fa2204c11586192626188c6f754c3806a3f7aa60c52909824f42a5fc51d26913a5e1418e96a97b16fc0c885daa977403c2a854b9875209da2b3c0c70acd160e2c1859aa96f14749e954b5854e3ecaa59d2a100f552c602080c31fd952be0df9104a36b00ac2758f8e96bf01040148097236a14145af54ada9022bf657e929aa95712f47d354a982ce143c05954a789da50b2a52c0332279528e02692c2a90314aca4054a180664962a4fc5b3293b1eec47e877a9197120c465529b82e24a6aa4dc0bf209549b60b8926ca93300d48785497a7c22392a4ac24f27f5524e02e80050451524629686d30aa9523e33a86e11f513e063738f80a91b186424b548b8b7e062c83f548981ae30baa43c02b09a61262952c5212549521642d88651f6e3df43e3888b0146520e03082db0aa9477629292ec82c7058c8ee52cda59a123a981c51f052a4c0aa40c6010aa54d1625f9344a8ff00b42c393b2a4af14e4050519d8dda1592845c041018a412a366c1a724ad159e020908b2696159a363c4210ec20e8c8ce878e8d871b3428886c68d7b1af43618518a8fb1d743bd547b8e7a0d02a3cc2350d3e3fc2a3bc72328eb0e243a8547387121d4a3f6c11707061fb498a547190763f32973c72725cd51be02d8254a8db1c843a8546b8e6e0cfaa34c83b1211519e08e81c4a8cb14bc8ebd1d70111518e3a894618ef622bc47654058a765012a2fd0df28bb3fd46ea4f719ee208aa986c7212619478e8f1808aa8b71e1c2ec5459871e3f5227bc4f702a5515e01b80391065488629a9220a8ab))) (q (q (ReplayFast.packedGroup 6 0xed2967c477259d54161db8d251a523a142db808508ee4a6c2be857b0ff61fe480d85030d2a19a4335949ca2030abc25d8dd50af23a3c14186231d0a11dca7281370536540c7528e97117622fc3f2880f02fe0ce4115822d000a002400591010431540e0208547059619d47b382750382070c00b8213220a5406485807aa9cb15e493c529f84b618ec330527983220df25afc4771e6a3a8405d8b5f27ba149c2a38f4d1d2e199c45d8b5729c934869af88869a3b03dc0b642af897a130c415848708ee0abc7e494cb1c8e14ac36c8601266a221c44f8d1d1c6202140d085b70bf64d7c3c58e5d0dba220a68ec6d9266a22241d28dd50c460a0c632c5790d2a1dd42928b55831e16fc2ed42af90560abc411c0bb005212ec9ee8505013209f42a385110a4e4284131825b048a010403b84bd08ee04fc950835510463cdc7868eef15fb199ca7e4823808212f436c882321ce02c4219827b041a226e3118e97102a08a2411cf231e0a2bf499a4355805202ec94f42af897a20ac2438fe51d1a1b6499a8887113e22241d286010a560abc2a38e971d450d2e0bf81ec855f3a3474b8e8d1a42347404f8ea3059619d4832819d1baa188ca75857d0af61404334866b0dfe1eec46c85f90bf6208c475889b0b261e2c1a9835506964974157875118c9242e0a392a1221649e2415c90b16aa20ac9f854ff8af24342a7dc7f525354346099929b02e203c4868482b8a8a12ec02684b50c6e12cc9f9848108ee20ac7878f390cce14dc2ca92b729fa3bc2837c229000a41baa1ac1a10b6e17e2415c5450976013425a863709664fcc240859510564adca7c94fb0a6e199c23b94351dcd53ee14185250daa093c6ea8e970af2231441782f1088e53ec09b54fd810a16dc44287fd253553e629b866708ee38cca1ace97267b2d5c45d50e1901e002411450c3a9f20bc284fc2970756063499e936f213e0272415c4bb1baa15e441586d10b5e50d429293950f560664870482b8af2397c95b8f251e0e0684141824f097653f409b844702ea0bc44158807218616baa7ec52529f70664a6f54f9874a209aa7bc447026d4ade29292b6a9eb063ca79c5bf02d153c6292818f27294fc62a284bb009a12d431593f301da3a3c752931b0daa199c976c29d0a6e4b7e35694e911912d5648584bb27e615149ee8ea50cce3a3c36a8e8500aa013425a863d0c56128423b85370c463a5c45d88c70d5a0a7415082a520ca2d5c73c910b099221bc43b88f516a92d5e04293f096ab34946948377028e3f6c3a9813116ae19145aa490b8a8a12ec02684b50c5612cc2c793f30986242ca7392ed1c9638dc369852d0cce37542bc92df0c0214b48a6819d266a221c44f85f90b6e477471552ed898612ec97654ef87561032976d3f3009a151425984b50d8e18ac333852d0db211dca778dd51d2e15e445d901b118e223c35485570bc24d7c292808525da38a2a77c6d916f34cd4a7488888d8f1b642c78545009a39042958601266a22244478887074a408c44f94eb0a0217e42fb819d034202e471a829d0506433c1768e5303a60a5c0c683ab0d8e2de2a76c433039153ae31182830d1d539e0768e171c1a382c98d86d50a5a199c96f490b8a8a12ec02684b50c5612cc2c793f327ba242c7488e7d0da614b43338dd50c46539c96fc29d25bd539e2bc8e7d0c02199c29686d30a8a41940ce93351112221c1d2889f0d1e1a342fc828d0eea16dc74494e71ce5242e48586670a5a1b642a293dd009a12d431e862b096611dc6ea8e970af222ec80d88c7111e1ab4354829d20ca04a499a85570bc21654256935f028e02148858e7092171b642a293dd009a12cc2c793f31d0e14ac30093351112223c44383a52046227c6ea862305061a3c34a85010e5617e42fb819d0352419414e90cf121553a61d28e96a9cf06442eb54e5831e3c0aa71c3ab03910586219816103914f7602080bb00524f72a70c8bd26694f869f0933498a7149462952df8d5a4b7c99a54dfa72a17543c49108a72b17649ca85d6a9bb06040f454db857a02dc216831c8823119420854d980964542a6bc74b0e9a013425c54d5837205a27fac08f1fea1232889c0c92225534e06482bd037e02c2a68c52d0a523972a67c8970aa9533629685291e45532e26184bd1c7953263a584b8988b3114a4054c5a53638caa2ac52b27e316dc41a53e5826643c4001810a82ab16dc0d08154a7970cc4196816aa76f12f42aa53b3897a4e1a9c8c19d0f1617ea9c7c08f28aa0f62876c18b037243b47e252098eea4f322e1c5c324114d1e0bb8088a137064484d4f4f84f23d3c13a53458f96222499ac60127e14cae0108164a63f1d340948374a61f1d2c32d52f7972a2e443508b84a5bf231c443415182ee054291bc541252d47be1c09390a39f14d48e750698a724b7a801c4e720d11fb60b8900283af075c3f651e3a76e071a8eac5252669463e261918ea32316dc8c846e382ee1b8a8bec721261d439636a90e48df713c437d51258a6a4d1286cc7230ea13ffe1488ffea0b710dc995487f88fa21fa305c47d0c1515b623d856ca07b151c82d500f817a40f22eec5350bb93f9e06993e49f1f150c97b41278cee049a7a9c525268d37e6210931e9bdf151c8be4dd9a24a123a6e1c02d2765127e291849e9afb19dc91b4d5b87223d4a201c7370805) (ReplayFast.packedGroup 6 0x3c22815c525031e16fc04e902b0bb5472ea819557294614aca928f0d006a3e9c42d886726724f442c7862b0596151c7d38fb7111621943e38623090e15548c780610da204bc12286c92aaa16a433891caaab7188c01a8133231d556614e86c2aaaf540ca928e36aaab1b7432d53918a8e0b2c441939101715476295951ca05709f481555538db24f9aaa8c7750bad553e99c914f298555362c7943496bf00d45af4569806a15a2aa5c62b096955263c185d2a353199c34840ff81fe1eb2397c031016915a62948889110e222c42e88670f824f7c24793d12672018439782310ad246a2aa3c44715a95516a3b9543916e23caaa0c03121e150760429454a48b136c3008b1496bf2394922888a8a070abc5af941d1a5637047d3850310c550765af82af2a0636143678dc70da650729a7d5210aa91b3e2a387490e960b2c3674b5f855e11dc9a78b5f1d1e02ec9988f390cce3e9c42d853716ae4fdc7784b5fa69e0abc5af93312a8602ecaa05543aa7a3c92aa0d5430daa3e9c9fb954110b5550e9fb8fa72a66216c33395419ef654fe94d8f06aa7b199c36a953296bf4d3c1578fa710c6406c74b8ea516be4c9c7504b5fa69e0abc7d3886320363a5c752867510b63dec69384770a6213cc5af882316ae39e29a7c2af269e4c22a9cc8632a63406c34a534f8052010424392b1028e04fc9a784f32a62439a9a7c0290176010485280b10a0a14342888099206e09f427990a1269e0914219827b041a54e2a9dc667043b021410e55398c464b32a9bc6231bb154063119500aa6b03dc01355338c460a0c6ec50ad9f4e42b494d541d9f4e3edca0e55318e121c6481b86290c4628f2a97c5a30ba554b61c783ff067954ae3f2810aaa53155482ad05505d5549e02090dca6130abc9848e7d2a4b188c622552389e6197aa90c8892a3f21747d3551d8cce2d5aa8dc11d06e94c2636c82af261152ce27994b282c3048c0b054938342524aa8cd1f104f554360bf84faaa071b64984cfa70c460a0c7db93091bb154063338dd8a9cf04a40e454e1a1ce4532a6bc19d2341524e0ba84faa56f221c99a435586aa4534216843b0f490d5621c842b0f490abe15783550d8e373e6e78ced097e37da6e7c4c3097a3392363c54529ad0d56157874d09760d546958dc10a06218c6ea85790b49140e80d8e97266238121aac74d0e9612ec02084b70e1a1c041b08487097a348c6dd80bb0c520d0c311828315ee2b6c19c82971b9d0abe25d82af10c6406c28183550d8e36f467484bf1bea4fcc837ce971c011b1e36383550a060abc43287c710b63dec431901b256e545483793f1a7ba12fc74b8f4ca0df204c9f884bf20de3c829f8c84b207b38fca628283213e04dc22385250b7e40f41cd817f06720f6295bc6c706aa140c15788650f8e216c43188132036151425d804d096a18dc9f984b3090211dc9f88f390cce165429b8b57256e3bc29f8c4bb27e63a5c7928e5f20df093c311828320dd4f7674b8e5e8d8f0d5428193f12a150d56363850300520104157886320360d546de90370a1a3a5c85282cb1c010d5625d86c72142140c12d8041005202ec03b8397048a0d549ee51bb82e246ea363c5030d8e3a846938e8f055e216c7bd8863203612ec23b85311d2e3a945af8b571cf219d44114b5f9a4e3a143328823253639e2411c5470596419402095030386070414d9105075609ec00b82132a011b1e02084bb0902151436393dd005240da363c4bb0a060abc431901b1d1e4fcc74b8ea48a070abc7db888b098612f428186c729962d7c72346c78a06130c1578fb71116218c80d84bb009a1514259882327e61b1c415ce4b168638da363ce970d8d208e2a2804d096a18ac9f994e68a07140c4158823105612f41578fb71116121c7f28e8d16bf1b6499a482b8a8a12ec28193dd055e4fcc7db888b10563a4473e8b438da64cd2415cfb71116218c80d86d9266a3a5c74342af890e0abc1b3835906ca1c2438c85031a4e36f46ce882b19d218a41328149049e188c0998b4290571c64384832b090e010405d8029206e40e489086290c46543450245038976130c25e85031996330c67086d927e62de467845038e321c2424380410a06347c05d8029206e18a431189388a07010424090370052342c68186d927e6188c1418d2f29c23e22157c82b055e2d7c281950aa5e3199c36a92f08a075454a8c9493097e38fc29894f91cbe38cc2db80850506188c23b94c50ff61fe40b888131096140c33282cb248204dc223833907b208ac8bbc39b22ed49062928199052e4902a49cf211cb63c0c1278623050604cc94d87fb0fee204c3e09492aa3337542bc91dca187430c34a551780160442a8ace49097e3cd2a78d4f10efa1e0c7f491dcaa270474a88c0f71f89543e2929444aa17385425f8ea096bf0abc25d804116be02ec01490a127ba01dc122825b04c60d5629385050a22151c04c827d0176010409f92a106aa542aa86c339033204daa85c4772a163c3c79c8afd1de1542ea85820d21ce09ec21980b0aa17188c44d82291e4a3c1c40595099ef64a6aa82c08522cb16dc9675101842645925afc4bb10560abc5af8e8f0a62440473c80850b6e37542bc92cf1d4a5414368929f0cea237ca83d2a10b5d54167478e79010a16dc02092cf1d4a151c141862305963d9ca82907511ba)) (q (ReplayFast.packedGroup 6 0x3edc3e888cd20361f2414492b30976020423b80412b12151425984b50c564d1429585572b1e18f4a5185950b321b1c6d286231baa1a542bc84ad0eea0d54950558f8cce4d7cac6c5e10d515626020824122e61f347db87d120364acc25e84bb2b123654a758e971baa1994791857905963d9c36e85af0b4a4a7c46f958b828e4c7aac4c241268b4d148b955878c323162ac2d4132669560e29694ceaaff0a3cabec897270d55e633a86c8aaeb18ac356556b832e175aa95c67904e953e6234903ca9530414a61543987f20a6a9f8d0171ad14cf60b78202a5db11a410452b391c609028e5c6190cc50abe157808a906f1b6447091728ad30cb4197905c855f1f2c444948084d750e49c34241855e4acc80780bd106e12ec2b484772afe52a413595151b7a37047788f39009a151425a90a32636199c12081bf0a6e2d5c970885b288109aea5482af106e12ec959957f201e02f42b4826b1c663c1c25f86670daa3c0c0268545096a4bb498d426ba9520abc41b92b30ad212ecabf900f017a41646178525032a006413e829729f204dc25f933d0a8a428c98d819d04d614642d891caa67b11dc7a68ef7267a4fc2a7cd4f91cbd542e71984bf29463c0aa54c2af256602f4ab582af20b24ace41b8569055e4acc7478ea5295239e40dc86d50cce12eca95950b009a3d448a692ed8c564bb2aabc18b040954ae0dc94b1002a446aa54c66708ee3a5c96fcadd11754ace2b48837055e48b4a51950aa01f52a48074d0d8cce2b7629b8b56906f15a41578837017a2b749598d0d002652a40598ef10a8e3e9c31182831e0e218c80d8f88a5670abc41b80bd15ba15a46868013016202cc282854725be02f4617819504fa080c9598145027a380470290e695bb0abc41b80bd0ad206e456e8ef120b2004c7d3886320363a5c8128f0695bb20dc157819d017a15a456e52df88ee4b7a959c08508ee199c36a853716ae4bcc42d92b2a5bf3ce429b957c95bb16dc617819504fa2b748e5c0f102f20ce40a995750fee04bca954d0d855e416441bc569055e3a3c68695570596004c8e588370161472e0098477037239e404285b7106e4c6c05a8ea10a4e151c752955d239520de0618836a397216c24685790a1e14148ac85d3032e1dd48e58136a18f062428b81689a1b15a41578e8f1a1a20de9668e148ad30abc23b8569218e130c25e92df017a416400980292952391c7158f5129464c6c042852b0b6e18ac725829d0da6199c41b52dfaae212f426184bb017a41640098019005252a429586d92b061514851931b096a06fc3158241053a30bc292819504fa09ac14b85190b6255e433392deab073974a828e30ab03199c356557f805252c2863c2af218e15a2a80c6d32a0155f604285b72adb199cab650c7817a55c4a819059295255f428086671de630bc0ca8fa701e209f414b88611e5a1f9c19c8179218e55d2abec52b2afa1b4c617827d2a6d55f623b8ef316ae55ee42d8fa6a953004c00a80bd0372061ca54557999e233cc7298e3525c20ce4aba55778b3616b2abac17901e2080c105819d087a054c3fd87f710961f941f081110eea4d5aab8c0bd20b255ae0099024a37305148734d0d89e652c22b4c2af0ad212ec26184bd0a5646e46878d0b1c1a3434746554fa20a04ec03e51b9898612f48dc84bb2a9e151402684b30b321b1cab58e171962151402684b50c7a18dc25985950b321b1c2409571229a0b1c97085af0b121c7488486790a3240ec2e68204aae306e4a828e08aad711dc061814320be43b403e81bf220a34bc67e8e97267b199c99e554f890e12ec23b8fc91d4652c433380151d2e22ec5ab9411aac639da8dcc4bb090e4fcc25d8fc91a46347c8a7c0c302865042686c0c3028601f4851931b04c646e22b4d503055e55d429585690da63a44a518e8d0a8e1b442958d0b1a1e3e9c42d886510ce1f1c99c94c12986163c315812f0b5216242c0882d05961b222b4c5691d22553c746804d0cce11dc2aa8889111e221c42e88cd16ae3d449ef8e730c5615e4356829d2ad534262bc914e8ad315a4a518e8c8ad31a5c6868d090aaa15a4ab85411a82248baabad503055e38349168e912ae71b4c295934eaae311dc7d3862310b637645ab828d1ce63a24ab7c1b9209155b643e8fa690af215c225554f8aaa221c444885d27be15e444587c110ce553aab5c1b90316456405c4f518a8a3d4283ad0ef20e942b609790acaad31e6c10255638372446a8e5c28725e146e60de90e6a15b136c2d7503d8f0e1eaa281c25b09e64c7c2d642af855e140c8e591b9207a558c7878fa710c21f9c31190ad1de2427c09b9561851a04cc19c817f2ac23e8a829c17502660ce48295567891e55967dc8692aac74b3481e55618016042a853c1a1214e4a6aaafc17f02195576333853310694b6e333853310f54b367d386230506093c43292cd0f8e4b6a7d6c19d1f5940f67d38863203639249ee8fa710b63dec431884b207a39228dcd1cb055e3a3c8dc9557aa7a3a92984c08510f546e68e5850301da46e42989556a373472c2818e1501da0abc98487bd10ce46e4aabd1631d4146e69e885470c5619d416591b8a6130abc8e585031c2a4c248788e84a61300c401a92c31d41472e28182af261214aca8191cb08ee549478886d30cce3e9c311885b1bb22d5c1468edf213e) (ReplayFast.packedGroup 6 0x1f4480d8dc11b7a121c94d8ef10382070c3118dd50d1e15e4368929f220a13cc95086630cc216ac31a859b0e0e18a2025c24122e61f44466902320360a24123804b009a417c33386d526b61dd495d829d05da10f47a8862b22c61aaa95dc04d229a4c6c0fc8f510c5614dc927c6a922c71e2c3d2505f84821534025824705121b1c2a2804d20be3d4426d863d096616642ca9163229a380416392e1249e15e4256524fa8ba45ca8b1c19d0372405c783505fa946012a3bbc18b29e50e661348bbc848f012c1238241010e03b498d829d22e61f4446683990cce1b540268f510c56493a1ccc2410a9a091c025808701da45cc3e788072636428c21b819d0a8a01341cc87771e4a136c2598599039204cc0be81e5088e04dc0c892790b3e2a223bbc241048e012c04380ed22c50e6602690251cbd012e120854d00960e646ff8f4c87333e64025854d048e09048b987d120364f72025c77704821534144905f22e61f347db87c10fa2204c2a380870d9e0b2c33a92bb003a00c4024804b20ba09d4196829b07520f8c1f3837525c20e64122805d0c463754a19c10704594aee90192baa0df062c2df94d4a0bf09048b987cd1f6e0a241238dd50af219d416585470a9a0904043905f20de02a400e8f5b04ea0a6c1f7956aa0bf417c05b533d8b6e1b8a95dc0b9033a06e480b8f0281ff03fc02f50b78b6620d2837c0b920bf06740dc90171c651dde1208247010e03b481282410a9a45cc3e687c1003a00c43bb88e3097e405479047778482153412391730f923dec2a380871c7e05f4165905d0eee238c832839b2a160674a194f8d8a622d5a123c54d0482091c06181431f1a1374851807d037e06e414494a320de38046bc86230cce1b540bb88f09f1b091c0a180c30a9a090404084f3296201f400a8245245a3bdc7c681bf037241bc70091651af13e3614481430186417c85b933d1f1a023a85bc50f0c4642dc04787d10f9a204c7db822d092215e419c9159032e04da85bc16f02ee059c783506f84c6050c28142478a9a0904123906f294642da59ecb3d1f1141be12384dd0a8a010425a84b30b321b1c2a68241294618f48b987d10f92406c7bd94d1028e41bc95d94caa9a345cc3e68fb709ba5102a65ce972a7d4aee88594e0a37305cc7fc92b28eef19d482e959304e9091e2a68241048e1ddc85bd1731e4a3e3695d87d09bff3a5c59ec8c5210245ca3bbc24122e6091c2a68241008213cc6d08d9d010e1f247bd82cb0cea3d9c411819d29a23b9a123c2410512153404391730fa21f2480d884b1ef646e41238147027e549c3118f891c0238140be929b1e0e439c8249065026e0a6c2888447216d091e27982410a9a549c14491730fa2406c3118f891bfe380c3e68fb709221f247bd884b1026021c243817d253615f42bd8f07209204dc14d844706720f8459e822d04561ddc0d481a5049a091c1088f8c967b15e459e8bbf020e2ecc39d83430c520d7c38b859b0b5546e612091730f9e201c3e68fb70f923dec3e8901b051215340ce94cb025e565c31184911f1215e40be929b03ca46e47835597a2e61f3c403817d033a04bc0f2843d088e04dcacac787207d532e27994caa373111c8dc559387560a6aac8c5b7237542de19c90b704ed19be33785b5106956362df816ca56705cc94051b9a4f204da2a6c24108ee4acc25d84c3097a46e42a68e47009a151425a94a30c56392c295828f27e3199c369808101161f443e487cb119a4d7c444958c921717842ab454da3724acc25d82410082242c2a286c7096616642a680c30286417c03e819d037e06e4882828f27e1153612092b3097646e42a6890b08ee437c3e588890fa223343e4852b0a8a010425a862b0102564c78886d32b21564e12092b32372153425d890b21be1f2c44487cd1f6e1f2444f852b0a8a0104259858f010e18049f594351de60a3c6ea85790b5e49e40a38f2d05360cf48a7c3391841242e2a691b9256612f425d82411e6e36ec6db86d30cce242c061814300fa188c147825b04c623c480f933c92171b4c25e95928a9b528c8dc92b3097a12ec6dd8db7229e090495984bd23720a3c6db8dbb0a8e12ec0438f0d01161f243e6889f1f6e5654368854f0a9a4a7c6ea85790b5e1694485858f286a3bbaacac241256612f48dc9593ab0a3c328dcc6d9237156263998628a9974e2c2d792c18252510a8dcc241256612f426184bb29965624960804d0a8a1b1c25984b50b32165431591730fa21f344668fb720f6564c14e958119e237542bc91b90959564e8a6931b03ea5102ac8c66726be5636ac693eaa0f7151425d804d20f553462db9204a583090495984bb097a532cac484c3010e0a248b987d10f9a406c7db94d10a8e188ca758dd50d2a19942bc8775059655ac2eb829b258247caa68d1730f9622243e888cd20361f241448ce319be020423b94d11cba155c333935f1f121a443ad861f0c3617842d9912f0d52236415088b327d95626061814300fa0914ac4931b2b1f0a747d95589848a050c0618041051245cc3e8901b20460bac14e80b50162151c0df82630a063a5c6fd54cb84824acc26184bb010e45cc3e887cb119a2224ac480ed299601342a284b52636528c315829d2b024cd472055818a5a5602a65d589048245cc3e5888925664cd4a655589848245cc3e588890f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x45e413e950099ff33fc67e8374ac7b1fd445085faac7714dca7e56399d4a12f47515637a82a01f2b1ac041018a0af4058842d063d58ce27794be862f0ad418b5631823a07220a8c0f102a145e694b82b522f1589eb1388e2ac5f4a84122807cac5b1e1c84d562b97062b7aadac74b0e021c34ada5629852609d2b13c2b5018a12ec8a28487008202d405885110dd62df25bfd34101152df6130807d027e3e4418f845b04f630c40e4815b273651725accb7f16b217a45be5625830605dc7165623806643c2b10c5810aed5036159940cac3f062c0db53258a524c92b0ec2150c85586e19c8c2680af089c0018057021557f60be95fca7ff0eac9ff56198dda41ae06f906a90931bb4af340ff843603fa3c4c4710c1104b62df8197075604b40b587810f12008407c884904f1585e89f8f4eabd314f4af4561583423ac2b09cd4f1aa21c72b08c62b0cc1583e28b85da86130c2417f8274a0f3022c3e588890f92219c7be960120f158367be88672c01582e109827a85774e0c15d5609a2b24f52b03c4df0965581628b8278ac070a741228318aab318acaac5601a1260afe2f4929885770dd415d831f085e1b2a15dc2bb057d3ea633a8fa8abff1d2c330503d88ce40f215fc2bf06e9575e7c1829d2bad56ee13086e108ce56eaa1bc191286d4cce0c89332abcf14f4af355fd830638e2afdc0cd2be50c6e7aa831aabf314f42f255f78b621762afacf550cc557ce27693c2abe3135c29e8560abdf1dd41f055ed856e4172af5c6ed09da1582af4c4d70ab9208e2768822abcf135c9ea50f581161f2c44487c91efa14bc87a918303b241e2839c2b720e55796888801d1ecd578e0be808eabaf1bacaeb55e18dd6196aaefc2b5229957767dd8608abb71bac33155d982fa4f92aebc467063149ae29a803b24d6028a97ed2fd0115575608e81489203240404555cb8bee572c37595c108e21ea43d58765019218248f892f52ba7534c05b801d0a2209ea8d2c4710dd64692ae8c1b902d9573e4339338ab9b0cb4197827aab970ad42fb55c98eea3fd2ae3cdf5097e33a2ae2c8cd111e5242ae1c6232acd5706826801d05821b3c903832d20b956fe3478fb90921374e6e98694a113022c33390889b0335fc6c08374ab7b14e441a55bb856e0a4c18c55b985264442adbd1d11c4554c6a9887d0ab6b18a432f55b383060ce45bb55b186722b428f4c0810b6e47a491255af808e12daad6c7810f12442438e85810b2a45642bb801b096556ae31b8d7cab531dd4ab555a78286036c82755a58a3a1762ad1c183026d4a560199294ab431d243614dd98da23762acfc1771d6156766909490ab37145c33b94df0b024b12accc32b065a101a18bc293062d48f626b923cab2f136c58c55938c4654e47d350f5811643d4928550b8e921ea29eec52f299d4eee105811d040d1aae37793ba8c7f150c2c48581105a1b2c36487910c7e1c722fbd14527ba17dc14786eb11c612ec9dd950b1cbe199c311847101161f4480d86aaaa171bac238848711c612ec9dd8ced19d240fca8a87a90eca09643ca8f5525c216bc2d687350ade04a438e8209042a0c1c88854e18dd6150c31c94e108ba52647aa45f78dd611c4471950b051e14bc25d808b0fa21f243e6901b113e3edc3d487ab0f161dd43118dd50d2a1a4c2bc854f0a0216942c785f6ab07199c3698690aa7f188ca93c6670da61a3aa8ad4cb0f55542e47184bd27ba1bac2388e230c460a3c3d5877523a2389c33395079ba61a4aa70c6eb2961534638e85810b2a16922e1c5c302d94cde99b8554a81f137ca0754cba8ba1ccc33153dd851e1bac238848b219a121c04587d10f9a406c3e08fb711c612ec26184bf27ba00cca2e824500ba04bca2054b18c721982a4cc2bf0f2a1b0aa2ec6630cc2183431453dd8dd63b643d587750c461a4c33391d11db94aee3d487ab23eb1d9421c8796a3a3150c31c948ea2c7188c349513d8f96217489e50cd8dd6038485d45638a1a141c2b14fe98b123fa2838c51d2161419602684b29feb174c2ec857902de3fd282fc7430e8a1aa2411c6e90cc5179628e85e48d6709ec83b90cc8a9b1b4cac14399a1de3d6a123cadd0f9109060bb8add23e9012e120828f1046091c2a6804b0482020423b808b29463ce429b8667009a3d4431587d10f92233456e88351de216c40dc818b229a05a414e86b30bc217cc1cc482384820a3c2a6804b1e1e091c120817d011e1f443e487cd20363dec7db86231f4e375425d857925363bc4a518f390cce23c434986d10eea1eac93c8355202616ba123c241051e091c2a6804b1e6a090423b808b0f92238c25d9515296201040618015204a3ce43338f8d2ac63bc2123c241051e09042a6804b1e1e022c12387cd1f6e1f046e08dbd104613cc6ea857905860b1ca83424788ee153402582411e6a091c79c808101161f24aae85b10f9e201c3e68fb70f821f4480d86671e1e021c0be882309e6188c6ea86930d1e15e43ba86d10f5616bc2e9843d025e141483881e490473cd4a8a94991c911aae8e887aa848f090414786ab0596091a355c2410a9a012c7878031008254549248e48848f151c1208087016a03b42a6804b048213cc2a3808720ca06747878dc11b7a091c280866511f2208c77842478a9a012c787824109e6151c043906501161f347db87c91ef6) (q (ReplayFast.packedGroup 6 0xa4447886910c321dd47f74b39898655ca229c4530da614b40998b3926ae1554444888b074a1f8c3e090f100c6000c8bc8e9329ca4f940b892bd1ce95396111821f2a4d4d5e68b804d0a8a1b1c29684bb20ca12d4315863d0b32180499a86b10f161bac7dd87a8967304cc02685450da614b4333902102fa1f443e787cb119a201c4448555097612d431595810d520a743c5914d033a079421e915a88a7130c369852d0aaa222442e888b0f8204cc0318245091e186426d95da8813199c5be807f0812396c7508f4702fa0a3c31188f120421b443e687e52cde40f409b440980fe00bc33384810d8e151402690370812385472b817d2042238c147862311e21f4425d86d12036419425a86930c7a59c2204c48100fe00bc026903708123a7459c8453026d4af615a845f85262c92229c62308ee01342a286c70cce3d4426d863d0c6e41942cc85950a6e1e14a7e8e79032259ac1ad845f2cd2114c347827d29dd114e22988be96733a7423b804d0a8a1b1c33388610976419425a85990c7a14dca7e8e792cd6097c3758fbb2a29102603f802f2bb21024810828f0f921f347bd87c10fca05f40998481009a40dc2a286c71ea2136c31b90650b2a4a6c3c28eff03222ce49ab92bc88a73edca728dd488130a3c363804d0a8a01fc47184bb096a18dc240903720ca16543c2859902662ce415a8293229a07241ad84530752052420486231faa2d2259cc04d0a8a12ec25a8637090240dc0be813303220a4c59c55d9826e568c14880890fa21f3440987c10fca04cc19c86eb22f2576400584bb171a089c30c9292ace31dd42cc9028acdf04cc148862322f2002c5c64b398a8a12ec83286c71672167cad685d6acdb1654a54566ba2160dd415e80b8acd3349c34b96678da25772b32d5832036223c472556d8a6611e4ab654978cce525ab31c28f0a99525e3699496acbf143c2ed56218af2370a5bed19b16f952a607c9620a403480402f51b59112222c3e5885d0f820224a5493de96fb46d4243965f16f95986375903cacbf46d4b2ec4bd2ae5596e368903cacb312f4471565789ce1972b1ac4c1006a58d28dad1b52cab139c34b807f0b0e5952b1ec1a1253616dcb1e56558dd616bc2d2812102920d6c1ca8608aca70ce45c54893912615fab28c6010d31593e3c287aaac9b1bac3d5564b851e023cb24c7d120364c4ca93564787360f7a9f1c61924f546d603f93e3236a3c7474096458da61304abf51b580fe46d49f14f1789823c5a8dad1b5006a3c5c74e96358da643c479592caa36b13048da53e38a66395c71d8e110cce1b4c810828f02fa55f43e8903511e212ec46687750c321bac7f7c7a11fde1962923d24727c5558625f8f168c17084430553ff8c5609143305237a9961e825bed23727fe57ec03f8e3f097e238c5be53ffabf6466c03f93ff0fab12fc01a8fa70faa43c29f4c29327d14ffe31186671c2a0a3c0be88e32bc623c425d87d10f9a1b4480d8fb70d2637543ba85790f5616942d7846d0242052291bd2372bf63c7291bd5fb246d4cce27694bea46f466c8dac07f1cae04cc01a84791d3a0204147817d2492578c25d87c90f9a55743e087e50b620174122821901de002c0788eff26660a3c09b8b8d21171bac8e54b7da3363a12430cfa710c21f9c3119560964b16fc0c893fe818b1cdc1a2407f964a0314845807f236a37ca062d1b5164a01fc91b8b7d164a01fc06286c71bca11e402082b5016206e4b1a8d7296fb2c9403f8d9116fa48de8cd8d1a96fb2c9403f92371bda1b1c6f2853304c22df4444924b8f96437a5bec6010e96154c99a84bb24952c9603f804121162c945be963f1be1590e40a868e914b229494d51b5818a01048da5641a02e3c02592c07f008203145be963f164a45546f04b2580822c94b1fc47f005640da592c32b00fe010406292371bd22c9468b8029206e40e4369850d0132429414c82f91b920ce45044b2580fe37a41b2871921161284321847900fe0314b1a8b251ae158e60dc80b30a1e05b2592c32d164a41bc6c656358cce589e1478240964b0d9c250871b0b3614cc30090210f96222459285528d3316dc0d08173010214dc8dc8089001a1f243e5889f28aa22242fd86992669562e310861d29392296a1a87fd11494bde01584e50acd4a5e4e2822313a545e60bf91518672042a5bed14516f9444e3758c7696fb1bac0628041236a0984279807d028e04fc8a8851116f93dc619c822a9bb311e4a7e4b8d83060ce47b8808e8ab322f4a9342b98dd61822121c2611f9501fe8cd824300fe0ae425d91128573422cb138041018a3e9c42d8f7b056a02d40588511033a06e473d85b701e2054c0ac817907363a64149827680ff48dcb13908b048634bc0628ea50ab212ecb1c854521464c6c832807f05720af4ac5455984863e9c7db888b2116589c7438d2f1a62121c02080c504c213cc03e8147027e454428885590da22df6b1a92a105722df40584243a28a48dc13080c51bb212ec03e8147027e010403c80172c4e121c8459297056a45548bc851101623f9414995cd04f656d4a0a91f108660dd40e4824302b64bdc25e8b8d026d4bde74a8b8d8c460ce40bf92f70c8a2e326ecd6272c7e34ac69386670082031415a80b10c46121c279807d1f2204fc0a391510a2245e413e8dd916f958fe06284f31f22) (ReplayFast.packedGroup 6 0x53946a3854b010e03941ac836710b235740a486d302661bac54b51ff851e022c3e8901b29ca351c92484c11a9e4a949ed80130c322164a938d5c966b36946ae4a8f966a40845478b3502e64eb28bac4c121e92a3e547803b166a14bc92d4a8f966a2a3c6c38cbf22230a3c0198fdfa4e2022a6c3c36306ce07348324a8f966a2a3c67ec7c921bd2a3e6c38b351fbe41945478d71090e238c67e84bb21e30984aed5065865a0cc4ac64fdf86c60d9c0e64d879efa2cd4297832d066235d40b285bf032205b46e69021033a0a443e880a1203600c4b1f8de11b4a54fc6fd4cfd8e321c243144b3599fa2cd45cb85251b0e1ef47ef8bb7197d3f7e5cb8033026643c47ef84bb28fe35c26c3cb970a5e3df40d38d869e8314945db4d87a532460c6ba8b65197d33f659a836306ce0cb41988cfd0b7e07340b64b6580520cd259ac36306ce052c0e28b650a4a361c0cf8b35176e0d641b3832b02922a2c0998cd3052a3d0259ac171033e0d641b380d1029203441958b3501263d04068832f065a334c8df82730266376c18186d3167d3d0619c828d17652cd61958b5b166a04cc19c8cd29b0f0cbc196832b1ea6066414c8407060209ca5b2c36306ce052c0e28d871a2605d40cf814b0a5e1c643848da51a5e3d0495380a1196200c4b1f86290336345c3118b649e833df43008def910e4faa6d2c32f065a57b26c3c19f0a5e0cbc1968293222209cc697829d0da6360e0528c8f9efa4ada63cc4bd1ffa351a446c1a719ed05961b18367065a0cc40e681648e1f3d043e44495892a240c07a870f1b1a223466184c3065e55cc8df8da498730a54619c7190e120cac19c828d0c4618a4611488d9b1a00a419a8d95097a034419584f315e63d4c19c8d868e1f11fc016903706ca0d9c7fe92a500a5169e14e905c892b03d46818d3706c60cbc1b3832d066212540e687f101121f245a78d632c0a05b224ac27d1a0634dc229c36306ce0cb419881cd232256346b140f5920603d4229919b1a05114e03f8cc308a653946c64453a33601fc6618d0308a600c40268d95098214a43f893b101121b443e487cd10ce1f0427384a927fe0182229cd0308fe01fc6618359065e0d9c198802702921fc404487c90f9a219c3e084531b2a14a426088e729824ce47cb86d10c56163c12284e72cae12542d3445380fe15142679371096a1c6438d870f06ce114a3f8c16f02ee321c6b14763825e05bc8ff46998bf633642608de08bf7130c3f840f59206152c1b18367111a072407a80bf1bde428c2fd81a11afe2df46ba45fba146323c03f835906ce05240998a8a81eb0d8c1b381c90c0214ac03f906501ea360c197832d187103d62a5832f065a03cc63c854b229a0b0461940f38b6e0684300852b0d3246e40b9800d01ea03cc04487c90f9e1f2c7bd889f16ae201c4448155286a17ec3b181e9290210543c784c1113b243444e8592a0cb01fc67e8cbf026605f480584bb098235d42a2804d096a4fcc31590651afd360e3008cf10d3232c2647c07f19e22df4670488d911a240a63ccd1f16fa34bc61cc2c120b9223603f835906ce0cb419885bf190e05240b6816f031e06440ce888d097630e40b7860101121f3c40381e703d204cc21e8cd318f2173c2d74c39897601fc2a58cb10982347c9f98c33881234ba446c6010a56402c658813303ce201c4469480866b0cbc198848106692e5e0c78c8695ff0104b1f4a8f808e58fa481cd83172e2a3c481860115fd2c46396947c95ff0d8c1ac84731a16360c58883f915fd2c465548173190e35a257fc28f15b1240e6c18b971866240c6d4832d065618045818af515fe1d74396917511592c3e9938db695ff1e1c59549039b520cb41958aff15e21e1c588875d0e5a1dec48188ef257e2c3a619cd83172e30cc3008b089867360c5cb8601065a0cac58183b915e92a8e5818af507722c22547cb9706c60d6461984731b52360c0bf8aa3031e152c1b3832b06722bd457881db03c62acc54781c52cd20522551c32d06562a8c55083b9154930ce5cb8d8306b20d9c0cc8525190e44846b48ccb029205c492a4b97972e360c3008c330332321c6b481711871321e2df93ca9873360c1b183671ad207240d08b629867152c6194b979b0618045cb4c3381d259a40764b979b520d8c1ac8473065a0cac5cb8c6918fe0f0c1e08b991eae30e25cbc32d0656321c63383cb07922e5c7ab8c32990f0cac1dc83bd077630847ab8b8a98f30cb41958c8f2cde321c1dc8c78acdf0cb419583bf079a319a647c32d065631a463f83c5191d59a6020963f009636bab2ac163229957661479515a1be53be7bb9526a50305cc94040018002001c9af54e58986238aa6bc43d0c114d5e40081e6a5033dec56e800d250148de17b914ca0cb1b4c9f5888f1122202446681e729ae5602478c73b0e391026b2a84088d633d5487d445388fe14849ed85870c4e12b40a4835922121c743b385d2881310243698b7d00fe114c35895851c211ac6369866700fe1ac4709817d0dd640f472782910c4623c2358cfef2ae601fc658804d0a8a1b1c23b86d30a5a199c25d9065096a18f42cc860129fa3824b35825f266a01342a284b50c561ac43c586eb246d3fbe369958488a71024369852d0cce2df42298b391d3640840be87d10f96406c46688890aaa12ec375903d1e76))) (q (ReplayFast.packedGroup 6 0x44248335079897a41e2b63c4bd2af944ee7dd913aad8b13cc33056c3849e0182b60c0bf00953cae2aa8f2b24a15afe31582452d7b139c330564dac9a560a828c8590dc2414400991892d7719cc80156b9a08259363ba94db88e2593218dd04b00920b0437094db06355ade26d94e0ad4b151cb5252e9a0960b3497456b589865402b59c24f1fdd4b9629484c125c95ac633392b91f115abe06984f10ac14d6e333935aad5b14fc85956ab8a7a42cab54c8e309761592b53c4e30ac959ee28d967aad4b409433a82cb003a007c28c80b72d47058c82e54a78a3a529ab50c57925e55a7e26b90b0a4fb14ec93e50d3a1a61f6ab4ec0c126655a6e270947ea79315049e4569981a64fdaa83c667051e541ab4bc04f01ee12cc0948fc4ad2b14f426b85e4a1db150406590ecad2712f424644f5852613d2b48c0dd09e24f0a8e4c01523912b8e56f8ae30d0a2b6ab47c3e504f15a3677681af1d855a2e3339068ad13007400b8078ad0f10dc1685685886e4c7ab41c87711e95a0674d803b1cd147868f08490acff0a0c7455427a84e028a893c19d224d59f6240818f0b7e59b428c91d5258a184c25a567b89c2157ab19c0c72c6559e614b9018acef02f488f567582fa235c810567381764fdab38d19b009559be0b781330d99595e30684b4ac970a9c17656398096039ab09c047096a192403c54238332508ab02c193284557b625d947eaa971b5c2968556a23b15e488e554185020a2c793411f823a047c059553f816a10dc059542f8ec20e8a9e5c0d51ea54ec62ba812501f54eb60c79134a4af0a5497f4acb8066495a562cacf15960b745624ecf81ea37a259acecf2981238647086d3166a369414780f51b2a46446bf4b35966a238647090dea6ab01342a284b4894f1fd40a942bf857e129a9a2c52f1f094ade44792caa4bf114c65c525b9b8a114c69e524d898644347a291aea40b093c7d9518d865e0cc4240942ea0c715e48d65039a28a03d27fcc07f0095101e196832b0532101a6cac18b190d360e33295cc9a6f129c02f84e70b1e04bc2d6440788ca101a02bc00500ad330e27385ae8ad30a742b44c8186722f825a0c32d066258e259bc1771ff2481224ac3670b35059613e82b504e503d607a86d9166e45cc3e58889190205949839335198505965a08165092a03d4169854b190203b498d8b3722e61f2c44486d9266a3652640cb3701ea0b4c2a5816500962bfc6c68c6b8db24d125a0c0f5166e45cc3e888cd0db20b4c2a5816500961c64384829d1f6609145a08aff0c520b2c6f896632b0212ec92f4b4181ea2cdc36c829d1f66093c8b987d10512408c17687cb11120b4c2a581650096330c66c82cb18f24fac0f0964a966f03d4169854b02ca012c24a8d170db22cdc6978aff19622d0414e8283049e0bac9fd88251a3e231c026854509a2552cac04b4182ca125407a82d30a96012c68b8aff092a03d436c82d30a96059468180ed19624c6c5af8d1e966f0594229c32f065a46320b2c49501ea0cbc1968453053a059467b82a720ba34ba0b2c0f5166e34dc1448b4111121f2c047935502de05946994b4181ea2cdc36c93351a6d2cde229829d01ea0cbc19682a70db20a2482e95cd0cca142c28b808b0fa2406c34786910eea174c2c386231be1114e5a08d37166e03d41698f6904fa114a5a0c601190203d41698f6904fa1b6459b8b410aae4fac2948d5d1a9e31ac1698f6904fa0bac127932719713206a098b3698d749344134b418a5e2d0404580a50fa21f2c811888905da076c2ab4b418fae1f747be87cb2046221c04782ed03c2155a59bc0f50db212546818cf70a5e22346c14b0b8f2e1e82037c06f00d2009a564c5471ece418c05b4a8f9ec21982481ca090772287224ac49516ca4a2407a82d3151e36346f086d90a52240c6a38f69034e00ec14b80a11b921f7481190cf065e0cb414e82a720ba37c2481cd8d00520b4c1b18359008202ec81c903701320a5c4814a8f8e321c2494480f5092a2d94564862905a6152c025836306b23da414b8473158e0cb41958dcd0c46111c6358c81151e2c2a564c0f5092a2d946ca8ac7897a540a481c4731b92111c4974495892a0a5c4814495892a240e07a82d316823da224ac0f525122cdc24a82d306c60d64239836504ca09f492d824f065a0cac5638ac90772240a92dcdc92497130ca81449585a60d8c1ac847306ca099438c87090656330c6698447092a18a45854b3781ea152c94482d301d6492c049804b166d49561e58beca49703d4169854b168203aa59bc36706b205241b282d304ca363466c824f02662cdc5cb81711ae12d061ac836501ea0b4c13292890a960d9c0258d8d19b20a0c127814902662d028fec18d02c92d7e2608b5e9fdf1b649fd4f6986ca0d8c197832d04e609e433a82d098f3093c6784b9ba3fa433a547c3c301262e6a481c32d06562f945b8809315951256565822315e103d648180f5092a2a3c7b48c7919ee034438c871b0e121c547f7961309e63ff46a38629097a188c58b4c79951e1c6438d87090e2a3da47f796132496222463c8b358da62cd263ccc79270d3fbe5b28cf7264e3fbc6ae51ff88fe00b481b4f69951e3da467b8cb923fe12ec261947f1a8d47fe65c832f06625204444888b10ba1f047d38d4708fe00b4aa080269ed332e48ff8f690062) (q (ReplayFast.packedGroup 6 0x18e34d8f2923ce3c9c0318137097a3cb4b7b8ec09e5b479c793804b00c7018c06594bf1e5a5c747444f2d80c61474065855f0a7e3cb434d8f292452390c333853108f24fdca7e8eeaa453479c9144063a3ce3c9c25d934709de018c7215347a3ce3c9c34d8f2909e61efa8f3c4e71ffa390c34d8f29019651fc7448f17026e52fc8888ec08d37032ca5b81370d363c9c2c38ffd099e370c7218e890c0204ccb3a819d034e428c760469ba3ce390c26e869aa3cf032ca5b91e7019652dc09b9295898623fe09996d08d37032ca5b8137008e180434d8e8900524fdc47f80771dd63b040978171215b067c5a793568d37032ca5b81370c0214ac81087cb1112155c99396ec8c7f4414b7840cb8c7e3c9c06592891d1118fe0658e890c7e02ec76080cf1e124d1c09b869b1e5236ae25e96f68d37032c744863f019e02ec7609347026e3c2430080290a5611dc29293271e5a5bb433393eb2dca22244438001074a2d5c2d88eeb031e51142ec827d0eea560a31fd347026e14ac0658e891c861efc2618f292d3a3c2405e8ec10c7e477477581af215a4a5231fd69d1e12390c0658e89017a3b040198083268e1efc7948137098614ac23b8dab1b5215e49ef885b1f6e3df44458ad301424d8c2aa829d0da2178c41a869b0c7e3cb2b4ed34701963a240e8966d01d54d1e0658e8901ae034c7848e432d3648a6793922900c5032e0658ffd2d39032e0438e43268e032c79397211d82038ca4597239ef23baab90d3c9268f021c9a396391e4d032e72180870a3a032c071971f8a8242ca065c0cb22795a76b4e80dd018e3c24b8ecec12d2a3ca4b70c03b24e349c4810569d9e4e04dcb708f292d3a12f40618ec12e374de4a5556e19e4e5b8409b5703809603a2b70c087264e3cb4b759708a68f3ff409b8e4301da4d1c07352c5a1564b129a3ce892e06522c77585b7268e573c59b87d11e52067446684cf26aa4534315829d2b025b82b81ce892e365c0c2608f2929164fcc9ed8eeb1e5a1864b75817729dd5c0e2959702ae3714ac25d9703a01605dca458eeaadc30b2c796569d8a96021c074804b1e4d5a4e26d84e71e521efc79346a588ee1a929f2c4c1201544f6744913d1d81488e28790b2a27b3de4775913d0f9a3edc28e92ef0af248a4246513d9ef23bac01985391b5636a4044808b02de09f428e92ef0b7e15e4914848d227a216c3eb922301461604010829d2e0609d2914c4bf2d2a3ca2911cf7d24462b2a8dac51f2165018e0318e89236a3ca4914969d1d8148a629896e0a36b018c74491b524de3b028dac0c1296d018e0be8133204248a43e687c10fca018c11193e49a1357cc3dfc1371c86342447287bf1d1204dc25f803508f246d49bc91e780963b028dac48d091e15e48ee8eeb009619ec8348ec09a13390c09b8529097e00d444488871116217443387c1091a4ce4684805e8f7f04dc8da8081026e14a425f8035270e5c6c3df886900be018499c812f0b1e5a4c43290810112022c08280fd042e479ab49d6930af216a2b8dc7cb10ba022c343848ea5cb00d4099860125c95c662df96fe9fe700ec29a8ff2ae2f005c8df571585064112a27c02901760262166c1a724f9047e2a38041059a01dc03c953f023e513a9bcc52f10b63edc7be886711164a649bc9092ae270adc8654237846e009ab88c62323c15c3e9938ec4ae1b0ce4116570b84720b42b84c6232a295c1e271851b1f3553bea77808eae0b005400d8429220a01ea975c50b25d55c0e33b92c48ee31dc47a757018e061c4431456ff890214f428c4ae7882a105c573436986d20d6c13256fd852e09d27cfc0bb1f3d5be60b996f8adf71b7caf34defa6be37bab7ccb4f0f924ddab7bc03b2dcd5bd641d942e9ef348947bc9180a8af0d14486c33915e51d7e2ac93ea8d4b067c29780f102e2180494d8b4f29fa58f49b387f910021d7c21286a50fb6079c9949259026a515c48656f38c465762b06d60d0f915bc603e8079008a4a82b5dc50b2d755bbe116805b02150b3e1678f66ad0b1c44389859b06de190aaafc38f28d53e1e11c968498ab1d141c082311f0d1136228834908993136099955e98930ecc3594c0b849e1b5c6054bc39fc64afa5ddcbbb18922ef42fa8c54977731345dd85e7178531362f485ed18995bb636c86d31e595bae141828f1d115ba602384d30056470403c859f0c9256bab73d4811e8a4962b72cc8f24b15b8e05d9120a783147c9e04bb583422ed2b57c51f2d5d2c461e28b109f3f46347cf55e58596579291ec6df24795b0627685ae9f1b11e47c65101858a44028eac01f23a923fe8c688fea1cb14ec872566d81825b02203c193080d1fc60be87f0a85f1084a1754a98b7652a22e0c5c12cd93d460268f5089eb19d427a546d871251b282dc11d20b5367607a8d9c830b02140c252c58a2e4b12b70c1a702664a529e0c53d01824f049aa5453849e45cc7b987cd000a514ab6fc7910d895b760dc80c921455b6e23887aaadb300b495256d78b1616bab6ac0f1002158063eb88692c0103fe07f8060ada71624a2e512d8a5e00cc8969362ada314bc0d392949fe71b2c362829d0c563fcab67c29d2315573e26085310b6e4d1c59b87c90bd2573ab66c0d92be52ed694d860102e204cc5da520f88de483aac0c6d32b015b2e26a851f2859557623c955cad93) (ReplayFast.packedGroup 6 0x38041b28363013e0b4429d82a7010617147fe8de88b8b1c64384832f065a0cac2438e970c464b3c31488bf18c216c413d8fb70672142c6ea81370af21e1c2e94421819e3cb220ec6d10dba36f42108dc5083a199c296832b190e35a404280f102f2171429285eb2b0622fc3f2833912ce5a8408845eb8a4a321c6b4817901e20cac3ba85d70bb215e42d885eb0fc2440a2f5c179010a3dec9af9187078a259a2e2cc871ad205e41db8d0b206a1dd414d85c4883b1b746de8421076e371433380f5065636540ca841d1ad2342c19c89c3048110866de85eb01e909b61368dbd01ea10842f5cdd100c5108613683b708421d5c20ecdbd134a03d2136c6dd0da209b407a841d0bd60edc3ab89a5832a0a6a3abc32d06562f8c5f083b9078a2eb45f2472799ee012c68b45eb81ea17ac6e8829d01ea376c1538d43009657346e4851115fe47cc669804d0e4d17ae2f58fb301ea06546894727a7f637322f5cdd101e9107636e86d1065e0cb4210841d0cca199c6ed827b04f20a7414b8fb31a5d1086196832b17f62dc45d68421078a0f1c5b64421865a0cac5f683d716dd1076196832b0bd610745fc8bed0f3a1e7c6008bfd17fe1d5c3939461257d10762f586d113722cdc4d28bc3083a10841748827074a1a445ba8c050f3a30524d2c6d10eea1e7c3cc8691134e26945d88c08978717ac4dc8b3717863f346034bc38f3a50bc7e68c16966f20fc42088ef120a4afc602879f1622304a4dcc32b17de1e743cf8bf717e62cdc5fa45eb81ea0744196832b0bd62fb420a8bf3070a26de225877990a623bc3a945eb81ea074436883790bd610542258853109e23bc41d92bf0ef21dd43cc8691136e26e460a8bb1917651546fc47799f9a304a2f5c6dd087a0cb407a81d10ef20de43cc8bc284db1b743688e010cce17ac5d8826d17d62fec6e88136978730045fe8bc3262d2fee196832b17f60ef492a4bfb865a0cac5b683b916dd2fae0b7819517d509b65d885eb0dba380433386d11b3a111c09b826d02de06645f5d0351a4d09b609b843d065a0cac1364bb18bd610f43ba86dd0ef31c541b187970f491d8601d8535054e509a2f5c5eb0ec20cb4195877917de2fe46028b75a57e23b44578b108ef30cb4195879d0ef22fb45f98bf7166f1d743908b368ef30cb4396877917fa30543ae8b37966e1dea3bcc72d257e23b44578b1118021d5c3bd4761826e0cb4195877908d21e743cf8d9d182e2ffc5fa8beb18261d8421083f9257e2dd4475817128d11de609b8787180d17ae36e87791c022eb44d38c07134a1e646018c090bc217ac9784bad876e0d8c1ac832d06561e743cf8473182e2ffc5fa8c0f07862dd40f985ed17611de61db836306b20cb419587792e561e7423981d12e5a0f141eb8c0117f62dbc0f985ed17595cb65f88bf326c74d8c3a7572b865a0cac5f783c517f15c9628e9724ae53114c7b4572780fe59a2b92c4ef0abd5c8e7fc8aff1bd15c8676784071b915c760c98fbcaddb3df456956eb8a5e509a2d3cf7d0b4e2b4ab68c4bd2a655b2e7fc8aff1a2d5a767c18db6ad271f44800901b0af2554434a568790b2004c26891b70a1619cc24c849b0ade452ab2fc4c30d0e08849fe56218846045c7ed560f8066463aae7c6ed217540068008490ab1b141c2ec54d98ee6232aa22c47f0c512076a368389103950b6392874ea7cb10b42158f28a71b12fc4715363a15e180a9acc05502913cae2978f2a9ed73dac33153578b7e16ec07d534780523062994c62315b53dae7b5865887ef50541fa83f71ab6175a032c0e900ca02e28f4c53923d115c69d880fb0ae216928bdc37129b144f626194ce883f24fc49482db1245053620f814ca23f23bc3a84fed878e51f24b7c96f004d3ca602080b09e4f1a849944f09826e39342608f3a9dd7008413d4b238b7e174a58fd683098d2b0e282965e8cbf01c432f4ab9963e2c8c56185e715712c8e2f485ed164507de0fb842d03913b0628385130ba93a267438b7d1d052e9e321865e965b142cb074b1f965a2c7c2fa8aba974356340cd4b6196c23a245d085f5174d3a262f685e917452d865b18b610bce2da2721cd091e661b4c7984d098db21b547a5423b850e0a247494237847608da59bd38d285d1efe11c80ab2d0d032e1cb93af00e2505a034c4bb2c41018e06580631e121efc793911f0f7e3c9c0348e4300c63c247448d09026e14aca458eeb1ef216dc0bb8ec1166e3ca4ae793e49a131efc79385211d1201a472180631e12522c270942d1dd63de47604b3780c63c2406590a3033a06e459b8eea8f7f01a406587bf1d1234242928f291fda4f4c09b4fed9fda3b0429c87bf1d12018c78480cb032a01a472184c32a3e52927f6c04b00c63c2406580690f7e3a2468496cb1e511efe03480631e12032c7f687bf1e524d1c0348e432e4601a47218fed026e130c29580631e12032c0c59693294a2a9c3e5885d0116123424781050d0e3caa7f6c08700d2390c0318f09227a032c9994f2d828645ea034c06900c63c24065806b82861a02034c4f300d2018c78480cb00d600ac7f6406b80d63cb409b53479d82428c0ce81b91dd648a62db8b369e5b3c9c79680cb05365bac311962b0ca62b6a035c0632d223c22034c047008601a403591e78b5a166c2b785ae9e5b018c8918f088d37050c02384dd26b1)))) (q (q (ReplayFast.packedGroup 6 0x14c04388e101121f246e88b410f9a1f947be87d1102607440408bf5197232fc6698ce108f200ec94c80f106721eb40d5810b041e4f6c7eb8bf98c3208b25fac4c11b9a35d49ed80f106721864b774bf380b608b25f7ccb9169e32fa5f6cd551af233a47bc805297cb065c83f47ed80a603d46ce8ce91aaa00cc6c38d7919fa3df47bd87ec97c70384b53488d8192169e0dc91a3065a0cc4ae840699b4a3802029c5a700a6349c27085a700a6349c28d826d06ca0d8c1ac8367176233dc03480df01c232c468181cd2942223483287d719fe1fd4ac84bb1819a3e72034c5a700a6349c136856480a7466c03491ff0a460d941b38bb700a501a60168b65231a3efc7ca8ce91aaa36745cb8d79255201a49554bada54a2c3e00992c28b4f03d413683631b4a1e22210cda51a5d0cd621085a7066a2bfe26c95f8866b10842d38b65008e0cd46e28bb104fa36f45f187d12036549c311963f1b5d169e6db833508420d941b1832f065a0cc42d387d7161e36bc57f8d3d05a24a640ce827b0a2e05b40d78d68961f0cd46e286670b4e1f5c6db847906ca1c6432184210e120d8c197832d0662121c3148b0f1a7a0b4401d9299033a09ec28b816d20d235a2587c26d2e4e13c432c45a78b4e34f46db885d08422bfc6d794ab1b7a15043e58bb104fa022c5878d0a8b4f0e943e583351b8a10845d8827d04da0d941b1832f065a0cac04f82d104f614440458d0b052e36a42d38b0f1b7a1b4cac18afb078a2c12587c42104da5aba2d3c0d3019e2eb219ac421161e2bfc69e802b0b4e342c5d8827d065e0cb404587c91efa417419a829d2d392c3e2d38421176209f46d78be51b7a2f8c3e68fb729562c3a5f5c03b1fbd2f96196832f0b4e417414e869724b6342c13690df0f923df47c195e71b6d169e210826d0b4e03d46de853f2d5d169e891842186ca0d64197832d199609942108dbd17ca2fac6858bed1b5e012c2618fa71a7a216c01985a697db47fc1368365065e0d9c196905d0596014c26894b097d72f9434b84211b7a332c5d8827d065e0cb40438be320ba496c3e4829d00665bb25f2c4211b7a332c5d8827d1b8a5ad46d784e7176209f466584211b7a3714b5a8daf06ca0d641328dbd1b8a09b45f291cb2a4d2f96462908128fe2f8e0458d0a88430d941ac826519961c643848be30d2e2f9428d851f084236bc3148d0b053a48f492d91cf1b6d2f96b568be38e360d9c5f193a7216609b4276836506b20994384851b28b92f8e276836506b2099413687190e120d8c5f1851b084218a4168865d26e2190a5f1c4ed04da0d941b18be305a25734288855c97c709b45e1c541211d2ec65e18dbd01ea2ec45f18d0b032a40625f1cbb1178636f4136828f09ce022c3e8901b17ca18649498bc31b7a0a3c04587d120362f945d88beb2b062f8a5f5c61904da0d941ac87750d0a2b8c5f4826500ce58fa5f2d52717c75ca46e24bb197862ec202cc05904312f0e196832f04f2142cb8f8f6884db1ba41364bb19b5e012c7b4426d97621bac6de80f504da09f4147828d1a16018c0c984692b312ec6141826c975b03d46de4ba7851e349a5b7d409176d2d06147828d1a252cde2a2804d26e2192c25c4b1d89c2126a4b3c9672b0526e605f80c9134f10246ce49a58c32549a4b3d01b256d09b6375826c8bd712fc88e93888b8b064ca12426d8dd209b220ec2a70a76509a136c5c5083a36f436e8e0104da09143688d55054e14eca1382eb006600ec4138ce91bea1f2c5b2808b1a4d171620e826d06ca0d64b918264883b0d9413683590da21b7432686530cae09941b283630b8a091420e86670a5a03d44b389a50bd6342cb848dae8bd7269c2f5872719ed17ae04587d10f92406c46685ea934f351ca5a8d16934b59a4025804101864d54b6591731bc22d043e4847916ae35c24b3d12301e91c9e3ab8e968bd726e44d2441d86ca0d8c20e8df10b8b2bfc84c82d10843142cae6441d9b8a0d941b1832f065a012c168950304f612f428894011bf509b636e86d1083a171413684210bd6012c57f8df08bd70d941b1832f065a0b444b38d2f01161f4480d827b0cca142c3478619213253ac6f8442181ea17ac39389a72922222444387cb1efa10824d3cb1d1efa231c4d38b65292222243e5808b137233da58ec8872595269ea808d4722823782393c72701e917ae07a85eb0e4f030c03545eb81ea0d941b182d10bd622ec4628f7d210210843ab8d47097a353c5b2808b0e4d1d5e29688bb118e269a210c421011633dc55b80312c7d17ae197832d2a4e18644b3875701161f443e488cd137217ac4d249b98a5a269e7be82a721ca2adc05285f30001269674b8d4692cf03d4067806a8eaf549c30c832f065a3a5c68b85eba6a24262136c6dd0b8a107413686d106ca0d8c2f582d1049e33c465c87570976269445d87c912ce022c65849a5854e0cbc1968f7d118e2adc8a0958100623384315827b0a2212d24b3d5271d2e18647b28cd88eaf32e415393dd163a32c401891ff2a0633622f5c6dd0b8a1074136804b18f217ac12786670a5a03d436e86d1196215348b9904109761f443ba901b119a549c30c875726aa18ac35495810f160a743d2914d03f24c6a3abc4bb0e320d945d345eb81ea093cb3b8cd88b8b107413685c5049e33a22e2c5c52e4635522e2c6dd083a) (q (ReplayFast.packedGroup 6 0x13447b286190ece38a49de93271dce3ba4a9388bd22191d9e5d78e7109a23d946e1852304ba3b7c12787671dd21b545fd942b1d4d2fee774825d1dbe4f049aa8ee70c921914605476789a211fc6b38d632d0e46dc2a185190ade452c3b3876d20612ebe12e8edf175e38a4045824f0f9a1f045fd8ee917fe4b340308f971dc600c442c8ee497ff2fec774825d1dbe2ebc714808b0f9622243e88813049e2ffc77186232002300ea19945297ff38a45ff8ee71803146cb564bff8976097476f86d911ca3b948fd801325492fee12e8edf175e38a404587cb11121f247be87d12036093c04391af0daa3a5c7538fb31dc60a745fd8ee701da239498d8ee497f73df412e8edf235e3a9c5d8c54121712ebe12e8edf17f62ebc77486d50cce2ec4a9984eb1dc52ebe5fd825d1dbe4c9c7728baf1dce1b64abe4baf97f64bf477193271dca359c6b192f70a7e1b7c753808b175e1f225fdc4bb17623ba49938ee51ffa3b8c25e90711dcd2ec612e8edf17623b8c5fad1730fa2406c7c486191fed2fbe30c8b3c976309746ff8ede84bb2ec4773825d1c522fbc7718bf51ce2238c25e8ee5264e3ba45fd970897fb0d14ad94bfb97ea0a3c7384bf584ba38a4068802917ea09f4a1f4bf584ba38a42798bb11dce09747148bef1dc6098401480d1281e3b9425e95011dd23e448df4bef84ba3ff47144b6f8846045c410425d84ba39c45b792891dc5171e2e385cf21192dbe12e8e7116de466c753431b8a8e0c6a5b7cbb11dce130c0198b6f15a62f8ea8f87d696df2ec477382d31ac23594311852f0066130c247918f10b621947db8f7d0f8e222c05093752922108c08b822f070e208212ed0df0f962ec4773825d1d4e14bc3eb8f85053a53947718d671ac61f445f1901b1dca0a3c9ed905116dd09765d88ee729ca3b8c12e8ee917db0a3cb2490de84bb2ec477394e51dc60a3c045852b17c609747724be38f9a1f043e4886717623b9ca728ee3098234dc01d80351d4e01fc7144bb189da2ec4b0c8e289763212477286ed17623b8c25f88e317c639c25d8c6ed10923b9401a851b17623a9c0418535217214fc7748be31ce20a3c86f87d10f92406c7be88672aba3e1494c85f109564f6c30c926097c703642b24baf8cea48825d3d05d2c5243ba5b7c9a51dd12c7628d8b1c96934d2c0594b41810656f258bc38b159f1c84a3141d383a64c52032c06501d926e61c281e1261630aa4d3c43723b5223621b951a8fe3078c225465d83f6032a095c12b22d9182e1f892d68b4f1be43bd456b802a059a26cc53d09b2157209dc13b008a010caa7413b80ee01e412d813a884314bc2968e6e880f1fc4198c18d02ca0cc419a84211a2e5c8406a840688430594034818d19b210846a38d951ef235c2210c18d02ca10846e88dc888430cd40648407867206340b283311bd20cd4136832b15f61b4c2d34331880e0cd2197c4bf27a109ce26a84b4831b063419a827301b20cc2139c273031a09b4197832d220e423a203c0e1066309b485d427382ca1c643848629066a09cc183882303190c86333853b110909ce0c6806904da09ccb548cb11a3e188c25f84ed162d09ce0c6826d0a3a57c20c6c3350642108409b82930642108409b8407031a349c47184bb00d233a425f8df504e6059438c87090c522e9c994427380d20cd407289b927e638020c6c321084204dc2038d9d02ca0cd438c870906c60cbc1b3832d06560a643148623031a35e4198919b04e635540e2819f157a2f2c17e821f175d0cc619a829900d23674674835906ce05240998b48831b0cb419891fd031a59b40b585090135101e19a8407168110860b28335187201a41908ce9066a2d046938d9d11c60a4404584bb097e1f246fa8f7d084238044d38d550a76460c953819d20ca35e2210d3f329423552190c33501ea572c190842101ea059419a84071b4a0a546198dda86430cd407a95cb00d20c8459c8cb0864303d489b833480d30cd4197832d00d20a545b7406982ca1c6438483350c522b3c44680690cce11dc34b807f00aa09b41b2832117c6020447195cb097603d46568d55174e437c29d862304c240043e887c92102197480d88350c56190c349856b0c161284395875b11b221c42644be3911a349c81c8334959f22340b28de900d21b4c19a8ecf01b609b438c8709065618a45978afb0446098456745a79b4a37c2034c33502ca01a42d38df12b9634bc01491309683059419a8de92b96349a446c88d066901a619a80f500d22236136906a8b4f369419a41ab81be3e020b2cffd02ca0cd41368be3035609b428d84e30e360d9c2ae93a7227106ae1ac83670291059619a81ab065e0cb40b285a68fdb18acac045a7866a014c0d585a701ea0324197832d111a1fb404587c91b4a0ad413d915f0cca3e34040826d1bf61b4c49e94548fdb32fc07a836506c60d641b38da522be3604b228d748b4f014c043832f065a369415a82731c0209f404589a713721f242d38d79065e0cb415a915f04f637d43328f8c83570cd43f68d95035523867bf8aca83570cd43f6805317da23840d58bef168213040bb8d7497df0d941b1835906ce05dc86f828f254a4f6c3e880130c32406c42c95271b012d060bb8cbe83570cd402980890f9237440d58bef010e2d0495293db0026186442c94ef1afe3de46ae41ab866a) (ReplayFast.packedGroup 6 0x45cc6698f049a6f1474af486d12d3e437c0bb87d10f9a204c7db8d371de60a041278623238534de14790889a1703846858465040e0674a5b95cb21be1c3c77e4d13a2124a32258c74d0e9612c2685d5cb1de933be8b98cd39efe2ada208c177030605bc2088cd329ca3bd2669cd6d1ade332e83f85bb0b7a32fa208c17d02ee09742088587106132fe8a593da982f14842dd85bd2296125c2c6889c8df70a04a29441182fa05dc12e84110df6130c2608eed1dfa45cc3e887c9119a3df43c386d90a5611a481f8f010f4a46bc333878b1d5a1aa43158f50913b143c28b91090c6e185c00e84b48df710442a58055010e05dc0be825d0df6039c0b7889d05123bb4754852f294a2174b2f848e913b152c02a80870df6039c04587cb182e3aa49258eac8df7152c02588371dd910460be817704ba05bc169840705261e1c23284110f5511ae01993052c064ff2208c41108d61b8447196631e0111ae23284c3098235cc77e956b0b1211ac6ad83432022081236fc35f06b607322edc47f1d7232b466586190df63ad42ed8cbf1cc5176e2ed82970bb61b7c28a8507004a0064b47809c8df7176c23386de8bb71b7c28a8507004a00642ed86fb113a398c9be80988bb73adc6658cad0a1a3ad41438cd31cc6176c4e58cef13b61b6475e96af0caa386c67fc24f133933be3288cca99a70a1c6658619195a11fc9158eb88bb73ad475b8ccb195a1b7c23f8eb90a26141c24280251f4e18a443187390e66406c74b8ebf19de11cc66980930bb533be214842b20b9334e665847f1d720a1c30c8cad0dbe006400f8395072601d470d8339049e4eaa665c6df199633bc75b8cd3051a274c44e8473071a0ce45024cef8dbe14542838025003233bc75a86fb1cc60a6404c809d06020f9413d4cef99961b7c28980230506274c1fc83e3052e25dc0b58e6302ee0972669c6df0a2a0094214842b04f532fe140922a8dbf33fc6698ebd199632b465f847f1d7212146778eb50506564c6858e630dbe29bc4ed8629052e1cec75b83cd14111b7e656847f1d72334c75e8cef1d6a3e9c431901b1d2e1b7c75f4d0b995a11fc681c8e31d7133fe23f8eb9195a3e9c432908119a63af428686d119de3ad49668e1b2d5e0a0c0458e6299df006437d8f951cc5334e6698eb5199632b423f8eb9091e3edc44580250df6398c8df94911d7d334e656847f2a063ae2665c47f0c463ae2656c47f1d72120475d85070a1a32b237dc47f1d721bec4714cbf88fe3ae42898507090a188c51586290e721ccc2e94cb98a0e14348594cad897a32b244ec47f1d721bec44e4cada1663af237dc47f1d72120475d8019003e12f425f8ebd0df6386a44ec8e3052a398a44cc4c325b922561b490fe8df313442c28c368de708d43538ff08b4f1c8c7ee457f912a22bc2d3857e8de310b40e645938b2623ac3a886f10de622743c74593920e22643c786f90b2531e6475875298c3105c9864c398192558c0dc801b016130ce28d8496982f14bca524c15831e4c0a609c17123d9303e2bc948c967b0a2459e4c0b808e137c03d4c098506018a603c283180b093c2b34bff8c4a189cb644bfb8982484a5d7d0bd00b92c86019852f098652120a6c75d02992c761c98b0184720992575c1af230216dc677458ba3d64602253c4a70fad107613a8277042a0eb42c5425d883a09741418ede959b54fc0e44a41a37a4dd2320c0510c8212d22e3c5470b8d1d8607195f28aa31b5c3b0441d975e39c420e84bb0aa251fc77145678daa50aa2a8c5511c5210745d78e71098612fc7738ee50a3e5aaa2a8c41d0aa23b9c2b38ee9264e3b9425e8ffd1dc5159e2a88ee7083a12ec5d78e7104ba3b7c2b380bb1d4e1d5c74b952725a23b8a2b3c25d1dbe154477386d9175e39c4014841d0ace3b8c25e8e9700963b944628ea7281e20bc15391cc8acf1544773841d09762ebc738825d1dbe3d947da86191f1222fc40782971dc2159c75390a10ecf0914b8645678eae3e222a8cbaf1ce200a420e84bb04ba3b7c6b38d63277a034c2b38ee50ece3a9c774803b0a6a0a9c36a86672282509c3eb87dd048a0e94466807d1d2e1ab477184a31b86167c3748b20883b2ebc738825d1dbe107477186231f4e218c80d8f891dd2154471495031dce158627880d30ac11d9e27885618a3e3e6a2a8c25d259a3b7a20ec25d1dbe1d9c77285511c52093c20e8fef1dcd10763b38ee50aa238a401a825d1dbe093c5d78e710a4600b42718b1d14825c1c77486d5083a3a9c2a085610ca62b32520c03504ba3b7c12780c100c23a9c3de85351efa219c9e88f83235e18ac14e8ee90a7e1b7cabc4551975e39c42a88ee914823b9c0699706948315447748baf1ce2148c84c86190ece3b9412e8edf1ac2359436c8529148202ec2aa8ea71112223c443803b074a20348118f7d10ce4c14347929921261774151829f0cd2046431788b910720934116837905e1290612e8edf0db213ac36e8b188aa32ebc7388523213218642758dc30ece3b9423c802d04ba3b7c6b38d630daa14cc5758ea70176159c85080411dce194c03b95271482167c45d901b26be325444785df0aa12bae5d78e710a46426430c84eb0ece3b9401d825d1dbe0a9c36a9141260a1f5c3ee8ee7074a408c7f380d31eea1a541768ee115d609a41df8b008ecf2ebc738825d1dbe))) (q (q (ReplayFast.packedGroup 6 0x6404b830b01393f7678581711dd93f3628380191f993f5e147967e9fa729bc3458a809f9b02740ff80988d6f121424086b71ebd3ebe94b821f044228127cec019003e3f4a7cbc0b503f202e27cac42904f53e463a4876511953e06aa08e9304fe3a2a7bfc9b5044628227bac3311d9d3cb602d8e589dd70d5c317497392f2128c4b94ee98dae533a321c23d0c853b9e05c812f25b13b9627980ec9dc70fc413c4c93942225b464983c32abe27f2714c73d068937e639d892a9bb727f41e28a1087834a7451343bb877627241e089fc87770eec1dc89c49b1b36344e383d5144536361e083c513bd3626a0a892a8f6b55144694253925e250c1e6892a8497092c1298b21091e00ec29786d9260e1ed459a9305110e1d1446982a31efa22e48cc918299431b5c9db4c9f8016089a64ec245025e01d264dcf7f235d32665198a0d0772288a649c96d14220f1c5194c89808e581a641c5210b0e4da22bbc013002a16542bb850f096531b6242911498c73bac0b54c39856a30e21d4c6d529690b26164867504f609d41d4829a885b10b40f9847298870e1486c8c0d9fc63a9a5ebc331031a05946c64b9f88560c045bfc20120252d4e21e86d105ca2b1258ec1831d012c6e3ab958286a71c84986875106a63f82580c0432a690fae08b84191fb5072e1fa81ca85f70bec58e43cf85ca1122171d47111d50b561e78c4305c631b416a83910f4a1cdc200833e879f0b5464f82e318da324c47b87b9191232641c287a5079e0e441958403173e07840e9844b089a2f5c20b841505be318c6418c0d16362dfc1f581f51b110f3e1e883cf1942100c5cf42d5993e324c47b87b9191232641c28b01181a326c16a8c4305be3b8c7b18bd685ab326c5808c0d193232245a981e3193e0b8c6368c9311ee1ee41c282d5089e105c20a8dda85ab0edc16982d518c62c6c1348c83077a3d5c5cf4c9b9602303464c8c8916a6078c64f8c9311ee1ee41c2844b089a105c20a82df1c52318a580c2e318da0e3c64c8c8916a6078c64f8c9311ee1ee447a87b7070a2c041db833f0e7a16ba580c44b089a3dbc20b82d30272318c02a8b009927322432ec3850ea50b8e64f92bf193e322464c82e316a619741c288f70f72324c5cf81e103a6112c5eb8417082a318c6418b1b023a07d49d78c0d043e37e2649c8f70f72327c1718b530cba0e1464d8ea71ec6113422488ad18c62f5c0e88413190604746494c9b993e0e1432e88f70f720b8c5a982d3193607440ed8b1b17ae032c60682d920b6318a64dd31508962f5c2098417082a07bc08e8c631906324e0ad81c501562c6a171c65d070a4afc0f188f511ee1edc3dc844d08963dbc20b84150272318c641824f04d2303462182e3044a32743298c9a8cbb0e141db83c907960f341dc8c43173e32846418269269a318c5eb92bf11ee1ee47b182d305b22c6c606865d16a6041c2e78c929dc70f4465083bb079e320c5cf8ee182b610cc3054c798802557a16ac2d518860b6464483f3071a487464d8c9905a63b842398c7907ee2d4a770d47711ea1edc16c8c8916360e2410081f916a62f5c127876898f31d041c38429085610b46418c6317ae0c94117962118f13b7e0fe90129d570e4c18284729d4f105c2244e71871a0fcc2394e29990637e61348c429bb7320c1348c629b9b08c412a4dc58b0e175a39fc73f011d36f60ff81f916c12e3e5c784a317112c5e3ae8b169b6f0e2c86c4dafa4a602e26d4c0e11d0205c473a4da5804241726cec745046a588240bc417045e0e0440b41f7823a07da6c0c2cb159135e68d782a70a764aba6bad101296535c622381811f5d35be01590f69adb182c13d43b5876a09ea6b4c74d0b59142628785090abd2dfe11c888c8d6b14bc5bf40e182de05f40bb825d01c21ad4b1287871ad235b471591730f9a175c7db920c9adb1e1cae58d699c5e359e2c3956a8d6b1ad40be8177228a097235ac17d02ee09742038d630d693596282850f28b5358e8b98d618f9a3edc6a7c14309e6510269ac6231baa1a542bc95a88d6b101c0be817704ba060c0b786b499a74d048b946b5a2e61f247be814309e63ff42d685af1dea15bc3c384691fd61ad465fc1290b351ad60a184dd1fd6082c0ce80c31d5a49f478085430f56500435a87a4913b45cc804935c880f05f40bb825d080e05bc0c18063113a3bb486f87cd1f6e4834418489d9ad6148401584eb2132126431286270b0a44243c285d88bd701ac0dec1bd295d10467be8667106a001c55b40e182fa05dc12e818302de334c20880e1294e3aaa070c51d294e34d46998d3d0bd63aa407095cb1d5a41fc287967a8bd71c44382871722e61f4480d82891a6634d428e84ed197e42c47568eb326b617ac7c487751d5e186444e95a48823334c208817d02ee09740c1816f2b3e04dc6bd8d791a9e032423295cb209e081c9dd8eff028a41fc80f850f22f5353e6bd8d790096353a669c41102fa05dc12e818302de334c09b8d611de220c48b987cd1f6e15e42c38dd51dfd35866bd8d792b96353e6658efe9a7b4e54a6f85810f09334e0b78cd320fe161c27085bb0b7a58241368d37997e342e3a685a499a705bc0c1817702fa097428e80331a16334c7768281049e159c78090df0f9a1f0403084bb2161334e0bb851d1a6e13b48588cd3271a3bba669c0332406) (ReplayFast.packedGroup 6 0x24bc1298563090a120c3c1877d126e24ac1e783b9125a0cb47708fcf0e3a24844a3874d12510f3e12987830f0e11fc1e7456384a6144c283847f123a175439a8787126e24ac1e583cf879e37241368563031924ee36c813692730f244e3493784a61df43c18787090a120c195871d06c251aa49ac7371f221ea2499c5cf257e1d443928a00925317d449a4927890a5112491c26913d910162028ee2879f00940118019003e51441298f91079d246639a8f908b43413c4ba44319416088c538430984a6009400c801f00461e6c18442e185c2463454142e18d421a9c53b42538862248c12982e11286246449485a1125e0b7c493826912821c8449b45a185c2009400c801f0046168248cc0250032007c01182d9125e16863ce8309928e0c24a28445184d20e8c4d1441f897e4882129c43112460b840128019003e008c4a083890ea623dc3dc945104a61e741e7c947061317b449085e7234624d2129c0250046006400f94510862248c4a0838912860c2449787a51ec6248489c892d083e094c1e883cf124d107e031844d1d4e0784494891d04d20fa4493821f12550f3e28380190ede0f9c98893a485c310c4242848305c2107c4918943127e24bc1c087a312821d4c47b87b9079e24b47e7873b1bf1107e170841f07e647f44a1441f85c20b961c6833c85c311444a1872d08620b94491893f128224aca3a82e111da249c457841f07c62c44496441f88a2107c2b1c93f0db2158c09b441f88a210c4491893f05c2249c20f892b12860f14134892c88a310c418489391246250c4a0892b0e5a087c22889190b420edc8358253078a3b7c214892c8b4324e44a089430e5a10c4491892b043e114448c946d11ee1ee44938fcb07120c24242848100c6168433089330f4624bc7b08ea7125124ce289850707f2516a2d0c0250032007c01187ab28a2118c23485a088a310c4491894328da23ac4838a8f103a23dc3dc892707120c2499689330c8e24ec03190a102661144497493b927624ac1918943076e41ac1e2892d08fe5c04988826912423674494523d80963b22915c6d31d21488625e8e48a0d7250c49583d71239376e83589bc9933376c64c521394e628141e68a2a927310c4491892b044624e26fccdf912850b96491893f05ca24ba906c9db07aa2822218c5130a0e121423f84310c5247fe39c85d28863250c2188df8a3fb24fc34489269fdf121423f8fee871f0e3c90e48f1890a120c19588f09bb7454c6ed4937926e24ba8edc04b1c85190e24284810c853f9e28a80251f293e1e1c587509b130e2c1c18a308e5b1cb43908a0a96932d2405a491184722442379ca3107462882218c65308620e4c3ce86f3128d32b623f84811d9612f476646f38c9a09b40128019003e008c49d89411272514499788eb11621bcc2f689290bce24847c3893488630c2428380190dd21b742188099124e145423f80251fae012c9214431803e14344978431016a09a44a191bd126d0e8e3ae8415077e0e8a49bc941125a0e143a88415077e0b8a218c92f0dba194c32b864d0612009400c801f004624dc4a1893b1266250449c91bd070a1d4447588b1107610c44948235082e3fc49f682a7094624d4a2891a31242076c9868cad076e0f346c48208886308e417f82d10862251c7f3892c926f195c49b8932a387188c79849378ca60c2449b91c3127124de497864d1276128c4a18941126a46f41c291a30ea2248447b87b91ec624da8e7c385089e214c47791cd8ea21c843918a72a38711fc24086231e5d468e2418481197d3f9e1df942e9fa7116c4ef8fe713b5116e7e986890d0e29ca184c45b05a6121423f8943061224fc4a087210e9e23dc3dc8df90d1218a4493873b060a0bcc495892f12520de41e68ea69bf337e449f43098a2a00941844a8f890a12041a8822f0462470c494893b128e3d7c34b931888b7250c375893f12821c843d091a312322a3c499845b0c8e37e6342893888b71bac3d587a11bf2143422d847f0a2a196c36491cbae021e5a6fcc6eb1246121423f848105ea3d84493865b043e37e431451c3890a1204117823112523d8449d4a8f9282248c16984bb265a2a3c11789288b43168449a85e92baa24828dec48508fe1c7c39487210c5229c27e5c019003e3f2a8d1c6eb0a26141c23f85d32a5e5b4a8ccc11d0de1296e2f48a5aa31b1a7c53e516d8d3a27c28a9c3cd077e27ea1e7c381082a0efc1e75139882a0efc224506b93420f344d44f75885e41aa6b7c19728b50f1e292942284e714f4139414d878e05323dfc2fd0f7d1ae60c68f7489cb13946b746418a86190217fc2ff0d7144c626a967c8a07098c2814b8d85162e32096cd95025943eeaff90fa88130744204466f8a6e19ba853c171214d44765cb94f0a22b11e496d489b8506226a883cd9522a5440e02580eaa1ff145401290bd861609d2547c48509022a3a850c92b124e0fe4081891ca1333ebc4d889a1044a2672832d065149942360d7825c949f04245275089804a006400f802312ea07fca28506b8a2a144c1b6842929b1262e4c88489131541962448a5ca0a329bc2448a4ea09f280c0848a4ca073038474981791ce9404e2c888d88d7310e435c970aa013088c4fe468b8d16088c4e483ff13f93fbe39d862886f7257c52781071411096612c837a9fcf1a144e94fe18a0e)) (q (ReplayFast.packedGroup 6 0x1dd43a4848509061d3c47688af06a21dbc7e788f10e7227f4513810912da0b4c129828313920fb47ab41c584da144c283848509060714518831307fa28cc390874f11da22bc1a891ff1f9d0d465198fef13fa2c445084313838a0bfe3118a2a85af468c2d641c5829a121424182d703a21e640e28a6714d20e1439082ff14ba1d4424488f7149a1ee489c8a171f9e1cf450183cd044a3a9c49189d085ff299c3cc8a690e420e14136874904a60c4c3a88a4d11ee1ee489c8a170ede10d44788a03079a041c2248ea70b42256c20c89ed131e02ac0ad9466838b0b5c0e8874904a612140ed81e305fe265c4b0843b023a1bac374804b2e0644740e242ff85ae078c0ed81d1070a1d4c47b87b912520bfc1a8843b0dd61ba402581cd023a16b21a8c3850f32266489c89870dba47c217fd1a30b3e252a16bc26d029a0b5c533838505fe0c4c52687250ea223dc3dc835087fb1ccc7c84351889a113c3cc8417082a29a44f68a1707a209a44e8431394ce0e14242848312321ce45348fcf0e42285c3a88fe322710bfe533838504da29742448723149a24648e7875106a2106420b88eb131e27b445891a30d6e29547e38a5e85af1e6416b83851b120de4542896114160bfc510875d077e113442888af1eda356c52842ff8e921214241876f1f9e23c439e892085af1e6416b844d1ec6113c1db8417082a0bfc4fb898313ca0f4c3b7931112c90bfe3cc82d7089e10547b18253204e47c44c391a320b616b216bc14d10a622d4477881b0ea60b5c0a68a71090a11fc24082ff14f219347b089bb0dd61ba44fa93970986470a17fc313097e4fbc17f43139b9a0bfe4dd8253062611fc374804b05fe27d411a93ed097a470a16bc85311de1d4c42a88a91036191453c8653137608c412a84c30c05053651d814d144a0b5c37b8a47070a0ff448387991492100c3bc80250032007c0119139089a3d8c50983b707a626243b7931112dd100e5248a25148e0e141298515004a006400f802303a207840ed896f131210ec08e875311ee1ee489c8a130ede056c98881c507da02ac13a43fd944a28ec5238385004a006400f80230f4a0ff40f081db03c625bc4c4895908063b844ff893314263f8c45643fd9496106c51d8a47070a09b42428483089e214c4778c2b146e0ff4495874d0f0a1bac03143fd8d420ff237bc14d05ae1bdc5128a3b148e0e143cc8a49120e24a43a988eb11ee20ec3dc892f125a262498a83b7079a51ec4ff492d829a289416b86f7148e1e645248907070a1d4c475883b023a094c0fa892c925f094c0e881db13120474496d3af13560b7c16c89cb13ce09a41d18a129253120c240937e920f16bc5128799149212142418907079a0efc4ff8a130e7a3f3a483ca3b148e28943cc8a490e4225647c388f70f72078c1c28253090a120c8be8c61089626244f38415204e284c3df8fcf04d21ce449446f7944a28ec525841b148e1e941c286f7120e25640f189b6920f28ec5258907146e167c4954907870a106c0128019003e008c61589b911d623dc4b787b9262e076c4c48ee12dea284a37bca4b04da120c24083fd0d423b0420189ff0772284c770898911d217d451c46a1876e009400c801f0046173ca3d896f079627fa1fec485004a0064241801f004616bc39a8d690e3a1dac50983bd0b9e25ba16bc14d0f520b5c0a687aa85af0b5c0a68a251476291452383852a161434283855d090a009400c8483003e008c7c887850e661cdc51e89ff257e23dc3dc822513960ff4509826913ce0b746218f6307962624770896e87fb4afc47b87b9077222b4a81813685af05345128a45090a11fc2408709031a0b744f38f610c5219620a6c14d0f3605343cf881d029a094c28380250032007c28680230aba0ff416b832b06b20d8c4ff8b7f08e625640ff893e85af05345258a45148e1454286892d125e279c36586a105b60b5c4d589cb0c8631e451f89ff046a4afc47588b1120e18bc37b8f26925f053440e850d0a0e157451d83fd12860e4c49743fd84a6141c00c83fd07f611a44a3c09d2e05250e0a68a3b0a1a141c2ae881d04a6121400c8483003e2a0a496c14d149628ec522850d0a0e157440e8253090a0064241801f125a251c4a18a83abfe1e140258b9f125e01ec23780ea928f121424086970d3a3d7c51f49438726145424284830a1a24bc3c293831b8d24be215825308e607e42f68988925b05342868515090a11fc365892d0c86562432c492d88fe532a40ec81d04a50c0618090bc829b094c0a6881d8602250a0a6c81d149224b45238721085e094c4978b7f12b23e1c475883b029a2504239414d84a6144c0128019003e008c0fc81ff131225bc0b3814d21de284a4a0c48309020d7c2cd492f949224b43ce8a45085e11a4497895912821a244e5492f903a141c289859f0ba52076524892d148e1e74522850d0a0e15741298485090224bc51f8f6113ce16b4100893713560b6c117881d00aa440c4a1d0ff04a524be496879d0a1a141c2ae892f126e16b24a0c0250032007c0118e7107f227fc49fc10312dd24de129831100e20804881492f8c5624b43ce8660925b28ec525892b149628ec2f691a3131124ae2f38a38925326ac51e8221139524862b18a50923b38f425e8e3e8ac7291c2448a70879f0ee4973430986561cdc38e42538612) (ReplayFast.packedGroup 6 0xf060ff85d886f3198c3218658821317ecae340658e920de408483f5090a120c1e080650cb2190c3c8871d0e3e1eac217850d0a0e157449b814d1fa6188c5378a7112ba29747c3854f11ea22a41f4897707f20bfa1e0c0650212198a1bcc3c10eca01940848749029a141c24284830a1a12042ae83d106f20fd448c878520a2248483292bf0a9e23dc09b87b907720f241e5840308324c444c58f6305ba17a447489cf04d227aa1fac50d0212141c2ae8065029a11fc241848106ce198c2cd83f501ea45ac34c43f5829a094c2408df5097e33a403885ac87a30f043a4876506120194084814d090a12045028a090912280448c818d05ba19647b089e287831d243b2830907821e6c4fe4309890a120c18443c180ca05341e889190f360f021e8c14d02120194283850d065a1e6c2ae8a29142228bc1e0854f07a1019603283d58e66249a1e8c5cf0f0e25b41e1813686a301c4a0d43139ec209d20e2c2fd04e901960e28109029a144c283850d0aba1eac0328a8114d2153c1a886a10f5611a4233850d0a0e157412980192e0602741f2831286a310bc1298515090a0094241813706a236347e7873904ea294c5cf810712c50d462d082ff84a60c2c5bf8019003e0ff2032c1090f5610bc28685070aba07140a682530032007c0328a6506a20bfc1858b7f12b60f441eb897521120fd21e8c27d0c32094c2408137020e12f42d0900101263a5217fc2ff14c90d462d083f905ff1a244e84065838a04243d5850d0a0e15740328a7f06fe1d4c47688af05fe119c23483d104a6141c00c9703013a0f945888a1c85ff04240328a7f029a07141bf875311ea1edc3d5833309020bfc25e84c306a2276c906821f1c9e26d4141826100c50d460a684c3021210bc129830b16fe257c3b4899503f211cc4a085ac80cb04243d5842f0a1a141c2ae81c5029a094c00c801f0a9e0d4432e813707ae0f141ea897d144227740ff80930ede09a41858eab01da4c44032807a8cbb1eac289850708ce11a432e86a187f2176232ec25300323064b814351829a153c08487ab0a1a141c2ae825300320bfc233846906a20f8c1f2894686a30714084814d257e23b42a782ff115e1eac1a883d187f216821a8cb110d12271a189c7ab0a2a00942d083f904f10bfe08487ab085e1434283855d038a094c00c801f026e0f5c1e283d505fe0c2c5bf831307fa25aa189c48509063f3c39c85ae85ff094c28a8485004a120c6c68fcf0e7209d44e68b9f020e253a0e2c109029a141c286831305fe10bc2ae81c514121cb45018a0b0a9e1d3c47688f5115e22a41e8835104a6006400f830b16fe254c1f4896907fb07fc1fac0931d5601ec07643e983be180a1e8c3d107f20f8c4b48fed13f50f4650483518d1227120e2c50d0212141c17f855d04a600640e2838d24390bfe08487aa844b1c841c28c0d0ea10716233846907e60fd44a341098f3a053408482ff044a0f341df83d307d20f440e283b70f320d448a989c507fa1dbc21a826911d6278c45882d91bb6193450382350cba3fc432992128cbb1a5c3cb435189061204350865d0e7a0d42350c74908fe5c04478465d829a120c240906508061dbc988898b0cba12242f488e914ad19764e6826913d20b64a9689ac87d31d24242848312d225ac3b78fcf11e21cf420c42258212089439682ff038a0b4c3a4848509060fa432e8a6714161a845108fcf0e72188c53846a1882a1a84538947d06f2094c48287b908961adc11181d112c2032c4dd46a184da121423f84830e725c0438e465d8212089439682ff070a1d4447683e90af2042411281c5115e1cb4368877b0eb2158e6ea8fb929d50ff632e8a0a87d3141c28987990ba50896084814d04da0bfc1fe86a1044a41942b18a51070a1c843a888eb11ee20ec3dc83a308061dbc1f44563829a158c39283850ea223ac47688f7107622bc3dc83a31eda100c3aa83e987d24c444c581db2629100e50a8489143108963a4848509061cf47e7871d0eaa089453887290ef6100c47e46b79b121fc2350c7990b43144cac6441992e212244bb43fd8f32144c28385d905fe1d24478876f0e7604240e283fd08320d04a2c83ff13760b7c4ee44199442105453389611b12078c225884f080720ec37943fd8e9223c43aa8225870a2b3a084c14d05fe1e640e28a8514d20e143a988f311ee21d43dc82250c8a29ec1fe81091446105422581d103c2076c0f1897f1332258c8d18a5909460b4c12980cb137a0b7c12789df0992024c2a5970282131e64169874904a61214241876f1f9e23c439c8a0d14a60424083897f12c607ec06589bd05be0b644ef826913ed0ff63cc82d30e92094c1db83fd14461dbc4788a0d07920f2c4ef8f5712fd0ff61dc83139fde2832112c14d04da1e645428a69070a1d4c47b87b911d620ec3a4848509061204539848914a60894506873d1f9e1c7451187550f260c4c1db8351a8f60cfc191c35f2aed0c4e20a89090896052c0e881db03c62664b188962844b0e143cc82d3044a277c1898223137a0c8c2258417082a27dc1348a228647094c0e881e30196258a189c32311620e14129801f0a1a0edc22383cb077225fc511876f04d24c444fb899901720b644de864d14f608d46ce8ff112c60a9c0fd85da85ff09b40a682ff146624641fe83c085ff28c40e282ff0e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c3a685130a0e35bc34b81cb04da094c24285d3272a16240ca81ff067e1e948f88c990cce019423f84751dea589c7494403839609b41298507090a100c3a487990b5a07ec9ca42d784a607d416b41f783961b74374842908fe01942408f1b1e3a3c7c2998667234612542608e3b1b22072c13682530a2a00942d685a520b60fdc0fb95190f4912560e586d108ea244c2aa8a39111221ec2ef8a3a885311fc032850d003e072c36886eb1e161b7478f86e91e3a199c21485db01720a742408f1b0a6611d424a89152a96263c444888f10f623342f9912e892b11fc032850d003e072c36886eb1e161b7478f86e91e3a199c21485db01720a746c8826d0a2a144c242848309021254305840311d2166c7f4877d0ee60eb41dd87a48c1711fc03284811e363c7c299851308ea008c3c591f10d5e05b4464930904b9125628980230bc216dc2f1899b04ba47c40b6442988fe01942408f1b0a6611d4041803b054e2adca0287d71efa21ec443890a880b019423f8f1d0db23c2a0b5d1f102d50fa6032847f0902391479883c989823cba1c9c06508fe12042028de486f30dec13d42e185c227cc170916d13f1072e4948379148a072c39a873914921a1451e41cb86f229141c983130792072c46543938a0e14342ae41cb8efa0de452485132b1a12142418a470f561e840e58fcf13fe2dd4509437986f2197c33141f784a6080428381f72332426c03f83e886f3141c28683930aba094c03886990792121432f83791fd2094c24284830a1a1e4421488dd0f0a2e7c3d443938b12141c286855d0c161a642d683c907ee0f24283850d0aba1a6446584810f561254b4283930cc11a66032847f09021a646f4439384a60c441c984830902505c2cd460b890a11fc9c585890c520f24241848106f212542cd836707ed125624184810852125446544298f2240c2202ccdd098237b21e4c3c908fe12040328de50e921d2c3a682532a161e846b485cf0f0e08044b98dcb02fe36421e4ca4500ca145423f850d0e961d249c18a3f14961a746f9431380ca11fc6f48ecf0db20cc2032c0650d6d02760ef81e312d90196202809d0c161bac12980650ab6012c36e85a3085213cc3d2831304a614542898025004647c413c827b012610e4168820502d60f22379c29b1e9d1ade04e860b0f55197610f8a068c17094c28a802500ca19740ff860b26fa10a2350c2530a0e14348598ee48cbf1ce4493465d8a260274ac6460b84a60c2c2cec3f91ead10a612985070a1a42cc2ce4405813a0f9628985070ba50eee1af90b486f7141c00c83e4813b02742768064860328bc1de8a1c827328b41de8a1a813b02741bd87a90602145401284050602094c28a802502720c4c1dd8093030e585a1bdc30104a607fc032881d0b390c0604e82530a2a009421487a906020dec03282530b3b13cc881442986f604e41ddc2530dd6440a0eec97512b60774514437b84a60dec06780d5017a3b0404e8065090216742bc84bb0efa0eec305848d085236ec9bc8d408c1712046fb8d59091a449c2014429890212347db888b08522c849838d5088531204672937919790eee2428fe9223a0d9c1b181cf08050dee09c825306f611c4b1c437b813a1ea4189c2530dd658e204ec79908521d243b2830900ca094c2838019062601cc32e865f05a6012cb1c80eb06d202740c381fb1f9a182c2e7837b077624ea32fc65d003210a43a4876506120194189825300e6141c32f804b00c658e40758369013a061c7e6860b0775197e1298515004a07121ddc3bb142224e44fd465d80ca0c4c129807308521d2424284830cba0b4c0c687848cbb094c2838019009658e4075819301390c4e21483d50f321454242802509020c4c32d464393fa268416c89e288531d243b282530852024c09c963905a606342fdc783119510a63c1842887eb094c1fa80ea8b4316844b483bd13f516861e583b912d510a63cd806504a6144c28384850906008c7e78f9102d60d9c1b1818d0baa0b4c2d1804b09e6440c0e7820487eb0a5407243eb9efe29ba09cc4f300c9045e1c181d7022e0a2c09c94c707d61faa1e4c36f039d05361168fa11ba901961fa814d0dd60f54283850d216601941e485fb04a6141c00c801f2e06440c03d85a10c8610a45bf83e587c60f92321c0650f491686129806507925c0c28a802504f2094c04985a08bf70fd4329814c87eb0534032848508fe56243d043c184ba05e478a414d829a1ba4286814d0a0e15720a6c92900ca0534242848309020f0439a83f50bf61ea41368dcf283117ee1fa83c104a61e7c331865907260c4411e826487eb0fd41e8825287eb0fd449483c107ef1cd4242848328310fd6129826d0cc601c41b38483090255da1e8c74b0cbe35a21e0c0651252094c3d087a5062a012c1e083d107ea167c038919907ee106432185fb14ae17d44c84643940617b44c245fb844626bc2f68980883329d45078223137d100e2018a6b14b6266a201c403131e179c4c644038bda17d452a43f580ca1e941e083f500ca1e9412987a1062a1b7402583c10a2a00944888f9508050f0612985130a0e0f02201c0650f4a094c3d083150726144cb818473033256321fec95113c6040c4b243e587ca02721fac019003e01ecaed83d087d3094c5bf85891ee90f4688182528793094c28985070f4a) (q (ReplayFast.packedGroup 6 0x18ac368801900ca094c23f865b19720894721830705fa27744e989c1265e550ca3c4225803e1b4431582250cb632e4129807303961454241850d09021b143648459123208e417e8315080a4b842d4859b06be099218ac25303a24bea112c5070a1a089216bc5a1192502763c3809c844b42cc18941cb80ca145423f850d270637ca04ec62b003e072c32b8315013a1bac20181dd05ae089400f865700320e148e688eb116220ec1a989bd133a11444cf435391a629cc4f789d3074609a450c42d78c56072c04e801f0cae006453889bb150a277431088d3086222cc1ff83e7115e25f47f68a2083bb077416b89ba83bb0774112ca2b0f6a26a20eec23505b20e144d890d92a863fc204ec315003e18ac0e58657076e006404e829d03ba27744e489df21b608920eec29d0a2a144c283802504f60fb42ec409d803e094c31581cb0ab60dec33383150cae1b441db801906f21e2c04e86af0b460d4c0ee437b80ca11fc240852d0a663d1a1a9c01f0976019423f88c9119a1f2c44790df29220a5c74e41dd80ca26744ee89d313be27341c491cd0c4215fc476409d803e195c1db809d133a27744e489df13a2253c1c491cd03c623dc1a987b9049e113204ec01f0cae094c187809d07ce0fb413483fc813b0edc1298515004a02741ff809304f607741bd89b1137626f44d484510c423f0c88f883e86f70edc218837b14661a2c51541dd803e0744350409d87d20fcc1f181dd013a07844a443f3937626f44d18b1712990fa65198a3114222c5c4ab43e387020dec5388a8512fa2884310841510ae3fb21bdc381239a23dc3dc844b089a3dbc20a824f144625548de8b4c86f30c543d2432d803e094c2ad806508fe1bac7984315803e18ac0e5865704a6156c36880190976019428a847f004a0c543ce86dd06f20cb42018f312cc60dec745432d887a019423f83e31e960c0c444888f0f96408c86f832d05d90f8e21e801f0976019428a847f004a1a9c176882720461f2c44790df29223a741bdc29706f609e21bcc9e107e61062196c29d00ca145423f802506f23a7a181c01f0976019423f8481292215542948f4883973f4c0e583e30f55072e129865b003e01cc28a80250f560bec13d41c5803e094c2ad806508fe11d474e82411dfd006603282530a2a11fc012801904fa072c0e2845b04ea0c0c7eb82ff9832087e1468c0883b30bec3d541c5839618ac0ec865b04fa14540128283038a0cb413c41c584a609f428a8025038a087a16fd13f061107660e5801f04da195c3cc879f0dd6076410f82df044228aa10fc065090a11fc2418db30f0a0a3403141d9839626c44dd89bf13521c8c1c2841b0ea223dc3dc828d050611220e5c02303960f547f781d9043e1a2450641d9843e28220e5c023003e19541ea89b50d1226f2011c651003f072c37582ff03b2007c01181cb00ca11fc3748e571e62093c240806508fe3d1c72b80350da2145401283e9026e0a0c099805d0f8a408c175829d2df90fa6032847f1cae111c14382f110521f04099848100ca11fc7a38e57072700d402e42ff803e008c0e881cb0dd20bfc12941d9803e008c0e881cb04a6152c0ec82ff8dd603b20ecc54b003e008c0e5848508ea14ac30081d907260bfc37583e926ba199c443941d223a019423f84811dfa130471741d983b2008a17fc06508fe120436e8f490982396200fc1cb00461ba424080650dba3bdc23f86eb04a6007c7a38f2f1e9218049ae8889110e1f2c7be82cd1da602ec8b98e9a803f072c01186e900ca007c36e847f0dd61b44129801905fe3cc47a583f701763b5416682a70fba408c86784cba88e04da1fbc06508fe072c011801f0dd21b7417f8f4b0dd63cc42408ef70da23a7414480810cce019423f8de71bd6015423a84cb10e221dc47a90210fa21f2480d88cd0cde55749ad8f890b661ca499788d90c0e1aa42f08a6685ff072c3689335110e3df493382ff0bb6072c368933511121f2c44386dd04da40840328507090a11fc23a848307ee346c74f87852136199ca0e8e748bb7144c283808707ee12560cc945a85ff072c368825300ca11fc99a88911012223c81188890f9618043758485067e0bfc05d8ec31a96524c88e8eac85ff072c37582fe867f060461e42ff876e019423f81cb04da1b4468d8e8b067e08ec22390cf13a228a414e8fe705fd0fde032825308fe3a4c05d8cac803f072c3748023003e07663008a3a803f072c032847f1bda1bac7988023039609b41298a3b067e007c038938b12b2468c0ec8988803f291c51d802303960064241801f090201ec4d5813f0712166c3a985a5147223ac2e785e710762924525879d125e289216bc2d9146107de33387570d1d008e0fb82d7039609b4032825308fe1ba437586dd1e623d2c24a8e9d0046030c7ce83f71da91256032847f1bda10a60ca833e8047019423f86671e62094c23a80231d3a039c8b987c915ba558c77f43f7848a0ea216bc1f705ae072c136825300460fdc0c5911b067e07d46b443f78dd6100c1fb806508fe1b74780440380ca11fc36e8f3287ef019428985071ade09b4368825308fe120436e8f491e7e37cc1438179067e065474f88e7232239640618ed6867f144c28385d907ee3b0216bc2d7039609b424180230902446c201874d0b3604f419f83f70b5d0cfe24184810b36) (ReplayFast.packedGroup 6 0x16f42dd91092296163424f42e39e1a093c02a854b05064b3436c8f1b27fa3aec1808e8301da48447d982e3299d0c0600c8f0d0db20a0c6cc80f50a464b4c17d854705fb0b2c33a85190a4600b427390031eca1db492e42fba99a3c8c179c5590aa907862d781e10b590b8e14e85270e5d0b86171919b05c10b8e34b854b23360a3c74442e18d2e152c74482e101161f4480d89a485c3152c5be94e527b63c6a16fc6c123e90b5e0618f2884a70c9c19487ac84730edc7a7423384720bcc132422588024872110c7e52a2d078639c90c883bb0a5c7da41d9817a5c720e9c3392a2e3dc20e5c41f1e6a130c72341c58cce1b546bc41899e8a0b3209cc17d0c024a42067cb0515560f0c57d409d8c520594290914b221216142ea406581c2023a01ec04d2636151414e87ed097100961d5818900474cac13d401f81c652da00cc01f004a192c032847f004a007c129855b0da2006425d848100462754187803d1e5e3cc42948b350aaa391444388670bba3b0c05d957d1d1500f600c803d004a144c283809d0bb2094c01189d5061e167204ec01914f200f453d8721004a008c4ea801f0cae26cc51682d913e209a450d83bf082a0b8ca3a403d84a6009400c802313aa0c3c53c801f0cae26cc1c486510f321e7c5368a7d14be51dc3c388f70f7200f47ab8978807b28b420d81e1262e113c09c82d904d227c2011c01f0cae26cc011822114d9009600c801f007a009432a864f14ee27543438a6c804b00f40128019003e191c4d9801f0c8e27547f7865c804b00f47e9803d261e009428a82df007a426201fc3fb08e500f665c8225007e00f400c80cf038a027436c81d2813b11fc35c809c838b007c25d9662813b09f400c806508fe02740468e4504a60c2c3d481dd0f55023604694c0813b072c032825308fe14342408f2f013a3d22067c47f0902089401f803d0032019412980cf1d36074c36c81c51e5d074e0e9801e819f11fc00f8225007e00f400c84bb00ca094c067888710ce53042ee8e111c4202fc72286d903a729dc327864707d5033e01f852908fe007c11284bb00ca094c28a850d2922155436c8313019e024c0e98f3303b208cc7f986cb05963b0a119c5130a0e1e6c2ec41d98f561ea448c8ec083a7094c0e2c0d5017e0fd2067c1cb00ca094c23f850d1d3e3a2c04ec2f7061623742fd87aa80e701fc797403f80320894032847f00e63c742408f47003e12ec72b8035046611fc03284811e8e007c25d803e80e71204032847f1e8e09f400f84bb04a601cc74e80cf01aa02f472b8f311daa00d42ee886d0f8e5b0a039c48100ca11fc7a3801f0976094c03980c31daa1774046d16910d101ce032847f011a395a01ec03d0902019423f8f4704fa006400f84bb044a395c0468e9d013a4f4443687c700e6094c049848100ca11fc7a38035003e12ec7f096c31e610276240806508fe14c47a3408d8902019423f8f47003e12ec04587c910ce00fe29893d0807b094c046801f09e600f412980ed25f201ca01ecfef0032007c032847f090200f401f8f2f0db229dc32789b509e6093c72a403f803e12ec032825308fe120406880d5017e395478d88ff1da500f600c8253044a00f401f808d861601ce19589350f5500fe23f8087065601941298e45298221ac445803f05f603aa01fc01f09760194129847f017a5204785403d8a52006400f84bb00ca094c23f82d30db229fc5378a77166a15543a0932f0c9e335c44388eb136a219c1c485dd0952388401f803d017a3f6c71d8413088639c4517401980320f5400c848508fe18a439c83e4803318ac04e808d00321b4432d86d11fa6007c1298073060e0da414d81c501ae3aac3d541c58da23f4c1298307003e01cc032851508fe143472181d90d91006604680191fa6027431582530a26141c32d8f590bb10066170801f044a1b740e9865704da023404e8019038a0c0c44487cb21be0bec16b806508fe0a6c67f8e1085f7019423f8db308523a2a0e2c065003e094c2ad826d0a0e121423f8ded1e964e5433384290316071216bc09d003e195c04682d685c3007c129855b044a074c32b808d013a03b416bc01904a6144c28385d30bb21624049899d068a3eba112c4f3003d0236112808d03a7006431582530dd60c544ed408d813a18ac032851508fe14340e9808d1b923cfc36e86c503bb1e0c7c8408d9972074c1128775013a0064315801f0976120417082d70cae1e643cf840303ba02347288555088a10fc444888f074a408c348869505d619ac46988b1116e23ac48790d90f1e2a1a16bc019003e094c53f8a6f13b61c8c3a788eb1162234c7f889b5046a01cc63c89f31eb20bec13482d685c3019428a847f0a1a37b47a586dd0d8a1e4436489db0f3609a41848903145d074e1128775013a006400f806504a611fc33381d30ab6195c3cf82fd065a04dc170899d1392093c22390411cae3c740678e9c85c304dc129829b0126031417082690672190a17ec01f0976259a170c5a1145640245b841d3844a027400c862b14fe276c32d869704a6145463c8a0906fe4afc47b87b91eb225ec0e982e12b9a246452741d3803e094c03982fb04d21efc1808a2f03a62652112c0650a0e11fc28686d1044a1a5c34f82fd2166390a17ec62b04a60bf418ac3070cb50bf600c862b04a6270417e865a844b))) (q (ReplayFast.packedGroup 6 0x3ad2201c03b01e20ffe8f5917e87fb0d04579423f85fa046470d81851c79053e17e8119047e034470d8e3d029e0a640cc9019030b0ff471d414f8a4a046411f80d11c7a11e417e8e1b007638e40a783fd1c7600b414a92a3056e19d4a87816f04ba03c42db818485571634313849e829f149408c823f01a238f417e8e1b0076020c1698e4107fe00b4af682952546543c0b7825d01e21b4ca4893051112221c15482ab0fc61fd44068845222a3df427b814f051a0ce41ec8fd90ffd0ffe11f80d10232390471e965d1c7508fe11f82fd0a9603ac1ff8ffd1e150ffe11f82fd1d6a0ff478643f7a72a4e8c3be8fe90ba908fe17e854b01d600a4a23823e87830a9c982423f85fa152c0758ffd00320bf42a580eb005203d411f8d9907ee100c11f82fd07ee3aec12e81af038e1b6478a828707fe1b741e08b6687ff06bc04986dd17810fde11f8f1b1e461b5c17e8ebb0eae199ca754341868a50542c485ae847f006417e854b01d600a407a834107fe0fdc1438ac71b221b6411f8403831e16fca8788c316024ed400c8029031e543c2df88c3160253d47e283b1003644146ba423f84ba071c0d786dd1782024c11f43ff85fa0f965638eb8868314a417e834107fe0f9428086d9050e5b4478f9141054e15443ab95270fba091430c88cd2b021006315952287ff0bf429483411d7e3ae425e82872a010ff625e971a87f7003c27f9643045105a601d852f0aaa4c14443829d1efa219c94c85dd033a18ac0b381690d8603e47e743e581061b641f287d71efa221c9d991151e3d0f968a083e487ef2b1c78943f5a5424e2a1f6c339068a309a1f2cac71e3d0dfe3b8827886833adc78c8f1322823d1465042fda3360d041bf852305fa0b847da43c38a8e0c0217ec11906820dfc05d8019198e148c2a380f505f90dfe1a093310232152c0258e3a86834a242a5804b0682533408c8f1b1e16390c78f8e3b08f2199c01480410a4a511c964944f22423c4c12e827d02de03c404283390b6e2b7444292f1104a1f843fe810b230e49fc09783bf033a01d48628f288683046405d8e371c8259b471d95ed023202ec01694471c720a1c8868889074a4b4ca93431f8582151c05b904b003a4e6402482fb8dc23d54974831e85c7412c00e95b92d490b8614b96a482330b8c17080350982046417d86e106fe0f0c1a0828f011a5afc90843418a960154072837f0dc21304273858727b640f42d786271cfe0d0448643c385c20b8c17d854707ca0a3c1e143e585c20b8c08c82fb0a8e0dfc07a80190a42341c5ff93da87ab0f54443437f8dc240f426083e506fe14a41c483ed21be40343e483f39efa219c1bc929887db13041f283eb86fe5c6c74043e587ca1e1c233903e87cb151c1c483e507870f0c04643e59d0252ac42d83d590ce0f521c4c28f051a39fa17dc11905c2130402a854b07120f9407283eb010600d426084790b0e4f6c27382fb162618643699491292e4fec7958889042e502a17dc0350a52130417d8e8687d73afcb318e6287cb04641c482e305c200d429484c10a963a2417dc28f05f50e2617084c10712598cab98e8082330b8c08c82e107ca0f9e14c971718310f96370803508f20a548df82b72e26083400b950f04ba43bc04286c30c565304b6a886886531d2cad0431ba936004c2a380bf0dc20c6c04c850b2705046617182e10a521304194811907ce5404a488889110e3df4433933907ca4a2475c43e7a5120f9a1f4c29918310f9e75f84c12e363c7a08cc4c104fa0a341f3957329220fa460c802d02323ae21f4d2891e250f9e146827d1d7e3c6460c802d1e3e1304a5586231482216c1228f7d2bad0f9604192990be244521f1d33909ce161c8fc43d5a9820f0e315948e87133a1c4718f1e86ff340c731437b8baa4bac8ac9393221103fe4448887111621743e0848f01fe123208cc083006a14a426084791112221c445885d1efa219c12987c11f064a64a60933900c208d421181190e8a094441c88b906f61a8c8d3437b9e3e234c24743798bd24ce21a9d4730e610cb6a3988a28653466c1714327806a3df44338ad32ab25302189c79120050c0e8ee825c85c70b8401a852909820c4c1938e7d05c60c0a193c31305c20c9c171c4c10a960b8a193d2891e150c4e36c949505c10c2656e825c86070a3c78582fba422533c04682450da218acb5e42e3809652ac9bc8eb485c3006417082e31b32365c6c980f505f63a0c1818f1b061212ec14790df0fa21f2480d88131efa14849ed8587093218643138625002e442493d84f90cca14642a382b72b72417475d8f15073600cc0518acb03060ce49c781b323de08b2184c05505c60b8417d83031e3600642908e831b3203d42a584e727b6161c30c86270c4a12648848017051e437c3e8901b24f6199428c85472b720394a2b8f1486070beca728e8285f70c0c170869705c60b4c6cb8d930986188c7d3885b1efa466c75d852f00662904b0780a1014609241288b6e85c33c8c1708e832cc6130c5f68f1a85c30c241718f2305c23aec0198d9901ea1b4cab993051e360a74273802d0a464b4c6e1900305f60a5433c828d083a3c52171cd9901ea3c3417184c31e360c4c741917305021f4480d83158db214849ed85870c32189c31292090d290c4e171830989860c0e9448f1a86030064291812720ce) (q (ReplayFast.packedGroup 6 0x5b9425d86d10db2018c0bf8339171617649fa94ca829f4a2404f8119038e053c2028601034e499c3eb87f5253638bc0688aba829f00ec93396e50fae1b643fa929b1dd9047e08c80f50ab614a494492e50a2616e408f909f029d16e614c831b268e3882289d2890a4a144c8cd8bb71c41144e3009289043e047c9ae814f1112224442288090a263b2c0bf8339088e13ec1ec819d073653d2289c5bf0a4a151cb39841519ba19c488e411fa512144c6d9811f1d85053e300928926ba22243fa929b029d16865da8eec8b3b13cc13094ca8ab712f4a9245598f8e5082224cbb51d59047e279811e87fb0ce41fe42ff84fa0bfa0e9c7e5101e074a179c55902320bcc227844888a30a3419c817f16ed11262928405251239642248bb70ab50bce08c84510cce58d417992890a5211e42a5859d29fa00a42d08ec31d5a034496445a196fa59cc776459d8a262df471042f382321144369852905061674016947f0b0e43e425d861905e5167608c84512c6a199c294847901ea53f4141859d029d14362c0850c8b3b16fc0c786d30a4a4cd444483a50aff4b1cac1450d8b1242a20a7c5251d5a38bc6b980bb2dc600a402084f300ee066409f94151dea053c31f44518a4a114428692891cb200a403f80bb2ce60104b7184f31e6601dc7808199025e3cfc22390a688a35acc2ad928908a1156e9448f328ab3046425e96f7097a55cc292854b158e48f4aad8bb72ce2389a299c297268d125629284948a331f8c82945158dae093c9f34513a5123912286ce271ffa3b5a283c6d9245513e614983ab27f113de94c8f83033a0a746d2816c89d71864878426b808209aa254c029017601048529061053a06741758c9d03cd12160208b48890714a425e934e889300ec22441d384fe074a240c00b1ee111fe160832888eb466c713445ba13e3932228d19b1dad074e0bf81d2889f00ec225c6d32dc9112636c96e4888745041538b9a887f1304a404429802a3be2202c4c1006a5b9a1f2c33902250f7e1658274829f111c19c93e515e1047e01480bb023d046608d81191c7a0f9408d814f1d060f7c202828f023238f404587cd1f6e238c25d84870dc209846cc80f51baa15e494f94cb0f5616bc09f8fba880b046c0a78e83023238f479184051e3613ac7fb86192bb1101608d8f23029e5bcc74143df8236101479183df02361b6478643df8236053c7418f0d023238f47fe8f1b22e61f347db87d120360f7c2a580e90502188c6ea86950af21dd42eb86dd207e50e456f4405829e046c7418f0d023238f47fe8dff1e350f967fe8f1a87bf046408d8e3d1b3203d42a58ff91e3600ac27583df0a8e14847fb84990c4e18942c285c708510f7e08c811b1c7a152c7fc8f1b09d6053c7418f0d05022fd4791423f82f2097208dc11b1ffa046c27384050232331c1f2843f0dc2053c07a854b0cea0adc093828f01161f4480d884b0a42161c9ed84990c4e005c88495b904f6106c2218e392bfa0e6c2a3833901ca08fc33e83de888714842c393e327b510fe08d8ffd0232046c0a78e0b1c820204369866721be0a3c3e490410a42161c894955c87cb10fc08c83e4887f1b6420282810236046407a85211ffa4f6c2c38cc70c32189c312910922e61f441a3d01b068e174a1f2c3e51c6d10c6884841a8033006458044298032344a211c01923b1107e00c89a682570064095406f803201ba11bc019046d107600c86bc883700648334419803240da20ac0190a31009e00c8026880b04640a78e0b07cb3ff408d426b848a096c13182eb2216467a08dc14f02320f9408d826b2cb238ec20295bb1e3d1016b2c807f1d72199c369803b1b16363c0408479051e437c82087d10f921f3480d8f7d2aba1f94a9392990eb6188430e819d209209746d480f10b72224c80e426b829e0f9408c811b2cb2101478586d9050245cc3e8902304d60914178843d2b2909ae1f28119029e046cb2c8f0b080a09ac25d86dd18b25174383873926fd10161db8f1f0cce3c2c36c82811b16363c040917320821f443e4901b2aba549c3ad82bf8c421874a4f426b8db209aa08dc405057e12ec25e8f13023601fc75c803b04c214a483687d10f92406c43384151e3e1b84aed96c528ba18ac39c91ab09551056148908b2a4d046e15f84bd1e161b642a58f13052212ec14d811b1e3e10540749196882b364407a86dd253e1b7402090dd0cea0b2c13a88df002e4a842818d748237006425e8f0b22e61f44409902320361b6478982911b2203d49ad95270eea186419c84150c56128ca91824527ea0bc41138ad1183e10f4106806d02561e9408d843522091056294847927e10afe20a96591e26596403f8eb900760a44294906d201a1f247be8867057d105629484151e263c2c14886d9163a1cfa20ac54b0096105436c80631d6a0a4483c4415ad8e09ac1488062880b596471d43eb8db2533a1f2c14f0232382c2a58fe51d02152c7fc83ea85fb0984340423f86822bea0c2d3f52c6d053e0a7823f236208fc29282fd023206145db8e3c830b14945db81851c3508fe11f8ffd029e08fc01692c904ba3ef40b782fd0232386c71b95ed0a5e1b645dc43c18dae0f0211fc14f0a4a0bf411f93f7224209740cc83e51e363aec78a81c70c460ce40d78abd244e2aca1f2c525029e08fc890816f27ee097420182fd07ca) (ReplayFast.packedGroup 6 0x4621e0c52909421304179828f011643d43e594a502310bce00896b31d15092e433803b08f2178c2f481b31682196c255411f85120faa008c0870942047c00841698a4a0566b8b92a2823f021c250819507a900461ea9135002103fe172820a802303fc0ac8011098212f432a8e4480231284043811f02b203fc26080110942021c20281950a9612f472c86d70a4a14a423c8667050605a432380bd201e148c04292f30b120f1c1a291f71e1105a629280830eae4504ac187d70eea57dc88a4159abda03fa008c0870942004408fd12307a900462508087002255c41ea401181fe57b404384a10c7e0f5401d808301fe12f4af6854b08f2128433a811f0a4603c48bf81af0b6e0ffc3eb81790fea00447848159041a0a5c83e411f897a1304af68525032a1b642508cdd029616fc0db91dd213e116c2ec87350b020d1419c859b0dba44746388635094631f207fc6710496047c0b480ff0942194408c900f0c863b22125c6550ce2047c0b4854b0942192c1798169023e00d434b80ff031e16fc2928529201e350469d8d3f1d8617542ec85790eea1234431885b10ca219c3e38d6f223a4f4499c806100c618142c882310c5e087c19c86232b8622c445b866b11d60cb4440411f8496448c08f808709421012125c671023e03fc04384a10496403c202411f89420f04891811e878303fc25083c1201e047a1e0c6710497092c0b4c65502d10c9e30c861682d319c41e0868702d203fc0c785bf0a4a17542bc85810b12027c07f8b970b7e14942a584a126f2152424684151b6642a20b4c4a1010e0f5407f8b97031e16fc29281690baa176433a878700c61df43ba85790da21a5c01d85bf0a524de42468db31b5a36c47f4821f0672181410a86350c2e186419388bb0f7a1a4c92893750cd604bc12282490d16067405087d90fbe21ac2ee862f116622c4475947321261cc4809468b836e059c102801b220240ea193c03b0a523df443383270142424c3cd819d0bd208140979384878319c401d85290db20f042aa888910ba5acc3458fa71cb11a2e36c816981fe063c2df8529007615544438f7d014206740b38015277e09f443385dd0c5622241d285250baa17642c487750d2a18646be86dd02d119c607f818f22ad19762ec8585283103f607e80108c17050c8f3424b958e197207fc67101fe092c292860b0a961284754804b1dda59dc17946718ce2092c07f937929564a2477646718a4a182e04384a107aa065492b40ffa95a03fa0d6cffd1d8503fe29284a10232065492b9289035a128408c9123010a092c07f85b70a9611e4305959d2479182e23c8ec31e66348430543798ce23fa207fc4a10232149434c824b00c605e42a581ad09420464891864b0a4a0de407f8ec286f302f4b5240ff806a03c4042852908f252ac07f885b0aa63dec433837924fd120e3699664835b4a2401d80f1010a092c294854b08f21a2c24181ad1c863ccc2aa93fb1112004410b821b292d06b6078824b2cba06b2241c4a1023214942418699822a35ba241c0f10496018c0bc83fe835b06b4241468b89420464891824b0d0f5c6c722465183a2194232fc0bd185d092e25082f32512448c343868b006a14a436c855511161f04169854b0a46012c32f80610782092a345c68722462b1c7174687ad66021429486d90aaa221c89182d30a9611e4343864720b202f40258013204a16dc9af8e588d0f14a436c8555110e3df401d917e8d03466c70f4193832659e232fd6b31c311976b598e208cb719a47754523ad6638ba0ecc523017a0764b5241ad8076021423c94ab10b63df443387ad25323e0c2ee8211041e06b47ae8657a23218ba1ffc03b07fd1956891865189420bca327c2b72e2643bc36145fbadc6513c0b7827d0bf5192e70e804b1c89191e5638e208c8755cc761463f897a1304710460b8a96012c8ed88e51c8917ee4488809111e408c2a384a888b7116c71745db833a1e2c2fe455b8a8e106a1eac11905e610142ad83d502320bcc2ad854b0bb6161c7fe84e701ca4b947038601034e2aec2d285af0dbe04a40a445db8a965a0473496e72dca12ec2608fc90da21b64745855984c2144ea2e844f8e0e16249bf43d5823203d41ea84e727b6189431385210b0e151c685843087ab14a407a8d1b0c020f5470884f300fe010474586d905064d7444487f50dba4a7c628829b253643743c38e75207e118c88543d58a8e1304b59948107aa3a2a202c2f302321014289844f0ab1171e146908b0ebd156620285130ab21804369854b1ffa4f6c30c875f0506171c5be8b5f1c0d171e5af8e0c8ab339a4300854b08123a2cb598e1109e601041418d1b0cce1b4c294847901ea4fac3af8889111e221c4488619074a408c46688092b061dd45ab8e750ab2141413595230c565604354829d0f1602e43d2819d087a07ac0f4812f02fe10a4a1b8e928ab316fc2e9909b0b120a6c7498345229d144e2948e9f0b0e3ff42738e17098200d4a0f87bd10ce46ac99c44059b5612f4ab9854b1cde52ac7fc88650ab2385a179c11f05e50b862df841a829f02ec170944e823f04642ad811f0a4a053c0c785bf28b6047c08c855b029e063c944803b0a4a101428985b919ba393430081a72dce05fc25d86cd025e44742d68b630e2e32fa2dcc0d12241144e2df818f251200ec29286012dce)))) (q (q (ReplayFast.packedGroup 6 0xb9e9ed858709ce189404e87630b5d085eb318ed683631b4471085872916139c86f8e190f9a038407887e529f216bc70f812f22a103f6040852908f24e1ca6781b11112222c01a93fb11ce1f0410b80fd00bd0b5e260810d05ae0b9c086854f0da20324169833108e25b6ca7c950b09161ea458483451652481c8f891f515ce2bd41c283cf16050b9e2a784bb0da20b4c19891451c4232f429093db0b0e18941fb94f90b5e0d0470f81fb28790b5e260810d0362092e06482d3066211c437596db29f2542c24587a9161a1df41a28b31240e47c457d83850f2e2c1420983ce83630b4c19891451c4232f429093db0b0e0a3c86f86190c4e18943e89109068d043608681b1049612f4008854b00963e9c9bc8e648497596408641b1958e0432092c39911050436250824b021a04940d883d500223a447fe8e0d0022343c19a93db0c32189c312949722122f9410f41b1821a092c0d88125002212847fe8e4b098200d49248655023106c625081b10232180409293db051e18643af41b1824a04340088654824b04341258f33024a391400896451d150496086824b1e661b4c0088e8b0a5212840928139023104960088e8b051e050c27980111d1602046d88dad08f2128404587c90f9a42047bd866f0fca16bc9c585790b02163c2cd81250252446c776840701e250742db927f0dc604442b6866d03620ce419d87d2821b0b9c14091730fa2406c08695270c421874ac184790f9202049af875b0b621b5c29488cd0cce417c18a82d70f96222477484bb1efa450400884a1266a4fc47c685b30232129412987bb293a23ac1db932f05360fd40618ae087eb050c75685af0ca24e2a16bc2e722e61f2c444810d0dae0c5412584a10d162fec66d8cd7050214a477491730f923df48a0863f0f962224aa587d12036020423c866726be549cac1861d0c421d6c7c685e30b661784291949d031641bc0dc818323e22da2086c6d9062a092c1738bfb0942396427991730f9622243e687e50f923dec3e8902305024cd408c81430b5e16b42bc85810b360494094911b1e020384078927f232204440868ed70672075c86082d6862b0b9c18a91730502592218ac2e7049645cc3e8901b05022fec7fe8cf319e20c52179d48b01c10b9e12584a107aa0fd40088e9f0022346c68b847905e60a0c3338e11028613cc20080c300d64724131825b2ac6407c73a82d704122b7441282e68803199c36b80110a5239a48a081f7054e15443ee8619048a233420086ac87eb12841ea824b07ea3ff421f4687a1ce0b5a21fc6672d660a0c008847927b6522c30c8e0925be3e221fac0112d663ff470b43ed858e06fc16b43df8b6e1b8c7d6901684971a84343824b0a5212841f68ec321be1f243e5889f11120f7c08c843f1c8a1b7419a8db30c020fd21efc3ed00223b0c19a90df0f9622243e687c10f92219c1478db30a5219c472284c1006a023490888e52672017c31582450da2163c09785a929f255542c08589053618a4416821507bd0fb635783ec87eb13cc94f80410cea10ac46f858f07e91abe35784a1023214a434c46afa45a00442948bfb05021b6408f84bb0dba53e414d83c11c990fb629484a107da176e34c811887db0a043578011028613cc36e94f90b5e0a6c76585890db20fb2215c8830bb64372173c43d053a10acb1782e68d5f2fec71046a18d0e092c35084e70a42161c24c80131ffa00442a584a10caa046407690251e2e387232ac33509ce161c9ed86250c4e1864685910920fe05bc044828f0fa2406c82386548d43139c290858727b6189431386191ffa45cc14486d917f61f4480d8d0b0d2a1dd42e9925f22111a7600e829b07bd1a66300889c8d174cd408c468789420f5412580110d0e39a468b8d1b0ce20bcc70846878496161c9ed84e71a16189c31286870a42004419a84311cc91a1e7fe852100225acc7038cb10863151c2184671818648bc131806a8cb749c408c464380fa5a240a3813f0592190a2b4cfe90b5d0f0619c8341184d092e2b483c11ffa0a3c279809f0942092c19a8db321be1f247be929924ce0674b4681190b7e062c88d8777036e050cb828fea84973ff401d80830d2e14a423c84a10db25b9408c91730fa21f2444e90231efa219c12980a3253245fc14f82a3033a17a4255874504960934178843d088a3fac0c581971de919462c0961f0b3515a61e084a10ad20f52321ca8d2266459a2b4c6dd00223ff474582830db2050c27994f905363a4c2d7858907d90f062a58011013e039c32885690c86391401d809f0a52128414783c122ea05bc08c926303165a32321d0df051e1f247be88670c8519562c385211a16442483f85d3032e1dd414d8b830d29190e94c803b0a521284933917f0232522c71584c1267217a480645698ad20a2436c91730f923df494c819d0a96004404f80e7007645fc29186dd2092190a2b4c5210b0e4f6c27386190c4e189401d852905121b648b987d10f92342c80d8f7d0d2a028c3ba85692799194600884a107aa194419a8e8b1a1e14842c393db09ce522c31386250932442400b907f0ba6065c3be86750de5194600886512d663842328c58727b6139c68586270c4a0044b59864ba91632c47048647a21203c483f816f07fd190e14d8ade866f0a0c46c8839066e1884126822c880b0a6cb1543ebadca) (q (ReplayFast.packedGroup 6 0x914065822d0b5e0aae409857910c63752093c195055614840938301022a19748ac41d3888e0ce41f081d3108d1d462a1841b822a106a3a4d27d0e7f1f7c190473b851254c48b947398986316a399d23721451bfe37f881f070d170e2e180210b791cc60748b268e5f004479745eb8bd6428a396c33901e20f540884725800a3dc2391d23b022d1c2e470808a8beb32ac5ed85f51945195e26d86510cad1bde0e58f308d732b1437b8b530d711bde58682d915dd1b3e169821e8d7f130c622431f8d9e0c7a2dec7130d7d15d600a8574865b16f4196437f8a2e0dfa379c4c314811aee1b286ba8d9b1b94a4c411b8942046a365c52b27e1104604184108d9314f489846c585b2205a360c2851ae11afe3858c488d7b134460b432181060c8235dc36f22f50e1e1c3946e8d730b6c5744569828615a235bc1191e4115d62ba812b8256166a357c04709ba3f42351c3f32c2a3af2350c3f31d720684756468b808e194426e86568cdb150c32084b10caf49d493b83748cab07fc076464b8376192a328c74d29910f1632883cd078a31fa328cc67077e31a2325d31f24ea234231fcbb51df9182e5da8eae8b533b0cb46852f168d15b619c80628aa3013498d920b01d9148e2388204898300c496144a7a586013c7aa923e894b4a6c77f448f959a02ca241c093177d11ae40188010fea3df488b443f85021ad221cc29d24650ff619c818307f9088619c906d171a08843e6442b848a2fe2203ce0711c63882200c2cb11064094877908687fb327c08843f582ca1ae21f9c1a721190f8e3ba87aa849b093416c883307b20f8441f875d074d0f562bd857d11b10f3e88294b28733004472b8f1d006a40521c2ca9d27ea2a821a9c2910512018a1a3c7d725310cee8c88f0086631b64144873e865b1df42e9431589e6182a167c2270d52231c40542ad9ffa39a2125ce1700fe39ba10dcffd1d15085e3c38dc4821b10ec16740fd894e4a62046c6570559018607881790221004610b80fd0022020c01a84c10a5211e49bc848f011a3df4433825307e63e0c94c93d126724c940da81b30e8a08d42f88889111621ec3e086a300c23fc41288356811b13049bc848f27be020c01a84790f7a221ca618061264a086ca05960080bf14840c585bf25de17642c2877d024e1c72008c24b01fa043437584a1011a0f5410b810d08e253e4b6d848b0eea017c01a84c1002214a49c28553025e221c7be886707c60cb202fc217006a130429483f30f7a017c09783150b0e330a18ac217098200d429483f30f7a0184124805f025e0434250808d07aa11c40088d191a2a3a4c146832d0fb221ac19c8314865b4a648bf819d2aae39d218ac24507e622ec9e893390c56163c2c885e92bc216a494c86190c5215e43eb86930c0a19ac31788b31162236447594731155092e250808d07aa03f410b84c1021a1bac23896db0eea1b4c241827d08d503f6125810d0dd603f2125c24b042e0434250808d07aa0c540088e6f0dc2130401a8cf919ea14a47d3862310c6216c432918f10ce1f1c09794f92db64f4499c80611cce1dd4118858f0b220a34ab385a90cd219ac2bc862f116622c419c88d911d60cb218ac4c12ae5092e08686eb04960c5407ec10d05a6128404683d5066211c4a85920701f90c56086808d09420f5410b84c105a60cc40088e6919f6148427393db0c4e18948848d6f07fa399a125c10d011a12841ea82d3066200440648e6919f6139c9ed85870c4e1894884904720fd085e12584a1011a0f540868217002232d425e82d306623e9cab993791c2e481c70342178942023410b83d484970434250808d07aa004418a807f05a60cc465a92071c2e1b4c1254315821a128404683d5002245147088cb51c0e4f6c31386250c950b9e17393da811b596404642e78c4a0b5e0cb8d3c842f451408641b18d9e481a046c28f011a04340d8808b0f962224250811929021304273858701164f6c30c8ffd0f9622243e7880701ea128408c93350c021b4410b84e70b0e4f6c31286271ffa342c2d785a5221205f409788e90b2e07b40a4843d04be1ea4b5e86bf055f1aec991421781161f343f287d12036128408c9527207a16bc729812f171a002c8bc41b1811a128408c8beb011a03d42508119021a0abc26084bb01161f2c44487c90a52128499a86010da21b4c0d8863f19ba3964160854711ba227c433948f0c5618d47f485a50b1e12ac018842a836301fc1308d4b1dae30c4b6297010c6a51747f4870726fd045e19c818302250236086808d022e14a414790df2c1a403208bc4bb022e1484169833127b6161ca4586270c4a342c24c9109002e41fc2e9816f032e02243e887c920363df47c1829d051e1dd430c84710dd61ea4877827b0cca1a4a08bc4c10976437c3e887c90f9a204c4258f7d0fca4a648a2828f19b6074437596db29f21dd472694cb0672060c12283e1044e002c10781170215023616b808d021a0b4c198957f0da206c41608329240d06c636880fd819211c43d48609087210ec21a95d2811b04348a282d701fa06c401a86d105a614a423896db29f2542c24587750efa0b9c6a48d45051e3b2c10b90df2cc6023490887d10f921f34840862b0462091480d88670f82555499c805f0c3218a42c78591025e1a4c30285a90cd618bc2bc88b311622364475833906a5) (ReplayFast.packedGroup 6 0x4c9c1a1837b0f0e0fe43d0842f23962b8a1bdc055053606145708ad715a24afcb4184c886874c9c1bd87870bae1eac3d0842f0b12118c8f887970686103c38a868a86f70a0c14d8adf153e1b54ad18ea486cb5c0c279844f28ba188c1b285791a1616bc2d2813f11d21c5c38d8629220a2b6c623842e86cb188c6ea900110b63a149398ea0866f14942df91dd0bb215e43ba82c5aa723752155c18f038e1a8c2418abc821322b4112810929f204dc143804b1c4a35646aa8623259a093c7cc84bb1db21dc40a68525032a0fdc382945d06d20ce41168813101e218c45f82371d2e483c3368edc829b58e43fe4109a9f204dc14388b5032a14944568225066e042426d835106ca0aac16283f720ae1c1431b801328ba196425a82450c32456419c857902990d960e293ff0acd0b163b884db29f2065429282ab058a0fda1a8c35906ca1c24132945c858b136c09b87050c6e08dca2e865910c6091430c88132e190aae3a691b71c0908de26d81950e0a18dca2e86590c3212442bc932122b216bc9ab84b506a2004c11b4109a59a53e409b8287032a149425d84bf0212373c227945d07ee091431187170ace0ce43ff8f4d045a099416282ab06f50cdea7c8137050e22d40ca8525115a07441128ced19d20fdc31187170c0a1c1419b84a109b618dca2e8659048a0e3c19c93ab045a1324407886f10e622fc45888a71d2e18b43018c74866f339c67594f9026e0a1c29c84771cb600ec45b84bb1f4e218c42d901b10263df44338e970146028484985dd053e0a8c0d985f10b2218bc5a088b3117219ac19b48b78c4653e409b87ff28ba0914132836f0672166c11682ab0b4922d6456963905061ff60e894f905361ff456c8ae10e3e4d8a456d123009622b49938d631cda3a94419c0830a724b3c74b88bb1efa231c41948ada2460a0c1128d631a56349c31194f909e604dc14d844f06720d143fe88ad184522be6b0808a915b5c040a184f3089e1e3c036945c83130624aa548ab8eaa4c9c76b48a98986565a04ac0bd201e10048128013012904ae2d7812b0b59228e7cc86b68e7f11dc39f91ae912705c49b3442f8f5610bc3d0478f8b5a16bc0f0856f0f1d04ae2b7812a9103004474d486daaba48b47a5485993b2275c6f74857a64e3d2a208c83308211dee29c94a11f0a1dec79248559cae3b54a508f1c90a305bc10b442789a2109a427c5870a420cb469b47b7808e1eda422c7a90c1210ec1024555850a022a112d2890449124e0ca901904fa12ec2498555117a127a41cc3f3038e2afa24fc49f2256175a419d0e50be649f224ec49d2dd2167c4199160844b3ff411248338a0a12ca112c22510661b6407688391089211e2df852126f5211608c883b8c022c9a41cc4cf01ea109e29084269067089441984e70db21484a7c858727b60a6c14185af1a1616943128adf03f623a438d83f6906708942678521254a53e42c3832d1906004c2bb829b050616bc685914b10b258ac10083630c112076331865906d218e430442df8f560b7c3d4481b8266429a40bd0a9248520566288bc10bda317a3c7c61102551bee0e38bda893b521c282802b09a6584c24e441d82fe2cea112d28904490d5629b82398daa093c1fd841c844b0a0c11c84d109423ff424388150df6349c6958355049e3a9436a85671cda3d449b8863d0c6e16542cc822501da40ec3c7860905360da45f4422596622c6456f82252d06131237dc815050613448b987d120364a942c38c830026186442c8f89102e380437d481785063e243e9c7d31e4920561418e1519d20d548b98e5f0fa21b54333901b26261a3a401c77517cd20060c5818327411ffe1af81452aed10767c496b121c222fa11cc28309ce1074290948b0b0e4f6c24c8627002e08e43fec1d129f20a6c1a28ad915c22b4430190af257d08e6a7c832d0b5e04dc14d81fb25d608e23f8c5af03f60fda37dc5af025e04f437d86190cc60da47d547ed8b1e166c255835f06de18ac9b94323806a139c2d785a5025e163c02e96bf095508f632c8663047a0d441918264883b3ff4076841c8d3b19d43f5869d20491fae33a90250596237c00e80491592538c82e441d89ce14842c385a50b5e23a4090857302920d6c1ca83970d72182420e87a88f7f39b471287bf1d791f4e72f8ea50f7f04cc37d47b984fa0a1c9a381368443060c1104301860218f41e747b78b320f3a390c753257e50b41c58112844b4cbc3a9874f257e1c84597837715f608945994575804215d23dacca7265e1d4c95f8ca506ee3f5463b479d84de09a4b2a841488af13743c387ab08c6115c33646f389b618e491f8659048a1864379478f88d2593a3bdc29d23111de681d83e387c6560a3b8c4db027a16642d6476f902a08b23b1c4df043e0ce43b793f50ec51dbe26f8c0b2d8a5174a658147027e18f424587a1085e0dd23b6c4950a1e19723b2c48122f11d8e0658afa8eb30a9cac0475580523e7a345c29b0cba35941fcc78707f21eaa32ec4db09623224a0085950c7a18dc3c287ab08ae118c3454427a7b6161c95286250c4e0cb468585770e390d5e854932286ab139c42c91b70c72150c009874d0b2a1964b5d96df22950c062ca93550c6e1b1c3c2835484630a2436a8667054e14ec59e83a9156e43948a0927d28921ab411893ef006e109c1ab40cb8c46))) (q (q (ReplayFast.packedGroup 6 0x204141955d0cde3e2415f935a83533a742b891730fa23c7409b829b088e06040d28e430672212c409828307c21a14115820d21ad069674e8f1d026e060422391730fa2212c811901b0506379c6f590cf0d8230ec5c0829d045e10b45648bc11e9606a40d281a11f12088c126442d826e10b41c6961a8ae3448c74e8289083237a408481611e8d10668918e9d0186065c2348207033a06e480b8efe8213448c74e8081026e042477f85b71ffe21b43e44109a2463a740c581b90212558a16dc22500de0b6c20c44cba64e390a20ccf1d034e14e414184190ae200a49938f4b1a120a9ca268447099515c61418de71bd63a748b9933f0f92408c4668f7d0462215a20ccf1d034e3d1c94c87d70f961fd486f8e9d00ce063c2524371a73a1f247ff42db80de08948918e9d1bce37ac8b987d10f92408c4668f7d04623d2c9938f4700764a648bf819d1dfe446c0c582da86870a6c26d962a80cf13cc0338512866f478ca1b41898c0206220b0d32709be050c8d687711ad21624a2e825b220a40ec21785cf1089040e305811880df040c0b0806f0db2012c19b910300220d0c26d8b27163218042618e1a8687492c7114103820601bc36c8161066e012c881834310710cde112806f0206058402581950a4a1b64a7c83370832099626d8351086a0da43b894f90ea25c2c304846f04ca3dac1b897011f160fda21ac4db0cc2532caff86372729106626d83510ee214945f385c10eea1e0ca65827586d209143a8970b0c1210f423782651ed60dc41098619215209d413e90c2866f065400886d9066e540c25d84c3089e0d14727939f1c610cde0ca86d90506188c19b416182c201bc08186d90096089420c8601266a004444483a510ba2c9c3da8ca711d61d0421a826301260a0c62844359a9a53ac6ea857d0af619ac33487ba8833448c36c847702324c9c75f83038cce3a5c2b188bb0af250741814161809601bc36c8103083208940b0441f87e6028220cd12327ee20e20b0d12301ea00a429286d90a56106430081a7266a5b945ed88870062071c7be85bf031e543c8ee80a528b6176439a8581053a4354461950b004e05843594419a2461b6408c8263031e024c0e383f305062f02081c04b00de040c20c841f0869120e01996e4886b012cb8186d90e62180408c88a91c15107e36c852b0512022c44e811f227a1f443e48601123a386c81188cd1efa330466282311c8248fc8c582452b1d1066037804b02065c0c36c8419083e398c3008730883f03d436c852b0512107c44e441980de012c0819703083210d407a86d90e62180408c84570e4e3a1a21ac0f50db20a2435a841f95be18043458118883301bc0819703081f1b640eb43d1802239aa1dcc29d2895040e03786d9009608940819639073f53e40ebc29b05062b7a081c39f29f20a6c36c828315be0a0c0a18b4b03ae2f0480881f102062e020ebc1431696314402a819d0bda317c8778c35081e07fc61d81d7077e0ee41e8440f82862d2c5c08feb08de040e19e8103184d0e7ea7c818b0b7e06dc6ca86d905360a0c56f837b178206ec0fc950b073d0f2e1e983cb07a331740628c26873f0a0c36c829b0c46315c9cd86290c1a4414b62437b833a1ddc88d818b1b2a31442f485ed1896317c2ba843523e23fac26e846f0cd90d0e025910305550b6e8248109802a0a0409b829b03064e845ac93f50d5e15d2037c04b021201bc88182db1c4a3af41bd81330556071c3518eb1151605c41a1819915350dee025837a871f2aa40f6819129ed0dee31187be85b7042403782da868704dc871844715690b6e025910306f6149415581c70d462afc1a18539078e04dc2238ab5112a438c5578a8b05b602943eb87f5026653121a1ce3f04ba0a0c078838f0b16004c0b7809685571494964818f002a026c9718fc50dbe0d0c1b78265078e4354155438f9c7e228c966824f0976159c8fd8f2486f7012c881847705060dec0e386a315622afc14d8787158219f41c7839f2df241a40198e14873f39e43858e32871f38fc3858e8486f70a0c025910306f6069c1c7839da0920d0c091943686870734378836906850e3e09b829b088e2b5486a8ab086f70a0c71f8e851146022c31187c9167a3df43e986750ef501be084822500dd074e07881710c460ce47b8917907b2083c108813502620e7c1ce872d0f5d01be037804b03a6071c3518eb106f61ee40148ebd1ab23554a238137071e13cc19c83411766024c559438f8a4a0fdc38887050e2e00a48908137088e05d410a8b5d263a1acc2798263173e04aa1bdc5b700963af447c8e6c83a7012c0378ebd06f61ee4311818f0a4a16fc24a91dd0bb204dc2bc877502fe074a1bdc06f2e06012c736828901161f347db88e31baa12ec2bc9279026e061614d81852b610d963338562868710dc35c42ab84d21ae2037c04b09e60d0c3dc806f16ca1db409b8263031e0d040e386a30556024c19c8ab285570ce45d9426396ca011c292802909e64484155939b28ba1924314826304b65004ad7870d0cee1844636850f0f6e4ec41d894f5083e318a155c4f307a256ac1fb406f805213cc227945d00ce063c0378623055501beb8086290e1a1c64308878f00de04fc2b840678a4a00a4279912100e2019c6b4938b025610642ba83f718da185432c434389e65c0c14183650942) (ReplayFast.packedGroup 6 0x89472b81f1201e3bfc12794f9026e05e419c80951a122dcc9fa8b9083e3395c76a81f129f208ec72181371daa395c77f91810fb221ac3e080330a7237a46f681950a4a04543a893210bb23d1cb6187830b020fdc25d83450c6a1fb40bc8339171d08ee09b82871dfe46043ec87c10fba408c01985391bd237b40ca8525049e159ca13805d05e23d2c14e812f087a045410285d9246241dc1fb41f19cae3b5429285bf1ade04dc14381f11c8614942df8d6f026e2f9c3ba80330a7237b433a87511e8e093c88e82150c6a0ce430b8619045a202c4088f7d2106028c27b82dd07360f6a0f8c5250b7e35bc09b828717ce1dd472b8ed51bda093c2b38f4b0cea447431a82150c2e0ce430c876f0d29069603a806f044a0afc36c81f101da069441d8e80834b08940378075057e07c414481a501da1b6449e852b113a1a743008f1f299e04643658231897618ac9aa41a58db203b40fc839d0db208ec0d2823100223a047498e9b266a111c1dc931a84631b6449e852b04620cc404784bb0f96222499a8119009a4d54812862b0d963c7a118c6d915be00440f9931b053a09a4582808b0fa21f2c811888905da4cd41de8f1283e704640c08f3a834b1b640d28e811c22120c73441a5811606943e887c90c02408c4668f7d1b1e362c08c8e3b1d7208c49a296cf1e3d07c6a7c836d044a01bc1bd82bf00ea07c419b83c100223a6c026854523e60b0c1638d171a364b84304865503e64f1a1e5ca631bdd07c61b6822500de0dec15f8075002208ec36c852b066e0f040b78331011e12ec3e887c92036408c46681f1127a0b7c851931b26aa07bc14e862b152e0bacac08f2c85bf3bf4a8e8f4883e312ec32a81f107964d5416f914c87970f8c7a443c184761b6481c83a185362e021b6c37b057e01bc112836c873f17b45b3436daac6006c2df818b036e53540dc8d9504761b641d983b121ba1e5c40a8269229a004474d826303720ecc1d890dd06da1e5c1c7854521fa11bc3d4438f83063cea1bdd4f900ea039c20782be85b7408c4668f7d04610afe03a806f044a3a74144808b0f923dec16d8f1d094a01d4112806f05b603b415f837b03223c7474e87eb1a1205f4555437b81da0afc72b8f1d1d3a04dc0c084470512022c3e788070f920204099838f03ca06742f190a31e8e55746c08f4a86db0ecc1d890dd0f2e34245d48b670bda2e9216dc2bf1d3a0a2404587c905b653e477f85b71d3a0a24040829b066e3d2c68485370cce276441a4337859641d444142db9cae093c74e818b29f204dc14d818327424fd45b542bf9cae3a74144808b0f923df43e888cd2046379c6f58ed510aa14e41189183230248547a5819d1dfe0a7433a904922de446a137c18b0b7e06e40db868684c71b1c6f241a5851214ac44b935c81f33b4c79d83711df901d603a806f044a03e40d280bb0a4a448cb399121289e05bc0cc827d0db200441318601266a223c4489023101212a42a28f3b29263bf2131c7550231069607c807500de089436c852b002206941378263057e180499a8887113e227474d8e750a8a50d42c78c88857f03d408c85450cb9098e0d2826f076e0a0c36c852b066e275c4ec82db0c024cd4444888f110e0e948118263113a346468a8e9f10b21d7cac1866f057d098e0c882830db22e0456f80410a8e098c0558b2485b70a0c36c852b05b50cde0d2826f01ea004414186d90a560b6c300889d0d163a6a16dd437002a16fc1d59049032203d46c881191d021e1c2a294cf213612ec28584850156318a137c29b05061b64628860102323c4c26e83c084c702e45e0829d2559069636c80c3073d03e60d28029288e01d400881a522461b6403782250d9e03e40e386a103f22f040498b6704c6075e08c8f3b02ea3bf207cc075034a01bc11280292a1e16fc0c788c30032448c07a81d721aa07341b6843b086610dc971827b01f242a43c187a283af1b6489180110052543c2df818f118600640eb852529ea09bc20a8549049b063c13141d7831e19d49da8c5302323b4c79d81a702fe2d9a0d2c0750db201bc1128283034a03d407481d715be0edc0fc814b0b7e06444619049075650dc5558b0501f203dc0e6836d082610dc1d090770d6621043c2871f120a3fb459941f9838e1a8455f41a9866e41220d2d4f90db20154367829b03ae27640d281f9035239d47348e9f03ff16dc0d7874883531b3c36c81a883f31b3c36c818b06f62f040fc81f51089069600881a5264e3a6a0d2c6d903ae0a6c3678055034a06a662886cf03523b2c8c88ef483531b3c36c80110a5640e41988b8103e207fc0fd8bc118762d2c22287690fde21d426341a58db2075c14d86cf06f62f040fc86d90d9e0a6c61d8011034a4c9c79d41a583160f2c5c04075844a01bc16d8ed50ae23c740208283034a02ec29280292ce6448477f816f03324a6c078813726621fec3fb84470672342481187e5021604bc8168074834b0894037828305b63b542b88de71bd63a7404091730fa21f2480d88cd035206941db932709be3d2c68493550a6e199c7c4935b0c56188430e86a90f1a527423d90b6834b0a6c26581a4835308940378e9d05b63b542b891730f921f4480d8f1d1bd237b46f38deb1e8e06a41db95091dfe09347a581910f0e13cc227903f085e4a7ca2e8463220a442ca88424d88f2)) (q (ReplayFast.packedGroup 6 0x10d457c82330d3e2b92046cf3100960234763409580c63cc40258ec7224639246e083f5011a14940ca83f70e0a025479891c3051a4b7412284db28b902566e083f50a4a06541fb870500c63cc425d877128ba08dc12291c3051a0ce49d4408d9c9200cc29c80831e6237041fa8f350dee14940ca83f70c0a55ec7be886725323e0c89291d3036a17c411a955d011901d603783f503ae053404a8e7d00ea38340fc8e8b0022086e2138e8c83f3012c26188ff1cc901d60088e8d00ea086c73e860100961cc204ac14d03ae0254037827501da0afc3c381f90a42161c26792a50ba6004c2bb850f096a12cc2cc84ad0f56118c0a441f987ea0c9c3008b2b164e1a2436981f9066f013496191da83f3136c21787ab08c619b479981f91d910c9e7858e370096130c75a83158de6136c78886d316310c06019844a857f004407681191c8e180407982be84eb05340eb809500de0fd413a804b062a0c9c01584dd26e216649aa86c700820c02193c04b0a563c2c30083272826155a193d32723b50c560088ffd1e5d09d6074831504ea03a418a83f50f0e115c193860116561cc4344868b15b10c9e7858323ade63c4218ac01101d20464762860100225be415fceef032205f45544275a382011c269849c847b0a3c35a42258da64a420ebc09500de3a3c0a68f0f03ae39243c382251e62148481087c91ef64a6c84d8ef0844b3c3c02591111d8d075e747822503ae3c3c0258ec72df23bc40c8878724f215e40be91e115561a145564225ae06075e7fe8f30829b53e404a409d8a0a143c6b7409580de018c04a814d013a089407681d7047a0a3400882751d1908f61a9823d04eb133c202423d86a60464300829b15b1075e00880ed1d16075c797422580c63ff40088e8b1e163cbc19f81618f9622242659334813b05840a68063044a027414680111d1a0fd411e409d87ea0d4c04e823d8a42161c2678c831a160cb414d962b01ce4d5430683f703f6078204ec3530a4200446dd858727b6139c19685af0c4e189414d809d03f658aa112c01107ea3a2c6d98f2f06a6022c3e8901b0ee208947a894a30c7a1de479942259d160d4c0088f2f01ce0d0a0b0cffd02c106963a584b682c305340088f2f07ea05820a6cf311ffa39240a68f3502c70fd4213414d9d1e0d4c04587cd0f821f2443385310b0e0c8a04ac06f00c6012c04a9703029a00440b18e7d1cca3a3430081a7225a3834993850705360a3456f416386a600440b181d7034907e604587cb11121f247be882b098652842a68f10834b3c3476293811fbd058e1a984f308090536025848700c63a3c7638f0f06a63f7c00291c3171902560378095009611dc1fa8011029a3994746808302c658e470684c3034a39cc2db959d0de63a420d2c4c30a56062ca8f81a482c7121c0b0414d8a56012c23b806307ea0d4c04587c9029a058c0c581f91c3a3aa489e87b30cf650720fcc37129ca38aa0b1d63906a6022c3e580110096058c0ebc3530685069626194a482c7391c0e594a51d890536008848700c605340b08ec506e23bba0a6c487031616fc0db8161062902560378e8f06a605347478353115d0246b49808a80eb4c9c283406f80de089403a81a501223b3c04a81f902c6075c36c93351112180429582970f0e12542d88a6114c632a4628868310f5075e08c81990022098c2928d3d0c6e3d420b1c09100ea089403781f9034a0254767823d02c618040eb86d90d9e31440498b2683af149436c933511222024443889f0c020044131852b07ee29845d281d70a8a013485585b127220f2c79f94931e01058e12e85b71e260a1c71d81190022098c295852504ea0fdc0b18f1f0472186426d881d112a198a0b1c401024a0b2c2ad809302c6432a13ac25d0b6e3c4c143804d0cee0aac1aa8f1f024a3e3c094827485571864ad54275824a237c0e4423d83f202440d2807500de089411e809483eb16fc29281f4847b08f42df801104c61b64292855b04ea4cd4447902303ea3d2428a8f3a84eb14942df801104c607d408c423d80221b6471d8e4d1caa180499a888f1122408c40490cf053a45340ce950c83f308940378075034a024404a8f1d03f2427c11e8efe84cb151c0268639229a12e4361843b29cd08f61418199288e0a5c00b90d71a1205c45c041f99e3a395c04a8137088e07e440d8efe83f316fc78e8137088e0a1c72b8525049e156c0fc8d0905e107e629285bf1bda20a43e083991e8e07d62a290ab2239025607580951e3a21543eb82ab0fea129204ac6d9055607e2048c1a500ea01bc1128095012253e405e8195201e1b640088aab04c607c4851931b0586136c9078351203d07c677e81791e7502460d280910f0e11a43d385251ade065414b811523e24dba048c091012a089403a806f034a00440ca85250d9e07c40fa826504773b4c6028f4883eb1b643a88675022a3b4c6f08efd1bca17648c087750fae0e941fb8695042a18d419341f18022099472a4091834a427c0d2852517ce1dd40ca8095044a01d403780110db21b3c0f8809117ce1e0c3ba92ef0b7e06dc6ca8581086a136c13a40918a4a2f9c3be878325de16fc0ca81b71b2a00447698f3b1bca093c1a293fd067231dc25d8c2715f61604048823d0b361e3c63881f50bd22f3a0f8ce211caa2c6c3a88e58812b06940ca807500de) (ReplayFast.packedGroup 6 0x3d5431d96bc864f1b9423887a90f221e54273950b2bea196409e86352dad0c562a583f505d3150c26784b10dc218e4b438459094d057e78c82950cea5c4c0ac815f228d09be2a2804d0b32123a11ac01123a23952119c54309b606f625894e0828700448e88e9a82830a3c33386d32d7104ee7a4915f1e3d042674b900724f9030e36a8442811b3ff4035c08d021204ec7fc8db3018601d4136814300d606f4976408d8282448c0464141862a04ea046c13b1ff20424797847902763fe40848e8b00c636cc061807504da19c40468f3320da3bb433382468277042409d8f31028200441198f2e828313cc0a1810902763cc4761806300223cbc34d8e8b05363e042d783711dda16240c58bfc8277448c09d81410212004411a82331d1908d60a0819700ea1b44104423389e6050c6b4819700ea09b499385af08d21e1c04e836884130a3c11a413b828204247478197021201d436891c3027505061048141021201d44718e650a5e1b449a74209828212f425d807502121b440a182091d1a4c9c74885af0cce087c31185792b7d0826147808b0f9a3edc25d948282830424747810906a6022c3e8901b00ea1b4436e8f390cce470c347413b851e0242084c07504da09bc0a0826f018601048128ef70212448c03a826d0da2050c279806b1ad2023412281bd1ff23f5c79482091d3e3a6c73a829d087a199c23c80850b6e0ba44178884821309bc1f680c300824094891807504da1b447fc8fd702823bdc08494cf0022022c25d82630f9204ec00a956304660b7c14d89248213448c7fc8fd71e8e1064084426f864e0afc891826f1d3e39a415383551a3601d41ce84df04da1b447eb81f7163618643ba95ab0732065c04e883108d20da21ccd1231cd209b414d91231a36137c2b48679073240e49b68e7486db0ce40c1810a84df01d489182bf06aa0c9c1ce84df008e09b41b6826e86d30da4644426fa2463f5c008829b07523b5c8b996630fa21f3480d87e51f123b2c02a91ad0af2162408b8345067209bc61443a98da2004402a91ad0b120d1404593dd0fa2131c466886f11620ee459e83a927de1d621dccf3f100204c21cec0111d363b4c7a4837b9bbe378c1a14327857e0d546b1912300ea09b4193804709be0db4891829b0506128489191ad0af216241a2837a8733062c1d9933b24350dee368836502861b4474c8d4f0c46158c19c8863184619a46148b45102619141c587531ee23094475820f116218ca1b6c197013a20c423487870ca212cc1b4d4010ade193431e87a50b123fac35791f10876005c16886b286ab0afc89183551bce37ac74e8ed506863d2a1aac2bf1ac6448c75280750da2418c1b24233828601d41368197230a082c22a823286a30a24800434385120cee16d808a864f004473587271d450b6e3e882db0f910c5603a826d02810afe36e807484eb0a14874808e800316dc000426f963e36da128c529097a52eca55424dade63b22124c3a510ba34d211bd32707a1080e2df8203209108d63118090840706741d58203014908ce0a1850300d5080e14e8c6283f3118422a837483eb0f4c348414d80223a8a0a0c6c7018617aa098c33b1dad032e2178b0a812b1c3c047408d831606e41378141040501d603a928900cf01bc03a808d012a019c0658131029a39140fc85a11b6607d20fcce450c023b0c07581a700662c9c55d96e71c86071c36f84bb0266150c0c7969702922a4a0a6c6010eaa3b0c0d39327049a390c37d413180de01d4046809500ce032c300804b026203ac26d8b27162a1b4c2618e1d1c96069c2a192c3157647540e34131809611dc0378075011a019c04a80cb0a560fd40989327049a48f457e8ea88263180429584a1034e1db49938063049a071c5ed8bdd0da63bcc0bf80f126ce42b4b1e88a5026204d4212859281973c2c0258eb507ea032c0758e3709860c52065cf0b1b0a00a43b6932700c63c443698762812b019c798804b1d8e149478783f5012a392401994a10fae1f643fa87c102664a6c02e8ef1048a063c21a40959e1e3cc40258ec70a7211dc9938f390cce53f41268ef080cf053404a814d023218040088f2f1d8a069c8968e470196066403340cb80c613cc2278f2f0682517410f833901962bd20a6cf0f1e62012c76381a71e6a4a643ec87c1029a392437b9622829b3cc40258ec71e6a3c3c0d392990fae1fd494d8ef1031e019a04ac04b0e5d023603a9289012a01bc03a808d07ea05340fc8db3032a53e40318233046a02f40ebd31b0586075a11acdb307ea14940ca83f70e0a391476184db0c6e517432c82450c1e16a49fe8c531c8508ce6d98525032a0fdc3828e45097618dca2e8f510cb209141468ec30c32183c19c822d1016203c7be88bf2302549c7768c531e6507e60a6808d07ea53e40fc806304660a3431192dd048a14940ca8434846708ccab98e4a846714943a841f980c612ec2618ccf0ee214940ca83f7086a0ce41468623048a0da41168813101e218c45f82372a4e483c3368e4a83af02f4851920f203d0536a7c808d029a1cbc0258063051a188c7d3950110b63df40088e471b6a36e4762803311322b2c569824904a206d40d98820829b072c1e48e44812b448c03a408da51253e48918095011a018c6e083f50a4a0654617920f07ee0cf48e183390ea22bdc57d8f390c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x17b4b468777168247c44a2405fa512152c02f8037057d017e02f8037002210640798e8c80bf4a2402f413989a212c435e835680bf00dc008805f02722eb47624139975a004474690df0f921f2c7be888907724cd48c0811929163bba02fc0370022017c0b180f397da3cda02fc54b00220fd410d40378272466c079805f046a03cc02f81391cb2388489b8e3b034e18042978cd719b61b4c33393eb2dca22244438891000a001c01b880d1efa2024a0e80a508b605fc146833903d21b14113413981e6017c09c813b8022395209cc05f01e6474472c813b0a96102409c8e3a8277384433386d31c420a3c35a90410eea536c3008e3a80bf4a2407981630a960fd40a081ed00be04641cc80110a42437c3e48f7b253604ec71841ed80be04640088e131c4614bc30081a702fa59d4805812f0976161c2d7405f836200447098e23051e339437091911c6211c4245805e828303cc0b1839d00222fb4709412d8c0208f2081ce0706aa385a079c0f3020604b4944852502b2063c0ca8119002218fa096d1d1020703cc8cd80f302064a2409680111da504b60088f4900661b4c89b83ea820703cc2a583f52db204b476b86670da644dc75c8103031e180499a8889112204cc1d287e3101205041f4902b1d9615e40bf83e48283136c2e08eb91a96005400992e31f8a10cc0ce81cd03ce04a4b4b817f096e3b2c31b8785075e3fa45614103a26e040a096d137025a3c7c6f981410b7e063c88e84950e0a3cfc300834502fe594a0a0cf1f176a3c02096d1370066199c369812d2dca05020a1c6df06790506292818f0a5e020c14a909f25463c4c00a801706720a349718fc5281a47c40ce86df039a460c19e81290fae270c60f8c2d0bde21ea096d1370d42071c369866700665b9412e90690dd6264a081c4491d7103e6146875e81e7152c1fa80f3025a03e408194a3002214ac13182c1240e1b8408c8601051e022c80687cf0976201c81e844f03e604ccb3a81ed033a10f47b387a9009204f63ca8f5528b9040e2a583f501e603e429082c10dc24f6c194820681f304b4008854b01e60fd408180f904663b4c888811881f347440088ed30a5e437c3e48f7d230606749a287cd0f8200cc37080f9230206cc77e818b0022378c6ef847129f20e3c19340f98dc20044769852f21be1f247be9183033a1f343e09251025e148ca7c818b01f1040e096854b01e60fd409e80e505d2046488880110232161c2738601020649e47668341287904b607981430a960fd409681410022348c29093db040f1894313843082831484160914d254a005c160855b2b725a8a09dc5bf0ab504b62a583f50a420c5409681190022348c73580330b0e1804b7384bb186e1894b3783f6825b0f44a4580111a4639dc07883ec81e7152c1fa840f025a0504008854b027603cc7a48409023103ce0a0813b040e3c7c2a2804d0022098c7a884db0a5618f49b880f30c021664780966b06b6599c9488181257a3cfa103c1410276577c0ce801104c6152c33384090da63d4426d863d26e216641038f13257a48a412e4207852241043ba86eb205104ee00881d10276457c00886d30192098c10383d31e7505062a58e9f0282102474041418192346c0a0820788ca065c10393bb037e3d5418b41419a363a4c8838e751d3e199c09c8e9b1f1a22ec212413988e21bac02694d30c1104b6207812d028204e4182ced71e3e069c0be9464827304b418286d31d7214b409c4305860a152c072812d086a596c2414435876e0a4c36986671b16363c04090df051e1f248409515124a4104394861d06421086337949e860b04b42a580e5002210847698ecb09b60c12210c0332cc612ec21083058da60a44182442188963c4a182c6670dd60c1456f4141881e04b40a08ed7006614bc86f828f0fa21f243e6813110963df43f285bf03164d14050829d033a53cc88d839b01de108427c8f3e8843060c19c83d9021610f4a034141828204b2206c1972b5a3fa4ab543d38cce0a44b5c430188ca0f4a096ce691d3e04b41808e80825b39a421080331d3e04b4749842511763df40509181033a39d40c594f307621bac3c4412d9a36065c2328293025a39d40788aeb07361e1c2064425851a5932207c54b07ea103c212843509ce161c375884f0b4a16bc2cb814906ba097c87d4435a916161c29084e709320ad40648013002e534c7c9850f0a2245646b685d2885b022c0998722884b1064207403da6e212ecae2803c8833152c1fa85450d8e1af499184d126e2320c2ca8627215108c63e887cb119a2224ac082312921103e2a583f502c6103c008841917da3b6a20cc0330cb60044a458bed08273de4782440f87a2101601980111d46348c33386d32dca0464a458e7720d200341f6c58b02de332a091d049286e0acc09143cb900641020b1c54b02c5003e33384cf1906186495280130b0e1484a4583cb1cc2399c1469527117622fc5ab880f001e3dc21f1d4291cf50f4e149812c860b1bac8208dd70eea18643d583052bb506963a681a48797065c6858d3d22b2595a091c12303990f261f98aca8783139c8a58496877b5b941dcc54b07531b4403a439d802239721ccc0111c250da6204825c86ab1024705432783a20814097805d23de2e742a78b98827b1b94238950b09ce1ea43ca8791064e18940f0813d25c2) (q (ReplayFast.packedGroup 6 0x110495a42078022393c08c88e30dc212ec0c08487063e5c442bc85a50b5e113c09093af28b905d62a580f3013a0fd411940f380ce00dc07980111c265bcc1ce40f38286019c01b80f302ea1804729852d1c1e1b4cafe929082eb00dc033814301e605d470b86670da64cd444483a503d905d601b80670a9602740a180a901e605d410380e511c6060404487cf100e12ec0c08601034e53745548abb087a056c1a08aa2840f14ac7038e270302180411241758a96027caef8103033a070c0c080890f9e1f2c40388890c024cd4a6e86d129ad03ce70596f31c8102a60088143013a019c01b80a901e6081c8cd801123a204647188e230a5605d40cf86010b6e11ac0f486e1056e0a5421e864f06320a343118649189d049600895b681e700dc033809d028602a40798e3919a2335471686a50d0103ce8cd81c701e6097471a8e1907e6180436986eb17b503ce8cd852b038e11dc14a812502ea086c71380f3033e1804a7e8887177a19fc99a421b8a56081623b8afc824b14ac23b8e1b1c820fcc0bc953a815300440a1809d00ce02a409291d1023238c470996f91c4504960a180a900ce00dc23b81bf046a049410d8e2c837f38247058e17010a16dc3008dee824b11dc11a818301121f2c4448125168638d2092c0890f92594407940a98022050c04e80670a960fd40df91d1023238c47098e4f0a5605ec9bb85b70c021f24948889f0da20c7c09280a9272106fe0a1809d00ce00dc0088205073a04640df8e30840b027c23b854b020608d41028e3526ee238c29586010f9212ec44f954d26e108d60408e411c72097429686670b6e08c690f8ffe843759447294207a3a2393a102c54b2ca20da20dfd6511c2506ee0c584710dd61e243d481bb23e253ca0a1c09d00ce00dc89b8143006e019c04e81bf0a960fd4102852b1872062c0a5848708ee572c6598caf196a381c7e480832d6e0a3431183391c2e072ca9385b30b6a22fc460880f1f6e420c7b8822d1baa083c10885790afa0f542eb884d10321dd441f825506920e041d383da840b238c14695011c2e00448e88e12837f027489b81be8397199c95c9526837f02740338037028602740338037090e11dc2a583f52b96382429581cb1f92457c8e88e071c2e06bc33381be83db0a3484241cb839607b20dfc1bf043907b6ae58e071c123e9c42d8f7b037e40ba0e5d5cb051a54040d88e16837f58940bc8e0882bf54842a94143ab96383a079cb4f1c4d027603380f3013a38ac84f80f300ce0274715818f0b7e00dc2a5806302be38dc0259103259200540bf833902ce050c5504163a3ba2f9c082c5790eea04120afc06701e602747158525006e47745f385790eea0ee4082c21f0c460b1204ec0370a96058c88180670a960fd401b815f01e6072c66784bb020a06642928d3d0c6e0274a23416381e60f1c082415f8a5600dc1dc934e820b019c6668cc9006e152c0828e3702be12ec0e5852b0c0222942c793710d4a3872082c06301e6019c01b84770a96041482b801302f2012c70e852f02be072c9618e4b035e54ea0afc0670a9600dc031804b1c3a05e407891c51f4d0416079806300ce00dc23b80bd00223874723852f035e03c40bc88db043a1fe433387db1c9613048bf40f380ce383403380370a960afcb798e4a80cf152c0338075006e14ac36886230e71019e033919b00ce00dc2a583f502c603cc08c81b101920ad43758789020a06fc28880b6820b0ad423886eb0f121ea4a6991f1212d03cea7286c7098603ccb6e95732d6e3a1a079c04d2ae603cc160904d0dc20992079d15f1d0d019e01b8067020a152c1fa8163052a03cc26181191a7255ccb5b8ebe820b00dc94a8067052a00dc033815f01e6130c1f48015286e04120afc03700ce03cc08c852509862ce408285bf031e543c0af8015051a0ce40b3862309b61b7c60e921d187d041612e81ed0f7a216c928848d020a47b20f6cf7d079103ce292819525fd019e01b84c311c600dc03380f282c7188c35f40f3967239bc00891d11cd5019e01b80f30066130c59c96e71d0e019c08c40f3802214ac01b854b07ea2ce40798ea30022130c01981631cee16fc0c581b70dc2348c23887a90f2a3d540f6819d17c6460a0f6c18b0b7e059c10281b580364404970416397c645fa079c03700ce11c4a6d86eb0f5253e43be91f11d324bd43bb83e280cf1b84379405f87ae08aa01bc03700be004472381631c89017e01b814100be00dc397803700be06d40798f330a5a36cc2a58e4303da3c2c3009335110e019c44f8b371ea2163c31b9435223a3bb20f6c54b1b660fd40ebc0bd032a075a0dac0f3006e017c397854b1d8600cc2928db307ea136c1de8f0b032a06d41fb827d043e18dc9df809d813a4c020dacf330a96390c761803307ea36cc1de8f0b032a199c29685251b5a019c1fb95ab0c321d7ca9388bb1efa231c8c1819d036a06ccb4685e30bda53d45f38b410d5247c43cf83fb18aa28d2079c03701e605062a582be81e703cc01b805f0e5e3d4431585451e6614b47458db11b5a152c721866721be0a3c3e887c90f9608c4a8a90410d9623347bd8889053a1874310800d08f61aa49f585510f1a17b4776949d02f649fa079c54b006e039c02f8e8b1d863ccc019852d0a96390c333828f21be0ef435a87c91e163df48c1819d0bc6) (ReplayFast.packedGroup 6 0x4e543d28199068247c41e28eca813b4a24033803700220274169854b02060afc7a4410380ce00dc008824f0506040c08c80bd201e06541e38f3b03e20ce41c241038022019c01b86d90c024cd4092888f053a408caa98f3b019f490428b8494813b3d4431b94a309b6019c01b80112512098c36c8525020602f432f8195078e075c04e832b04da033c6e441038a4a4dc42c780670a5600dc008826305a6152c07a81030c0201d478f864d223a0fdc141824f007a06641a0809319023c4a081c067006e0044131935d1112223c44383a5101a408c081889f053a45340ce85fd0bf21d0c28085b70b6a16cc0a0911d04b9050603380370db20a0c12790330d221a3c9f3958a8207408c03380370db25c5207dc2830475009e03380370512022c3e8901b010e000401380110db2139c01793db0a42161c30c86250c4e342c7c486951bf64822017c067028200da013c067006e000426891730fa2406c14486d9240a0a742908c830b0e186431286271a161a3c34a8d832411000603380370022000401381411e91009e0008067006e0b4c2a5802701da00bc0a083051d3d00be98d829d0db248141658e9e804f0004033803705060b4c2a5802701ce1b64127802f1d3e39a42978033284e0a7436e918a805f093c36c82d30a9645cc3e887c90f9a408c7be87c1286210f401782bf1dad00be2978033175e460a013c00100ce00dc169854b004e0afc74f40278a8a0004033803705061b64169854b240a0a748a68551033a20dc25d93f32c810006033803700220b4c2a5852d000203b401385db1d35009e2968283004e093c2b38e690d323ae2013c2830db24c6c14e8103292212ec9aa862b2b02233c41790448003199c296869700ce00dc14180110db2000474d823b22e64104a8a92050fa21f243ba86210542408c4669431087a1e943c586a927da22cc458883d11d60e8c3a791f120de287c16f40018cce14b434b8067006e0a0c00886d905a6152c00080e7049e159c73491732082545490287d10eea18841509023119a50c421e87a50f1647c435493ed116622c441e88eb07461d3c5834001809a019c01b801104c6199c29682830db20b4c2a5824f02c6345c00084bb26aa4dc431586370c7a16642ca903b005e059cab78197081a56b407d83ad0f4a009c205878b041a0ccc16741679d260ce414d80750c9a0d045f0400180ce00dc12785450a5a1b64169854b221a54a4443888b053a1f042a896c3000239d20b1c04d0a8a199c2968067006e0a0c36c91730a9a410490287d109761dd414e88cd26aa3e5c315924e824b1b5c82a954a8207223c8119044813b15143ce40918c4e04e2033c09d05a6152c15f809d0db2049416980670122152c08181632206390499a81a70c02224440483c72a1a394a0b1c1030a4a019c0488cf319e2027436c8125032a058c69e828304921f5c84f86771c6a10e49204163813a02440338e53020606542928cf319e21b6409282d307ee1c143888677042a0d1419c81631ca638d40d7936b02f22d6c14e83b48207019c0488125013a1b642978e1722e622743e486011ef639049128e350153062c104409d815202740b383e70205059e054815f013905061698140824b019c2a5812505a6012c04882bf1c4d0496033809d0152152c1fa810302ce049414c831a82cf040c04e8067012211d2081c067013a0244081839d0dc240f40544143831e16fc2b592c88123024439381428123152c0a182d30096019c33386d7012214b4a828e1923ba15e42b141438152027434b815e807b09bc01e4067a496019a048c1430122152c0b382d30dae012c0de8e071c16069c647927c837b152c0b382d300961b5c0a180910a5a0a243339173113a1f443e49023119a3df482f81bd054e0b6c93e82ed03b633020dec6011c35059e008814302065bcc70941438122152c2618067249a44341698011111203b402587cb22e639ac9228e628123152c0a182d3009658e40b381bd01221c9c70340918a5a06fc040818b0022152c169804b0dae14b423b8cb719760a243339173113a41043e887c9119a4d7c048875b0c3e186c2d986cb0bc2236489788b3054218c20dec1430a960b4cb1c8167009611dc0de8e0903fe381a0dec52d037a06fe8b9889d0fa21f244668f7d21ca17b493e41bd8a960b4c02584771c32199c123917282cf00442a582d300961b5c2968477098649348869337111215e43e58167031645cc73584db0bae24c458c8b152b3a1e643cf85e105a9059e261910d110e49342a582d3009611dc0b38d0d1cc1059e261852d023d040e0a180a9013a019c01b84770a960fd40b381031c0e474470581a70c0206fc70b93eb110e3df49b0829d08bd040e70586010a56040a0b3c8e302ce057a0bac29d1649057e3c384670dd610bc30441038a96027c081907b02bd059e25d85430379050e054809d01e71e1ca6d40a98286027403380a901e6063c0b381190a4a0044727829502b239740bf86d3051a1bac5c041678a960fd404e8143015203cc8cd8525031e16fc14a92a3002a004c00b81672436503436f81cd2baa0dcc09484db096e18dc7f485aa81e700440a1809d00ce00dc2a583f501e605d408c8e1319be338c7278181067e1f243e687cf1efa1f94403820701ca388c29781a30c02069c92c8b2903ce07a401c87210716))) (q (ReplayFast.packedGroup 6 0x694297866701f61d7ca0e861901b63bb208dc5250a960004046802f1e163c7c7898757054e560c3ba936b213a097207cc52f0a960004046802f023218040d381150aae00444488f2f1012543206dd5ab223902460a680378002152c0488ff901b602341dc8011006e398c7328e6b266a4c9c44494e91cdd00de04880db0a96000404683b90a5603e408d93351112221c31183a50fea3df401b8127264e3a44a75929b0cca008c73d41278a96036c15f8126806f152c000808d006e046e0008119264e3a1a07cc4770cce046c99a8601034e06244448887074a3df4a0e862303da0294739875f01f2018a08dc54b000202343938e7c81f309f40ba40db8002036c08d800101f213cc0088261005e3a8c370851281f31a5c0af80db81b61804000854b01223fe402a81931cce188c07c82370495064e0008261005e024416980db09e656d4034852b0326188c01b86d10a26576cb6297010c7a18dc2ce842f2542078201bc0012dca4cd40028889101a00dc99381bd1d3100de01b81bd851a3dc20c9c0010106180423b86670da64fac6f796e51112223c44585b50b6600141d2885d119a417c31181ed1baa1a34688857d04c21bacb62949d0c5621fa08dd32702bd036e09d80910002152c7fc852b02324c9c731808302be000408c93271d0e1b4c31186671a02341408d82d308ee015473f838903da0ce40e588bb117e16d4463880f1f6e3dc41168dd50422083c1ea88b3103218c412a86a906ee178419e9112812300bc000852b01223a0430080db07723a2c99a8011111e221c4488e9b119a227c404932709be3a7c333809d1cd24dc49aa858f0c5650d43568e75053a45340ce85bf2a1a3a4c0c883ab0f0e17642858c6281b700bc0488e810c02000403f8e6901b6069c9938e9f0cce1b4c9f596e5110e001c7be8add26c239d414e845f1d2600bc00080db264e3a7c26f82610b8d059e36c93351122202444790230c02000426e8047088e554c122807b025e0d2a0b1c471052a1bd20a6cf410001050614687648277451400041398e021c34314930e824f00bc2a5814d00223a3474d804b0e4e39aa08ac02f00223cea081cf4900763b5a07ac5892a91036e017888081230004017854b00d6036c000802f0a96450c03540678bf64cd201ec6010d6900de0088e94805f3ff400040238322080a007c24505dd00060338001001e04ec0338001001e336401b86d905a6152c017803d1c4214bc0488e1101ce0a2407a8e3b022a4644a678e2f0976062c01140f58c02003c0338001006e00f471080911c221b6421f4091812214943a8802e8123019c000800f006e00bc36c8e3b266a22243fa86752536314c717403da94600be0338001001e335c66d80371cb200bc710803d0686384201ec067006e0a0c0338001001e00dc01786d91cb238840c48e3b032a336466e852507ee0aac0fb402f80ce003c0008e590a5a199c66c8cdd006e1b640178e3b03ae38441448f510ee218ac31e903b22e641043e88775119a493a017c067006e003c0008e590a5a1b64300802f19a63842017c067001e0004300804d0a8a152c01b82d31cb201d49dc858f0a5a1b6499a8887113e50d471785bf11120e94292845b031e0a1c2bf400f805e003a011c6750a8612c4320920f036e19b4546864b0762008a007c03d00ce00dc0078011051200040488cdf19c60e7419d8e228123019c01b800f051202445f78c82812300046788426807b00f42968126807b003c0008127007a02440b7948b042e5892048c067006e003c144833129de12ec30c93d8807b040c0088001007a180471e403d81ea003c0438067006e0b4c2a580ed024e151401e85c10122320a093c00119e200442138e5c820714ac0338037113a003e081800100ce00dc36c80111c26003c30081190a5651fc24992d4801f00040088139005a33946708067006e152c295935d112220240a0800f1c9e049c1698e3d01d6524c9648e3082830004008813919ca33841e1400f80ce00dc169854b001d04e6000801100ce00dc36c8e5d02720464b3b81951c46406413e87570b0e127a09cc6010002004472e802d00ce00dca238e4f050e4b4c3af4103adb20004658842681f7223c44388cd013b3df4208400f8326003a013ce1f054e394a007c0eb03b900062a58067006e0b4c15f809d0002009c00880fb001e39ac68f8404801f027400080fb004e14ac03380370db24f6c30c81030cce0a0c12793e10ace398c67b800e8207027400080271a5e109a07dc027013a004407d8ea30cce019c01b8011004e027400086d90506093c29084e727b6161c30c849927c23e241fd8015023222eca0e941081f7027400084d126aa1514033803705a6152c03a826d0c8a30dc37c858d02710276033803705a6152c04e928902060afc0338037002203ea081c067006e0b4c2a582bf2512019c01b86d905a6152c295810300665b942928283049e159cb758df31be23c7c14e819507ee01d431b86771afa41dc92086190ca6489c8f88f3f067208b45f88bf7101617b479e4103813a4a242958067006e1b646a38d4b1dae0a0c12786670a4a040c3008eb9032a0fdc31b8d7d0c321a3c11c88bf0b62203c24a822d024b0ce476541038a4a019c01b82831dae352c6a384db0db2552c3af8889111e18641d290232b56560c1788775087a) (q (ReplayFast.packedGroup 6 0x14ec04e4117851641b43e887cd10261f9408b8c0f06510caeae58202865312041b64327a0da48ec0084323a13e0c6e0c78137083a0c5e29283450e6e1cf45aa4315a88e04da182c7e3101a1d92181c24f242d0bfe6038e3a85df1b541b242dfa35e1f74466873f0bde4392000c0012b450b6e00094c485b300046bb42d58002380a167c00119cd0b160008ce88563000467642ab800235ea09bc001026d0a860008d2685330004692426f80023a92132c0011a51098e0008f2484ab00046ab42518002366a126c0011b3d092e0008e14849300047424247800239e211ec0011c0908ee0008da0847300046ac423780021b6a11ac0010991089600084c4843f0004798421b80023ce210bc0011b7d081e0008dc08407000472b41ff8002379a0fbc0011bd507ce0008f4683e3000478e41eb80023b520f4c0011bd1079e0008dec83c300047a541dd8002397a0ebc0011e1d072e0008efe837f000475841bd80023c1a0d2c0011c65064e0008f0283130004778418580023d320bac0011cb5059e0008ea082c3000479a415f800237da0a7c0011c7d05360008e4882770004675412d80023a72093c0011d1d047e0008d2a8237000476e411980023af208ac0011aa903e60008d528123000476c407380023892037c0011cd901ae0008ec680cf42a4b7f405f8002023478740478736054201ec1c70f56064486a402f8306004619c8113021612240058b8c800f0b4c0374001800e00bc63580070002152c02f8ff9007a011c25d8011264e0934000932700be14ac003802f051e188c08a817d01f24a42008c0470976001c008805f0002152c7fc803d1d8a5bcc13080911db5011e00388e300bd00be000800700be152c7fc803d005e0464000804725865bcc75f402f805e00042a595cb00d5017e033800718d6017a033c02f0a96000402f82d3011a046429584dd000e00f403380410a8a12d43158d8b1b1e004414486d900aa45cc08f87d1119a4b0c2638f1f10de199caec86cb0d52188430e847b0f1a1eea033c54b00020b4c046802f18d63ae202fc007005e00042a5805f00ce01fc19b808d2b0a3c2a033c05f0002011c26e81a5005e00f403480071d8604ec75c860121be1f2c44493eb2d6e3b5a02fc03d002200bc00080731da500f6003803d0a5e2274300800100be4c9c003803d00ce45cc3e68fb70f923df43e888cd203614bc08f84bb013e021c169854b011a03a414486d9013a34b46d391910c4653ac6ea825d0e761994334866b0e5615ec01181852939019e01e852f000e22743008007005e017c01e91730a960004169808d1b1e362c16d93271e3d017e01e80070a960004169808d0db204b408c403d80be001c000806702364c9c093828f077200f2093c54b00020234191411b8a960004033808d00be001c0178f0b02c2437a07cc6d10002098401780f8822b0004130800711c612ec017854f1ba61bacaed80fb8eea0292033c00100be001c033932704c2238c25d802f0dd603e6aed859d014b5c0406540a188be50dc82482b108521b7c44640678002017c00380110a5e0154033826109be028486f87c90f963df444486010aa6131c0d392592bb621e400280390c32207cb3a8f73026a0952050c00109be4c9c130802f02763c7c84595d880cf0a3c003405f800e0044017854b00be3cbcb7982bf1e6d017e003805f00ce238a048c6e1005e144a033c4bb0002098401786eb0a25017e0008261002214bc0178ddf1bc6437c3e487cf1efa201c02f8f49056e469408c81a70c02068c92c80a5000600e48dc8efd09ea04540f994dd03ce105c1c1882080bf00043699663025a12ec8c98118806f149484e4007800e02441dc8001006e00a42a5852500be028400880f900ce3fe43009335111222441d2885d10120bfc3118dd50d2a15e43ba8b5501f64c9c759944729263b4207dceaf288e524c7664067802200bc00088ab1e923b4c300806681f300dc04883b9000e017c0508b79002200bc000933511121fd407c87552ce64a6c77e40f980220004014802f1da6511c0b38eca814300dc04883b9000e017c000854b0c02028407c8ff904a25c3c91e40f98a4a00bc0008ec3029e3cca050c001006e00a404882ff0a560ee433380a10c464f82050c02f00023b0c3aa96731e5e3764776405f8a960004046802f02324c9c3aa8eb51d723afc23b8302800f001c0008533006d001e01b80910772001c297805f0c02069cb728557000a22244438891074a203442e8f7d10124d8405082830c4608ac1148dd505b2041c0f540a180c6188c10f822b0d2a0f5c1e681e880bf00dc292800100be4c9c04883b9000e14bc2a5808d01423c6478882870c46036c2df818f23ba04142ec40db84ba05e40788b4f11b6202c3fc8f710fb6001420f40a1806e02441dc80070142188c10f875e814300dc04883b9000e14bc05080830212178c96740a18122199c01b83b9000e11dc297808300c6188c10f81ed039622ec45f85e31efa203c39280a080bf152c0008091011a04640d383b90a5e18042ab88911012222440683a52dca00140088037000e00a417f80db057e3d0c79b862309f6017c34a40db8a96000404681190c02188c3af4007843e000407c93270a5e00bc08d8601034e5b942ab80071122202406d8f332a1a3cfa06dc02f0002221c30084df008e) (ReplayFast.packedGroup 6 0x396472582892916464471a402780465a44866833309c2008c19486ab0666522c715828f2321008eae5820704160f94013853b090e010c23b80830cce008c1a98063030641b43e486e9106a579c723809523d206742f885f31c561ddc88d815d23e215d45d1402399fa082c10380270cce0f9466781d117ae14ec23b8f7d16ae38ac28e81972b36008a105c329004d081e8a28068804f009c10391452d220f92103c027090e010c0ee836d1c95009e243804305a607e4b4a848700860b4c0fc969122e61f247be82891cba45c472e9299033a00ec04f917f1c6a062c88d90490eee15d401391f103062d820fcc08d03b904ee046813b03b906d6124840904dd06a603f840903b9067e1378b7d02cd05a603f81dd16fa05d20b1c26316fa1ada0abc19d0e65054e10181f3049e0e4a0a2c17b02ae054c1df819d234209d205fc0bf1ea5014e0218c0100a50506149971280a70afc02185210b0e139c24c801727b6189431380530282342c1698165221241fc2e9816f032e1dd409b8291187a1f444258339056e591c82e4053857e010c02982e9028a014c273858728fe4f6c685824702ce189c3128646828b010ca458141808630040a0809f028a058c0a78f7904ba05a40d4800082d3058c0a08145029e027c04487d110263de412e808701ca010c0d481370522139c02dc1370b0e148424b92270c32045c19c822d00b62bca0b1c141028a058c1f9853902fa40848eb87c91ef60b6a0b1c141028a069c29c804302fa49c48eb803b108e05d20a2cffd008505060218bad00864a24079c5870a423ff404f824926ca092c09994a124de1f5c3ec84bb0fc620343e0849700ba186412781270816050409b4069ad220232028c59b0ffe505a021c04300a2051404d82bf00d204b47bc81cb031616fc0db853903d2079c37080f308e204dc3d481830f2a475c7aa819d223606d4291406980d20afa0acd3ad2796072ca148136828b010c028809b03e252843eb87cb0fea4a6c0e582bf02d240840964139813e1d82034c6e101aa058a028c09b008601a40cf818d010e01549c681392b9658e410381611ef2150c31c92c309b6062422e801b00a2062c88d864b033a0514385820b03f20d4a09cc03324e21adc11981d680d3026c0cf809b00d206340218139024e081c0b085250a86099458783e9062904e609c913702d2474435b8c13032504e68e8816680d3026c03440db81ae43aa034c043097e01a406d926f03ae0f9c1d4813881b712fc29a926f226e149433a82b72482056409b818f0c460a3406d40698086049c25f926f049214d437082b71f4e216c4328f7d10ce1f1c197862b1f521b0c282918115964944123819d025e062cab48be68087010c034809b040509961e191dd0ce60de2034c0690136067a108c1d10ec1067e16982be80d301a402183fb0136067a0d5c8e309761b9c29f93d4833f05d40a6803b24e20cac0a740fd81e205c40cf80fc80d301a404dc53f212101a6021824b00d2010c0a683a90136053c1fd8175050604e40d280f1007645fc1ff87d702f20e9442e8d35026d04e629292ef006e427c082409b808601a41fd81750076027c0e880eb075249643eb83a50fea217416d818f0a4a026c13e862318ca3752034c04307f601a489b814e80d305d40d383470a4a1fd41d782da808701a41fd8139042206ac021809f2d223c2c14082e1077908461fd813900d206ac02196910ac23a020d5c1ab00865b841ea41ab8086074429f972501a63a6c1708da9080639d2034c3fb027201a4021c2bf03e6010c0d596e1025906ae8a281f081a3064409b404381a200a4021413984220afc09c83fb0355090e311833907c21b1411641ab91c612ec37085588273084409c40698dce037c29f84ef0356142c169806904c20bf40a3813f253e0aea108c51d09de42c209cc211057d01160c883ab18c5010e16983f50dc20984279824302725bc40228043227508461fd8f41080a451437082d307ea027c132829902ce092401d92590fae0e943f1880d10ba3e9c6ea857d0af6102c09b828d06723dc43b283fd045a0844107866b0dfd102e12487f52536048c123440589e60984ac343fd8af2047c349877509e616bc217929f25410feeb7d91d1057d08fe0bf823e87db147c06b93d287d7147c2e243e9a85206221f3c18917c646021f2c08d02990f6e146876687af03c437191770f590f56797828923220b8477e43d38a7e106a1e8c707238d0f369128eee87930a040eb43c588ee41a21e1c5bf08290ef612e86a1202d0ee613796f903790ed628e962c82d3063c0b443af831e0562170c53f05c10eb646b808e85c31474170425189ea04da126c1d7049a09441a143a786623a021d1c6d5054e14ec2238287034e51321cec4f10bc90276463809c8247048c22f4399852604da1c7c137000230f21c5c08d04050e2642d848c870b188c6ea828d2ac90e0e3688006870304b40fb81ff06850dde33386fc86db238c25d86aa83a70a340e9436985160ff21a4cb9706910c7e229831e86cb1c542de4357842648d21aac35d0d750d2e27396d686931494364433fa7d2145c27c42cf88ee14ec0418667067d04ee0a6813b059e0d0a19fc87d1ba90cee94283a6866f391c6718cdf06850cce7228cd719b60d0a198cd8f1b160d0c7854329a2e61f443e488cd013b)))) (q (q (ReplayFast.packedGroup 6 0x68c01c8f7b0fa2212c409817d013e0f34a50926901f60ed486a80d10dd24a3a07dd6e100ce016c24380431e6e40843e48f7d24d20a74a508f7b079a14ec0d18dbb031a1f44425881302fa00e482481b701a3018c6da8db90dd2032c3ba83530485019e01c961911c65b8481087c91efa528481087d11026406c8408487008611dc72e927128be188c1478321000a15f47b8822480b70a245f5828900b60a8c14f84870086019c08790210f9e201c3e68fb70f923df43e8884b02fa00e46fe8539034e5284b7c81a31e0a0ed428e8f43088e079409a8fdb10de03442bc81072bde2c8a068c2350919016e81087c91efa49a201cc03900b6008c169824d0072016c033d0210f923df4166405b80a6008c131805b03c2021c01c82d3077249c400283a90c4608245c680d08073019c02d8053004603ec13181dd03c2086c0be90210fa21f243e688131efa1f94129813704c213cc4718265253208d443c8877103e23d446a92710e4208dc01c86eb2bb6304430c8291070e1d92132c05301f6008c0d3826284a7014c07d9661043503ee011825303ae03ec011805b03e211dc04f812304ba199c8f440fb804604dc000805b03e2019c0a7805301121f4480d88e30cce0a4425d82610dd6198c30c80fb0d25094e02d8253043e0994b7081f284cb016c81087c91efa1f444098067040605f426e9259169e49a400281cb053a117c09b829109d63dc2129c06708ee40843e887cd2102406c7db9271000a00ec1298320844b199c34982250469094e333828f28be188c7d382350afa2e34349822590e21d6c8024067844a094c3e48f7d0046019ca5081d680cf00cc12987c91efa014c0118ab700cd094e1128023011640841e44225844a016c011911103e1040600587cd1f6e1f4440981010921089614790df0fa21f3440987e51f6e04c410bd661026d02a615994b880b7014c0118ffd0a42161c9ed86190c4a189c02d82b1058a07740a791090cce408414787d1203649ea02dc4e727b6186429085870046021c04f8ffd01ca0a3c86f87d10f92406c4098f7d00b602a429d866723061a4c3ba94bd07e502a60298067a942098a011c0a904e6199c0e88023006633bc5eb82650fa2406c03382910367139c29093db0b0e186431286271a1648243494067851e019c0548273004614ec13287c91efa3e1414e9183033a04dc15b82a90f9a1f943e08867006633bc273848703a20a64226885311de21cc39081b3042e0a4c11241b3810600cc14e819d004a06cc7bd832504a60b6427e9186844b1d143a384ab044a31020d9c03303a206cc13a42b7804a038214cc067026e09cc29d8023015209943e48f7d230606747c2829d03a200cc6778bd7004a0a640c482ab08e20a4ca6d86eb063a2dec3bf83f103f641dc1a542999ef2008a13acfc123de4652054c2752b96019c03a86d100ce008c139803319de3de4054818884eb019c139808700460e0410f866703ce07a429d803301065984a6d87830efa04dc3ba8183052241b48eb890120821f443e4869f2036219c349861904ea07ccaae85f1095509d626d95ab29a109ce86f806700a61f44409802304ea09cc1194275851e572c311945f0436093c601427380ce014c0118f79291606f2132c2f3011108ce02181e08417522c0f041b78e061c441d985c282bb11dc190413b8e060d92098c3391f4e188c5f9802e812b045c09796c080cf04ec0338d95012a04c209dc0670b7e062c0db851d25de1604276813b0b364334029815d033a1ddc8f88b6103060eac031415d80460a3c385413b8a3a4bbc2c085891b2a14f4b8c84b12151019e0118f790a3a074407080670af216242c0858702762f5c0ae88fb23c212fc30c90cd1ad63bbc29e90a92b56442420a415da19a3bb209dc0950275019e0118f7900a613b4685820b012a35fc0ae80670bae411c284420b804603841328089210211dc27680531ef2082c28e823322520c82132c4ed00463de428e808704e609943ba86ab21ee174cab5829b002e0dfa139c4ed00a6008c7bc820b0466099461b86192a0d09963558eec8467008c07080890f92219c7bd90810a72475c23b84ed00a63de4105851d2b96199c19085b10be217548928197079a0d4caf486d12081082e3558ef282bb1dd42768d0b00463de4029809500ce143c2e493d50da245cc14487d120361a5430c8c3704123c02098c51d25de16042c485bf031606dca458be700a6008c8b982890f923df4565819d0eee446c8f8876b02622d845dd818307de377479f920321525c647a141318036160428e874d274e15d47f483c30c2609ca033c0231ef21474169805309da027c09d85d50ba6065c3ba8efb050a15543e8901b00ce1c4433b81312dfe480c782413b8046161c2bc80531ef2517c78040678a3a13b4011813b02ba16242c0910900cd05762768023027614743f893d28277014c20991730f923df43e8901b051214741698053013e480c7c1815d02761c4c2dd85d30eea04c60438131186e43dc14d8619002e1a4c3328f4e82bb161c098413b853a014c04f8087026243dc14d80172a56113c38e4095804600cc67740258756431c0124027826e065c6b3878120fe16ec1e04023804e008c04a869702764514101948b034a161c4188371026d02560138053027645140ee4027a19a014c01180272d22) (q (ReplayFast.packedGroup 6 0x17841d281f51551028e011805304de054c011811f0601009e011811f0542029409685870a42009c0118247014650a412540a58046091c051824b0066014c13786670789028e0d78053004609bc333853900d2569c7fe8137025a05e423b821c80db014c011800f04de199c29c824900da091c94d87f90fb652841258ffd025a11dca7e406d8046003c03681270b7e09240d3805304de199c08f82a10a72020c04f8123026e05fc05180f5068a0ce414680a5014e19dc8548fe90b822c8c0798775025a18a43118135179631cc2f092f518f5029e01185bf01ea01b40938249034e047c150805304de027c1e185490b821c7405391f107620344134813b1792056c5c5413b82762f445e285e70d4e2f1c2578bcc8277056c0e68b950b32179c5c440d19766056c5bb40a7842a014c83b827905ea0be495d40a5804616fc12481a700a609bc04f86790efa0ecc19683c30ee615e42c385490f2604b4b808623059e31cc5e585df039a166463740a3801e008c124809f00da049c09181370046148409681a700a609bc33385390c460ce414680a3049603443eb822b014a3dc43b28005041a1fa4053901b053a07b407d813b0da21dd406540a580461484096805304de199c409880f10c622fc7d381ed01f612ec368877504c20294aed422b804604b4311812f247208ac7d188130976218ca2040d1851a008c290812d0c461f8c406885d0eca3e9c6ea812f21e5028e146813329420c143eb406d804616fc124805304de0a9c36a82cd0fae1f7442e9023219e04dc0c8927920fe15e46ea812c801f0a7cb4a800f01461e1c04f80d100a61ba4052806c8147028c04f800f2d2a0a7c068851d00a6066c27685e50dd2143c288806d089e176414d8629042a585a051c09f001e5a5414f80d10a3a014c2df8d87076a03d4af986e901c601b4051870d0c51028e7fe84ef00a6027c374806d28ba0a6c31483d1042a205a007d695053e1474029802300d2003c7488d2f1a62385c0518e9f0b0e522c12682d709c2189461940a38046014c7cc8ea2801f008cb4a829f00d24d940078e8d01463a2c03480231c1a12fc23c86670a3a14e43118fa710c6216c80d8f7d10ce2b74a01832f1ce61a7c9e78be6814701a40118e0d066a343c28e93db2916189473982d70545003e03486d5054e199c01193650a7213b405194050fba1e2c81188cd06ee1ba4138862b087a003c33042b381e2224a154d5e704da135429e84b10a3a16fc0c585c1258a5c62151d42900c50a7e02982998dde579cb0c851d09da4334ae790b3007209d4b6085ad0b024e9a01cc36b06de00e213ac149275e0d7487d4273892a04da138c6e90f5109962c384e1186e16bc1c88fd4813b1b54b25809d1049024e0bf8339170e024c60d425386e60d840a48d68849b008c74c83e31c2d039e074806901cd090e1a4853d09aa12c211bc4bf24dd08d6b11805d097609143748660844b10dc13882d081fb03f4b558e5c8413035caf941b78a76020c96782fe8257034caf9404f86be0dac027865680a301a42d696c10b1e15bc25580512c2101b627695f31046038c32c807104b601b4b0e812a82a7008c0938069180e092a09cc47122b504d623b92b901f504c604e88ba8207015410f813302a503ee1469162812b0e2c8a2820280b700cc15394048087023c7bb935a8073182418890fa8047021c04f80230072010c00f803915fe010a00fc849003d010e011805b0206010c033c0531e45010e029802300b6040c09880430a6a016c0118067020600e407d8f7904ba13b428d90df051e1f244808f7d053a460c0ce833f012a3c62021c0431e3d04c69c6806681f7019c02a80fa8207019c01c80550046021c04f876100ce00e428e853b00b6008c08184ed21be0a3c3e887cd12023de440987e51f6e0a7412e845f1e2a04c478d80958b0e0252081c03909da019c9c680390dda00e4041806721be1f24aae85b10a763df48c1828f12020a74433803300b6008c04f908f020614441de80450be2178c78984ab06721a7c1a08c7680cf016c01c80230106019c71e80531c820a3c0818e3b0c460824a2f41038a36161c9ed86190271019e02d80390046019c8218043036e3c8c08180230072410c0218f1f0c4604d20dbc06700b6008c0db82251b26365c1a18f0c844b00e48218023066200e4041862328be0a3c104c5790a3a04e20dbc1030071068e28e85d2820713bc13091e480cf040c02d80671ffa18640118087026a0e9c1a786191ffa04d401c851d01060a3c09cc66701161f443e4901b2aba44a4349413580a600e40118f111e3e369c6d1828122e614741a891710fa21f242bc857b0afa0a8c80d884b1efa4a641f981af033a16fc59190490baa1dd478c816f1ba61a4c16e86690cd60cec1ee41038c3200e4b0c802300b6014c7918b3d1e19016e888803900b649c401d84e1000600142c38ffd21ee30cc00a8619171a393ca1b91b91c61019eb0c803880b75b84033805b007258648888e5481f700e401180870271019e029805b02fa019c07d810306f63ff414083371936023a081c2a724d503ee03380fb00b600e404f8f49020649947ef8f01050a0ed479f40fb8072008c043809f01a1019eb70806681a33ff43b0406780b63cbc7fe938124e1016e81087c91efa019c02d8023090e010cb708f370a76) (ReplayFast.packedGroup 6 0x23c3e48f7b00b6014c0e88239022a04dc050805fa53606fa02dc00f1e8201bc25d88e309d207aa029c00f228a0462023cfb3025900f68cd81b523a2059c25f8fa68077003c8cd80728067080c86881ca804f159406f8033004e14742ae850f0aca034c01d804700a6068c2bc805f00b6003c28e855d0a1e068c01d856501a6149c023816f09b21a5c04086670512023c3e887c9203623347c4905f0c321ca47fb806900e216cc2db85b5007a31440418ca30bde44bc65586a9054a47c430384a3190a353419d40838ade166c1af836b0f560fe4239403d8bbe00f2038c00f0cce557441a84771da500f628e856501a6136401d86970bc6178401e8bc117b22f7c2ba91f107f22e82034ca43192e20d42f185df17aa4b0464a405f8a3a1574287803b0aca034c0238053034615e40b7805b00870a24021405b801e0bbc15640538aca173c27296c100e2532a023c51d0bb217543be87870eea147426c8697008e014c02d805f03aa077c03490d525ea32445a885e70b3e322a034cbd3167e1e6c2cf8bdf0bce2f6202fcc8d0f3643541dd94430be9016e007844702fa399a029c00f1cc60a043339040808f1e1c5d28047173a003c0298e63088e399a029c2890741011e3cd90d5073e2ea2019c6d5004f003cb198027035a003c368803b00663ad201dc0dd0ac900ce1ce800f0a1e00cc368856522b2068c0698e65001e05bc04487d120361f243ba866725023aa493c80fb00c500ce00786d10af21594069945f1cc9009e013878b073a57cc374853d01a6113c3d087870065009e28e80272d3216fc1da80f50067003c73286e906a60d1414d856d184d009eb48800f1d523ad429b81a10b6e4a6c3fb87f50fca22842ff858f0b4a16b42bc812f24d9008e0ce8046803312ec2f2400f801e006402d9699182a0ed401d805f2d36008c7228e4d0486395406182091c75008e007801900b630541da969b004e018c01d91dd0af216fc0c780532be6035c78594a102fe1f5c01187e3087a313413880ef02d5009e02f91af0fb21f040e2862b006600ec00c805b001e0824013969905fd017e01d801900b60ed40078c152d32014cb4d8f331cb23cfc02f82091e3d00ee00c805b001e3054b4c8053048600ec0348e4b1e6e08dc1048f1080d3003c00c805b182a0ed401d80630cce029201dc8330075019e2bc82ee80770064007805b04860ed4b4c80532be6035c01d8e5d1e86019c02fc44702fe008a01dc00f00b60064b4c95f301ae47742bc805300763e6472092590fae21746ea405b8032003c095800f0032082402f800f00325a6c02983f304ba016c0348e2f021238d2034c0330139016e02f800f00325a6c02d851f1dda38ac11b96ab1ddd017e00780192d36016c29c805300be08240348e4b1c8a081471b4069801e00642db82092d3601a415382b3036d01a600780190b6e017c104851f00a603f4720405f81e216dc0d7800f00325a6c02d8acb0b1650a43ef817100be57cc06b815d05fe3f7202fc2090a3e014c78c92230929016e00796cd003100de146970c804f04cc11a4023834e04cc86994a08033016c00785250046014c03480290032098c3338533026e029c0c7950f0b7209f402f8383004e1dd401b4019801e01a40149447034e01a402d8023001e014c09b817f0106043c16a8f410436111c00c81bd169e1f84405884303a5006609b80531e82086c143844702fe00a404f818f0b7e4fdca8788c3062e006419c8b5b0de2024a041c1a7001e01a402d84770a72199ca7e86671e8201b4084818880db029409b406980b611dc00780230a72014c036808303ba053c33394fd00d20692041c02300a600cc0418263026649bca5084bb0fae1f643fa87c1253601740de82450b7e028a041c0830cce085c02d800f00460294053c4770a720fcc12e823f043902968ee80370af21dd41c240838cce00cc02d84770a72020c099926f294212ec3eb87d910f61f042d8805d048a028e02d8487001e149437580f528b901b600785250046014c04f80eb00da4b2404b8199026e028c1f49429037a0e8c12e40a380a607740a783a3029901b6011805b00a601b40ee814f029a069c084406d8046014c019806d0436098c04ec13306065282036c03300b611dc333906900da301c0c4406d801e0054011809f01d6016c029818f02864b8c36f82252baa10cc0e6812900da075c099832280db0b7c1538aec80b7016c011800f00a64a2411981f11c86087c15382cd05661f740e590230b7e433c139405b801e016c9448f410405016e007802300b649bca5084bb0fae51fc3fa929b039601a60c78295213e04dc18b845080b74a240f84023801e01a4036802300b63efc0ac4023801e01a403680330046014c23b809d04365a2c0c4409da26e003a036d123226e0532034c023001e01b49448c0705a601a429c8083034a45941c5406d80a60e0c1698023001e07e40de803323021f5c3ec9429074a21743e0813705065b0c69a84bb28fe0782011c00f00a6008c9d6805b04164eb4a458c070715016e944821e8047003c0118187275a14942df91dd006e516c0824027826246a2011c18700a61b4403a80d508e20d34304400f801e01b401180270316522c09680a3026e016c02981ba80b7008c029826f0cce027c09380e700d21b54143824b013a1cfc8d7805b0fae))) (q (q (ReplayFast.packedGroup 6 0x52ca03dc147082a02b40b6929b0395016e2e692e300b50186021808103ee07fc0a3931b03e611e4210955c809b07c40a3820301da4c6c0814031843e07c4140800302fa023c3e48f7b07360eac0aa81ca8017051c02680410206080a001c1470006087c03f8203026e00042bc81f1001604b4145842c8017051c0928003826e09fc0f88447000215e40f381e9028e05fc19c800304060104005812f006204b404787d10f9a204c42587e507b20da40308111073609140e580ef09e601f403d80170b7e16042c4816d01561aca018c1470af2000c9588202801704dc0018203067205fc08987e90fce1f9481187cf100a051c13f8447011e0794096819d01763ca414e8383219d000e19c817f04fe093c09980030226089c3f380050f860172000c1f10002080c0998031026e055c10f818b049e0ce40018227000a002c02e90bf22f1000e099881110261f9c3e29179000601720c5c27f043d00c6018812d03320df20abc1470062466c0964145806204b2092d19b043d011e223824f05e21464413400d9ef616dc56e800d028900c609283a9008e072c2db80e1024a087c8b987c91ef61f4480d82890102051c01881371ff603c4371819d07363d6c0f0935b2aba05140f94031824a087c01881f10002080c8b987d120361f241448081028e55ac3ba935b0d22078427f82cb294607cc01a83d6808f049410f83a90002080c0ab804702fa07c2023c087028e06e40c18137004a0a74127804682af049410f91730fa2406c0a3803103e206e4ab1818b0036175c86e877526b60782092c087028e04940ab840903e1055e0d681cb024a051c0648667032e04dc148817b1ffe1f247bd814715ba3e34006892503e6055c93f4197824a199c0a380c9035a072c29b85b7032e03840d7c0810112246c90f41ad824a021c0a3840903e230e40a34125851e04920d3c675174d04960f080010406051c092813303e2095c0ce81b9202e072a092c1e103d2051c09281b103e10496000820303c2022c3e687c1024a017490087e50f9205f412284bb010247440f984790432002c07881cb09ea04dc8458b8c824b078401a91d103e500c614080010406023c3e687c103a2021c16980ed028e04cc018931b03e600d40d3805c806300041018133011e1f343e081d1010e0b4c076829d034e01740188124834f00041278202824b051c7d890251a11003e00781248347003c2034187801e0ab20b5c00f1a9505760078e6282b7003c7134159801e08e20a9c00f1c39051e00781ea8287003c6a3413f801e3b6a09dc00f1da104d60078eac8263003c730411b801e3aca08cc00f1d5104560078e18821f003c7574109801e06fa083c00f1a6504160078e6681fb003c73540fb801e388a07cc00f1c3503de0078eb481e7003c75c40e7801e39ba06fc00f1c0d03760078e6481ab003c67d40d1801e39a2061c00f1d9102a60078ebe814f003c08d40a5801e3b2a051c00f023102860078ed6813f003c710409d801e3b0a049c00f1d8902460078ed2811b003c75d4083801e350a039c00f1abd01be007811480db003c048406b801e01ca029c00f00dd01160078cf6802b003c6ae4007801e01aa000c001002201fc15f4001800e0054000816f00a601b40228137050a023c3e788070fa2408c2238007002201fc046819b0b7e3ff40208ff903c2390c02190cf0eea0a742e984f30a0a3b9c2d7406d802201fc0468ffd1ff207c2022c00100a63ff4022806d00bf05bc02f87c926a5017e0c8805b8396004403f808d2a1207c2022c007002b3ff4036812c8003004400380011ffa3fe4096400180223fe400a81370672005409b80531ffa004403f808d03e2111c1428001011e1f44425955107c100560298ffd002201fc046805f00da07a40f881e703c2072c0be80430eea50dc2df8b2d002a03dc02d804480db3fe4008405f80223fe402f4069aaba07ca02fcffd01e2004403f808d237207c2029c01100fe3ff47fc821e800f00447fc8029002202ec7fe807f011a01040f8821f00a64b240cc81cb026e03c494d87f7000e1f94a1d812f22f1016e02082c705860f3a029c5252dc50046007801100a614cc0374011801e014c037801100d60afc08d86670daa003c7fe81eb002201ac0468119026e111c12a80f900da07b40df88bf11821f94407908303a5014e00780531ffa07aa029c00f0022021c073806b051208e408a808b0fa2406c409862328be3a5c08d8053048a096c7b9822d041a0b249508107152a194c003405389e6190a008c011001e3d0403787d121bd0046008800f1ffa07ac7a0806f00a605f4b88857900b616ba008c00f00be3ff40f58f4100de014c0be828f2bc61f343f2850b11c608e408a812f028e04fc008813705260d5c054837480bf003c7a0806f00a605f40078f4100de3ff40f58623051e5c4404785790f923dec02f809300d20edc04181bf0b7e0ce461180c50ba5024e1cc800f1e8201bc147808f0f923dec0418093037d020e94d805280bf003c7a0806f051e023c3e48f7b00a601a4041805f0127003c1308f4100de0a3c04787cd0fca3ff40f597110af2238c02d85bf005e04bc03e830f0b3a174a041c00f1ffa3d0403781eb11c60b4c1db828f011e1f343f297111026188c913802f0afa0ce47b88037041e4cb46144069801e09847a0806f051e) (ReplayFast.packedGroup 6 0x5a6c010407d80fa13b4035407d85a601f402d967709c600ee01d805880fb0b4c999804a80d70044035407b8af200ba034c2892b924102016c0e9005a0392033c00502b5018e0108063022a15042f2406389da0082030c3d302b5017e2a080cd212901762a08fa480b7080c28e971f013d01660a7805b1c82016499980f880b7053caf9814f01f20304705805b003a43740ce80cd1c6e0a0402e82e1029d017680b825c80b7053c170825d0b6e03e433a82cb04f60e6c0a780c11c16033471b82810dc5016602c8e3b029e2ec407c4059829e03e40668e370182382c14080810daa14dc333854108ee45cc82087c90eea20d42d880578a3a179425d8ff4807f00fc136853f211d00fe01f8165066a0634afd8142807f09b45e1805705a60d8c38a879704da0d6413880cb007e3da202bc3630e2a1e5c136871b06ce3654af38dd1020e073c2cd808302f22ae46de827080a70b1c05782c32789011e03481e0805b01fc0084009800a00240038003a512149489b800301450026002802d01460654292805300d6093c14186d50cce4a240a3847705de226c2bc8009268500b614186d505a6014c002806b03a203ac29283c7000604dc016804725920422002d6cd00ae014cb4d809d013e1b541418005001f08240794005849e5a6c28f800f02660012007c2f105d6111c14e80cf014900160a1816b104e20a440687c100ba001401a8229044e024430c800f2b56066469e4057ad9a11dc28f80530cce13b402b8059211e157c36880d701f203dc7cc94eb011a22ec121830880b3015c029850f00b203e40a980672641016629e80570cce016404980f7097e035ca4490bb04fa1b44a9b405788ee199c8da85270a7a015c02c8093097e53f44308119076a018a02cc4770cce1b54177953d29d615e425f88bb23ba2b74087405788ee014c333815305de53f42bc91dd0229014e0958010808b5a44008403981360a62017c51d2be642ccb6081fb22b1007e02280d500a6015c068851b09c2016c06f801f01ba093c017815d04ca161c619809b0c4a039c16b82830daa041414d833917c2194c613402f80b6007c1088052803f007c02c815c803f016c029805701a2138400f81d10dda00bc8ce803904ea5b042c1910e80b7061c02bc05300ae016cb0c80de80b7016c0ae801f0faa03f202dc05700b34334029405781ba007c07e802f01ce54f425f80df00a613b4026c6e9004d00be04d8052803f0134068801f00a6147423b84d721621aac07380dd0cce3a5c45d82a915ba04c200fc02f003e014a026c0530a7a42e2017c0530a7a0e740294021805e0082011cc870b7e0eac82490a918c602bc1e14021807601ac0108137017e06a4160824b051e578c3e48f7b009a069414986752bca008c13b404d826e4af4035403b829a00ec125828903a201ac0258001009a023c3e48f7b004204dc2c3927905b501360e8806b009600040108851026d00c6363815e804300bc018802100770744035804b00674a240004031804200bc01d4021805e01ac1db80310042031419e838d0f561b940d44021805e0ce4125828b006207441db80330336008402b838f0fa2212c0bf83e10eea01ac02c804d061e1eaa02cc02f0672092c1db838f0fa2212c0bf828b07b20e6c018806b2e2606a202bc031005e01ac02b82c10351015e017843d03a20edc019819b004200c4125828b067201ac02b8c210352078c0ed86e5168a2ecc18c811d275d015e017843d076e0744019819b004216fc018806b061e1eac2e8855b035100ce01882d3005e092c145833902fe01ac1db803316ee01345c38b8b03c60e3c55087d10f9a0bdc18388130fca2e145b68b930eca08bc2d3404d876e074417a830b061a4c6c010840102d100ce1db80c51c52175a018c02f067205fc1db81d1029a03b4223802103362a841728aa4805f07440174021804200be0088ffd1ff20002010c02100d606a41608547016e070c035904b00920b0415882c505f50086125828b076e0534223833905362b441728ad4801704cc43084bf064e059a001c001002201ac099800b00a603940be9561011201b43e887c90f9a204c7bd87e509b6000c010813705160ce40178057248d008604487cd0fca1f24040801100d611dc0c88a89154e544c0a483970c460a3c54e810100b1002e005817f02e204dc84f81088017004403581330016063c2df909f026e0c6c18b83392a2605241ca8397170e111c00380f50dd647742d1945c80170044035810925361fdc3f29053026e06640e381a115360044b3080ea8007042407892b28003051c001800123360a4c096800b028213d4af2828f01160e6c0e5819d0f923dec0a8400b828e00040f8919b08120782000c003000215e40f8800b025a0a5c84f93470065002e15f81e1043e000c000857903e20a040be808f0fa21f3480d90230fca002c14e8e431f120bac111802103960444077943680430a040be808f03c2199c94087c88017087c0f8828102fa023c3e687c1010e051c00580410099002e00586770a16144410f8003010e051c05a80ed03ce07a402f83f68017087c0f88281000605f404787cd0f821f247bd87d12046406c04382bf03c20edc00081e703d2051c00580312c1609ec01080171c86010c7c487290c3a0134030805b00f6143c2d880b9033a46ec0e581c304d6)) (q (ReplayFast.packedGroup 6 0x3342a0800f000e0c7c00180cd2d4e00fc2a0835509da1ac41b087010e1a18a47b5400f800601240e080b2801345540014007800603342a082bd038602da002c55b000700440078009000e0014001803f0b0e13841298c370c4e18948848587000614742e9877509c230dc30c969b2a0e007a007cffd000900260028ffd0029001e00180050b0e00ba002c00f0012000c026800f0012001c0018027003e001400a91230151009e01380030bee0234b0c938d00f9003e0048007006e000a004c009000e003c00f80f30022027405085370daa199c1448081000614748b990410f921dd45f381350b6e5a54038400f801e000a004c007000600b407b8009003e001406d80c2801300b40048011018500260168003000e03dc00484770a3a199c120811925de2f9c2bc8775008a006482093890da212fcaf48092805b001c004802d002200ec6ff80a88077000cb488019002a000c28e86d50cce41043ba8be722e61f2404084770a6e2b7441a85b1007612fc087853d00ad00b600f800700060014016912301b60052016c003000a00440544009850609f400180f729120a3c00f40078012001c001802d009b14fc37381ab212a036400f402d80120a6400140279092000a004c0270006026c00181d1002a00243b040278006001c2778027003e034c9e1402782fa02243e48f7b0022000c277929b004e013408d40278b7e05f404487d11026004400184ef0a3a1ba41da80f5004e517409d862307b5004604d8002800f0744001809b09da028400280070022159414c80e280231ba40014007809a000e00180a70012007c01681470022572c00391730cce1f4480d838329d500b601681370b0e000c0538009003e0a442908667002201bc977810902f630f43e8901b036500b6008852100de0564173401180a2001c0088137005a048c084402d82960162008c003014e14dc004801f002204242db81c7005a028c0d0891f00b5017694091de80b7020433382308023028c00180a70012007c0c0802d00d614dc2df86670522023c3e481330022016c08e81211a3a47c455c405b8102245c41a805b1a3a2a2c8f885f31531016e0ce8129075a177c5484011814601ac00180a70a6e002400f802d0302199c0998291011e1f240408011122e20d402d819d039a0eb421d85e11531016e051806b0266000c0538009005a004454585e3152500460018051000e00440a4835b08da0ae202cc003014e0024051801f250e0422028c003014e002400f828922e61f4480d8f890c323a5c9ed814680070afc0288003003d014615f806f02b2014405195cb028e148409c84e70b0e1e542d7849925c2004c00b825880a301ac8e8806d271a051cb3084e70a4204dc09981168077199c0344037a19a03ca00ac03b003e006402880c3014e147c0398015049e0a0c01b813b033234f43828717014e01cc00a90a9052e0fac84f8215038e490c054811b03422eaa01bc0a72d360284311805101860a0c1278339006e4eac40584bf1ef604fc1f6824301524a6c08d4051ad9a029a01dc03b0032030c053805101424e34424813e80a3030c053851b09c2433405481332042045c3e4813b1ef64a6c091811a807700ec053808705a61d8201dc0a70a3a006401d805129160282028c03b22e61f347db86e92bd204fc42f91b2807745cc3e68fb70076028437495e9027e01ec8d9403ba2e61f2443387cd02360a242db86e3073603c4169808109c25aac09f8479006a14c47c687b10cca083437495f300a209ec10092ba8033017402c803b01161d8402c851d00ba006497780610076017400f808b02a60a2403287d120361f2408a85b70102016400c86671f125574120861901f611dc9eb805a80bb4f2402cc06b00ba0774045804b00b6148401d824b029a0a24010805900324bbc1ef81a480bb022c035804b00b6148401d824b029a0a2401080590752006433392ef034a09040bb806508f21f240ba90350eea55ac00681368033027c05580a50af2161c02d8289271202ac05282890a3a006423c809100ba056c33386d50482045403183cb00b1018e02e808b0076084202ec0ab014a12ec02e805922e61f247bd80672536018a033c4bb00ba14742a083c30b12160401f82532151006604180a50156019c144817501f615042bc80192711019e04f80a5015615e414495f90976133403340ab8076092c28e971f003d029604580911c9614dc33385790b0e016c23b80a500b202acb1d80628157022c0a6851d02a6150419a8ccf0a1a0f0a052c4770116054c0a690ed00ba38ac25d8b57071102462bc8091013e300402d9071097623ec17080e0813f022c035804b0105024601d809b0495022e045807d007657ec372824b0042077402c866706560324a4581a501224c6c0ba84792c4d024615a807c811701f401d808b0496008402c832b0a42522c23881a50122077433382b500420164064803b04964c6c18e817504fa11e4120409181920b8a045c05f00f9020e2c3805a80fb01f4035803b0976138c0d1407d80d641c414c4067a712016a01dc03b0106019a01dc05b007601f4033966d2666053203ed19b00cd00ee01d806780d6147cb568066807701f416980c1017a00ea03ec52500fa022c0358f9b00cd022e03e82d30116016ca5f804a81171494b3b805926920082041d67700b2) (ReplayFast.packedGroup 6 0x1001201bc00093db0c32000c00480050022001c1248b3d04c5001e00085870a42139c24c8013001216bc68593db0c4a01ac13683f703f607bc0fe802d00a60122001d289000300340088003001e141428e8525001600040a291730512016c02e80070b961f44035801b2046017c14e82ed0dba10f48f887a4801f000c2df801100e6000402b8d6f17ce01bc09681370eea07840c1804280171474292812c8007002c28e852500de000a005c0730002072c0378003005e00940ca8137007a47da001c1e10cce072c2db8085000e07fc0fb8011025a45cc14480e104824cf459e80430f9211f423d875d0e52011c001949c800b01d4002800b001a07440009289003d0016006800503a2003caf98001002a139c2c3800b03a216949bf85af024215cc9ac8027072a1e1c09b80370072551a00ac4cf190601ac3228060801f0744af98032801b01d4025400b8076002c28e80348017012c00b802b0a42008400780450476003400591730fa2406c00a8499093615e42c2858d0c3208847c4813704c6008c038825c802b012c01f8016801f149400a8029078e026404b92c904fa05bc007804b004204dc00b825d067203c400c812f02161fa4409803f1eca10ac00e40198096005c01f8018801f005401492c90a4a0264018800f008200b4133842300d100f619e839101fd00d601a803d00a1011601082488083003c0188035009d007e02a804c8033007c00c401d803a006201fc4e9003100f627880188077081c00c402b80560062014c029003100d601a8018802b005400c403180620062011c19100450036006800a806f0a0c0054025805e581200fc03100ed00760188078802f0254000401180ea002e0258005808a0024002803f0016522c01e400b808a0024002803f00c6005c14780450012002c0208667029614dc120901700ca11e40ce87d1006e233402c829d00d61344368957500c1002e0228009001600f4008801700e20a3c00b4011808a0024002806d007d002e0228009000a00fc00f80570076019c012801d0072002a002c0450012008409985212512005c002804100f6139c08b81370cce0644008803c80f700242909289004201540e88587000a005c026817d008214dc33381af0b621752002c01720421f247bd929b007a16fc0024045808a01d628e8073801e42ca006c2810491001e00383a880070034001405380a6000a011c023000501c61ef800280df001c15f406d83b2000a035c00700e901a6247800280cf43740014063acee000a030d3550005017e905800280bb41bc001404b8006001c025405baac6000a02cd14d0005015e807800280a34d24001404f816a000a026c00701d901260588002808b001c10f4041800e086a01fc00703ad00f6003818880770b2c0014039800e0a6a01bc00702c100d6063800280630104001402f817a000a016c0b30005007e0dc8002802f001c09340158176000a007c5410005002e86b800280132ec400140078072000c00595c10006002c8af800b05a6003c00480072b96005427f847903e60a3c0d988c52102019200ac009000e0a3c00a8193030a199c120401580120a3c00595cb05a6003c00380650fa2406c00a8667048206cc0e540158006002400380650f9a1f2403f8019006a02040de80f1267a3e343d8839b0cca0834945400b8006001c00a825d0016002400b81630fe6577a00bc0030012001c00a825d051e0f7a00ac003001600b40038015037a0024a518193003e000437082c10a8e0aac169800f20e6069c00b8521062500b69438008802b000c0058009010e1022008c17300b9003e01f83f480130024376800300be0022005c003019a1504af5850b000603342a08007056a3e4c05b801d009253b413d40098006466c0018007048e002c0da85b70012059c00a801080171b84007800902ce001c12385b70016004400580158006032408f82d307ea001c15a84e70a42161c9ed84990c4a189c0098017221202d4a69907f0ba614446b64011800601fc00c812d097e03240038247010a0c7cab6826e8017000c004800b0582151c12481670a62001c12382d307ea01fc00c8fa920e6069c315801d042602e4086801103924c7c08e801527a212eca7f85aa802b001c124824729f621a2004c00300120324a5181b480230d7c941400b833e000a003c003001e30e42df800700160004001858705a60fd403f84270dd6139c00885a50b5e04840a4835d06b611b412f86b10f525af42a382ae8017002c3c1877d05a6001c1fa8015049208ec00f802f0d6d00560018031000e06d4372811f090e002c3c1877d05a60fd403f8019005e00b400a8167295212ec298858f267221a442e803c8063001c243800b0f061df416983f50dd600440178031002a12ec47140318006102400f8184805f000c2e0915d1ea10056001878305a6001c1fa854705820054017863b1f7604f43d4402f8d9a4862016c0030e3a20b431a914880171bac00382d307ea004400580030a8a3d44b5b863d009e10bcaee400b800e16fc01380010016092400f86b6804f161c29085d28017001c013800300fe00640be800b042d009e001800700fe00640da8167097e2184128401f800601fc9c68018802b000c1af836b038236ba008c00300622df423f823c801f466c00140078dda000c06691550006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47825 : (runProg 6 (evenMask 217) (s47825,get4 s47825 0) p47825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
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
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h54 h74 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s47825 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,Z4436,Z820,Z820⟩,⟨Z1544,Z5362,Z1544,Z1544⟩,⟨(R u47 Z2444 47),Z6622,(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3666,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z1107 18),Z4716,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5657,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 Z2760 54),Z6936,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u10 Z469 10),Z3875,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1235,(R Z4839 u8 8),Z1235,Z1235⟩,⟨(R u37 Z1885 37),Z6041,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z7360,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z685,Z4192,Z685,Z685⟩,⟨(R u27 Z1399 27),Z5098,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6288,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u110 Z3194 110)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z896 18),(R Z4504 u124 124),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u27 Z1566 27),(R Z5436 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 (R u18 Z2559 18) 54),Z6738,(R u54 (R u18 Z2559 18) 54),(R u54 (R u18 Z2559 18) 54)⟩⟩,⟨⟨(R Z322 u8 8),Z3752,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1155,(R Z4755 u8 8),Z1155,Z1155⟩,⟨Z1765,Z5788,Z1765,Z1765⟩,⟨Z2815,Z7001,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z548 91),(R Z3984 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,(R Z4879 u8 8),Z1254,Z1254⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6067,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2947 57),Z7453,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z728 47),Z4264,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1468 u21 21),(R Z5165 u112 112),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 Z2258 108),Z6320,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z4573,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1609,(R Z5470 u124 124),Z1609,Z1609⟩,⟨Z2639,Z6791,Z2639,Z2639⟩⟩,⟨⟨Z383,Z3814,Z383,Z383⟩,⟨Z1184,(R Z4782 u8 8),Z1184,Z1184⟩,⟨Z1825,Z5969,Z1825,Z1825⟩,⟨Z2850,Z7107,Z2850,Z2850⟩⟩,⟨⟨Z608,(R (R Z4040 u8 8) u124 124),Z608,Z608⟩,⟨(R Z1356 u74 74),Z4937,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z1988 101),Z6124,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7697,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z761,Z4316,Z761,Z761⟩,⟨Z1505,Z5218,Z1505,Z1505⟩,⟨(R u101 Z2320 101),Z6464,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3637,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1034 116),(R Z4657 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1644,Z5515,Z1644,Z1644⟩,⟨(R (R u116 Z2698 116) u124 124),Z6885,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z399,Z3841,Z399,Z399⟩,⟨Z1214,(R (R Z4810 u8 8) u124 124),Z1214,Z1214⟩,⟨(R u108 Z1855 108),Z5994,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2892 116),Z7296,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z656,(R Z4112 u124 124),Z656,Z656⟩,⟨(R u91 Z1382 91),Z5065,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2060,Z6233,Z2060,Z2060⟩,(R u57 Z3118 57)⟩,⟨⟨Z793,Z4368,Z793,Z793⟩,⟨Z1526,Z5314,Z1526,Z1526⟩,⟨(R u47 Z2385 47),Z6534,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z828 u112 112),Z4456,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1548,Z5372,Z1548,Z1548⟩,⟨(R u57 Z2497 57),Z6715,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3690,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u54 Z1111 54),(R Z4733 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1726,Z5716,Z1726,Z1726⟩,⟨(R u54 Z2768 54),Z6971,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u10 Z478 10),Z3881,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1240,(R (R Z4852 u8 8) u112 112),Z1240,Z1240⟩,⟨(R u101 Z1891 101),Z6053,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),Z7423,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z700,Z4216,Z700,Z700⟩,⟨(R u27 Z1403 27),Z5119,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6308,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u110 Z3203 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 (R Z906 u2 2) 18),(R Z4528 u112 112),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u91 Z1580 91),(R Z5440 u124 124),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2592 u82 82) u118 118),Z6764,(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,⟨Z1167,(R (R Z4761 u8 8) u112 112),Z1167,Z1167⟩,⟨Z1788,(R Z5848 u112 112),Z1788,Z1788⟩,⟨Z2827,Z7056,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z557 91),(R Z3996 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1959 37),Z6071,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2951 57),Z7634,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z734 47),Z4272,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u85 Z1475 85),Z5189,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6450,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z992 18),Z4584,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1628 u64 64),(R Z5481 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2677 116),Z6821,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z387,Z3820,Z387,Z387⟩,⟨(R u85 Z1189 85),(R Z4787 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5981,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2855,Z7116,Z2855,Z2855⟩⟩,⟨⟨(R Z612 u74 74),Z4052,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1363 27),Z4960,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2009 u111 111),Z6131,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7739,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z773 u111 111),Z4328,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1511,(R Z5240 u112 112),Z1511,Z1511⟩,⟨(R u110 Z2365 110),Z6494,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3372⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨(R u85 Z1070 85),(R Z4668 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u128 Z1648 128),(R Z5601 u112 112),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6891,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,⟨Z1223,(R Z4815 u8 8),Z1223,Z1223⟩,⟨(R u108 Z1859 108),Z5998,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7305,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5072,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2067 57),Z6246,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z801 u8 8),Z4388,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1532,Z5323,Z1532,Z1532⟩,⟨(R u47 Z2389 47),Z6538,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3493,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4472,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1552,(R Z5412 u124 124),Z1552,Z1552⟩,⟨(R u121 Z2523 121),Z6721,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z285,Z3696,Z285,Z285⟩,⟨(R u54 Z1115 54),(R Z4743 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1737 u2 2) u38 38),Z5749,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u54 (R Z2777 u38 38) 54),Z6980,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3886,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R u101 Z1896 101),Z6057,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u110 Z707 110),Z4232,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1423 91),Z5123,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2181 47),Z6312,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R u27 Z945 27),(R Z4544 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z5444,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),Z6770,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3784,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4769 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨Z2831,Z7060,Z2831,Z2831⟩⟩,⟨⟨(R u10 Z566 10),(R Z4009 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4898 u8 8) u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6096,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z2972,Z7644,Z2972,Z2972⟩⟩,⟨⟨(R u47 Z740 47),Z4292,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u85 Z1487 85),Z5206,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2276,Z6455,Z2276,Z2276⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1003 18),(R Z4612 u124 124),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1632 u64 64),(R Z5490 u112 112),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2685 116),Z6831,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1199,(R Z4800 u8 8),Z1199,Z1199⟩,⟨(R u116 Z1847 116),Z5985,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2859,Z7126,Z2859,Z2859⟩⟩,⟨⟨Z639,Z4068,Z639,Z639⟩,⟨(R u27 Z1371 27),Z5008,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2032 u38 38),Z6136,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z777,(R Z4344 u112 112),Z777,Z777⟩,⟨Z1515,Z5246,Z1515,Z1515⟩,⟨(R u110 Z2375 110),Z6501,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3378⟩⟩,⟨⟨⟨Z184,Z3653,Z184,Z184⟩,⟨(R u85 Z1083 85),(R Z4684 u124 124),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u128 Z1652 128),Z5628,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2738 101),Z6917,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3861,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1227 u8 8),(R Z4827 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u116 Z1863 116),Z6022,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2915 57),Z7335,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4156,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1391 91),Z5077,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2100 121),Z6254,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z805,Z4404,Z805,Z805⟩,⟨Z1536,(R Z5345 u112 112),Z1536,Z1536⟩,⟨(R u47 Z2395 47),Z6562,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z885 18),Z4492,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u27 Z1559 27),Z5431,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6732,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u69 69),Z3716,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1135,(R Z4750 u8 8),Z1135,Z1135⟩,⟨Z1760,(R Z5773 u112 112),Z1760,Z1760⟩,⟨Z2808,Z6990,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z531 27),(R Z3976 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1249,(R Z4864 u8 8),Z1249,Z1249⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6063,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2943 121),Z7442,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 Z717 110),Z4248,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1446 u124 124),(R Z5141 u112 112),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2205 108),Z6316,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z4560,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),(R Z5457 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2626 116),Z6782,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3792,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1180,(R Z4776 u8 8),Z1180,Z1180⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨Z2841,Z7072,Z2841,Z2841⟩⟩,⟨⟨(R Z590 u44 44),(R Z4028 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z4906,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6112,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2980 121),Z7665,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z752,(R Z4303 u124 124),Z752,Z752⟩,⟨Z1501,Z5213,Z1501,Z1501⟩,⟨(R u37 Z2294 37),Z6459,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3339⟩⟩,⟨⟨⟨Z151,Z3620,Z151,Z151⟩,⟨(R u116 Z1022 116),Z4644,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1640,(R Z5500 u124 124),Z1640,Z1640⟩,⟨(R (R u116 Z2694 116) u124 124),Z6846,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z395,Z3835,Z395,Z395⟩,⟨Z1206,(R (R Z4806 u8 8) u112 112),Z1206,Z1206⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R u54 Z2875 54),Z7137,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z644,Z4084,Z644,Z644⟩,⟨(R u91 Z1378 91),Z5058,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6140,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨Z784,Z4355,Z784,Z784⟩,⟨Z1521,Z5288,Z1521,Z1521⟩,⟨(R (R u110 Z2379 110) u112 112),Z6525,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3385⟩⟩,⟨⟨⟨Z190,Z3660,Z190,Z190⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4700 u124 124),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5636 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6924,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1231,(R Z4833 u8 8),Z1231,Z1231⟩,⟨(R u37 Z1880 37),Z6031,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2924 57),Z7345,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4172,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1395 27),Z5090,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2117,Z6262,Z2117,Z2117⟩,(R u54 Z3176 54)⟩,⟨⟨Z811,Z4420,Z811,Z811⟩,⟨Z1540,Z5352,Z1540,Z1540⟩,⟨(R u47 Z2404 47),Z6593,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u112 112),(R Z4444 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1545,(R Z5366 u112 112),Z1545,Z1545⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6623,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3668,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u54 (R u18 Z1108 18) 54),Z4720,(R u54 (R u18 Z1108 18) 54),(R u54 (R u18 Z1108 18) 54)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5671,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 Z2762 54),Z6937,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u10 Z471 10),Z3876,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1237,(R (R Z4842 u8 8) u112 112),Z1237,Z1237⟩,⟨(R (R u37 Z1888 37) u38 38),Z6042,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2931 121),Z7362,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4200,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1400 27),Z5100,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2145 108),Z6302,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R u110 Z3196 110) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z898 18),Z4508,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u27 Z1570 27),Z5437,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u54 (R u18 Z2560 18) 54),Z6739,(R u54 (R u18 Z2560 18) 54),(R u54 (R u18 Z2560 18) 54)⟩⟩,⟨⟨(R Z323 u8 8),Z3756,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1156,(R Z4756 u8 8),Z1156,Z1156⟩,⟨Z1773,(R Z5819 u112 112),Z1773,Z1773⟩,⟨Z2819,Z7007,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4882 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1938 101),Z6068,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2948 57),Z7459,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z729,Z4268,Z729,Z729⟩,⟨(R Z1469 u21 21),Z5171,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2264 108),Z6341,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4575,Z985,Z985⟩,⟨Z1614,Z5472,Z1614,Z1614⟩,⟨Z2646,Z6818,Z2646,Z2646⟩⟩,⟨⟨Z384,Z3816,Z384,Z384⟩,⟨(R u85 Z1186 85),(R Z4783 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1831,Z5970,Z1831,Z1831⟩,⟨Z2852,Z7108,Z2852,Z2852⟩⟩,⟨⟨(R u108 Z609 108),(R Z4044 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1357 u74 74) u82 82),Z4946,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u101 Z1996 101),Z6126,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7703,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z764,Z4319,Z764,Z764⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R u101 Z2322 101),Z6485,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3639,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u116 Z1035 116),(R Z4659 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u128 Z1645 128),Z5550,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6886,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z400,Z3843,Z400,Z400⟩,⟨Z1216,(R Z4811 u8 8),Z1216,Z1216⟩,⟨(R u116 Z1856 116),Z5995,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u128 Z2893 128),Z7297,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,⟨(R u91 Z1383 91),(R Z5066 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2061 u112 112),Z6234,(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u57 Z3123 57)⟩,⟨⟨Z796,Z4372,Z796,Z796⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨(R u47 Z2386 47),Z6535,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z829 u112 112),(R Z4460 u124 124),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1549,Z5378,Z1549,Z1549⟩,⟨Z2511,Z6716,Z2511,Z2511⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3691,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u18 Z1112 18),(R Z4734 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R Z1733 u38 38),Z5728,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u54 Z2771 54),Z6972,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3882,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1241,(R Z4853 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1892 101),Z6054,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),Z7424,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4220,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1404 27),(R Z5120 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2157 108),Z6309,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 (R Z908 u2 2) 18),Z4532,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u91 Z1584 91),Z5441,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6767,Z2594,Z2594⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1168,(R Z4764 u8 8),Z1168,Z1168⟩,⟨Z1791,(R Z5849 u112 112),Z1791,Z1791⟩,⟨Z2828,Z7057,Z2828,Z2828⟩⟩,⟨⟨(R u91 Z558 91),(R Z4000 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4887 u8 8) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6072,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2952 57),Z7635,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z4276,Z735,Z735⟩,⟨(R u85 Z1481 85),Z5193,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6452,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨(R Z1629 u64 64),Z5484,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2679 116),Z6827,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨(R u85 Z1190 85),(R Z4788 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5982,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2856,Z7118,Z2856,Z2856⟩⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,⟨(R u27 Z1365 27),Z4962,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2011,Z6132,Z2011,Z2011⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7746,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z774 u111 111),Z4332,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1512,Z5241,Z1512,Z1512⟩,⟨(R u110 Z2372 110),Z6496,(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3373⟩⟩,⟨⟨⟨Z177,Z3645,Z177,Z177⟩,⟨(R u85 Z1072 85),(R Z4672 u112 112),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1649,Z5602,Z1649,Z1649⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6892,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨(R Z1224 u8 8),(R Z4816 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u116 Z1860 116),Z5999,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7332,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5073,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2070 57),Z6248,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z802 u8 8),Z4392,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1533,Z5325,Z1533,Z1533⟩,⟨(R u47 Z2390 47),Z6539,(R u47 Z2390 47),(R u47 Z2390 47)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4476,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1553,(R Z5415 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2525 121),Z6722,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z287,Z3706,Z287,Z287⟩,⟨(R u85 Z1123 85),(R (R Z4744 u8 8) u112 112),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1752,Z5760,Z1752,Z1752⟩,⟨(R u54 (R Z2778 u38 38) 54),Z6982,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3934,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1246,(R Z4859 u8 8),Z1246,Z1246⟩,⟨(R u101 Z1898 101),Z6058,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z711,Z4239,Z711,Z711⟩,⟨(R u91 Z1425 91),(R Z5124 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2194 u44 44),Z6313,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z947 27),Z4548,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1591 91),(R Z5447 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,Z6771,Z2620,Z2620⟩⟩,⟨⟨(R Z348 u69 69),Z3786,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1176 85),(R Z4771 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1813,Z5955,Z1813,Z1813⟩,⟨Z2832,Z7066,Z2832,Z2832⟩⟩,⟨⟨(R u10 Z576 10),(R Z4012 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1307,(R Z4899 u8 8),Z1307,Z1307⟩,⟨(R u37 Z1970 37),Z6106,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2977 121),Z7650,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4296,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u85 Z1493 85),Z5209,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6456,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3322⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨Z1006,Z4616,Z1006,Z1006⟩,⟨Z1634,(R (R Z5491 u112 112) u124 124),Z1634,Z1634⟩,⟨(R u116 Z2686 116),Z6837,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1201,(R Z4801 u8 8),Z1201,Z1201⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R u54 Z2862 54),Z7128,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z640,Z4072,Z640,Z640⟩,⟨(R u27 Z1372 27),Z5020,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6137,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z780,Z4348,Z780,Z780⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨(R (R u110 Z2376 110) u112 112),Z6502,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3380⟩⟩,⟨⟨⟨Z186,Z3654,Z186,Z186⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4688,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1653,(R Z5632 u112 112),Z1653,Z1653⟩,⟨(R u101 Z2740 101),Z6920,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3862,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1228,(R Z4828 u8 8),Z1228,Z1228⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6024,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2917 57),Z7341,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u91 Z1392 91),Z5084,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2102 121),Z6256,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨Z806,Z4408,Z806,Z806⟩,⟨Z1537,(R Z5349 u124 124),Z1537,Z1537⟩,⟨(R u47 Z2398 47),Z6564,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z887 18),Z4496,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u27 Z1560 27),Z5432,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u54 Z2547 54),Z6733,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z297 u69 69),Z3718,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1147 u82 82) u118 118),(R Z4751 u8 8),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1761,Z5778,Z1761,Z1761⟩,⟨Z2810,Z6992,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z541 91),(R Z3979 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1250,(R Z4867 u8 8),Z1250,Z1250⟩,⟨(R u101 Z1932 101),Z6064,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2944 121),Z7444,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4252,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1447,Z5142,Z1447,Z1447⟩,⟨(R Z2222 u111 111),Z6317,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),(R Z4564 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),Z5460,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),Z6783,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨Z1181,(R (R Z4777 u8 8) u112 112),Z1181,Z1181⟩,⟨Z1818,Z5959,Z1818,Z1818⟩,⟨Z2843,Z7073,Z2843,Z2843⟩⟩,⟨⟨Z596,(R Z4032 u8 8),Z596,Z596⟩,⟨(R u18 (R u10 Z1327 10) 18),Z4908,(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨(R u37 Z1974 37),Z6121,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2981 121),Z7688,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z753,(R Z4304 u124 124),Z753,Z753⟩,⟨Z1502,Z5214,Z1502,Z1502⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6460,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3341⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨(R u116 Z1025 116),Z4648,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1641 128),(R Z5503 u124 124),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6848,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z396,Z3837,Z396,Z396⟩,⟨Z1208,(R Z4807 u8 8),Z1208,Z1208⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5991,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7143,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z647,(R Z4096 u112 112),Z647,Z647⟩,⟨(R u91 Z1379 91),Z5060,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2056,Z6161,Z2056,Z2056⟩,(R u57 Z3111 57)⟩,⟨⟨Z787,Z4356,Z787,Z787⟩,⟨Z1522,(R Z5294 u112 112),Z1522,Z1522⟩,⟨(R u110 Z2380 110),Z6526,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3386⟩⟩,⟨⟨⟨Z191,Z3661,Z191,Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4704,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5642,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u54 Z2754 54),Z6930,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z455 u74 74),Z3868,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1232,(R Z4834 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1881 37),Z6032,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2925 57),Z7351,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z679,Z4176,Z679,Z679⟩,⟨(R u27 Z1396 27),Z5091,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u10 Z2126 10),Z6264,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z814,Z4424,Z814,Z814⟩,⟨Z1541,(R Z5356 u112 112),Z1541,Z1541⟩,⟨(R u47 Z2406 47),Z6594,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z826 u112 112),Z4448,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1546,(R Z5370 u124 124),Z1546,Z1546⟩,⟨Z2488,Z6624,Z2488,Z2488⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1109,(R Z4724 u124 124),Z1109,Z1109⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5689 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 Z2764 54),Z6938,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u10 Z472 10),Z3879,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1238,(R Z4845 u8 8),Z1238,Z1238⟩,⟨(R u101 Z1889 101),Z6043,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),Z7368,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z695 u46 46),Z4204,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u27 Z1401 27),Z5102,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2148 110),Z6304,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z901 18),Z4516,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u27 Z1571 27),Z5438,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2570 116),Z6740,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3757,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1157,(R Z4757 u8 8),Z1157,Z1157⟩,⟨Z1775,(R Z5839 u112 112),Z1775,Z1775⟩,⟨Z2821,Z7014,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z554 91),(R Z3991 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4884 u8 8) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6069,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2949 57),Z7466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z731 47),Z4269,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1470,(R Z5174 u112 112),Z1470,Z1470⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6342,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4576,Z989,Z989⟩,⟨Z1617,Z5477,Z1617,Z1617⟩,⟨(R u116 Z2674 116),Z6819,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨(R u85 Z1187 85),(R Z4785 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5971,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2853,Z7109,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z610 108),(R Z4047 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1358 u74 74) u82 82),Z4953,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u101 Z1997 101),Z6129,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7710,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4320,Z771,Z771⟩,⟨Z1507,Z5222,Z1507,Z1507⟩,⟨(R u110 Z2361 110),Z6486,(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3357⟩⟩,⟨⟨⟨Z172,Z3641,Z172,Z172⟩,⟨(R Z1036 u82 82),(R Z4660 u112 112),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1646,(R Z5574 u124 124),Z1646,Z1646⟩,⟨Z2700,Z6889,Z2700,Z2700⟩⟩,⟨⟨Z401,Z3848,Z401,Z401⟩,⟨Z1219,(R Z4813 u8 8),Z1219,Z1219⟩,⟨Z1857,Z5996,Z1857,Z1857⟩,⟨(R u128 Z2894 128),Z7298,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z665 u69 69),Z4136,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z5067,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2062 u112 112),Z6235,(R Z2062 u112 112),(R Z2062 u112 112)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z798 u8 8),Z4376,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1529,Z5316,Z1529,Z1529⟩,⟨(R u47 Z2387 47),Z6536,(R u47 Z2387 47),(R u47 Z2387 47)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z830,Z4464,Z830,Z830⟩,⟨Z1550,Z5381,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6719,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3692,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u54 (R u18 Z1113 18) 54),(R Z4736 u8 8),(R u54 (R u18 Z1113 18) 54),(R u54 (R u18 Z1113 18) 54)⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z5734 u112 112),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u54 (R Z2774 u38 38) 54),Z6973,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3883,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1242,(R Z4855 u8 8),Z1242,Z1242⟩,⟨(R u101 Z1894 101),Z6055,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2936 121),Z7425,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z705,Z4224,Z705,Z705⟩,⟨(R u91 Z1421 91),Z5121,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2160 110),Z6310,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u47 Z3225 47)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 (R Z909 u2 2) 18),Z4536,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u91 Z1585 91),Z5442,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2615 u52 52),Z6768,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z335,Z3769,Z335,Z335⟩,⟨(R Z1170 u21 21),(R Z4766 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1799,Z5923,Z1799,Z1799⟩,⟨Z2829,Z7058,Z2829,Z2829⟩⟩,⟨⟨Z560,(R Z4004 u8 8),Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4888 u8 8) u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1961 37),Z6093,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2953 57),Z7641,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z738,Z4280,Z738,Z738⟩,⟨(R u85 Z1482 85),Z5196,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6453,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1000 18),(R Z4596 u112 112),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z1630 u64 64),Z5487,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2680 116),Z6829,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z389,Z3824,Z389,Z389⟩,⟨Z1193,(R Z4789 u8 8),Z1193,Z1193⟩,⟨Z1845,Z5983,Z1845,Z1845⟩,⟨Z2857,Z7119,Z2857,Z2857⟩⟩,⟨⟨Z621,Z4060,Z621,Z621⟩,⟨(R u27 Z1367 27),(R Z4963 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2017,Z6133,Z2017,Z2017⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7774,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z775 u111 111),Z4336,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1513,Z5242,Z1513,Z1513⟩,⟨(R u110 Z2373 110),Z6498,(R u110 Z2373 110),(R u110 Z2373 110)⟩,Z3375⟩⟩,⟨⟨⟨Z179,Z3651,Z179,Z179⟩,⟨(R u85 Z1073 85),Z4676,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u128 Z1650 128),Z5616,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 Z2712 37),Z6893,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨(R Z1225 u8 8),(R Z4818 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6000,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2904 116),Z7333,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z5075,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2086,Z6250,Z2086,Z2086⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z803 u8 8),(R Z4396 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1534,Z5340,Z1534,Z1534⟩,⟨(R u47 Z2392 47),Z6540,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4480,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),(R Z5416 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6723,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3708,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1124 85),(R Z4745 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1758,Z5764,Z1758,Z1758⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6983,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z512,(R Z3946 u112 112),Z512,Z512⟩,⟨Z1247,(R (R Z4861 u8 8) u112 112),Z1247,Z1247⟩,⟨(R u101 Z1899 101),Z6061,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u110 Z712 110),Z4240,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1426 91),Z5126,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2198 108),Z6314,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4551,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),Z5450,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z6777,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3787,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1177 85),(R Z4773 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1814,Z5956,Z1814,Z1814⟩,⟨Z2837,Z7070,Z2837,Z2837⟩⟩,⟨⟨(R u10 Z577 10),(R Z4020 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u18 (R u10 Z1321 10) 18),Z4904,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u37 Z1971 37),Z6108,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2978 121),Z7652,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u47 Z744 47),Z4300,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1496,Z5211,Z1496,Z1496⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6457,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨(R Z1014 u52 52),(R Z4624 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1635,(R Z5493 u112 112),Z1635,Z1635⟩,⟨(R u116 Z2689 116),Z6839,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z393,Z3831,Z393,Z393⟩,⟨Z1202,(R Z4802 u8 8),Z1202,Z1202⟩,⟨(R u108 Z1849 108),Z5987,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u54 Z2863 54),Z7129,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z642,Z4076,Z642,Z642⟩,⟨(R u27 Z1374 27),(R Z5044 u124 124),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6138,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3105⟩,⟨⟨Z781,Z4352,Z781,Z781⟩,⟨Z1518,Z5273,Z1518,Z1518⟩,⟨(R (R u110 Z2377 110) u112 112),Z6503,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3382⟩⟩,⟨⟨⟨Z188,Z3656,Z188,Z188⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4692,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1659,(R Z5633 u112 112),Z1659,Z1659⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6922,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3863,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1229,(R (R Z4831 u8 8) u112 112),Z1229,Z1229⟩,⟨(R u37 Z1878 37),Z6029,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2918 57),Z7343,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z674,(R Z4164 u112 112),Z674,Z674⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2106 121),Z6258,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨Z808,(R Z4412 u124 124),Z808,Z808⟩,⟨Z1538,Z5350,Z1538,Z1538⟩,⟨(R u47 Z2401 47),Z6570,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z892 18),Z4500,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u27 Z1564 27),Z5433,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u54 (R u18 Z2548 18) 54),Z6736,(R u54 (R u18 Z2548 18) 54),(R u54 (R u18 Z2548 18) 54)⟩⟩,⟨⟨(R Z298 u69 69),Z3719,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1148,(R Z4752 u8 8),Z1148,Z1148⟩,⟨Z1762,Z5785,Z1762,Z1762⟩,⟨Z2811,Z6993,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1251,(R Z4872 u8 8),Z1251,Z1251⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6065,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2945 121),Z7445,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,Z4256,Z724,Z724⟩,⟨Z1450,Z5144,Z1450,Z1450⟩,⟨(R u108 Z2251 108),Z6318,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z971 91),Z4568,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u116 Z2630 116),Z6784,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨Z1182,(R Z4778 u8 8),Z1182,Z1182⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨Z2847,Z7074,Z2847,Z2847⟩⟩,⟨⟨(R u108 Z598 108),(R Z4035 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1354 u74 74) u82 82),Z4922,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u101 Z1985 101),Z6122,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2982 121),Z7689,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4308,Z755,Z755⟩,⟨Z1503,(R Z5215 u112 112),Z1503,Z1503⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6462,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3633,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1032,(R Z4652 u112 112),Z1032,Z1032⟩,⟨(R u128 Z1642 128),Z5504,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2696 116),Z6854,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z397,Z3839,Z397,Z397⟩,⟨Z1210,(R Z4808 u8 8),Z1210,Z1210⟩,⟨(R u108 Z1853 108),Z5992,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7150,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z650,Z4100,Z650,Z650⟩,⟨(R u91 Z1380 91),Z5062,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2058 u112 112),Z6162,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u57 Z3112 57)⟩,⟨⟨Z789,(R Z4360 u124 124),Z789,Z789⟩,⟨Z1524,(R (R Z5295 u112 112) u124 124),Z1524,Z1524⟩,⟨(R (R u110 Z2381 110) u112 112),Z6528,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3388⟩⟩,⟨⟨⟨Z192,Z3663,Z192,Z192⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5643,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u54 Z2755 54),Z6934,(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u10 Z460 10),Z3873,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1233,(R Z4837 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1882 37),Z6038,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2928 57),Z7353,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4180 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1397 27),Z5094,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u10 Z2137 10),Z6285,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨Z815,Z4428,Z815,Z815⟩,⟨Z1542,(R Z5360 u124 124),Z1542,Z1542⟩,⟨(R u47 Z2407 47),Z6595,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z827 u112 112),Z4452,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1547,Z5371,Z1547,Z1547⟩,⟨(R u57 Z2490 57),Z6713,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨(R u54 Z1110 54),(R Z4728 u124 124),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1712,(R Z5691 u112 112),Z1712,Z1712⟩,⟨(R u54 Z2766 54),Z6944,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u10 Z475 10),Z3880,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1239,(R (R Z4846 u8 8) u124 124),Z1239,Z1239⟩,⟨(R u101 Z1890 101),Z6044,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),Z7375,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z699,Z4208,Z699,Z699⟩,⟨(R u27 Z1402 27),Z5116,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6306,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 (R Z904 u2 2) 18),Z4520,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u27 Z1572 27),Z5439,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2581 116),Z6746,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z326,Z3760,Z326,Z326⟩,⟨Z1158,(R Z4758 u8 8),Z1158,Z1158⟩,⟨Z1787,(R (R Z5847 u112 112) u124 124),Z1787,Z1787⟩,⟨Z2824,Z7053,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z555 91),(R Z3992 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4885 u8 8) u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z1958,Z6070,Z1958,Z1958⟩,⟨(R u57 Z2950 57),Z7633,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 Z733 47),Z4271,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R Z1473 u21 21),(R Z5177 u112 112),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6343,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z990 18),(R Z4580 u124 124),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1620,(R Z5478 u124 124),Z1620,Z1620⟩,⟨(R u116 Z2676 116),Z6820,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z386,Z3818,Z386,Z386⟩,⟨(R u85 Z1188 85),(R Z4786 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5972,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2854,Z7110,Z2854,Z2854⟩⟩,⟨⟨(R u108 Z611 108),(R Z4048 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1362 27),Z4954,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2000 101),Z6130,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7733,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z772 u111 111),Z4324,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1510,Z5239,Z1510,Z1510⟩,⟨(R u110 Z2362 110),Z6488,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3359⟩⟩,⟨⟨⟨Z173,Z3642,Z173,Z173⟩,⟨(R u85 Z1069 85),(R (R Z4664 u112 112) u124 124),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u128 Z1647 128),(R Z5591 u112 112),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z6890,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z402,Z3849,Z402,Z402⟩,⟨(R Z1222 u8 8),(R Z4814 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5997,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2895,Z7299,Z2895,Z2895⟩⟩,⟨⟨(R Z666 u69 69),Z4139,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z5069,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2063 u112 112),Z6236,(R Z2063 u112 112),(R Z2063 u112 112)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z799 u8 8),Z4384,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1531,(R Z5320 u112 112),Z1531,Z1531⟩,⟨(R u47 Z2388 47),Z6537,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4468,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1551,(R Z5401 u112 112),Z1551,Z1551⟩,⟨(R u121 Z2519 121),Z6720,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3694,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u54 (R u18 Z1114 18) 54),(R Z4738 u8 8),(R u54 (R u18 Z1114 18) 54),(R u54 (R u18 Z1114 18) 54)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5736 u112 112),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u54 (R Z2776 u38 38) 54),Z6974,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3884,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1243,(R (R Z4856 u8 8) u124 124),Z1243,Z1243⟩,⟨(R u101 Z1895 101),Z6056,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),Z7426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4228 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1422 91),Z5122,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2170,Z6311,Z2170,Z2170⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3551,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u27 Z941 27),Z4540,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z5443,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),Z6769,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z346,Z3774,Z346,Z346⟩,⟨(R Z1174 u21 21),(R Z4768 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1808,Z5953,Z1808,Z1808⟩,⟨Z2830,Z7059,Z2830,Z2830⟩⟩,⟨⟨Z565,(R Z4008 u8 8),Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4890 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1962 37),Z6094,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2954 57),Z7643,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u47 Z739 47),(R Z4288 u112 112),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1483,Z5202,Z1483,Z1483⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6454,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1001 18),Z4608,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1631 u64 64),(R Z5488 u112 112),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2683 116),Z6830,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z390,Z3825,Z390,Z390⟩,⟨Z1194,(R Z4795 u8 8),Z1194,Z1194⟩,⟨(R u108 Z1846 108),Z5984,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2858,Z7120,Z2858,Z2858⟩⟩,⟨⟨Z634,Z4064,Z634,Z634⟩,⟨(R u27 Z1368 27),Z4964,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2028,Z6134,Z2028,Z2028⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z776 u111 111),Z4340,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1514,Z5243,Z1514,Z1514⟩,⟨(R u110 Z2374 110),Z6500,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3376⟩⟩,⟨⟨⟨Z181,Z3652,Z181,Z181⟩,⟨(R u85 Z1077 85),Z4680,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u128 Z1651 128),Z5626,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 Z2714 37),Z6899,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R Z1226 u8 8),(R Z4822 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z1862 108),Z6021,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 Z2905 128),Z7334,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5076,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2093 121),Z6252,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z804,Z4400,Z804,Z804⟩,⟨Z1535,Z5341,Z1535,Z1535⟩,⟨(R u47 Z2394 47),Z6561,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z884 18),(R Z4488 u112 112),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u27 Z1558 27),Z5417,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,Z6729,Z2537,Z2537⟩⟩,⟨⟨(R Z295 u69 69),Z3713,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),(R Z4747 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1759,(R Z5770 u112 112),Z1759,Z1759⟩,⟨Z2806,Z6984,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z518 27),(R Z3975 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1248,(R Z4862 u8 8),Z1248,Z1248⟩,⟨(R u101 Z1901 101),Z6062,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7436,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4244 u124 124),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1428 91),(R Z5131 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2200 108),Z6315,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z4556,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),Z6781,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3789,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4774 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1815,Z5957,Z1815,Z1815⟩,⟨Z2839,Z7071,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z579 10),(R (R Z4024 u8 8) u112 112),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u18 Z1322 18),Z4905,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6110,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2979 121),Z7658,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z751,(R Z4301 u124 124),Z751,Z751⟩,⟨Z1500,Z5212,Z1500,Z1500⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6458,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3337⟩⟩,⟨⟨⟨Z149,Z3619,Z149,Z149⟩,⟨Z1021,Z4628,Z1021,Z1021⟩,⟨(R u128 Z1636 128),Z5495,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2692 116),Z6840,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z394,Z3833,Z394,Z394⟩,⟨Z1205,(R Z4803 u8 8),Z1205,Z1205⟩,⟨(R u116 Z1850 116),Z5989,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2869,Z7135,Z2869,Z2869⟩⟩,⟨⟨Z643,Z4080,Z643,Z643⟩,⟨(R u27 Z1377 27),(R Z5051 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6139,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z783,Z4353,Z783,Z783⟩,⟨Z1519,Z5276,Z1519,Z1519⟩,⟨(R (R u110 Z2378 110) u112 112),Z6504,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3384⟩⟩,⟨⟨⟨Z189,Z3658,Z189,Z189⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4696,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5634 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6923,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3864,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1230,(R Z4832 u8 8),Z1230,Z1230⟩,⟨(R u37 Z1879 37),Z6030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),Z7344,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4168,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1394,Z5089,Z1394,Z1394⟩,⟨Z2112,Z6261,Z2112,Z2112⟩,(R u54 Z3167 54)⟩,⟨⟨Z809,Z4416,Z809,Z809⟩,⟨Z1539,Z5351,Z1539,Z1539⟩,⟨(R u47 Z2403 47),Z6572,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z894 18),(R Z4503 u124 124),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u27 Z1565 27),Z5435,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u54 Z2558 54),Z6737,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z300,Z3750,Z300,Z300⟩,⟨Z1154,(R Z4753 u8 8),Z1154,Z1154⟩,⟨Z1763,(R Z5787 u124 124),Z1763,Z1763⟩,⟨Z2813,Z6999,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z546 91),(R Z3983 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1252,(R (R Z4876 u8 8) u112 112),Z1252,Z1252⟩,⟨(R u101 Z1935 101),Z6066,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2946,Z7451,Z2946,Z2946⟩⟩,⟨⟨Z726,Z4260,Z726,Z726⟩,⟨Z1457,Z5156,Z1457,Z1457⟩,⟨(R u108 Z2253 108),Z6319,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),Z4572,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1608,Z5467,Z1608,Z1608⟩,⟨Z2632,Z6785,Z2632,Z2632⟩⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨Z1183,(R Z4780 u8 8),Z1183,Z1183⟩,⟨Z1822,Z5966,Z1822,Z1822⟩,⟨Z2849,Z7080,Z2849,Z2849⟩⟩,⟨⟨(R u108 Z600 108),(R Z4036 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1355 u82 82),Z4933,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z1987 101),Z6123,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2998 u124 124),Z7695,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z758,Z4312,Z758,Z758⟩,⟨Z1504,Z5216,Z1504,Z1504⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6463,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3635,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u116 Z1033 116),(R Z4656 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1643,Z5505,Z1643,Z1643⟩,⟨(R (R u116 Z2697 116) u124 124),Z6861,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z398,Z3840,Z398,Z398⟩,⟨Z1212,(R Z4809 u8 8),Z1212,Z1212⟩,⟨(R u116 Z1854 116),Z5993,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2891 116),Z7295,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,⟨(R u91 Z1381 91),Z5063,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2059 u112 112),Z6164,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u57 Z3116 57)⟩,⟨⟨Z790,Z4364,Z790,Z790⟩,⟨Z1525,Z5309,Z1525,Z1525⟩,⟨(R u47 Z2383 47),Z6533,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3390⟩⟩,⟨⟨⟨Z193,Z3665,Z193,Z193⟩,⟨(R u18 Z1106 18),(R Z4712 u124 124),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5656 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u54 Z2757 54),Z6935,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R u10 Z463 10),Z3874,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1234,(R Z4838 u8 8),Z1234,Z1234⟩,⟨(R u37 Z1883 37),Z6040,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2929 57),Z7354,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4184,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1398 27),(R Z5095 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6286,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u128 Z3188 128)⟩,⟨⟨Z817,Z4432,Z817,Z817⟩,⟨Z1543,Z5361,Z1543,Z1543⟩,⟨(R u47 Z2408 47),Z6621,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47825 ok47825)
