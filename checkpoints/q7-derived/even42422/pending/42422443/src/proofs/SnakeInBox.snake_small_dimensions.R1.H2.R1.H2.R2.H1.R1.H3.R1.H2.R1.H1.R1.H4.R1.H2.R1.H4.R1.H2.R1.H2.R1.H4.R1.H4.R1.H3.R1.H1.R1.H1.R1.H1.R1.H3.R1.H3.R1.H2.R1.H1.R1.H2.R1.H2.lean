import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31634 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 4094042157) (lf 9372080988917983051816) (lf 4094042157) (lf 4094042157)) (node (lf 7449731087) (lf 8191147077034557440008) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107241) (lf 8560280145480326545468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927828394254614662) (lf 1966147) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466515) (lf 693629112828510216) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 8191147080333092323342) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956283625)) (node (node (lf 8043618172539877081226) (lf 136350985551916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 12616958003) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 990876586591518746) (lf 141302345474209) (lf 141302345474209)) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 1080956280014962716) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171361) (lf 135805524607056) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789388457) (lf 127555160834096) (lf 132506789388457) (lf 132506789388457)) (lf 3244303))) (node (node (node (lf 729663413244969092) (lf 3195245) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1433647) (lf 1080987067414741036) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1152996279988125704) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 8707863109667572662340) (lf 958515) (lf 958515))) (node (node (lf 14295474329) (lf 1116998270033264704) (lf 14295474329) (lf 14295474329)) (node (lf 1466535) (lf 9529876494) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 999877188910710798) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 12684861595) (lf 125356808634426) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 15972810803) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 10738073632) (lf 1876069) (lf 1876069)) (lf 70926889590849)) (node (node (lf 1335331) (lf 1008916278163537948) (lf 1335331) (lf 1335331)) (node (lf 178127595151426) (lf 1044957171353976926) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846266603) (lf 129755526299716) (lf 16846266603) (lf 16846266603)) (lf 3277089))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 1071961176731410574) (lf 1144024269400817728) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134423) (lf 6493947546356924235790) (lf 14430134423) (lf 14430134423)) (node (lf 1859763) (lf 1153051255569743952) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 98966515908636) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1153019920428040206) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 8781713106670514438158) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792889672121417788)) (node (node (lf 86441664369572614550765582) (lf 16107880534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 1112518862144634928) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 8707709967489032486944) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224686273)) (node (node (lf 15503532199) (lf 7084324435803647606824) (lf 15503532199) (lf 15503532199)) (node (lf 126458200129670) (lf 8707502788712033533960) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104396091621) (lf 130856782774366) (lf 139104396091621) (lf 139104396091621)) (lf 3506487))) (node (node (node (lf 900812294652502150) (lf 10604339230) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 1135039062526099552) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 8707583856803861233678) (lf 6376087579) (lf 6376087579)) (lf 16980549845)) (node (node (lf 101715631349897) (lf 95668786282536) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 1153006175592538138) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329681) (lf 130852219371546) (lf 70925010329681) (lf 70925010329681)) (lf 139104664527037)) (node (node (lf 7010483411371519295630) (lf 6346436649659320827928) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9371810785588751483038) (lf 1112510067393658948) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1908841) (lf 8707854082677108604960) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 57727649128457) (lf 9371783751342576058408) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 8707583853505326350344) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 1044931877553176624) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 59927477755949) (lf 1080962878158569516) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040845519) (lf 8117414143935113560072) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074417) (lf 8781713131959281877052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 109961632899100) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 16577003528) (lf 16443187381) (lf 16443187381)) (node (lf 12839492374438441811996) (lf 7231970431693979353102) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445854497302812360888)) (node (node (lf 51129505521691) (lf 125356003328046) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 655411) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589668512) (lf 1071941381092147226) (lf 140752589668512) (lf 140752589668512)) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 6862963500321660567580) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 140746078945331) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789159081) (lf 107764756545596) (lf 132506789159081) (lf 132506789159081)) (lf 3391763))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 11142328850567662002214) (lf 9150611975841031946284) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 8781641045777941495816) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1044956066809086032) (lf 2056437) (lf 2056437))) (node (node (lf 954848893111255172) (lf 1117015862219309152) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2023615) (lf 1112485874513608718) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 1152999578523009038) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 14832378013) (lf 123158187999296) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472861) (lf 17181335680) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971973) (lf 129753110380576) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002361)) (node (node (lf 6778363939) (lf 9150548916650155622428) (lf 6778363939) (lf 6778363939)) (node (lf 1026937276964864197) (lf 1112519964743286878) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941613) (lf 14898937936) (lf 1941613) (lf 1941613)) (lf 3408175))) (node (node (node (lf 1188972293469052934) (lf 3416479) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 26941189365801) (lf 1135039060378615872) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885333) (lf 8117261024846317568014) (lf 8120885333) (lf 8120885333)) (node (lf 8121131109) (lf 8781650099156684619868) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 16107405340) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 792718200235491354) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 6936696432321592819738) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224768221)) (node (node (lf 122606352326811) (lf 139653010145376) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 1112496872717058108) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611204) (lf 8191237162221244547104) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 141303956119745)) (node (node (lf 15503581351) (lf 9150359772062875484200) (lf 15503581351) (lf 15503581351)) (node (lf 15638012041) (lf 84671522357256) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 140753327095916) (lf 139104127590605) (lf 139104127590605)) (lf 3440955))) (node (node (node (lf 2195484) (lf 11543863340) (lf 2195484) (lf 2195484)) (node (lf 1080961229026328744) (lf 1117024664285020260) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832853147) (lf 103363622961166) (lf 14832853147) (lf 14832853147)) (lf 16443416757)) (node (node (lf 50031738724379) (lf 125355600674856) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 792721498770374688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 8191147086930162090010) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131196)) (node (node (lf 8191210140627843072142) (lf 9150359763266782461976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221944865) (lf 1062957276212330564) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500738601) (lf 8707863089876363362336) (lf 66527500738601) (lf 66527500738601)) (lf 3178761)) (node (node (lf 128104447402121) (lf 9371810772940340330536) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925259) (lf 103363220307976) (lf 1925259) (lf 1925259)) (node (lf 132507192090799) (lf 8560280138883256778800) (lf 132507192090799) (lf 132507192090799)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 9297996777246626889772) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 882780299124572168) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347121) (lf 1062957271447371844) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1728659) (lf 1144001176099864606) (lf 1728659) (lf 1728659)) (node (lf 417815) (lf 98415418146824) (lf 417815) (lf 417815)) (node (lf 139103322218709) (lf 882783597659455502) (lf 139103322218709) (lf 139103322218709)) (lf 2056315)) (node (node (lf 4093911069) (lf 102266661453876) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899919687724) (lf 14764703795) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7181492323) (lf 8707854079378573721626) (lf 7181492323) (lf 7181492323)) (lf 9445881518900173848766)) (node (node (lf 123708011454621) (lf 9297933718055750565916) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 999920069864292403) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9150666052579047833768) (lf 127555966140476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 1080980470479093806) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 8781650052977196253192) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 1044957166320730192) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273092) (lf 139654083993726) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 9076653869361316282518) (lf 1112496869630050318) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451359) (lf 8781641049076476379150) (lf 69825364451359) (lf 69825364451359)) (lf 68727732019261)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 96762392371248) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304280644) (lf 792721500716531744) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358969585)) (node (node (lf 1315079681447624738) (lf 1135039057962696732) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 1026937276964839556) (lf 5903597689503081414664) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1639378441399517228) (lf 17180917840) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211569))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381430828) (lf 1117015866312949856) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8120885273) (lf 9445426598155821203470) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 9445795936206219739228) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 94568603549726) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 84667764465690) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (lf 139105067049149)) (node (node (lf 122606352326799) (lf 16913399932) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 1112510066856788028) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 990879885126402080) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770506747171569856)) (node (node (lf 3288670247) (lf 8264952085320225423400) (lf 3288670247) (lf 3288670247)) (node (lf 876623) (lf 8707556831907562078216) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 882802289357127728) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3350935))) (node (node (node (lf 1171471) (lf 12886040640) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1144050660901109880) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 122055320911886) (lf 14698569883) (lf 14698569883)) (lf 974951)) (node (node (lf 10404369013426501156891) (lf 95669054717996) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 135800424103968) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 7231970438291049119770) (lf 70925010313249) (lf 70925010313249)) (lf 9445872510601273245884)) (node (node (lf 35736342749213) (lf 9150539907251877609496) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 135804450734160) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835916005) (lf 8781695102167609573408) (lf 136904835916005) (lf 136904835916005)) (lf 3178765)) (node (node (lf 128105521160329) (lf 9150593959243499175976) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611405) (lf 122054918258696) (lf 15906611405) (lf 15906611405)) (node (lf 131407411994799) (lf 8707863098672456384560) (lf 131407411994799) (lf 131407411994799)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 15839133869) (lf 7896161321232462676012) (lf 15839133869) (lf 15839133869)) (node (lf 22549364817) (lf 999873890375827464) (lf 22549364817) (lf 22549364817)) (node (lf 1153054011731837104) (lf 8560280149878373056580) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147990675) (lf 1134999473396146216) (lf 12147990675) (lf 12147990675)) (node (lf 1515687) (lf 1112516660436992008) (lf 1515687) (lf 1515687)) (node (lf 139103053717709) (lf 8707745986390446866446) (lf 139103053717709) (lf 139103053717709)) (lf 17114833147)) (node (node (lf 10478164998020239958042) (lf 138550545711156) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399665325) (lf 15570108467) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 9445795899922336022554) (lf 15772475619) (lf 15772475619)) (lf 70927023841345)) (node (node (lf 8265006124671624773784) (lf 7084387479601361141788) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 565315) (lf 1062970470351863900) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 13153992772) (lf 8255299691) (lf 8255299691)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 1080966177230372916) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 8781713103371979554824) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 1062977062656868432) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 16107372568) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 999897533097164814) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 8781650056275731136526) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 68726792364093)) (node (node (lf 52228882915343) (lf 16913072252) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 1112510066051481648) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 8707655924293503942688) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751857)) (node (node (lf 3154452519) (lf 9371954882630858309662) (lf 3154452519) (lf 3154452519)) (node (lf 15503908999) (lf 7231763262812585050120) (lf 15503908999) (lf 15503908999)) (node (lf 132507057873069) (lf 130856648556636) (lf 132507057873069) (lf 132507057873069)) (lf 3359031))) (node (node (node (lf 756688309476966532) (lf 3277185) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 9150548947436481200212) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967193) (lf 7231844330904412749838) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 8781713150650979549278) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 136350046027806) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751533025091634) (lf 990890334647713818) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051105) (lf 120956614574106) (lf 53332690051105) (lf 53332690051105)) (lf 141304224653533)) (node (node (lf 105014032031887) (lf 139654889193596) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1071960077420576828) (lf 17114325179) (lf 17114325179)) (node (lf 15638257831) (lf 1071944679627030560) (lf 15638257831) (lf 15638257831)) (lf 3162371)) (node (node (lf 3288670217) (lf 7084387486198430908456) (lf 3288670217) (lf 3288670217)) (node (lf 1794253) (lf 6936696422425988169736) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 8707746005082144538672) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 1216014783430647814) (lf 15033524320) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417811) (lf 2023475) (lf 417811) (lf 417811)) (node (lf 53332555816989) (lf 140747018862606) (lf 53332555816989) (lf 53332555816989)) (lf 2023655)) (node (node (lf 120407194837147) (lf 13423181868) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 1071944680231256096) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010214945) (lf 882790194729222170) (lf 70925010214945) (lf 70925010214945)) (lf 115457138711704186634616894)) (node (node (lf 53330676293663) (lf 6346436651858344083484) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 135805256138832) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404841) (lf 107763951239216) (lf 132506789404841) (lf 132506789404841)) (lf 3293453)) (node (node (lf 1044936279962468488) (lf 1080990365681238056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449747535) (lf 140746616209416) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 8781713125362212110384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342673))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 401453) (lf 1080959579623637036) (lf 401453) (lf 401453)) (node (lf 1827023) (lf 8560081958509419560968) (lf 1827023) (lf 1827023)) (node (lf 141303419363565) (lf 8707854098070271393852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 927837190347636870) (lf 16644137080) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 806229004821676040) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 8560081961807954444302) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 136905641238713)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 12617932860) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 999883785980477466) (lf 140752589668572) (lf 140752589668572)) (lf 141304358887615)) (node (node (lf 10625756950164884652056) (lf 9150341751067296202780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 130849266335795) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835899561) (lf 129754184122416) (lf 136904835899561) (lf 136904835899561)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 26941189316623) (lf 9150593961442522431532) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 8191345235418162102280) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 8781650085962545086532) (lf 1007667) (lf 1007667))) (node (node (lf 12147957893) (lf 1144019867797536832) (lf 12147957893) (lf 12147957893)) (node (lf 1466519) (lf 12013649934) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 1044913185855504398) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 14832345243) (lf 16107651130) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472885) (lf 15973376110) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430972003) (lf 120957017227296) (lf 59930430972003) (lf 59930430972003)) (lf 70926889394241)) (node (node (lf 15235080355) (lf 131954818383900) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 1112516666208354398) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943843) (lf 130855037943876) (lf 16040943843) (lf 16040943843)) (lf 3326241))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715618958) (lf 1080987068756918336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038103) (lf 6936669404126758780942) (lf 14967038103) (lf 14967038103)) (node (lf 1728691) (lf 1153052355081388112) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 720660606197432346) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 9445795893325266255886) (lf 122610245099679) (lf 122610245099679)) (lf 114852565098911132447113276)) (node (node (lf 88521357615255) (lf 16107962464) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 1071953475719815216) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070778040516) (lf 8781496943784004911136) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 141304224555201)) (node (node (lf 11745419427) (lf 8412490009113151242280) (lf 11745419427) (lf 11745419427)) (node (lf 126458200178822) (lf 8781289765007005958152) (lf 126458200178822) (lf 126458200178822)) (node (lf 132507057823917) (lf 129757942218856) (lf 132507057823917) (lf 132507057823917)) (lf 3522871))) (node (node (node (lf 900812294652502148) (lf 10603749406) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 1144046261780856928) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967087323) (lf 8781370833098833657870) (lf 14967087323) (lf 14967087323)) (lf 16980549813)) (node (node (lf 828750302635278472) (lf 102265856147496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 10737836064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332689952801) (lf 7231916395095520575514) (lf 53332689952801) (lf 53332689952801)) (lf 139104664395965)) (node (node (lf 8191075032088930599054) (lf 7822194189957278826520) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 999906881429028932) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 8781641058972081029152) (lf 66527500755045) (lf 66527500755045)) (lf 3326211)) (node (node (lf 57728185999369) (lf 8265006128515753967656) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695883) (lf 8781370829800298774536) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 1062946276331094064) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260741)))) (node (node (node (node (lf 1161964990027153414) (lf 3318163) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 7315267629) (lf 9297969755648862617644) (lf 7315267629) (lf 7315267629)) (node (lf 14966972559) (lf 8560136001704948105224) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363505) (lf 990899676335702084) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10109185075051814371347) (lf 1008892084880957468) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1098981675520925874) (lf 806241099449761800) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890978005) (lf 8117414147233648443406) (lf 123709890978005) (lf 123709890978005)) (lf 1153058410315284664)) (node (node (lf 4093878299) (lf 16107552814) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 1466448) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589652128) (lf 1153006175592775706) (lf 140752589652128) (lf 140752589652128)) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695649) (lf 140749501890640) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835670185) (lf 12617121852) (lf 136904835670185) (lf 136904835670185)) (lf 3490067))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1117024660526923820) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820741) (lf 9445723832432693313544) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 1062970465587003472) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273106) (lf 1144037459983581280) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1368215) (lf 846775145766289422) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 8191345238716696985614) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 121508719763613) (lf 16107700288) (lf 121508719763613) (lf 121508719763613)) (node (lf 103915996946589) (lf 846773490995847216) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315726437) (lf 130852622024736) (lf 7315726437) (lf 7315726437)) (lf 141304359002353)) (node (node (lf 6778363945) (lf 1080987066340999196) (lf 6778363945) (lf 6778363945)) (node (lf 954875284611965060) (lf 1153049056546455603) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792429613) (lf 15570108496) (lf 68726792429613) (lf 68726792429613)) (lf 3440943))) (node (node (node (lf 145137145552902) (lf 3441021) (lf 145137145552902) (lf 145137145552902)) (node (lf 35737416622121) (lf 1144046259633373248) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 8191048001141289992206) (lf 5839167513) (lf 5839167513)) (node (lf 8121131093) (lf 9445732885811436437596) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 136349911810076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 846761396367941658) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 720660608143589402) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224768189)) (node (node (lf 88521357582479) (lf 16107995236) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 990895278289027123) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455)) (lf 141303419248833)) (node (node (lf 15503515783) (lf 9371720700947792756776) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 6936669400828223897608) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 140753461313646) (lf 139104127590573) (lf 139104127590573)) (lf 3522875))) (node (node (node (lf 2195500) (lf 11678081070) (lf 2195500) (lf 2195500)) (node (lf 1080969475564880044) (lf 1144046262049292388) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070931) (lf 107761669537806) (lf 14967070931) (lf 14967070931)) (lf 9298276040562678857908)) (node (node (lf 50029859659795) (lf 16107503656) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548349) (lf 1112485875721568288) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 8560081968405024210970) (lf 6510321697) (lf 6510321697)) (lf 9445872513900345000124)) (node (node (lf 8191210140077751713934) (lf 1117002668952191000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567473) (lf 1071964475467087940) (lf 70922862567473) (lf 70922862567473)) (node (lf 1621361843598311524) (lf 8781650066171335786528) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211529)) (node (node (lf 101716705222793) (lf 1008916278968844328) (lf 101716705222793) (lf 101716705222793)) (node (lf 1053962173398220938) (lf 107761266884616) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 1080969475228434476) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549241934) (lf 8191237149027105013768) (lf 22549241934) (lf 22549241934)) (node (lf 141303419314353) (lf 1071964470836330564) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403111059) (lf 774711504212951080) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 135798813491208) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 8117450176030667472910) (lf 123709890928797) (lf 123709890928797)) (lf 8523849851)) (node (node (lf 6241394717) (lf 105565196386356) (lf 6241394717) (lf 6241394717)) (node (lf 95509714816837451367415836) (lf 14765416540) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023779) (lf 8560289133987883630618) (lf 15504023779) (lf 15504023779)) (lf 9408965512754617893054)) (node (node (lf 123708011454617) (lf 6862999529118679597084) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 999920075568562268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9150666052578913616040) (lf 129754989428796) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 1080987067548958766) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 9445732839631948070920) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023651) (lf 1062971565098647632) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1144050654123114616) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 98415820800014) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186958) (lf 9445723835731228196878) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492573)) (node (node (lf 18144022454287) (lf 15034024032) (lf 18144022454287) (lf 18144022454287)) (node (lf 7084401006900703232156) (lf 135801497845808) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 8117360113933724549152) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904033)) (node (node (lf 1315106069726691362) (lf 9298275991627431346204) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 15503843529) (lf 78074452492296) (lf 15503843529) (lf 15503843529)) (node (lf 13429788191944845590572) (lf 122060555403356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309873))) (node (node (node (lf 92919001325701) (lf 3408255) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369129474381414440) (lf 1144037464077221984) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120967253) (lf 87970459942926) (lf 8120967253) (lf 8120967253)) (node (lf 7852564565) (lf 8707908159957497610334) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410057) (lf 105563719991326) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 98416626106394) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 103364428267546) (lf 6510338141) (lf 6510338141)) (lf 141304224719085)) (node (node (lf 122608365609119) (lf 17047617662) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 999902477677985843) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 999887084515360800) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506746634698944)) (node (node (lf 2751782921) (lf 9150395800859894513704) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 8781343808202534502408) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 8117450194722365145136) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375425))) (node (node (node (lf 43432789794823) (lf 1638539) (lf 43432789794823) (lf 43432789794823)) (node (lf 434227) (lf 1144052859924365436) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 127552879132686) (lf 16846119067) (lf 16846119067)) (lf 974935)) (node (node (lf 10404369013426366930962) (lf 98967589650476) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 990879885126164512) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 8117414153830718210074) (lf 8657838161) (lf 8657838161)) (lf 2089087)) (node (node (lf 53328528793629) (lf 8265105198911463276568) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241712) (lf 122052099571763) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659657) (lf 9445777888822361391136) (lf 128108608659657) (lf 128108608659657)) (lf 3195149)) (node (node (lf 828759099802173576) (lf 9298167911833444024360) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129757137707204) (lf 127552476479496) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203773452463) (lf 8781650074967428808752) (lf 140203773452463) (lf 140203773452463)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 129754989985965) (lf 8265096202707324796972) (lf 129754989985965) (lf 129754989985965)) (node (lf 5704933395) (lf 1044909887320621064) (lf 5704933395) (lf 5704933395)) (node (lf 1153054011731804336) (lf 8781641078763290329156) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295474323) (lf 131952939196460) (lf 14295474323) (lf 14295474323)) (node (lf 1515671) (lf 1071955126732570632) (lf 1515671) (lf 1515671)) (node (lf 121510330736797) (lf 8781532962685419290638) (lf 121510330736797) (lf 121510330736797)) (lf 16980599019)) (node (node (lf 10805813403) (lf 105565599039546) (lf 10805813403) (lf 10805813403)) (node (lf 139100906021045) (lf 15570722920) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 96767761055776) (lf 15504007331) (lf 15504007331)) (lf 70927023808609)) (node (node (lf 1008911880453079196) (lf 8264979100320919928860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 1071977664975962163) (lf 1613893) (lf 1613893)) (node (lf 13355992209000642732130) (lf 120959433146436) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3178785))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 855780697969049742) (lf 9298023803242437673012) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269653364932) (lf 9445795890026731372552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 1071984262045827152) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 136349643374616) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1044933529370951694) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 9445732842930482954254) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419804)) (node (node (lf 52228882882575) (lf 17047289982) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298010295745849426076) (lf 999895880608145456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132933) (lf 8781442900588476366880) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751841)) (node (node (lf 11342766243) (lf 6420241649148895789096) (lf 11342766243) (lf 11342766243)) (node (lf 126458200178888) (lf 8117206978352254140424) (lf 126458200178888) (lf 126458200178888)) (node (lf 139104127639781) (lf 140752253354076) (lf 139104127639781) (lf 139104127639781)) (lf 3408183))) (node (node (node (lf 900803497552822404) (lf 10201686040) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030849705) (lf 9150593983432754987092) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 8117288046444081840142) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 9445795937305731367006) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780617) (lf 138549069316126) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 999883785980239898) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 122056126218266) (lf 6510338129) (lf 6510338129)) (lf 141304224653501)) (node (node (lf 122606218076303) (lf 6346382606463792283672) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 107764152664132) (lf 12819226783) (lf 12819226783)) (node (lf 16040911075) (lf 1153009474127659040) (lf 16040911075) (lf 16040911075)) (lf 3195139)) (node (node (lf 7046832169) (lf 8264979106917989695528) (lf 7046832169) (lf 7046832169)) (node (lf 1925325) (lf 720650712538939400) (lf 1925325) (lf 1925325)) (node (lf 69826438324271) (lf 8781532981377116962864) (lf 69826438324271) (lf 69826438324271)) (lf 3547567))) (node (node (node (lf 1216014783430770703) (lf 15033172035) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 135804450734131) (lf 1482931) (lf 1482931)) (node (lf 68725987057749) (lf 7231916388498450808846) (lf 68725987057749) (lf 68725987057749)) (lf 2023639)) (node (node (lf 6862900449933387776138) (lf 123156845821996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 1153009474127421472) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490653) (lf 8117450182627737239578) (lf 141302345490653) (lf 141302345490653)) (lf 115457138711704186097745982)) (node (node (lf 35736342732825) (lf 6641584557038233780252) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 129749620490291) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915977) (lf 11811815472) (lf 136904835915977) (lf 136904835915977)) (lf 3326221)) (node (node (lf 8560118009301034123400) (lf 1117024660258488360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465167) (lf 7231916385199915925512) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762365821102) (lf 8117450201319434911804) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178845))))) (node (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 7315267629) (lf 6862999537914772619308) (lf 7315267629) (lf 7315267629)) (node (lf 1958095) (lf 8707655911099364409352) (lf 1958095) (lf 1958095)) (node (lf 132507192107185) (lf 8781641074365243818044) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927837191354310794) (lf 16912572540) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363716799950966136882) (lf 9127223304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441861148) (lf 8707655914397899292686) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956185273)) (node (node (lf 2214830107) (lf 98967723868206) (lf 2214830107) (lf 2214830107)) (node (lf 35738221912093) (lf 13154803780) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709958095008) (lf 1044919782925271066) (lf 123709958095008) (lf 123709958095008)) (lf 141304358756543)) (node (node (lf 10625756967207516225564) (lf 9297915703657241051164) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728433) (lf 130853897093200) (lf 141300197728433) (lf 141300197728433)) (node (lf 136905372803273) (lf 130853695766576) (lf 136905372803273) (lf 136905372803273)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 8486529189186280128556) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569875) (lf 8560280116893024223240) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 9445795923012080205892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670937) (lf 16107765899) (lf 14295670937) (lf 14295670937)) (node (lf 1564839) (lf 16577052686) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 1062927584633421838) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 121508719730843) (lf 138550948364346) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 15972884590) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258211) (lf 122056528871456) (lf 7047258211) (lf 7047258211)) (lf 70926620958785)) (node (node (lf 124256760676515) (lf 1144024266984898588) (lf 124256760676515) (lf 124256760676515)) (node (lf 125908377215173) (lf 1071978764487606323) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 140750642741316) (lf 16846282987) (lf 16846282987)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 1071961176664227982) (lf 9371954901322555981888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 7231817309306648477710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 8560289170271767347292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 105563585773596) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 10335182874) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 9445804900524521013262) (lf 140202699612319) (lf 140202699612319)) (lf 114852675792886373586534460)) (node (node (lf 88521357615247) (lf 136354475212896) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 1153018270220443696) (lf 4362592287) (lf 4362592287)) (node (lf 1099005867797004484) (lf 882793493264105504) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 141303956250849)) (node (node (lf 15503515811) (lf 8486276985408123666472) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 9445372551661757775880) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091597) (lf 130857453863016) (lf 139104396091597) (lf 139104396091597)) (lf 3359035))) (node (node (node (lf 1171595) (lf 11275427880) (lf 1171595) (lf 1171595)) (node (lf 864788446912544936) (lf 9372063005305799114848) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 9445453619753585475598) (lf 14832853203) (lf 14832853203)) (lf 16443547861)) (node (node (lf 1269787) (lf 13423149096) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 12013797408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329633) (lf 792718202181648410) (lf 70925010329633) (lf 70925010329633)) (lf 139104127525053)) (node (node (lf 8191210140627843104918) (lf 7895981166252251250712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 1112511166905303108) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498665) (lf 9445723845626832846880) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 97318121824393) (lf 9150449844055423057960) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 9445453616455050592264) (lf 1925339) (lf 1925339)) (node (lf 13503584176538181550126) (lf 1071953475720052784) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 499757) (lf 7084387488397454164012) (lf 499757) (lf 499757)) (node (lf 16040714383) (lf 8707709954294892953608) (lf 16040714383) (lf 16040714383)) (node (lf 141303419347177) (lf 999906875724660804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237139) (lf 1116979578335592478) (lf 1237139) (lf 1237139)) (node (lf 466983) (lf 846775145363636232) (lf 466983) (lf 466983)) (node (lf 139103322218715) (lf 8560136005003482988558) (lf 139103322218715) (lf 139103322218715)) (lf 1121531563521933496)) (node (node (lf 6241361947) (lf 136351119769646) (lf 6241361947) (lf 6241361947)) (node (lf 68723570745373) (lf 974928) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 8191345245313766752282) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106302)) (node (node (lf 106113677910169) (lf 8264916049926136627228) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 140746079264848) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052579048063144) (lf 120958896275516) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162395))) (node (node (node (lf 1543577607) (lf 3260783) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 1135039059036438572) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 8560289124092278980616) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 1071977664975962192) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250788484) (lf 136355549110392) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023591) (lf 1112492471583473678) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 8560280120191559106574) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 14832607389) (lf 136352327729216) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 882803945067020336) (lf 139100905971885) (lf 139100905971885)) (node (lf 7047258181) (lf 140748226822176) (lf 7047258181) (lf 7047258181)) (lf 141304359002337)) (node (node (lf 6778429481) (lf 9371954881531346681884) (lf 6778429481) (lf 6778429481)) (node (lf 1026932878649892996) (lf 1153049059969204328) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1639378441399517284) (lf 15838576720) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506479))) (node (node (node (lf 145138219294726) (lf 3539325) (lf 145138219294726) (lf 145138219294726)) (node (lf 11215908654132681343016) (lf 1008922878186094676) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967255) (lf 8559982882616152113166) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 8707908158857985982556) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 138548935098396) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 846775146571595802) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 8117288053041151606810) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139105067180253)) (node (node (lf 122606352326807) (lf 136354743648356) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 990895284127760444) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 8707745996286051516448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171700960)) (node (node (lf 8486285992611741450374) (lf 6862999535715749363752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839309448) (lf 693629114774667272) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007368016167116) (lf 7231970450385677025328) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277117))) (node (node (node (lf 17985536028) (lf 12080734260) (lf 17985536028) (lf 17985536028)) (node (lf 1080969475564880040) (lf 1117024664419237990) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846151899) (lf 9530114062) (lf 16846151899) (lf 16846151899)) (lf 991351)) (node (node (lf 10404224882845128286226) (lf 136350717116456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 846764694902824992) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 8707655920994969059354) (lf 70925010313297) (lf 70925010313297)) (lf 9445872513899808129212)) (node (node (lf 1318945) (lf 7896161310237346398232) (lf 1318945) (lf 1318945)) (node (lf 70922862567457) (lf 1153029268759904324) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843598311464) (lf 9445732852826087604256) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3227913)) (node (node (lf 128105521225897) (lf 1026930677478359080) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738501) (lf 9127460872) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 12617908397) (lf 9298023798844391161900) (lf 12617908397) (lf 12617908397)) (node (lf 184724396580942) (lf 9445615746041636225032) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837160) (lf 1153029265336959044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 864783491928686632) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 990866690986631176) (lf 1515699) (lf 1515699)) (node (lf 139103322218701) (lf 8191237152325639897102) (lf 139103322218701) (lf 139103322218701)) (lf 8389615675)) (node (node (lf 51131384602653) (lf 13423247412) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 14898937907) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 9445777885523826507802) (lf 15772459235) (lf 15772459235)) (lf 2105473)) (node (node (lf 864779649745649816) (lf 7084360458003596869660) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933327044768) (lf 999920071542030428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925227) (lf 130854501072956) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 1135039059170656302) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804037) (lf 8707908112678497615880) (lf 14832804037) (lf 14832804037)) (node (lf 2023635) (lf 1071978764487606352) (lf 2023635) (lf 2023635))) (node (node (lf 1677910023) (lf 94568200896536) (lf 1677910023) (lf 1677910023)) (node (lf 3825639449) (lf 990890333842407438) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 8560289127390813863950) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889492541)) (node (node (lf 52229017165851) (lf 15302459492) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 990888681219186736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 8191147090228696973344) (lf 128108474425541) (lf 128108474425541)) (lf 141304358904001)) (node (node (lf 1315106070263562274) (lf 6346436652957855711262) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 15503909065) (lf 6493893499862860808200) (lf 15503909065) (lf 15503909065)) (node (lf 1639378441399468076) (lf 127558113624156) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3391797))) (node (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318524526761) (lf 136355549610104) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510256153) (lf 6493974567954688507918) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 8781695136252470034526) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 123155906297886) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 135800021450778) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 107762474844186) (lf 53332690051153) (lf 53332690051153)) (lf 141304224719069)) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1062952878165819452) (lf 12819325103) (lf 12819325103)) (node (lf 15638257891) (lf 1044923081460154400) (lf 15638257891) (lf 15638257891)) (lf 9482770504547611443392)) (node (node (lf 57727112241161) (lf 9297969753449839362088) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246157188972610) (lf 9445426594857286320136) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298226494919463764140) (lf 8191237171017337569328) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408193))) (node (node (node (lf 1215997190170861574) (lf 14228217940) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 483379) (lf 135800021213210) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 129751902421006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2040055)) (node (node (lf 87421711769747) (lf 102266124582956) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504365) (lf 1112510064977739808) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 8707709964190497603610) (lf 6510223393) (lf 6510223393)) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 9150548914451132366872) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241696) (lf 122057803939920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608659625) (lf 9445804910420125663264) (lf 128108608659625) (lf 128108608659625)) (lf 3244301)) (node (node (lf 1044936280432255142) (lf 9371954888128416448552) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 8707908134668730171440) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260753)))) (node (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 15839232173) (lf 9150539918246993887276) (lf 15839232173) (lf 15839232173)) (node (lf 14430150867) (lf 1062924286098538504) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011597586608) (lf 9445723865418042146884) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295670931) (lf 1008911878976176192) (lf 14295670931) (lf 14295670931)) (node (lf 2023609) (lf 1153019920025387016) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 9445615749340171108366) (lf 139103053717661) (lf 139103053717661)) (lf 16980599003)) (node (node (lf 103914654638235) (lf 13423296570) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 16577790056) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 103364830920736) (lf 15772442787) (lf 15772442787)) (lf 70927023808577)) (node (node (lf 1008911880453079192) (lf 1080966175619760156) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221260487139394) (lf 1071977669606621276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 122058944790596) (lf 16040960235) (lf 16040960235)) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 1080969476167958586) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9445804897225986129928) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1153049056546455632) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 92369446043676) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 1112516660839645198) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 8707908115977032499214) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672658419772)) (node (node (lf 52231030431759) (lf 125358553464916) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808193998979228) (lf 1112511165563125808) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644037) (lf 7231970441589584003104) (lf 134705812644037) (lf 134705812644037)) (lf 141304224751809)) (node (node (lf 11745435815) (lf 6641602578033813061672) (lf 11745435815) (lf 11745435815)) (node (lf 117661570236550) (lf 8190993954647226564616) (lf 117661570236550) (lf 117661570236550)) (node (lf 130307900350637) (lf 127558247841886) (lf 130307900350637) (lf 130307900350637)) (lf 3424567))) (node (node (node (lf 900812293645844612) (lf 10470121500) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607919) (lf 9150593984532266614870) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376104027) (lf 8191075022739054264334) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 9445804944504986124382) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 139648580960286) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1062947928685772826) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838175) (lf 127553684439066) (lf 8657838175) (lf 8657838175)) (lf 141304224522429)) (node (node (lf 122606218043535) (lf 1080949682676662296) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 135802840023108) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 8191345248612301635616) (lf 16040911015) (lf 16040911015)) (lf 3227907)) (node (node (lf 3825541129) (lf 9150422822457658785832) (lf 3825541129) (lf 3825541129)) (node (lf 1679499) (lf 8117288043145546956808) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 990888681219424304) (lf 69826438291503) (lf 69826438291503)) (lf 3178821))) (node (node (node (lf 96217938911367) (lf 15301959780) (lf 96217938911367) (lf 96217938911367)) (node (lf 1532083) (lf 806222407751811080) (lf 1532083) (lf 1532083)) (node (lf 53332555767837) (lf 792711605111881742) (lf 53332555767837) (lf 53332555767837)) (lf 8658034793)) (node (node (lf 8043492070650799079562) (lf 125355869110316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 11811577904) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212065) (lf 8560172040397571784730) (lf 123710025212065) (lf 123710025212065)) (lf 141304358985967)) (node (node (lf 53328528777241) (lf 6862945485923151052828) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 129754385449040) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608430249) (lf 120958090969136) (lf 128108608430249) (lf 128108608430249)) (lf 3162383)) (node (node (lf 1044936280432255112) (lf 9298275998224501112872) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449862223) (lf 792708306576998408) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 8560172059089269456956) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3195229))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 4094042157) (lf 7084360466799689891884) (lf 4094042157) (lf 4094042157)) (node (lf 1695887) (lf 7231970428395444469768) (lf 1695887) (lf 1695887)) (node (lf 141303419363561) (lf 8707863105269526151228) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842271574514024582) (lf 17046790270) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685090997) (lf 12013600776) (lf 12685090997) (lf 12685090997)) (node (lf 12839492372788973043740) (lf 8781442890692871716878) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153058410315284712)) (node (node (lf 33537319477275) (lf 123156980039726) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 16577495108) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 1062934181703188506) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 140204578824415)) (node (node (lf 10625756967207516209176) (lf 6641602571436743295004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 135805658841168) (lf 141300197728417) (lf 141300197728417)) (node (lf 136905372803241) (lf 140749300564016) (lf 136905372803241) (lf 136905372803241)) (lf 3358995))) (node (node (node (lf 1613957) (lf 3309933) (lf 1613957) (lf 1613957)) (node (lf 61027123585039) (lf 1080989266438029356) (lf 61027123585039) (lf 61027123585039)) (node (lf 981902380739747986) (lf 8707854069482969071624) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023669) (lf 999920069864292432) (lf 2023669) (lf 2023669))) (node (node (lf 810733705035399300) (lf 131956428505155) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564823) (lf 792711603165724686) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 1071934784022380558) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 12684894365) (lf 13423345728) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472877) (lf 17180917811) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806341) (lf 127554087092256) (lf 6778806341) (lf 6778806341)) (lf 14167680481138641207360)) (node (node (lf 6778331171) (lf 1080981568782778396) (lf 6778331171) (lf 6778331171)) (node (lf 125907571875973) (lf 1071978769118249054) (lf 125907571875973) (lf 125907571875973)) (node (lf 1126030764565946594) (lf 14764703824) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1117024661869101120) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 693632413309550606) (lf 6510272597) (lf 6510272597)) (node (lf 8389599349) (lf 8707863122861712195676) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 123155772080156) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 12013748250) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 87971265249306) (lf 140202699579551) (lf 140202699579551)) (lf 141304224768237)) (node (node (lf 105014166282395) (lf 138553498501216) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 882808893070671932) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 8117450185926272122912) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956250817)) (node (node (lf 11745419399) (lf 1080958479843557416) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 5903651732698609958920) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 130857722298476) (lf 139104396091565) (lf 139104396091565)) (lf 3391803))) (node (node (node (lf 1269899) (lf 11274838056) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320616) (lf 1080990369707769956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 96766553096206) (lf 16846135515) (lf 16846135515)) (lf 16443547829)) (node (node (lf 17044376608787) (lf 123156577386536) (lf 17044376608787) (lf 17044376608787)) (node (lf 1126003273486450842) (lf 16577200160) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321745) (lf 8117360110635189665818) (lf 6510321745) (lf 6510321745)) (lf 9445872513900345131228)) (node (node (lf 8191210140627843104910) (lf 8264916047727113371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862583857) (lf 1044942877702815812) (lf 70922862583857) (lf 70922862583857)) (node (lf 66527500754985) (lf 8560289137286418513952) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 128104984289447) (lf 9298023796645367906344) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794187) (lf 96766150443016) (lf 1794187) (lf 1794187)) (node (lf 132507192090855) (lf 8191345257408394657840) (lf 132507192090855) (lf 132507192090855)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 892973) (lf 1080966176693501996) (lf 892973) (lf 892973)) (node (lf 184724396580942) (lf 8781496930589865377800) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057856689) (lf 1044942872669454404) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 1134993976845107230) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 882803942382665736) (lf 516147) (lf 516147)) (node (lf 139103053766813) (lf 8707709957593427836942) (lf 139103053766813) (lf 139103053766813)) (lf 1153058410315186360)) (node (node (lf 51131384569883) (lf 138550143057966) (lf 51131384569883) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 2023504) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181475939) (lf 8560280126788628873242) (lf 7181475939) (lf 7181475939)) (lf 9445881521099733975230)) (node (node (lf 123705863954585) (lf 1080958479038251036) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 140754065293392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8855486620552901755048) (lf 122058407919676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195163))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 1144046258291195948) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804051) (lf 8707863076682223829000) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 1153042459476590672) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519223940) (lf 138554572365948) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023575) (lf 882803942785318926) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 8707854072781503954958) (lf 69825498701855) (lf 69825498701855)) (lf 70926889607261)) (node (node (lf 990895282853224602) (lf 138551351017536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971869) (lf 1112496871911751728) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 7231916398394055458848) (lf 7315693637) (lf 7315693637)) (lf 141304359002305)) (node (node (lf 6778429485) (lf 1117024659453181980) (lf 6778429485) (lf 6778429485)) (node (lf 1026937276696404100) (lf 5682236760618164142088) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1639370194860933164) (lf 15972810832) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522863))) (node (node (node (lf 145138219417609) (lf 3359103) (lf 145138219417609) (lf 145138219417609)) (node (lf 1369121227842879528) (lf 131956429357152) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510272537) (lf 8781343811501069385742) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 8781713149551467921500) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 139648446742556) (lf 1677910025) (lf 1677910025)) (node (lf 16711688377) (lf 882803943590625306) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 8560009910810986151962) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180221)) (node (node (lf 105014166282383) (lf 16644964472) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 990895280101228604) (lf 12953575611) (lf 12953575611)) (node (lf 13208400238713586335782) (lf 8781532972581023940640) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 9482770506747171700928)) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 8117261021547782684680) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 8707709976285125509168) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309885))) (node (node (node (lf 17985536028) (lf 12483387450) (lf 17985536028) (lf 17985536028)) (node (lf 1080969475564863656) (lf 1135043461646352504) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070875) (lf 120955809267726) (lf 14967070875) (lf 14967070875)) (lf 1040503)) (node (node (lf 10404368998033204142098) (lf 138549740404776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 87966299349024) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 8781442897289941483546) (lf 53332555735073) (lf 53332555735073)) (lf 9335178535360133824700)) (node (node (lf 18144022470681) (lf 8265096191712208519192) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862534705) (lf 120952453726259) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621361843598295080) (lf 8707908125872637149216) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3326217)) (node (node (lf 128104984289417) (lf 131954818482216) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480325) (lf 120955406614536) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 8560289146082511536176) (lf 140203907735727) (lf 140203907735727)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (node (lf 129754989985965) (lf 131954818514988) (lf 129754989985965) (lf 129754989985965)) (node (lf 184724396580942) (lf 990866690986868744) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367919587504) (lf 8191345268403510935620) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147957907) (lf 1116985074618228776) (lf 12147957907) (lf 12147957907)) (node (lf 1564857) (lf 1044933528968298504) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 8560172033800502018062) (lf 139103322218653) (lf 139103322218653)) (lf 8523833403)) (node (node (lf 6241624093) (lf 16107601972) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472891) (lf 14899634270) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 8781713113267584204826) (lf 15369789603) (lf 15369789603)) (lf 70927023841401)) (node (node (lf 1008894837821505688) (lf 1080962877084827676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602263833815416992) (lf 1112511168515915868) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449976939) (lf 140750105870396) (lf 7449976939) (lf 7449976939)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 7084387492795500675124) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 8781695088973470040072) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 1153043558988234832) (lf 2023603) (lf 2023603))) (node (node (lf 2080563219) (lf 123155503644696) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 1112510063769780238) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 8707863079980758712334) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889361469)) (node (node (lf 52229017165839) (lf 1966280) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 990890336124108848) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 8560081971703559094304) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929)) (node (node (lf 1315106070263595042) (lf 9297915704756752678942) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 14430052487) (lf 6936615357632695353352) (lf 14430052487) (lf 14430052487)) (node (lf 139104396091627) (lf 129757136912476) (lf 139104396091627) (lf 139104396091627)) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849709) (lf 8265105231896812109908) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868889) (lf 6936696425724523053070) (lf 8120868889) (lf 8120868889)) (node (lf 16980582645) (lf 9445777922907221852254) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893321) (lf 16107421726) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399003) (lf 990876586591281178) (lf 34638710399003) (lf 34638710399003)) (node (lf 70925010329693) (lf 10335420442) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719037)) (node (node (lf 122606218076311) (lf 139654620758136) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1112518862949941308) (lf 12819325087) (lf 12819325087)) (node (lf 16040927463) (lf 1062937480238071840) (lf 16040927463) (lf 16040927463)) (lf 9482761497348356702400)) (node (node (lf 3825606697) (lf 9371756729744811786280) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 87970057289736) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 8560172052492199690288) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440961))) (node (node (node (lf 1216014782356905990) (lf 14362435670) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417827) (lf 135800423866400) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 130851414065166) (lf 1810525) (lf 1810525)) (lf 2089207)) (node (node (lf 102815008792731) (lf 105564659515436) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 999887084515123232) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838113) (lf 8781496940485470027802) (lf 8657838113) (lf 8657838113)) (lf 115457138711704186634747966)) (node (node (lf 53328528793625) (lf 9150593950447406153752) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691421873) (lf 127555362160720) (lf 106115691421873) (lf 106115691421873)) (node (lf 132506789404873) (lf 103365904662576) (lf 132506789404873) (lf 132506789404873)) (lf 3260685)) (node (node (lf 1044931881915957384) (lf 1080989266169593896) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376005711) (lf 130851011411976) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017710) (lf 8781695110963702595632) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 129754989985965) (lf 9150548925446248644652) (lf 129754989985965) (lf 129754989985965)) (node (lf 14698586323) (lf 1071931485487497224) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 8560289157077627813956) (lf 1007733) (lf 1007733))) (node (node (lf 12147990681) (lf 131954281373760) (lf 12147990681) (lf 12147990681)) (node (lf 1564851) (lf 1112477078420455438) (lf 1564851) (lf 1564851)) (node (lf 139103053652125) (lf 990869989521752078) (lf 139103053652125) (lf 139103053652125)) (lf 16980598971)) (node (node (lf 121506840682651) (lf 123157785346106) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021037) (lf 15839158380) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 107762877497376) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70927023611969)) (node (node (lf 1008911880453062808) (lf 8265006121918684200988) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 178126521409602) (lf 1153042462899437660) (lf 178126521409602) (lf 178126521409602)) (node (lf 15906726115) (lf 127556503011396) (lf 15906726115) (lf 15906726115)) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 131954818678848) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967038163) (lf 84671925010446) (lf 14967038163) (lf 14967038163)) (node (lf 1859795) (lf 1071986461069115472) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 94568469331996) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 1071955127135223822) (lf 3825541145) (lf 3825541145)) (node (lf 123710025097375) (lf 9445777878926756741134) (lf 123710025097375) (lf 123710025097375)) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550798358) (lf 16107864148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 1112516663121346608) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 8117414157129253093408) (lf 134706081079493) (lf 134706081079493)) (lf 141304224686305)) (node (node (lf 11342766215) (lf 6862963506918730334248) (lf 11342766215) (lf 11342766215)) (node (lf 126457663258758) (lf 8559928836122088685576) (lf 126457663258758) (lf 126457663258758)) (node (lf 139104127639725) (lf 129757271130206) (lf 139104127639725) (lf 139104127639725)) (lf 3473719))) (node (node (node (lf 7379454317793297612932) (lf 10469531676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 1117024664016584800) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 8560009904213916385294) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 9445804952201567518828) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 94569274638376) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 1071941381091909658) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338081) (lf 129752707727386) (lf 6510338081) (lf 6510338081)) (lf 139104664527069)) (node (node (lf 122608365592719) (lf 9150287705672744402968) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 990899682174271556) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 8560280130087163756576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 7046766601) (lf 9297996775047603634216) (lf 7046766601) (lf 7046766601)) (node (lf 1794255) (lf 8191075019440519381000) (lf 1794255) (lf 1794255)) (node (lf 13503584176538450182222) (lf 999895880608383024) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195205))) (node (node (node (lf 783713206178758790) (lf 1966219) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466531) (lf 1112467182413004808) (lf 1466531) (lf 1466531)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (lf 113643749955258445950943288)) (node (node (lf 8043618171440365453450) (lf 16107536428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 12013928496) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 9445615755937240875034) (lf 141302345490593) (lf 141302345490593)) (lf 141304358985951)) (node (node (lf 53330676293661) (lf 7084306414808068325404) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 129750358917200) (lf 106115557171377) (lf 106115557171377)) (node (lf 136905372803301) (lf 122057602613296) (lf 136905372803301) (lf 136905372803301)) (lf 3211535)) (node (node (lf 1417261) (lf 9372062974519473537064) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 8117360100739585015816) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 8781532987974186729532) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p31634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba223dc71502ea1ed2050c177110a028404f806702da01940b184bd0caa02e423d8d870e76220c77d885a88f71c5476a81758cea39ea050c0b9110e027c0b6806700ca02ec0b0835710de1a5c3378177110a0cfc1548163095a02846c386f909f6213c778885110ba1f4c77440a18e2a1d2476a409f8172027c4388d8702ee0f9c1f180a11de6133c443871d0cf605d4441874911090286448888f0e3a223433a874902e9027e05c83e707c611ec43881750e2a05dc0b680671dea2184762888509f60d1409783210e76028404f82eb10de220c43a886d057a192c7308ec9050902e60bb816d017222ac442872d02da125c285474985aa39ea23dc4cd1de905ee033806506a2031c0b040b9817221c20bbc17b10f21d2423d817710b511ee77380a108f53bd60b6806700ca058c77a417780ca05b4033817710c20d440b080c7089e21da773c17b0d5a3b661f383dd10ba129c778447b82f621e435683e707ba128443a847b09ea37723a4c17b02da21e4438872301723b640c0817f10b63be442e417b8e9205ec43848b18e2e22c23a4c3e71dce05b43a4839506a60aa46c386ad07ba3bfc0818ef1095210dc34588830e2e221a77fcee702da0e4c2858efd825a21723a4cee71b0e0b3c16687491de6220c42d8717110e12ec77dc45110ed1d263a488609dcf05ec77388709de3019c673c1050226339a773c74b10fd0b6e13a82da8e9305ec0b6806700ca058c25e8ee710ee21c41a8874902c2220c05d845110b53b9e0b6817b057621c232ac06700ca0a6c14b81608577019c0328ee682f705b40bd8d870e320aec455888685771954430417b8e2a1954778816d00ce019443088ab02c612b4443866f0d263bec1a386f910b6213c0bd82bb10a221743e9812f05d60dca77dc8870d2619bc033816d00ca058c25680bb02c20cfc1ab886f1df21be413a82f310ba214c42487c7020a0b6a77cc06700ca02ec0b0833f02c612b44438ee90cde1a4c37c87d31def214442746559de20d8c0b6806702620d1477b871502ea3b1409782eb013e02844368875056619541428ec906e53bde778816d0a153bc67788ef709f6361c0ba87190e4221fc44388830cee25cc2c288729def3bc477ac8611de7019c0328ef319d204cc6404ef380ce019409a813718813bc60b6806700ca22ac0b184fb1b0e1c644434eef8cea0b4c3444eed88c204e40774eeb9dba01aa774c06700ca02ec04f816110da0d5c1a8886f1cc221c23efc8430fbd3b9e1a8839505360582772ce6f0ee13b8e1cc8edf9dbe01a2454c58b11513b861cc806b1dbf0e7c76ec77b0fa21f9a76dc80510821fba05cc16d00ce0074007801507c6019476c8163098e0d7c0b080b910f2060442d4ed990c205e443c417590c205d442d47b7907e1eda3e2c8510f893b5e1ad823a892f125c762c85d1d8a21825e3c10d178d3b5643888830e3a221a769c5330c89059e0b382849d8f19d41698ec69da319d42c18688914719d476348a186ba17e23dac8a10f6a228a142c27305093b3e33b86990e153b160b888708323125c0c880671d8922be4288838913f22bc390889e9157019c03284c102c5228e4518725115522763eb883d907e20f23dac71b0e3a22720b3c7b51075058e0b182a702cd3b360c18ec18ee6210c3ce48338c721b9a3ecc35f10651d963b287d89a1f343c0828d5e9067019c03280c71d81205641988149d9719d432e82c90d113b263ea87b590921ed23dcc6a50e1d1d9e3b387b905253b1e32b86889d8b0ca40974ec38eca205a760c4c702d539a613e8e689d7f09ec1454ebd841e360a75dc2111aed0b6613a82d89cd31a9473442418d321c3211fc23f054a090275cc96908a6258a378c46901f91bb637886290dd925fe4bf89cf05ee2762173c27d0d3e0b9a75bc2bd056e273a75ac67b017e10742224eb38cea19644b842e184fa0b82757c6751d5d3ac633086ee92df19d44b745498cf2071428d855e872f0e5c65984e71951150e2a1862b0a910e5e27984e9193d0e4e1cb829707253abe169865b0d193ab614b82a503f129be5238a6f0e3229c2755c1291d5310d425147378e6e0d4c3874e9181c6054c15847618ec2206a4bbce911d26208e41187e1906e1f824bac2cf0d1d22ce33a88a985a61a3a450c8b311521c7c45041fd817e038a0fbc1f7053207f24b8c2d30d1902e605d80b909960f9c010496d92da25c44ba844712ed25ce16a868e92df0b54346496d889a25cc224896e889b1134229896c9d4f01940414ea58392144c2af4ea38cb21a1a750c0c7098e0d7c222863b0e1d3a7e1018e9d80d63a6e1278e998ee6210c3d84e9780ca0204041805d00b6031c1ad82d103813a561cc87710fba0e7c214806f020612a2749c3990a520e823afc06b0eea1d7c3f083a09d2314a42d74e8f8eee3a3641788009d170e6429783a09d13077c0264e878b3a0faa742c0db014d3a0e3f287a790161e9a740c46b0c8939fe11280789cfb11bc1f547a58f4a01aa73dc6570d1539e60ed852d036539de02e805b1ceb0b440fa4e738ee239c6420877c81b303641584e6f90821e32736c82710161de23d2c1b30eea20dc3d24e6b8a5616ba0e0c67903820ac2734c35905d129b620680868acb29b42b289fa9ccf07042af4e65817e1112731c1ed03ce0ac2730c2b305da0dca2a6c50d0a99) (ReplayFast.packedGroup 6 0x3440274f35826a137c799c0d103053cc61e7842b0832120c797c7fd0fe1208641088430fe13cb63bd87d10ff22242795c42909513ca6358806a8edb20dc3b6804e9e4f10ac7714f25886610b42d14f23886a1282790c02707613c7e0de823c85c709f4171473b88c61cea3d1c7d10f453c762d183ea9e370b8435545a38b4a168c322408580ca021278cc36903093c5e03383ea9e2b04a4251455189fe1542789c70909993c4638085fa9e1f123c1f54f0d89fa3aae1f68eaa9e171a7c1714f0981a2061a783c2cd071d3c1626b84849e0710d40544eff81b6016a3e6c82f0f993be63e8877a8f4320bc3d047fd90861ff277ac10f09ce1212778c7f11d9313d420c4ec588c61332520c4630e02290255ac463148313ec2664a3f89da1062413c4f908311ece03387af811e1bc237dc0650df51e3627984188df700d404046b18ef61f443fc84188d073b643fb456d8cf619dc26743978cf619dc26442d7854219042af422b87b60f5c2ab86090bf1039603487710ee62104421878d0ed603bc000804c816b13d411583ed01ca0fec1cb80b504560fb427380e507ba0f5c0208ef109e63592115c4f304550b56095819e845703946d240f18d061912072c0b507f20fec26883d907ae039426584c90e0203c464d815109ea353a078c0b507b20f5c26880e509921c0426583ed09ea03c2072c4f50ada0fb405a82d51d8a0fe41fd80e501e2139c1ee83d71d92010404040f187f20fec2738ec902a2358a072c3ed07f613441ec83d70e02133407884e70456042c072422b8456316c0ad8ccc845705440a48c4881e3139c64581511a7d03961e783d707b2134438084cd0262209c07283ed07ee0fe41fd83d109ce1bec10885b100da1ac43bc8771101621043d9878d01e20b5c38083ed0e2a1bec10885b105e608ac3d78d22934b182c2fd47af8e020fb40a88c7f1dfe0e3430583b5147d1bee6b08151195d08ae1ed83d704a2094c11081b90bfe08ac1da87af0fb6215c37d8a41134a0624097456d87f631ac05a83f909a20f641eb856d099a1c046d1456d816a054427a8d1e8aa31c0426642d5816a3b141fc83fb09a20f641eb84e70aa23b2438084cd09923be433d80c7087e13d477a83f318b62ad46568caf070e054c77f83b90ab615741da82b11e021d443a982d305aa3c0c3058bbb0ada31fa781c02500bd3c0636586d70c893bfe77c8cad07b60f5c2ff85f50442182c63f820b1d3a2eec77dc03b078e0efa77ac3d90e023be41f686dd18b20e1c0958751094a196c4b7819e9de708ec2ff455189a202d476284e707b20f5c7798701099a13240a884f51df2010477a85511a3d206e0ed8e9e8aa301041eb83ed1ac2206c1da855090370fb402083db07ae0efc2ff83c7044208d45ee881b1a653bd677a83ed1a953be61ed83d70c0e155c2fa4ef587ae0fcc76a8d5e9de701041fc80b509ce0f741eb8ef307da13d47788d629de702d41fc83dd07ae13d46a78ef182a20202764cc9b07da32c2413c82710161de40344b95972a01aa05acec5016a3b22774c6b90422045c773c5b11cda01b2761c37d07160ac25cbc28104fe00825cace6d0b612e460ec81b09037082c74e456d83c223922a8cea70bda24da05ac3ed07ee02d4291c4e709ea357205ac3f707da0f5c7788ef300823b5477383dd1d4e020411a82371dd201041fb84e7016a2e5c5c98c23113e00941e380e100b502d60f083f707f20f442738e4717222e54105806b1d3a1de43b9880b1086209c3d9881b0ed616bc129804d009e148c1a180b5005e034c22c82930ada1f0c76185509de70fdc1fd84e719553bc61fb83f909ce3922774c4e71bcd3a760f08e9c9dcf139c7224ed58aae0f141df4ec987ee36724d1c10d13453b167648ec507e20fbc76a8603126d3b261f883ef09ce38762798e1c9d8b0fc41f783f71d8a3b2276cc80b0f653b161f883ef07b60f5c7628ed50c061c041da85f49dab0fe42738e1a9d93139c70b4ec587e20fbc1fc83fb09a20f641eb84cb09921c0470d8c9b09de05446a74e7b82a2132a730c7f9100610441e78482915f22bc73084db09ce392a730c8af1c5e134c71b48af89ba13cc2748e26915707c406f805e9153009c1f684350755227e0a5814f056122462778418911f39b42d7488d9016209a443c0c308891ee633b83590f711c3e33b870e863f0c7c34f86e8851709f418c828a90f3023c010484f913e22b23f6c04b0efb1df442087688f6b0434699476585360a5c0b5473b89fa129a396c02b00d61dcc421876b00951a3e3f683d48d170e64208839f0cab1f7c3f8464b80d6125e208847b8ef61f443fc433f8cea1a2a15dc7910231064633a88a882ff20dc3b6417b8cea1a3a0bbc2cb00b1027e0bb888502fe027c0b6832902f60e4a0bfc17f013e05b419f819102f70aec04f816d0e5e05ec77a433f9db20aee0bb888502fe027c0b6874303230aec430417f813e05dc0b6800f00363bcc0bf885d02e63bc4442887909f612441c98323015d05fe779809f02ee05fc0b6817b110a0ca4397839282ff027c0bb8191110905ee1f383e3099a05ec264409f82ee027c44240b9915e213a050c8431041027e05c816d013e1954050847b02da019c03283e702c60f8c26480c702c20d5c19f84ad10f221c4443886f02fe0604337869710ba216c37c88570eca)) (q (ReplayFast.packedGroup 6 0xfbc29d8ed0a09b008c02d504b87fe04e403d4669814e19a4054504982a2102c37d5047881a020c44f86faa08b14042535043858a3afa7cdc40d1f354106101903f8a5a40f6035903b9dba0e8281cc77300d540de2d090358b3e19127c5c67d1f1540ce05380a90cd23afa818c6ad090140be3b0856ea05b3be4347502b9eda19142d083eaa05314ec7ce50278a420e82812c3d5100d408e1f783eaa043157c80fc63f08893e562ce84050c023e52802c3ff20094076164833e8163024421340ab83ee2392008c0b1002202aa80dc20303b240660358f650099405e00187a49f1f077c7f28f8f009940560a28086a0270fbc29b853f074a3db425485bb07d540462388644a01f3c4c11a8083029e052c44f8e63071209b2806c3f10b9a402e36f8f6d07d540260a28fb8a00f0d544055005827201da801c77300dd3f7e0128fdea003214402c4fff87e23ff636c85cc9ff7009406d8fde9ff31d5c3aa86990e253fde1ac86a50e253b4e29c8ed29feb144c2af4ff38e521baa40ac3d707c217423ddc8150f753fc6040803d05613fbe20e84449fdb167430285d09f7f10047df4feb8b3a18042e84fe988be03ca070c45d0905036607080d88197110c0654fd188ba3f427f3cef900d13f9629683a09fc706ac1d04fe18fc23eca7efc3c70076016a7dec6070aa21c047de44c98e0213227eec2b11fb7030406280209fb339c403b4fd78d5a16ca7eac6b30b693f4e2ab83ba9fa3134c2414e7d881239f27e7c52107593f361d58fcb8cca15027e4c03b00413f1e35985b09f8b3ad41de4fc3801a02027e0c03900b13efe0158e7e9f7b0f942fa4fbb8fd60f1400683ae9f73046c7cf4fb783de09b27dac23105c53ece215839e9f6310c43224faf8f96215a7d6c3d309093eae08d8e969f5311bc2a84fa78e021d4a7d2c02500760f1c02e4fa39cde117c07780090f793e86015804a9f3f023c07e4f7b86f63dea7a6c0db1e993e761f68027086a0ec27cdc2351d4d3e661e288a89f2f10147cac5570bf13e4e01580769e97082c0354f3b81aa03741584f31880a0ef2789c2351e1710340424eed805601e276ac40701093a5e04780a89d231334679c6a506b20b8a520c1391dda22c60008076915b165c11285e29157155c1df485980821faa428c1e503d60ac2424c40700820202423c02b0ee239c403c484387da3b42420c27d1e9520fe05d8e90906f00d474b482f89ce3cc240ec3991e751d7e1cc875e9023008c455455188121542407c4091e2519fe45888ac889b1164226454d8ce215322a7c6710a9d0e7e1cc839e873b0e641ce43a187320e82336c66d0cfd1be633786f88def19bc37b47af82361eba405c27d1e1520162058cf28fd7101476a47db881229023e5c7db0f951e2e41f878a8fa320fc40847638fa21d8a3c2c7d10f090f5642183d48017210c0054789901e1e22312c8490c491d6e424875a8fd3212442347c790921f1a3c9c8490f25022e428808a8f2b21443ca47cf90161f3a3e0c82f10b11d7641b875c8f7b21043de475990821d623dfc8411009166e40e859a87ab1fac1ea47bd8fd20f52149c7c105251eee3df82928f171ef414947878f760a4a045c78701151e263c5808a8eb71e24045400b8eb6002a3b1c76300151d763ae800a8eb31d640054ed1804a0eb23a4c6750e91221e2118886848319dc1204eb785a63b4239bc6770e6d1bc603386f09d4b0b0475b4ea18cee3a824b9c67512e53a8e33a8ea292eb19d44ba49718cea25c2733c6791d4903ee03380fa81ff019c07f410180ce040203fc06500fd29b60328a6c810f0194043470b8cee1c2a174c27d05d11c4e33b87128e1b19dc38640fd80ce03f2346c6750d191a2633a86888d0f19d434347118cee1c42732c6791ccd157e33c855e834b09fc0d2408180ca020231bc67b1cc9111633d84448107103404142d78c6e0b5a759c5831d653e4621484a2905b178c25b882d101320bc4044f8f8fbe1daa7c6c40507d53e2e37a8a709edb119c7b64f898cfa253a7c3c1eb03ca051c0a182b08f5f01943d74f8587ae0f7c2514f83845a0ac2418c80b10613e0629a853d0c893dfe37a85e29cf7102c23184fd1cf53df609480db033d3dee1c480388ebf083c297875e9ef31dac3bf804b00ee3dde0668131032d00e601b80390561294641185ae8edf1f443b7477b8cfa2942031c77b0fa21fe4209406180c200340314f758d7212127b9c0d109d6061a041c065007e08dc0414f71883e11d27b7c15505613db623286449ed7168c2fa41f183e20ac2665c1110216332a3e1c2930fb61f0a3c7c8430f1d3da621786449ebf195c3744cf380ca11bc0ad8f5e99933324082811319e5332669f810d19913d9e0f0804e9ecb1dac3b9c8430ee52d465a68b5105613d8e1b88d969003200441787e29ec311542434f5f81fa005c0404f5d8216045c68647af828a1eba7adc6a30e1d3d6635c85b09eaf07840358f559d32094a7a9c9fd13e61c6c5004f519d320942516c21b14593d3e01a8f4d804601627a5cf0b094d3cfe1a88f3f02d10b9613e835705c93d263b988430ed63d1e068804a999b044408b810b19993d1649889290e3624b27a1c4f109093d0613e82e49e7f0a6c1c74813907e204a41ac41d0c89189641a86248f33203c3cc4f3d879622a279dc5290ebd3ce627584829e6f) (ReplayFast.packedGroup 6 0x474e0899165a2ca01b2835c04320d547465208770a39f056c080441789e6105a017c02f0ecd288e00f80130159286e51184571435473627b84dd1ad1472e27b8186a39310440ff90d08feb1fd420851c782b20b8a1c8c35102ca0a6c1c851c580560fec3f6c7ed1f25470e0828068a383436402751bf8082101c1de4fd3880a3f4a8dec2cd072146ee153829701c5440601583fb2202012a8dcc3ed076146de27a8410a36b138c20851b385de244a8d8c4d1235f0fec208476d8eda1dd28d6c1391f2546ae106806ea3530fb41d451a7825a0042260c4c106be1c4264ccc990a5a14bc65e4c99993214ac64b50c7a18e11128d2c4450899468e182830905f628da4c4c9892342261c176898aa343262417882f7140d43f601590fd0099467e26d8410942309ec508919f14160bf44c34a0d8aae17e411d8041140b11141e14989931228141808a0ca33f284417c82f71321284613e827b142228141858988a32709f413d9192a33b04ac19c519ba336285450582ed1421466e8cd8a0d05f2281a8cdc2f3060628128ccc3fb00f1465e09591958dba12928c9c12b070e1b7419b519183b627da8c7c20b1b9d29067378e7107fe29028c6c603223d462e2998f6ca007412c801877ea313030c01051878ab60f0a8c2c3e507be19e433b85fe9b9f080c1068dcea307030401051818daa1994252517f805601d2897c693225e1afc3f48852a2fb4104620517b9c1a04e4648517989b645de1fb8416a2eb0fec20951738caa104a15bc64d056d45c63e28844a2df0f941ef916d8cf219dc2fa4a5d8056013252dc10b00d9296602183be94af00ac890496d9906207463d444d92da113452b844f0896296a52bca5908aa2972226c457089a114452b516b8b2e0fe43de4fd980563f643b849a58e02269225cc131087a12e2870d0e1082945a610585b0a2cf043422f80eea2cb3a3c24151638fe2457a255c7750ee61f843f8839f082210a426884a5894a0f64255516186b608f28afc4e70821457606280bb00b5456e37a84b6a2b30e0c135515788de05242655155804a0f1c41b515381b240028a8c40d0df5453e06e8389033d20061cf8801090526b637a89aca29b023c0a38143228e00e4800514b81b6008c1bd8383071240cc01c808d200145260aa9090a28f037c8a2c287014d450e273842b0d15450632a839e8baf0434034458b8b1625c22e7c5cf07b6175a89fc5ed227b07242af473789761cdc31d86368d3b00845cb81c305611a6e34d869d07d515362b1854ca27708e40a78084a2730f2401d88aaa26f0fb41f54eaf9d663abc1d751358eaa1d4c32b8970a26714ac86942db8d2e0b6a898c041080e3a9a897c6930ded44b6395835d0bde0902895c34706e944a61a2837485cb03dc172512787ee44962078edb0965448e1e887f3082544861fd841321c601e288fc59d0ba5447634c870e9e0b1174782511b88c610241f55119841e01aa88bc605081a17e288ac3f90825444e29587a4a2230d7c389510f89da103a886c7bd103e16c284ed09d1f3d403e304900ea2170f942e844c989f61322884d0e308213ec621c8fb0a20f13d48808f46a20b440c23d90dca207044c0345101a1b2104287fc46901fd132620484c8a1fb3f643b450fb823605247cf50f98cea163281ac5d70ba21a6c81a50f7841e364a87ac75d0ee943ce2058151010143c60a8819aa1df1b6428084a721db0f942e650eb8c7e169a874c4a121cf16842cf8433085a1912872c38d04dd437e1fd90df0821438e3c287f8a1c31ef43f750df8fde39c47c950dd89de104286dc7ef081d43663b787f88eb71d6c3c350d78db2128286ac47b00d1434e2d78e6d00d5434623d806aa19f054478950cd8a2e144c01083c1077e100c44350cb89f6129a864c5590561431e20183bea18b11bc0b450c38b3a17ea860c4a90d36169a85fc42d088942f63338ebea1770e843f287e70f4e1dbc0d990b98006013285bc0011e8d41e61109078a16b409425a50b38d5a1752741ce83036542c60e7826882bb057404050af88da11ac84c50ad83860692855c52f07393ce622f8f388fff3ce43ff87e1073d413e1e5904ea1531c042fa50a7880a3c72852c22500f5428e07f906101f94286850839e906f101c01d83bf106e0ef273fc4011cfd428640080e0856f0adc336509f855608f2352c4a70946198434d864486b31a941ac870ca13b0d5c07f509b88e611c484cc5370a7e191279cc42b1e71146e0e2851b0349425e297908ea12b0f1c4545091806a3e0c4289090a12714843d2509181be3d3a847c5970b5d07c60f481f08cbf197c2a0508d87fa1ef27c1c0811f063a9a845d03b00dd4226239835505c5421e2179036a10b112c0c1508382ba057c1584f8386b63e0a070c4d901c142061108ea6a0ff048c04780fea0b702bc0aa905aa0fb0fac07f86a705c541ee3b5877300d141e60988086a0ef024421f8426a0eb04d423080eea0e700f401f82b09edf05647b75071a06e0faa837c02b1e9141b628589469d2f048c74b506b808a0ac2834c3ff026e01da833c0771ce601a2832c3f10dbe10dc25450638b3a39f60338e7ca0c30d5c405505f8162191282ec3c7004e10d405480af0176416e16380e2a0b303447d050578a52415681d80689157101445550538b3a3e32828c20300d5407632e901ca09f))) (q (q (ReplayFast.packedGroup 6 0xf9497780730dca183c10985cf0a424c0c014859d07c207bc96a827114f22b8c3b183c9158a0efc09292cea6070e6413c82770eb243d43ee81031e560e72980c60f00e6084c92a92eea5f70fec97b493192ae24c43908958a5ef4b74209525587e2495296ac38304dd1d8e13c8275020a4bda039c7631602081c03592d507e201cc562806708d2414c59087730fe24bea3b1c76315f94bfe1b58310a5ab1d8c58092d5166a081c03587730fe245d45b752fd96424bee88a8b08a5bb19541d047638ec62c0458c852d036d2a160ff92dc8ec74bec584876315094b7603592dd0ee14bee30781ef25f607fc1e4839904f209dc03587710eb200a458081b70a4201cc2c785550ab2008c0d28ac510f3019c43c52fb83de0f243078b0104e608340db85210b26497c50441b7841a06dc03552f9817605a2039c07302162c0286bc3fb09e61a2a039d2f9073209e413a90f500d21dc43ba87731cde29043f087f101da03cc039845b162a4b5458883f109fa2c241cf84170852435c59352f984f209d497a8ae325ef04cc772c0691dca03b297ac10502162bb2979c1ff0a421752978c6d907e2129a977d2d516214bb6234811f094d4bae1b88250a5d31fc4973c4f5235d4b9637292bca5c7414410181b78ef21e9c0db52e187424b7e32a9114a5bb1d640158a84a5b7117425a522984f209dc91452d98f7e12da76dcedb096d48a63ae87811cfd02fe05f844124514b5e38785faa57f081c95f4fe9821a175c7728fe8a5ab4b1c58452d38046036c7d54fe984f209d47f450f584f209dc87a8068914322842fa52d186f6066a967c3bd0046019c04784690de203fc01080c706ae489c0e28811056115d628985751cc94b3679d9144a597118c964c4fd09454b1e1fd9142836f09dc13981b69f230e7c7c880688ec70fec1cc827904ee00ac20987630ff11ece09187b2a58b0f1c7684b9184ee09cc5c852c384ee09cc0d852bf84ea09cc08892bea583119c84c52bf86d20c3a84bc205212d4af6234812509514aee08e82dd028e03ea95cc52d20a93bfe0118efea56f089474f52b58fe24ac2959c2151fd54ac61fd915ea55f0fe48db52ad88060faa955c42b1fa13de60158f78a5530fc425152a7812e0082952c48d07d54a8e731826e9fc33f843ba52a188523b828dac3f723694a7e0159068a53b00a47a3529b82263c9a94cc20b103948ee91d8774a52f0f3c2085295917211444a052938cb61a1a858c22121613ed623980851f6a49ea87dc46f21f54a461f78f20a51f05fc3f9915ea51b120c1fb87f59d1a1fd2945c3fb25130434943c06922c71dcc8b15285804a0f1c1d5528383be487a741ce8307414a060478100a4ff0fec86e527d87fe01da846c45d21193ebe01a8f9a8def14847ce45fd86961a5c16c8faf0ded17de2fe83e10bed49ee04780fa8f731c443dc83530671333634a86be9993333466442c18c9215a4160866c895f0d2c2575279818e05aa35ec6bd22e20b62938c6bf24e2212a93bc3550475162e32d858a850b19441424ebf8586198e3318ebe8e7b1cf41678174a4eb04ac93152738cae1a1a938c7b70509495e0339256a4df0d74388526d8e321a4c37c526b86aa0ba2934c14d02a640027ecc3fb1fb201a241dc6bf0fd220ea908c45f24223b9403652678952499629084290739498e36e84a69e07003c00d8f02a4c31a5c37c507b805641ec026465d8a424152257c697095e1be2164c65d059100ce01880330f150b26164868ca4bf0b2432e8ebea4bb01bc18987cd8f9a1dda92dc78b0f5608a292cc6110db6174a92bc35505c1495637285d2a4a7040c7cf52518cfa2512406c70502a613323c2c78510190b4616882b0a49f044c03642b9849e0ae4128524d840e045c036524b80b6162402c524980d61dcc923c7f122291b8e3718644805f07641018252805b00b40175245808200828d6c3ff2359490e2d1911aa48301241258074a47f0564047907ca47b1fcc764523b82fe3cda91cc741033d48de0d28020a41b01043fb920d10620f4c2ef523580760172887c3f909da1adc8878f2f090948ce11a9130a46307fc132522f8056104c3f887ef0fe61dcc738817f00d201dc0258103245b04c40668198a457023c7dc84710de248a6334843b0151489e00c8549077d489637a8a64a44700ec1df522182620334268819ca43f0fec015921d88264364026521b870e4866093819e85ab0e0c16a52178126050c07e5215808222aa909c1211009484608680eea41f3a3c036482d81023a9c09882211059483620387f70fde20c43df84b7096604c421e8087078608842a585e4a417062c424517789aa45da05ac413016a1062904c3870706186a903c3f907ee388a885c3d92215481601283ae9dcf1ae42cb8ee6a4071034020855b077d48061fc8414a3ff13d48fec0d1220145ce2ce83f122363d6c1f5485590aa1be2749d1731d2547ee22f810901dd47e608a84d908ba3dd28fbc11100dd47d61e58ed0a3e700ac7c751f187e20f942db84a8a3df1ab42d651cb86e2472a8f6c3d1041e16ba7c8c1031f2147ae0638444a3d3051442451e7890a3f9e7f38802812b025421351e5821a3c9a8e0c4f501a2470420c51e383b2013a8f0c1511091477e7728068a3bb398c15891db86fe099a8ecc6db0b9d475e23184fb21ad475642484bd1265) (ReplayFast.packedGroup 6 0x195420c4a81905e2c24061923f259e2a547f4820320a21de43b987a70fe22e448bb8a8120922b6a54ac27904ee09cc1cc820320a21de43b887a70eb22e440d88029152a073c7a652cf95923fa459a523f818643ec9678b11247e4142967cb35167629e61fb9142905f29ec41783f10dca17542cf85a107ca04b48f8827120ca10bc53c8644905f20bc584525d87b20f942ea482f96223fa492e8ac3261220bc881526da206044c417c7730fe220bc86e525d82422014929cae3220648fe3b987f1245345dc58a4ff18ee62cec772c7f122ed2e2603487710ee639bc3f88b2781e60f3c8db4a7b8186442c2e786ad14f62c9c5c48af314ea2cc45d58d8a97132e247f48ee5175640245654bab84ea09cc5d54ee5a0122b2253ac27504e62bcc53a8ae915da2eae103811724b92c9e2e786ad018609d413986d9173601ac3bc87cf15fa2c0497f8b2697372bf41038b00971309d41398b4b166a081c03587790f9e0c4c085900915ad2dce03287b3024648fa579cb4b166a2bcc58cc207257e1f340354a7b8b9e29ec88592291fd240245624a7b8db61b943568a7b17122dbc5778fe92206044c568877702423a344028f0516e529ee3568b1915c629d6881811309de1ddc746842b091124861fc914291c7421c25440c3a4da030c89848c1892e01a207bc3cd077d030e07b80c30c22183c12d823104ba09d4139839b1602083447a88f311ee237c40582e324be240c13489010e4223f42b48baa8ebb102c0a8808481ef44c4061860504b608b4118825d259e03dc571827514f2238c460875c91c709c408e814514f523061748ac50d4e1a7c7f485d507e22c4207bd2cf04ea03dc3aec8f5124206ac47140f7964209e413b839901ee2304040801700521d72460c27307be06dc372831b0642494c46040f794f209c4098889f158a2e6c0aa80f70561227e13c8275020a3b9207bc28701ed1d763ae90f50fe6040c082811322921bc458841b787ae0f842ea40c3818606da134c6290c721512062c89f1fe1030e89880c314ea03141168ae3070609a4137522b9cca0f0a88bc1c107850316062922a84d309cc0fc82c5122d031613880c5259e173c1388b9b018b08d4206859d222e3e6c134826b010a03141658377038147763f99176a23b142425350f987862e9633d80c705612e6e59086e5262e4c4a07bc33501ee0cf25c1c6db223929de33c90f894eb29d40dbc2751602083447a91310462202c2e78521036d29d65c18271263a29dc0988a7507e21b9492a85cf07ca14845d28b9a94ef2e0c138930304d209ac03f81e706ee0e0c01e8a7723b94c0e5c18271045a08c45718a7907063da60938a7b9e76065253ac27114ea09a41358377070629dc5798e631fd205545614a7584e208c45718383029605141378e6314ea3fa453d4b8384e22e0c1f886e524aa173c1f083e50b42167c2908539260600a40408131174a29e47b484a8970709c498e839917064c6487a802901020f8498a4b8384e22e0c98ec235081a16748b68f9b0bf609a404280c506be398a915cb01022248aa98dc557222d4c6613892532612044c239910b08e229ec7694ba584f209d4081812500d21dc473780ed15892e6e25384a909a210a41ce87e10fe62c849008b08970704c413c8275262e01a43b887731cde1fc4076931317062e6c56f815b22ee2e9298bc11316214c5698a85d10ba614cc29c86e50d9e2c84989827102264c249298a7b20214c561ec83f11642494c989d3111611494e9299308a6230fe40318068a61f14b4970530d84d209ac16581f8a617041482a53098226041456b53078eb21da2982c3f10dca04ac39d4f7f87fa3dfa8c1c03500ca214402a91829e57035c7a740c3a4da3cac0619305161244543f8877300d22c040858111158a1ebc57153059f5e2c827f5c6f512a53cae7f5860501861b9498283f11e564b3c2ea4f2b87e20f9479553059fd618145904feb81861b942e7852107e2447c7f540c3a4da2c4420380c2a5fb0e84977c65522ed4b3e2908feaa4db01cc550522b80d21de43e7827504e608340db83130a421ab42e740c39fd2030a8a4d11515a1030e01a80811d4e0d6c1388ac514f2452205fc0c3017d484608d922a9dcf084477350cd8c66433282ed05d11511ee676787b8a347043490851a1a3464682877c3f121dd44ce10791329f7b10247de480d89fe203252dc21114b53aee1058ebaa28f008c8a35117846a445a065c0430195022e13c808a8f1309e43c45261868e49b28cbc34b24c1461e2029186a27714048cb42db86960b6a7d4c40d22753afe0a48fa894a329441d04eb786463afa443c67b110d2a1632c8eb68ec70f842e94073873209e413b8763150a01ca914c5cf16331b9458847638ec648a403981ff00d61de43d3827715fa39e458c407380e6148497d8b0880e701cc97786e507e217542ce8b2107ca01cc96792eea4534bbc914859d16420f9403992cf8dca0fc4795cb09222a1fc43b987df00d20e7c0818f2aa45301cc37283f1042617542e985210c0a3fae59092e116111d8e3b181ff00d61dcc3f8913925f91d8e3b192cf00e64bbc37283f107323fac2ea8b2107c216541f28401245200a41e483bf0a962bf458482250bc220ac41887730fee01a420a8103260313442535229a4522bf2967c52125c62bf23b1d30107b6)) (q (ReplayFast.packedGroup 6 0x42971c57307853a0e745852f040a07643f38e830ede42e2967c3530e21490e36a9242a57f118425b5297885637aa94ac55d07854a0621584e71721494e0478164a47f1f9c3b78f3693db0f344f641fd910e02bc05482c703f948f62738418a45313545ef50cb88c6432a8c1c557078545862cb85b0a293101c0db512389f61282355c7070d5544363ef839ea1a31bcc2ff502588c240945a9509f854e427a2dac7e5111a16d2864d295129d42d62cb8d84a1230a0413d80aca0ff13bc6f3503b88261a0c127502b8f1e47ea808c02301ae02340544ff18caa3f927f4c2a502c93ebe09080fe820f04d40834f199ede1eca528c52d1e320e823ffce8b0a5e08143f0912314a10426215845f02121ffa7acc3c9102243241df4f198fc248f21aac3550479041e0838f1882bf057c11c8ed495db101c5764f2b84123d6276ec88700412eae22f8baa9adb08848984d438b2e44325d5c10909052e6e11c815f14d92e261b884e503092dce049810096df11a42544b53826a118425a4b4588ba136485a4b4388de4a0259dc52f040a16ba59ac6a507d52cc6424916122612cae09284a4964f0dc41294b198222061258ac59d26352c46234907e96130db40c2415d8222045c6a8403d807a0572580c45f021a121257dc38306792bde1ec83e50ba52bce01f8f8295df0104424814b1f052bb633c867b00820f0a571c3f10b9e47c42ea4ae19a86045c6b14adb883a10ea56bc3f9082d2b160378edd073d01fe118814f00fd2b0e1fc83f71c912a8626a84ed186529d61c1838d1b2d28de1068d94913f0e240f6826e908b036c7a74841842620de37285ce8f9f4344209479597ca13b45ee476387e21b9442086208d7735d42708d6a8c4713542768d6c80ab01548988231045a2124203803500ca008c7958f4f172e037c8488ba5038319e41e14055a26208c442484071f5e00d40f781eb0c4601541df83bd05ae031c0e0462383d607bc8988231045a21242038faf006a01945cb8837174a0f0c33c854923051886109925486770fc481540e182260382189c3f10b9a0f94250431187ae1d8a187c611081608d42ce8f1085234b748da428f87ee09e623087bc84ef117c22e8d0284eb4a5c242427389de138c6d9414184f609f419d40f3850209f407f40ed89c613e472540c3810205547c1407380e62a8444f82771612030c0ff806b0ef21f3c57080ed16021b64356827504e64afc53a831106d61ebc57d40ed818607fc03582790ee239bc3bc87cf15c211dc03982910c460a3c310827504e616a456b816d146e2c04189830f06d61aec42287950f5e2b1407980ed08c2050251bcad7018607fc0358ae107e2040c39d8b0102161ebc51b8ada84ef030c57e839904ee09e40ff806b0ee21d640148f9b1612030c0ff806b0ee61fc4561489f95c2227c37280c307e207fc035812b0e762c2458a8a3787ee12aa44fcae10dca030c1f881ff00d61dc4737827904ea09cc5848ae315da2b14082889f01e60f3c3b987f109561044195831d064a05e451b4aeda5424af2570cb11018607fc56fc42b1dc12b5e5718b1916012b46205815b01012b2621484d10d15030e03980c3154120be3bb8e8d255506de2348b72818720bc06181b6905f20bc5844a7b88e64042417c82f036e148453d83f10dca04ac39d8ac925ed2b2e01a8efe95930fdc58a4a7b836e148441783a10fc21fcc53d8ac51fd22c4253dd0fb24522c42420c3e5094d20be0db882f0187148406183a10fce3be453d482f905e06dc58486e507e2148406188410a424b8a420cae910824c2c564484195d2049495e8429073a20143f08b3b0fe646d2417c1b70a4240ec588910315c506de58480c3105e06dc57e83f110822c04103806b0ef21dcc3e787f114ea17542ce8ac3a22a2c8253ac20704ea09cc35686d906260c44085836b15c121060db87af036e20bc06188411662362c58c8aee9083030c13c827514ea2104565820700d61de43b887730f9e39bc3f892bf15864bd407983cf08252b2e13c827515da2b2c97a8b88908311a40618a7507e2023c09187b301fe20140ac8ad1040e01ac3bc87730f9e1fc495f8af707ee1054268884095a3030c5768b53236a1fc43b98a7b973601aa53ac27904ea2cac574811100d21dc43b98e6f0fe229d45938ac894eb2ba403487730fe246d459d879782b61eca0dbc82f018606dc3cb8b311b162dbc5d58fe90d5a2b4492e90088f2f06dc4178a7b018629d43cb8fe915ae2b2c1038bab00d61adc3b98ae10fe2180c8a48ade95af402487d83d907ca17543568bab14f22d4a3cbc16d00e60a4413c8623051e188413a82730b522d2c103806b0ef21dc43e78e6f15e62b5c08580ed01e60c4c187846106d6050435d87e90f2d2bce0a2839904ee09e45a5820700d61dc43ac80292012046c1ef83d907ca49ec04390070ba929d65958b35259e045c87d8ff100d11f363b98ee4836f20bc0618af3036e2cc46c58aef22061f3495f41b7818620bc5798fe914f629d45a18b450ef21f3c0db8acb257e2b0a0dbc82f168a1de476c80c314f62d0c35681b71736494c0ad808504420944580836915c52d16035806922060c345764b4396562ba435b9103168a1dcc30187f116862a061fc90dc905f29ec4178a8107e21b9409585d507ca47c4253842909a22c245c8c39f152b) (ReplayFast.packedGroup 6 0x1fcc3af857d22ea355a2bec3a10fce1dbc3ee8e7103fe1d7c093838326e2205460e447d87421f843f993b120aa314c0ff847d0afa31b2471d2c717dd18d631a843a902b1f843f991748f23477452e457d98de04348bb8c3f21f631c223ecaa50c1e049c1c19235106e188437283f10a720f9447143178c12445466041af83fe148490b81af062e183c2e788370db606ac83d80690ee61fc423e8be517ba4ebc5ed447d824e232218bc75f275506be90b852103fe040c3c8860f0b9e442c41b8815035e06a40d5847d01e6023c7cf80ff05ba0c5c18d826f04d624540f381ed048a15f42ce916d273617d40ab8b82978f2f1c5ee47918ebe34a40d581a90ebe1e446d68bf508ee0fec00552178a4207fc3af9217276220dc13a52178a424ec462981ff106e183c8858103070648d41378c6f154a043461f808f242e4aec731408b835641ea005c3990056022c026876b0fbe002c20d839e902b183c40a53b18ebe31d29d7c4ed235d09d603487730fe21ddc746852103fe31d430785cf0d5a1b6c6378c6d18f213b413a53ab835641ec5fa447da7560e64015804d0ed605fc3ef800b0fe60e7c20d93af021a11f48d78cd6a75f369c1fd808aa75b00ac8bf804d23bb08840e782668f2306ac6db8dad17ea04340158cdf009a43ec0bf91dd1b7d02de7388eec811700ac026876b001643f498380b70232022c3c853ab979204345f753a9a606337a8adc40108c204e48ad5307805643f402680e7260d20de3078836a74f1b94571539b845e4e6a9d2c4031eb1345e0968d16a74701ac974c77325d14e860908f9e8b2319e433a8590a73f0e141374fc181ae3f029cec7e10fe64b9a9cdc23305614d6e9ad8068a73349fc23d9102a72f08445f453958222044c604539382ea0cfc32d84a8a0c31ecc588906116dd4e4629083a1271f1f9c3b78f469e933d240344d67a68e359a9c5c61327154e367608068a7170e14133538988aa192a0b7c3fb0fe21fbc3f987731ce205fc0348f9302de3e829c3c4f50c954e1627a8be2a7074d9463c4f458de63d1438e871f12894e0608b810b1a0125c67fc913512e218a4389537f88ea0faa9bec8310fee4452207c4e1081d4dee2ab8fd314b217d445084450c761c3a9bcc3ff0f794dde3599160a6eb04ac19b4a9980760f0254bca99152e0ac29b9d06b08860f0a2dad34f1b5514a629485b507414dc60158fa1009a03340e78195266209923f6c02b0fd94dbe33b85f6a6db1174240536b850e0ac29b4c7b31a113d7e2028557045616342fc83e50b4a3d7c254523584f609f4199448b87f645d4871807a8633008c0f79234806f008c06d81ef00b2005c09480a7015200dc9b4838325aa0b5418c826d032a13f42458faf06b605aa9b4c1292066087444f536788aa3e829b2c4f31e514d8e3f087f315ad4d86290903ca6bf19d433b8754a29b008c06d8b0f1616453466b535d9f461dc264ccc99207925de2cb8976a6b71dcc3f891749dff0f2401d8efea6b31ab499fc6f30ea522ae30984050aae22ac52c933f1cc522ae30988aaa6af10a48a0d14108254d564058cf30ea54d4e098819aa46b0f2491a535195be305a9a7c3fb0f9d3b9e08b8ee6a65301ac3ba87e126514d062158da6915710142ab88ab0b222964022868505624cfe11987030bed4cde03587711ce21dd40bf802b0096033402681cf033a09b4998c131044245fa996c13103313e463b987df1f214ca67d98c6ea3c701041de512d82263d0a5c4c105026a2e227a1c6b31e85421625084a70852040c56245df8cde19c42ef4e5f88d204942534b6f82462dba727cfe51b07195490047298e521d7c6c14e0989fa4ce2394c7291c1236b23b6c1d90eda4142704c20b266d345e1eb83df08163e149a084a8888f111c8424ab58a5e355a47ec10503051cbe36e8b2a8e531ffc397933f04064a0477093470f9e3ca421483f909a213cc22987288e5f1ffc99f88fd04064a040358ee1268e3ca43ba84f308aa05fc397913923c630ba397d04923c61cba4d7d13b1b251ca61fa8e591c9e397c0a890fb0252129489d8ab51daa345c704912d0e52042c4d7472f984e1cbc61d48fd8ffe23f430b839b265207dc1e6933103b227ba994c8fd267e4124994932ca69b0f3449b48fd8ffe4d341cd8543040608643e788fd07ee14b4729534da67e0e6c82483cd02a2103494080411daa0efc2f98db709fa3b1299fc7ff267d4d2e09184a4a67f080c99f5349843223ea9a3c3f7268b136c325534380d63bc63b98ef0a6831b74284533f80d61dcc3f88ec91a5146560969194a67b0e1c08e8198a4a70234929533b869e0c5c40553398252129299bc52f20794cd610c88fc9edf3dbc76a51df820a477c08290749d373a6c7a5531f87f24c7a999c12b09494cc68208c34a65f086447c532da22a104c995c3f71cb14ca63f89039840640e2993c041080e0efc992d13103922cc213cc3fd04f14c8e048843a901f13f4231880ea643102c0a880868bdf17bc2f9858ca63f165c2f0531d8262212298dc7ef22ed4c66761819ea62f020400b80a70586065286dc3f921b507c62a1894a80c3101c1df88490ab2053c0a581f101b20182397c1510fb5043e35c810f090909063978240a62b086419e531389b6250a985c88707854c263318010a60704c43d952ff883a18dc05352f5819a)))) (q (q (q (ReplayFast.packedGroup 6 0x164c1da8557089a134427e864b02eb0fe465c40e786263e14251817507ce0f94231858d1572155480640378016039c01b83190ebe089c71c427584c6067a113c3190ebe0fec96393472746192c7708e4d1ca635bc268845508a610a470480db11761cf47be403781ce002c3af8cbd1dc21d7c652822700d61dcc3f883170c96329421584f5195e00dc630422787f244e466041a78ebe2fd2073c00b0ebe039c65e8c351c7203ae770872d07f64e22073d3b100161d7c07380eb183a4e8c5f040eb8e5a01ac3ba87731dc21f843f883a101a211548d78ab481cf1d7c073934f1839039e3af83990e5a01ac01587750ee63b840bf87e10fe2297407390f501d609d43ba87e1074214840e78429019a04a4008842908ae112c0d3925f227640720d3c58d0b260ed44d440eb9dc201ac3ba87e10742194c396817f14ba0afc3b88e7100561d7c1cc8609269e38fc5bf840103a6069c2938eed00ee1d6411380b308360a4c3c387890c4a03ac2cc87bc81cf01ac3ba87e10e5a3b843b987f10ebe160c07382759f6611548d78e2a81cf10a4066810300221dd43f083a102fe29743b987f10ee239c4015875f073209d407383fb235e12ac03b84d11d6e4cb2073ce71034e1d64073807707fe38cc10e832d1c1109d63ba87e107421dcc3f8817f0ee21d7c1cc81030a4229740e784291ce200ac22a91af034e1d64073807722fe4eb4200822107060e347af8e3e81cf04c407382748b071cb4035877502fe297415f87e107421dc47388ee100561d7c1cc8609269e38fc5bf8b7b0802074c0d38eed00ee1d6411380b30836039c3ad400b841a002a194cc7715ae31e213ac7b31a0d06ae081865c835306ac79b408b811e046c053400b8016022c0d482751b2215f41948daa865f04cc8fd43298f2a07fc19493991b690ca62c1852125f509d63af82751b160cbc3ca860f03fe0ca4555816d19924e7404783a10a42442c85185ce8653183c0ff839907e20ca466981051dbe415403484290a421dcc88587f12362128a194c3f10c1e07fc23487b316220d5c556852107421f843f991af09a213e419484a6955b202c2e7432fa732380c197879582062aaa197c32f102a33d2197cb5516ae0fec0b680230f662c441ab84f50d1610a48088e9702d2037c01c93a484eb07bc01181ff07321e54307827502063b7c82a84290a42173c36d832f159202b400b83118792017a13ac39904ea0c4455693411dbd2b263a483c90b252ab60898da68623183c0ff88370dca0fc431085330a72050457b831107d212a42178b0f067509d613a8aaba5d201a213ac1ff04ea183c0118105022633649ce808f07420e7c29084292216173c07f8a95863602ba3cac75f07321e54081812d1dbe01a43b987f125ce10ac71547958ebe36b43af8795152a01a43b987f124fe36da54ac75f14eb044c6db47958f2a2056082935a8f2b0fec0b692e700461d7c3f887ef0fbe39c41cf84292022337c04787b3162202bc09882dd063601dc0b484a5097e12f4014876387920ef20d4c08b00160c646c881a91b55195606d8023007601620d4c57d1a4e0fec0ff812701b60e0c0d49235032a067c0f5813109a246bc3f887ef0fbe39c41d0839f00f601dc2908429044200a42c1901104d6184428184bf02a612f488b42758c1e20dc3b1852109a20e840d7c655235d06a606d8383032a099409882210915022e0458c73035e31a2045c00b011631ca0beca950741022e01181ff0ebe07bc0458c57155a323c55580db0c1e01647bd826e81171d7c0ff81ef18ea183c96a8c528017022c005817d1b564d6c0d48bf282fb31cc045c00b0116362c0ff8c6907f605f4307827520aa01a429087710eea1dcc2e78e7102fe1fc48ee927f235e302427c83298db2365a13acbe903530fec0b78173082105f66c5875f23fe3032045c75f035e022c6d68bed0c1e07fc1cc802b02fa41540348edf20f614843ba8429039e173c0bf826f1f420ca419192f482fb044c6d381ff272220da045c1ff07f605f4307808b0352415403485210ee620dc2e787f10db649fc8d784f9185506a60ff810302262fbc30786e507e21d8c57b8ac90951022e0ff860f07f605bc0d491af074205cc045417d8ebe47fc5fa417382e605f43f641af83fe1d7c63a81af20aa09d42908836835f183c0ff8105022631bc5518aa5187e20dc37283f10c4214e484392bc801706bc0058d908edf1d7c6c944178d8e1912005c1af001634720d4c7dd0fce39c43b791dc801706bc6c58c690f2a2fa40ff860f07f6002c1d087dd0fce1f84738876f0fe63bb452e8221039e099c20b8a748017002c081808a8017183c0ff852122160fec0d481ab20f643f4005810d02623e7c66947958ebe303497d83fb073206a40d5907b14ba4c1c005817f19ea1fcc87d91771c0d06be0d78c730f2a0e8482a87e10fe620548ba8d54902b1f9c3b787dd1ce2040c0ff8383102a4dc460d47959b562fcc0d5921e8b071b941f8847d274e0f942149301172115f63af8dc288fb1b941f885d4835f06bc23e857d17b60e843f087f30fce1dbc3ee8e7103fe41540818d210c1e0fec8d784d10ec647743ca83850db61d5c13785830b9d477652e90b11dd92f6e0ff860f070609ac110812707421f9c3b787dd1ce24dc43f087f317da0fec8d7807b09a24d4a2bec3a10fc2) (ReplayFast.packedGroup 6 0x2bb403283c50a7a478c1df8c17087a15542ac8807179a023c91b45ad880e2bb42cb805500ca362c619875f1822200c60d85ad1dd2305a2d6ca91086a3e741f6846320ee148489b85ad0a2a209472787c1184213dc1b686b50cfa1c9a401c0550ebe30441e2917f11522f3460b86b909d62c044018ef914b530ce10881110b2e015460c8f7b004e3ebc60b84351f3a148474b8bcd001230ca7d7c2110222483c8fc4f7b80aa3dea7afc4351f3a0fb4096846320ee44dc25485150da13d1e0138041080e019421a8f9d025a07f41e1854921e900267378279001241d2403c4d9026a40945a980092056201a16fc08f05be3eba6a0c1151a812b8e8918f5f1e8e462c7af8ae300d21ddc3d091dd109204c479951dd89d6369a8c5c5972426362c7748da6a2ff01045684f47a2463d7c8bf90ed0b2e44cc3ba817f0ee238a4718908d000a3d1a8bfd123229b009c020840700ca0f148f183bf110e15642aa9236a05b04bc4634f5f80ca01040138b97080e2bb42cb8055086a3e741f68e970a4240b423191370a2a41dc2d688291df201a4081811109521b446c545ad8b5e16b410886ad1ebe362a727c46309f6128436a8e4ea05b22a41e2859722663414718810508c2477c1fe8069001240b2891c75f1b31445e3ab87530d0a1c1415850f59fea399c01082a524a63b52876d1031b4d43068609136a1d74c740c150c1888a18ec875505f9fde12a282dc5190abd407e71784d91c6d3dee3af8c108eb31fdc8af453d8eb214f2244d1ab1d1e122274bc08f0f66048c82d8e969ebf04b42544f378a72462a3acc3ef004e14ec30783b108621d6278ac3ef025a1b9445484351f3a404c61ac3df095114f6032812d086a3e741f685350a7a30d47b690c1226d3c1609683f10dca1cf43ee87e10f7a1fcc22d930108213b7e0ad80869d171b942da4e5f8db20c4a55cc3f11571394e29091ee9c9f1a6c3224e4d88ca4b02703c46322450b4e16981f89c0714ec1d44d91a536369a6b7caf7095135860ad8b429a831ae42444d1780ca00d45828cf5804a2e5a652c10b2355323e08280690ee61fc48da4c35886a345a619c81f0b5d30362a481a5203e0f0a5edc5150b4e18a42a04bc78cfa4892512c52b14492dfe1068d8890432084847403d881600f25bdc4f51c9d28a696f8e8a8c6718cc2a24a25944a270c2b38a2896af174c2e7859f0a89281632182d714092d561c68501033d16d63b987df00d20e841cf81030b692b8e08281131a012ad623183f109f62ad2564c2131591288e2a286670cca288a564c611273d2ae63728e5e956b1b6484246e3897a1112368c6d10dc503b627780ec89e313c471349918606264245dc20f1175194e3298c5b0222322a556c42f012202a2555cbc7022604145e74a7f897e142253ec3f11e2926a6332843b0c7e151241fc00b107e40fa4a6d0c501fd15be0e7856e916304cc45891fa91c7238c08881171ac1238e6a081131c0520fe3af800b276220fc6d68fe50fc21fcc3af91af09ea34a241fc83f0ebe22ee1068d92907f4ec4005883f25721d7c45d810d258e0e0c09380db229a065245dc0db0c4a134432a88bb1c5606be0d78fe4917713442b0839b0a8614044598fe50fc21fcc8d78e410a5a19f44a6483fa762002c3af91f317e91e563f9878c8f1308346c8474988be341239ec3a1073e16d6290842915c50ece1068d8a838f1a740e382b086c3083463443198db214041894317841a2fa2075c267053203aa073c3f10b9e2bdc0d584a6806f0434520400b806e002c2da80e684ab084c9d34037863200da122c7490e7a067a075c297048900de01b800b01d6079e9a08ee081d700dc073800b01d6238a0c9caa118461384615403781ce00dc005819326c2079c5f6872d01a234820f3c60f07f6192c77084d108520c4c36c83fb0c9603ac27a84f317c9064e00593610252002c01b80e70f120fc4307841b0f2a362c03587750fc20e7c214831703ce07b40c9825504be0ecc2549309019a1cb45488a9306c10ece1f883e50b9a123499b8bec86c30fc43c4806b0eea1f841cf84290cba1dc43df8129094612a426882e72612033479d818f0e5a0d8460c8bcd0de60ffc09c92be8327183c20d83f10252442c2e784a305ce4c24331819313110c5e3078a7702520c5c2c685930aaa0ed41d98b0b107e0f9c1f2900c907f0fc483284a90d9a417a3cac0370c1e04a4877800b01ce0fc477084290cba0fec3258ee1268e1154279872d18651e261f8860f042604b43728af7254212a2073c0e7063231ca3c3c1ef0c1e084c96a475b87f24e1a073c0e718e51d6610985cf0dc240d232ec46302524b22329c113022e315a2c1c117241e160a312c1270706067a2c1c6b71e09106e1f88b110f660d5c42082e3101616842e640e798da039c005934281cf314c005803701ce31b218bc60f025243bc1f8831701ba1d24876939281cf039c99443178c1e004492f901d044f084c8ec40e7a68e01ac3ba87e1074214840bf8ee10852183c1f888410252039c0f682270022198c2e6829387ca12a2113c1ed03ce073c09480cd01aa013c53f8a7d177a398c41f84fd25a1039e03587750fc20e84290860f025243bc9a38ee10852089c06e80e709fa31c2073ca7707e2039a113c1290c1e01ac3ba87e10742148442093471dc210a4008925f0b1a)) (q (ReplayFast.packedGroup 6 0x3a9c1ad808096271a5c16c4aef87e21b648c64ae5880e2bba563c10b040e01ba55fc02b24f92aee32d833e951f2a3c080820f0ebe4d3c5578abb249244643e78abf0ef21dcc44687f1078a1fac8f680b5001a3f3a547c1011517083c89983d10f9d22460208407077d0406080889116092a1e1fd8eec9507008c21d8a9c8357008c7424101963e040454181ab151e2b7a0d5cb1f020206ac5418a8b0ac2183c0058ac716262a1c3ba87e1073e10a4029831900a62b945438b2916452a1e0298a8700d12ca63b987f115ae2ca2572c63d053e16742068235219e3ffc96b4ac780a618f414f8b4d151e01ac770877308521fc418c8d9715ae2d642ce840d046a433c96b4a8b963e04045418a8f207e2c6a541c053024e2a0a0d5c1ab0a422c7c080805315060e843f38ef9151e01aa543c10b022e2b1c5728b12950709f413d838304260cca4f6c6e5266504065418b1f112227b402981010f9e4d3c1fc83f7150e08845458abb0eba2e82543ca87162e2bfa545cf95157e1d745d349ed8ac21904317854505420a542b081fb0a5a27b40ef81db15152d7e88a90e31f7d2c5e0ec8e9e9507008c5414ae5823e3b72551c59d07e2446a54ec0db21212a0e44880530c5e190c13d828101b6029c84881290875245e02a872891232c7c0138891122e2a1c34192831635283613e827b04262d7a48bc3c7004e21cc7d7468387de1a0a448caa30f63009c35ec27f0502019492246838a760f141d6430f84fa0a040a2811d01f504061018afe80a7014c898810080a70c3c123805302021ca468b830f04423a7c0ec8a86869301947bd4053861e09ec58b868300a61ec43bc8ed906920e54127890b11e224142e181ad12110e56591822515450d26341913080a716a454182eb0d06014c38a86db0c0609f413d8923122e242c4a883490d2a194435e405380a60c3c123829f052a0e52029cae50f621dcc3f8805311222e7a029c7730fe2209a028c05300a200823d8d051061d0e561ca8a8304fa09ec3728f468d070c3c5728b1704421a0c97590390f611a0e54186830dca1b6c3568b1715ca2e7c2778113249e1ddc3b98e8d0fe212141e790dc8d070a841878247053e08f41108a0d0c02180c341881b17591a0e1878221162e1a0c5724a0d861e4144506830f04422c5c3bc8ed9049e076c58d4a0d85420c3c123829f047a167411d840d141a0a84541830f048e0a7c11e8221162e2b9414a827d04f60e5419b810300da1de476c92eb049e076489c8a9c8d0713e49758683083112ae82a806b020612aa506c2a1053e190c1518a0c96d30fbc29d85cc95070c3c123829f052a0e3c5728b6916060da454185c712552da61878b1716d22b92506c557215228325b4c247053e0a541c78b0306d223da5a3c3cf10012c5e101830e95bb0fc409686e508c612a254dc30113992a0e13e827b1227244c48d82f9125d20560ec8a9a82032b94551881515ba04048ff8a8282032b740798b170ee239c40818a8704fa0a040158fd920d204c40804b17820601a256ecb47158d0406080846f162d0c3e572830f15ba20545514141825a05025b1cfe500152b76572830f15b903ce14f82a304fa0a0407d90c501e52d7e36d833495bb09f456e8b11158d2d1e0338e9695bb2a8c9cc8b12861f2b94032827f05020c3c0208ad9804e00823adc3ef078a380a0a0c6e502810c3e7e48aff160a09f41878b1100ca0a7c151875f0eb608d476a816508c62c7c567c3f120a51d6e5918b1707f2101c13e8b110eb62b8c56e475b88c60fe41cc806507e20fac2ca875b03fe3c14547c20d16050c3e5a3805504fa0c3c5b18b6916be3584277811322062b3c3bb845f0f423a3424284830d5a10a45af8a8f052a0a8c13e827b01c600447b9812f06c6084c19a430f968e4a6c13e8b931732358456c810500d21dcc3f8830f255e2e72187c30f104e2e7a5a3c009168e1d7c5af4b478c5e0a5413e84ef0ebe2d8c5b591031ac2044c11a8777159e3a3422f8b011e861ab435c8b6d168e182c1c287010bee1d3c2ab868ca0571ae44a34fc99f9240aa7a4d1df020a00047a4502b853e0a8c256816510913f267e48b13204b0fdc8824fd7846a10342ce86050bf13f2613e8b109f5f09fc1408fc89d2f00ec74b4f7b806a33d2666c65119993d1e09683369dbb11a40794e9780462e5a736c0a9058e02ba727c3f1206a1b7c2e74c338082101c03291e3077e221c2ac9236983314e419d48079cda423a004c80700112b8e209888f820a4352412c041080e0194412488b83be013a412d1e3244e3b7240cc2112491201e35a92ae900700148b547fb820a33c23e0c3f90e4f104c35ac7f10b5b1dcc88c457187f2104c3f8877300d204446c4453d8a423f5c25040098b2e01540328aed080e2b8c54885ad0012484c5e681050ebe30447af8c1709d614f460d820f0a56223c037453d80aa484c5e6806515da101c5488f5f182e117c0138041078a478c1df84430ab2083c03787790eee223474693771602120c61086ad0852184c1c29117075e12ec2b8874e801316b402084070b2e176402a8c1907fa3dec013853d18363d1c60b811308ba136428286b5179a002440387fb103210f424183c30892152c295856a8d6b1364020840700ca023c09080211116152442483c3026210f45a2453d804e01545488041080e) (ReplayFast.packedGroup 6 0x26de13e827b12f60bb44be48398e8e1ce44f344af85d61c5414f829504fa09ec39a87410e960e3c50089df13aa27f44f982f7056e261441c81891dee12bc4db4ac18a822a5c30c45418a822a3e5478b0a8a8315049198afe8a83150454bc5a90f6304045854541848e2b0458f87291a2e19043178541152e1ec25b3cd6d1d392a5e14a82a1048e07ec54b82190a56270a3d8c2470e521ec45b34a9783b20a8414f82950546076c54b4ac18c1218043038ac0a2d31fcc0bf9168a39f3f2c1e14b6d84fa0a0422d845f239e2b4a560cb6d161601ac3b987f10f9e0fec3c68ac096db1ca490a83c516b64d945b6492580a62c2a48cc91905da24929c9c4f31b0d4e463f5800d078a3f4c1ed85a507560eb420e8f808ecf0d340598766a0e314fc838538f928a251c38b8948a66734d49998d329dd73bac1ce4b5796ae150a9c4c29324a94dfe1018d7c9d7b081475e5377841e34a27d0c3fb1f414dc63948dd8a6b7083c6d0535384064d1a687c2031d790f9e1ee83e70951333e68793530226333a9a9c10d1a1d2bce1568af29a1b35740828d0ca66f0fbc1d8403f807e0202467c7430725232e46688cf0e2e232a999c4d909aa34c205cc0b9232d30d61eb8c3499a7334c996c10b0222331a669ccd3020a3472291c4db0a4530265e7810b18114ca608b8d769ebb3d746c753099b2e363c2708d8aa52b0114202929496c301544ca8c9696932d2408b8b6085270f6c1494ccb9996362a983c00b1b3d4c0633a86770e994bee38b89f4838319ec0e0494d81b60f322b3c94d01f515962b3856514d116ce10886b90b654a9e1a782e2837f081c1088df08147028c95341bb837e06ea97ad13d0785438e7f891789f93036c7e44f259e4a438a975c5a507d53d8622f8f6116014b9e27486b3160120864109114a5bf42647ce52b583be4ad251dc13914750b46929905c817b1a1c75186570b99016e20680350106016c02e8b29017a0b4296bc3c5112106ee0dd8020a4ff145c01046a18d421c2a743c12d274d2d1e2158b472285201e1f884630db22a54253842924fd105e30684168da701942068e868a73201c0364417882e40dc36985390b9d105e2e885d30a7214cc20b4bff97fe37a40ec8c2497ff076c0ef8bfea5a3095c89852c98a2e0692533c63f0c7211d24fcc1a50c7e18e428e937e93ef18fc315843a8ad33ab413645678ace27dc2b189f88acf15a42b38a668773221c1dc8020a5830b84171808f08e641f295fc2a5052e07ca95ac13921f941c68579070a55b42bc88545bda15e16f4811527f82063b8a8b5c1df20f5436e2ce840920453f3e1f792849d9b051437d4a3b89b6437a505c105141528568b590da941729043b891c2940f04d40828ecd23851b1609490131f391b062aa8b6a8cc711cc2388f80861b175c08691d086030c04331830d061228ea331c301142a0c2c5034301860a0c1c1808a0a858b0b14331461f8d82187c3624a6f84f60b1415841678c9a059c15b489d913a0ada524ca4914de3f3c52540e385320aac07150e380760f1c0128fdf00ba3ad42ba8a989f5f00947d75069a0d2438c8da527d804a0f1c01d805ea4bf07640ed8c0a94931bcc5244fa787e23e9a666c2f9199949161018b98906f084c41b462389de188a572caed15c922b620088aca13b023c84e4b1386962c4a54ec023153928361c28a0ca0ef11ac83b515586924552113c611044d203e0a9880ea46b196c56d5053818e414a5bec10116f920b61fe882ca0fb019c83e520d87fa4832352c3e50d49489635083eaa42f13ac8b251fb89d610ac8fcc45f100141be8379102a3df3b3403447bd88d2009c21a87b31d56063c7d5400587fe39c43de800520d13d6601d8f58a3db165c1fe85e0a3c7043420081331f461dc488149a5881226928eec7730fe248f28ebc77325691fd63fa84829f8b4b1490283d71f893d0e3f88f430fdd47067f8841282fb14b40be51a183c2470260cc533183146362ad8b6aa317184436c8af71f4d45a60ec8a5c9f43104c86c8fa091570f144554fe382fe1f847f18a5ca25b1fac0068682a1eb18fc2a050dd914208ea867c5f511423d6a866c0270d0543162cb9168a153089440d50a587c21732790cea325263c82848c401214941d698187ec8127010c04983bd018e1bc252cca591fdd414e25e8feea08b036c0938194a07f045c8d5503599c6375409c8c7aa0633aec6e74fd9965208f2524ca6f14923f3e38e8fce94931c5c5244fcf8e4229ca7e5c2a30c8611127e4c02324213f1e290847c8be317c40e4905a85bf11cc16f4fafa58a0f1c01d90cd173d3eb6047905c9333266495e4fa78db241120c3c36d030d3dee21490309ee710242ff85f90e0218727a3c46f00ce4ab2786c4631e1909a613485cc9e871e3c73888b09e57439c89b4f25880600ec1df857500b93c1676c82509d0b165c7954e0382b613326e6c4ff1f4d2eb67d9802b271d2d367928b4c974f1b6c8c64ba18416493c3bc8777111a3a347e383d322592e7e9628fcb25092e761fc915e952b0fc48eb45b380da1de43bb888d1d1a3eb42d94999825a023c54a8b10932b0154005457f8afe3a8a4c9c203041a373231ac6270c6926264c491a11332264c177899493330bfc17a8998973308346bb40bd817602f40404b938e2e24ba5b5c59f0a3d2d361f6911a9653))) (q (q (ReplayFast.packedGroup 6 0x201e302911e90071b6c30685ce8b930a6c14b81688b7716ec2e483ea8feb1b949c447e9804e0fb421a89988fab083c035877502fe14ac0ef90b90f491f2e85790da8a73076429c47c98dca49542e681ff26c11f1e26191ea8f8b0f1421691a88f6f0d440b447b186d6080412847818dea3dfc2f283d30a9612cc21e8a988efb0ba419b474788c649d239cc46f01f91cd626a845d25191cc62cb91328e57082c84788291df23d2a37bc2030c951bae09184690f6642740b4431180760c4235fc0251e49012691080488d2f4e447cb466387b2198c1d64693828a046c804908924f51a3e804814502360f7c7da464d859606f40f94643824a43fa320caed153d18f68ae81688c5f0f9483290868bbf13ec40345dd80563f8c3c091988b8b0ffc11286f50bc9169e5948164808b01142ae83be8b131bdc0d9458789ce1fd22b2c45d1fa20c1c24045418a423ffa29cc02b14ba1df473f44b19ada3a7a257c4e70c95077690f912108263e840e981dd0fde39c403b834d0166496a24fc3850e9d12562ce86050c4111fe81787e486970d2c215839f0fc21fcc8bb8d2488f304348fc434b88560e7c3f38ef909ce2d1c96385d702060d2c62943a787de009c99b907720e10e5635c91e686eb0f348df434b900a331a1a0c59d0a0a142c19ac4090c063c42185c495254905c60b8912885fb0b3c34442db86b63f72064c0c923110b5e20e90c685731a8476785d2856b0e346e64281856a0a0215bc5211dd50ad63af87b0851f165c200868e8503059c582427f8ac2002a13ec92502ce18bc32181ab02522a0a0b3caff02ce07e602a8a8e82cf059c58d8b0b0202083c0fc427b828a3c4a10bc54b263d07e657f8a8f161604040358779106201042039131078a3e6c1df82211646085c2a583f90bc1059e5478aff2466158416b80330c5e0a8414a86bd11220e9c0fc816684b72db422e8b7484af10a454e41678d1a1592019ca970066083c5be40538082101c07b403380a604040198b7d0c222e2c30782950c5e1a2414f863d0a821c345bb82d704ae362c1098a8f00aa2a440b382a103f2077c4e289cb1392177438e89bb04ba270212bc2eb00a62a3c03280330c7a18bc13e827b080e44c412e8257233626245be86110b6e171478786ea81d3102c27e81511d89014e0198a8f00a6184c2d480650a82190431e862f04fa09ec203913104ba095c2d380e9066a0ccc373849f1e1d03a62d4863d0c5e09f413d86e901d1090e2038041237e15dc1e14053951e00cc96885a902ce150430a80532492090c5ad40538a822a3c12d80530546010420391e11409096e0198a8f0a820b5c317829516ee1af4898889104b60e9c3468a2484e3211c035424382ce00cc3088b7712ee2df20b3c541164503a68cd8b028173136496d407b843223c2019cb0b017215041508295020216a430c86170b02161c2c4803303e50146198819e8067040459185970e2a014c0288acb020209c403d806b0ef21dc44468ed91062458401980e880f704040298b2d035614bc081853880a315842d482a1053e09fc13d8281069247d4421824307ba014410c88f1116a23cc4808395056a059c7748b3680670fe42cb85df1ce208944568e7f00f6094415c8693068e200c258803310a903a684b8aae81732c2c57f80b90a82014c08085a90c3203a409480530a8204042d4861901722bfc074919300a606ac2a081010b52186457f80b904fa09ec10f828f13121d0450840e980a60a8414f8295054603a415b8103024e2d4427382d98d6201b215bc0e900a606ac15b8814835709ec14081aa856f0404029828f050a1ab48b088291df24142147c1d915190a1613e827b070e0cda074cb23020216a4175827b01d2040c29c821f035a23ca074c63d0c5e0bac377821f142102e65608541161604042d486170ac202e407482eb043e09f413d89bf137a0bb417c89c1107212ba074c053024e2c0a05cc5610202150407480b9042f165c59140e984fa09ec4db897f0e8e12bc07482f905fa25ea074c27d04f62734185897c8173158438a827d04f603a405c89d9139a25f439a87470e821d2c4f089dd13be276c349864d056e11fc41d40b981d21584080828505b2085c38a86ad0e821cac39c85b1112a27a44f2881f05b60adc14780b8842f03a4029828505b204042d4827d04f6085c4f389c0842f0e1c39a8b13042e272a16cc5610e2a1f243e5883d109a0adc1a089e50e820b621a0c7150e8e1d1441c89e309ce333216cc71513ca260c4fe874b199a11fc4f842858e2a09ec4e7897b0e6a1d1c3a0874b13ae274c4ea89d10d2e0d2c323847f05b245c435f40e980a605b438a827d04f60d8c07489cd06820a144ea869505b21f1c42987d506ea3a944e987310e8a275c4e884db24c10a161a087150e7e1cac39c89d113ae274c15e83750fa63bdc26d919681d30d8c2b0805302da040438a82b3113a0d041ba87d70fa61f543db883d0f8a3bdc3f482b701d21ab439587390b62225c4ff881f05b60a3c8cb40e982021c542a082a1053e0a54151827d04f60cdc5ac83f9050a2d446668edd1132261456680e91a850a161428899130a27f46a1874508f227ca44ec27d137e0d8c13e805302da158444e81010b5209f413d89e7866e087a44ec2b30e2a1cac39c89e113ba227489549b784fa09ec4db82f11535) (ReplayFast.packedGroup 6 0x4dc61038d8aa6df0514673536da1f633929b0c08f023640ca740ca111d014d462eb9103198d4c8e54f8194a63f002c707531789d22c022b2c4d30ac94c4e56f8d98a0f30dc412890790309485e0899216a5d7140c49952e5a6a23042593c1f711bd11d6101904120a2076c70a8d45164e1de2212c47513f2109401052d194ce0faa86ed0dd0bf14aa6033909b07d52c9e76c8b26a4bf497c6bb52a597da07640ef8de0a51b08446c652758a060662931d1b5185d30265e4810d181149865f4811717dd433e1f8859d15de103486786d2a4b3081c5f452518a0a231a70cce19022e37f2916c113022238127eccfd91d4d489608b9221991604343cc51f9840e36328f5c3f125c9421e21b9086a38f1ecc8e38b10a3b31c5428451278b3a180c2fa46738cde19cc8934f6387e2180c7b151d589aa4db2087c45f021d3f362318f2a8b4316847e651a989e649428cdc14522a12c0e0858d8e8f33363c87d8c42827f08a43cc813e8f8f1b941f78611070a1f1c3fa8b0321cd43a61f786d90a022bdc98090e90ba5465e89a90e4a317343c3e7516f83fe08348b751898a022ae28b8c60323b145be2ce8aef0c42365a8aeca8b17e945668288d78a2a7140c4a1514ba28e00e2895c129153e280288ec21322b1445e2eb8bd0a01f18248074c8d991a4c1465a491586062452807c2351d36403a885c5012625436e09488548633183418c50b9a2864dfa768c59d1da1425e687864aa11304a47d3507388fa35da7bdcf7b25210cd62ce8334a0e3080c276897696db14845b6446b87b211ac7c091f4a0cf475c88c50618416274260ac701182940be9878c86a00b4dc46424ffd8db6186a7f9caa31bdd3f7636c930110a93f5e66890631afd3f463948bb29deb117c35c8ef4942310245084fcd88da0faa7dac4e717dd3e5e29c8c6a9eeb0e4c78889269dbf102c76f4f0f86be430a726c60d0a1515b615782a902c215b24ccc40d07e2167430089990da645b47268f371e1d3d8e2ce8ffc9ebf1ca463a4f119e22361c1b68d769eb7118c20583ea9e5f13e42718e5c9e4b01546bc4f239b42245c63a4f1d811e427483e4b6b881245bc1cb45538aa62daa788c3691ec53a06204916d1d020faa787c6e50b991b3e30286ce9cd7083c73546cf84261b3c88f469b8d3611d277bc6231ac93bce1a58d5e9dbb0d2c6994ed1842a1742726c60107e21b4c79b8e4c9d8b14b475cc20d21153a967389004900310ac27388009d3719e49b749998b3a183c2068fd722da154c4cc44c988c61322726c2152215380e1b582529a8745dc69a4d17a1b245da678c1171ee926662ce840d00ca0fc44cc900c83bb00ac1fd81dc95b3023c56c4ce7823649ea2a0c4d10b52040430886d90a6e14fc98083f11eda3c8a255c6d907e2039c0ff908509560f942a04ccd9f9a3b4261bc13907fe04348334b758b3e408c4fb48358cca20d25b6c429240912067978480902737542b1c7291901153614580a6851b20f44098563051a15325acc7190e3a2552249c49309220cf25a8c4431eb12cee1f892e520c12cde86a882688e749ec7dc8473254d2cd623492a8839710b425141c5838a072c0104b2d86ba071a387cf5b244a1c3a591c165010d2c7e0ed8c368f6b339c3da8cc68bd717ac3ab4217808244c42038221042e0f0a58dc3c7237d2c4e0ec81df1bdd2c161c3875690470c9410a4699842201b2336d0ab10462cea324c6990cae3fca2b1c6490ac619b2581c6750cee1d3a566cd7b044a31b2560c0bb0f6d2aee3408644953f06ac8a54a8585462a1245ac12b11690ad630582b48f8f084c92c474789f61d1a1a9c4210f8d0116202804484830d4c1204a9da6be445a54dc4031ebd2a5e202937a951f037498b4a8d88ca4472542c29b26e52a0e8ea91be8d4b0f6c3524a2387e2462a004c16d0011145e28b8a228f5b04e466345858b0a4a4a3ccc7990f5926de63589b71af129360808b5a890b483c2424a2b821a33c2156c67905520ab433b8ef2944b148497b4a219ce601aa508c46d25d526461f790708ec700ec3b14987930e26444c54a0580ce11a45674a0189fa3df24ffccf3087527f60089323014d103e1fb840e93d3117c8f349e789ce29324f2cd97040e361a4f0ca2b145e1c6c51049df8f960fbc1d649dd8416089474d49db878a3f4a4ecc35103120e3a34fc69f0ddd275e75c845508b22872326cd3309ce34c214ac29705320a5414e829b22a510ee237840b1c05107e20f843a84b3096432649d588aa3b82371c0c70dc5274e54285ce93a3018c03649cfa0d60f0a043d073010d27361678aba939717d40e485fa937f083403549bd8b3a18042fa49bb885e10dc78e49b7844a368a4cccf370da521362548293109926161018ade873b11fc1ce497f8dca25fa4c1c4670d3612a24bfd2550c5e4e224bec151033125ee290822692ef0fec325492594be29843908a42920314043098756916b140493148559f4e183442a45eb8bd61d4244ec7730fe21e3224bc3f709c2125a44cc20b0f9d225e75192932371125e24b8f4a912b0e1c6e648559e6e43ba429c7f122f10ade21482b6909b3cdc2e64847a4ba129a41dcf6d16690eee33d8679077520e6726925c8753080c3e7401987da11942338f81075210cc1ef83e51eda155428f8019077d20a63f8881f83fe16d240ad22d00ed)) (q (ReplayFast.packedGroup 6 0x10140f38d9881731ddc74687a10ee21efc089813707fe02e407041e780ce00ec1f78cf503ce408a2b5c1af0196348223fc5f31b15079e96283c70776426a0d7d139019606bc50281e708fe15ac4ef84950ff6313408291c30ee61fc48da8cb51dfa2a8a3fdc7fb22f9277e89c8a050ad631cc3fd89df18851fee08292b88ad7317c6638fe50fce3be48288ca518aa125462b447f835e079c84a8c6a83cf06bc89c80cb0b3a0fec0f393c11a4e11fc1fd8789270d11fe3e792f703fe3f1a139d1d100d1079e0d78a0503ce09cc551909508fe12549da809e84e706bc0f3827307f628141d4856b092a37546478ce28ad7281423fd2e9137e1fec0344273a12a06ba0f3c1af0196425468f41af835e079c139926d18dd09ce0d780cb18a5079e0d785a90202079c4448c6a83cf079c0d785a90202032c2b58c6a83cf06bc065847f18b2324c8128c94835f44e41fd81e704e64b1c0d784f5132a192c1018de893bf04447624993804621e2139c5a9020209cc44489931b351f7628d83c284e7079c1fd80cb04e6264c3ee8dfb041a4e1a381c0230e0526a600e89f884e7264c0f383fb04e611fc2678dfa93274e640f3c3fb2272032c0f392c72382357a44ecac91d661d3a0f3c5a90202032c0f38d1f111344e4202803b07de4a1496283c70a6e3cc402283bb106a1b3c7ef82db9cea3e920f3c1e707f616a40808405019616744448d4715ea0fbc96283c704d61f2c66482da9113032c3ee93ab1a791f762d481010ad710142ce83ef004a0f1c7a383bb13be3324097885c83cf032c89c81e70ad6357c8718d5c8e07146c43c456ba58e079e0f380cb0b52040468f9139080a00ec1f79285258a0f1c29b8f31008a0eec20e88350d9e4ec2267c20d0c95079e06584cf1a3a44e496381e71abd15169778fe4899f032c68f847f80760fbc94283c71e623ad47ef42db825e2222135c3ef25524b12117d0271ec507961b48b18835f13d40d740b9888e02e206cce291c7a160c71840cb85b644e401d8ffb019603642a28d99092a281489c84051b5614b40f2938918fa076c23f8fe483cb410429693050076361c6728ddf0cfa0ffc26e846102723f943f287dd0ec21efc25a843d0786152c2b540d98196281416d91391ff603649bd81e51b1636ac0f3c52d041a40f20f2cd8b1c1e33e470a8dd11326042c1b581db1eaa01ba06cc0cb048e0a040f240cb83ce0b6c7fd84cf0e06032c89c8dab20822bfc6c38ddd09d210ac44e40cb9ff60b6c0f384cf0e0610142ce82470c0a084c88e92d5050245b4135822f10a2036406593bc8e0744e4202859d0c0622548b68703227226a46f08b771c5238c4101842b08ba134c8b2810d1e1e34124d4d04115fe37746ef842b09a6227623c8f0f19c91c0e506860304264b544d4826b10a117ce106900083cf0b6c7fd81e6899f3fec16d8d9883cf36641d981e685b744e47fd84cf0be60b6c1759305092a1c0c641935319191c0e381904121c63202381cc7b26a63252370c52d25ba103a16dc5f3099e281489c8ffb05b64dec92286e126ca32fa370c6e1208249146bb93a318811b866448c45193a227465245f3899e0fc47fd859d0be61b9424a86e107f64d3c97992f68dc33ae49a745458dca04ac9828a051ec6180c280838723021d4c3ab854512de1c0c8c39279033117ce20284cf05b64dec89c8ffb0b3a17cc1fd83f1269e4bdc0ff9175228214842ea87f108521b7c3b9868700d2040c01180db202202a4556801b061619748d245f393264d3a16dc5a90202133c0f2c4050b3a18148b6803b0046036c0948f4d052a0794819801b003e023416d44cf8b5204047fd86e10be6133c89c93c7278a4a049e3cc9318f6139c9dfc6b120a1133e7fd84ce8be71b842d481011ff617cc26792c707f64eee9bf87ce9e1f047401180db2422022c969808f0cd2051c0a182870c6a2b6c94a82b08be71b842d481011ff6133c1fd85f3276e3ae61018d78899f44e4202859d0c0a084c88e92d522da09ac11780d910a2032c26746e1a2723fec37093bb277e3ae49e2924515bd3ae64ca8f0f1892322c296810b1d713c3e787899506c2422a9dfcffb18d64eee9dd93bf258e26547f287e71df226fc6c653bb9b360fec912cb7f095d1b8637093bb227245c491293c598fe41046565225a5a610a41cf87e10fe63b8c8bb9224a787045c46053bb80764eec9df53c187f647029dfd245269d3a069a38e448dc33fec8b889930dc2324c64491dd137d1b861fd93b70be70ea46e944cf93524ef2065c4050b3a45b4542814d0886156c2f980cb099e006c1ec8af70dc23a029dec5030c4945c601d93ba9353084c8b889a9024e40429ddc02301b60a549b052b38742148495953b9842a173a9dbc3fb095d4ed6101934ea767080c4bb53b19d6a4ebe93e81f5053611129d6c3c71fbe3e940228e74a7570834257426b84660dec13551d58fe21ff48ea53a58b9a1ab48ea53a38216422a800c1172115311e87d8c469e1f045c0868c428c67189c31942db81b6008c3028a9f032a0b6c7879000a11714b484548958c061b6c44a539f87ae0f7c85185cca73b0fc423486d2858b0b140084fc180463f02876d0ed1a412c262728b088f5b04dc3d6537383fe081c9b942b787e2173415b84a0a713328c33e8ca8a6f708545775373a4aa362a7b0c10d1ec1) (q (ReplayFast.packedGroup 6 0x347c635802b1dda30dc3bf878319aa1dcc40489bf00d612dc6c481ff02623ee45c18af6864b07e426a83f701960c942ee867f0056406c6c0467f8dee320a2eec4d507ee18148bc864b0fde1fcc0ff8e7102fe31cc5438a5d0442073c13383830f110c960fc84d507ee032c192864b220a080c69b432589aa0fdc20285a902021674302800b22da409462f8d4b00560fbc61b8cc7255247247f641f989ce07e2117ca870bba28820fcc0cb045e17640fc816d0cfe3e5489682210f9a0c9458b8c7a8f9b05b42ec832515be1bee1018c668cff05b42ec8325277e320a192c3fb0dee1bea0fcc22f01960c94896867f0f9a34bc0fc8c588f9b41bc068876d18f519fe793811306950c96065822f064a34dc0fc8c5e864b032c11791030ee61fc495880d10eda320a117c4e701961764117816d064a44b4123800b0df631aa192c16d080a1674302916d048e16a408085d900161bec64b8cb507de418c62685d7021a117c77c8e6123ce10a43569291056a14dc3e58cbf017a0c9433f46fb87f600ac88091af0fe21fbc3f987731ce205fc2eb807700f22974059834d03a604fa192c5a90202325c1928cb4845f032c005822f225a31ac8fe8d1e845f31cc8fe8d2681970004065822f2466199e1fb83a917cd194637b8c02845f032c22e84d507ee2bb420285a90202167433386510a8a0ea4117864b082244140ff92450fe21fcc3b9817f0bae01a44458103019a346c6bc8cd1004e40249b7808f07de4aa4053831b24b9199e1fb8041080a155c4de83c30de610f48924651819648cc26a83f70c96080c6c040cb8002032c91984e7277e2f9a065c0cb2466194402084051092199c2ab89bd0d2b131c1e14667909204c40208ad11b0233740ec80e48ca3032c9198dbd10b235fc4c28d9c8197000406592332262088440d8be68197139c06540e5821a117c07240cb95da01942d48101246619441f793bf1afe3f5c3e585d7021a3be40658e608ca344c4110881b1afe35e40ef852d20aa42ec0869245242633422f9c3d30965169e21e84b28ad7141c473447587de19f41a0cf2111d90cae38084ff071a44d44f543258e0e3ec483b909925210c760ef83fb251e2972117c09f00523e6a0fcc3fb22d2457a0c2c02b1d11032e2149290813f345c74440018002019418e8aa3013e36a406581f9030a41443bb87a10eea1f84000831d273a44e404f90411a0a2e241178e3c83f3000404f81f8863b032c000809f030a0c74192913906560cd68208e28865706140658001013e0c7419290510eee3a3489c811306563ce4682432b8226080c845432582da01546ee8ce50f6a47ea18ec185013e000418e80351326068489c820320a21de43d38e791b550c760c280cb2272027c00080551bc23774089842b2116428492292131bbd032e04f831d1a4200040328e9701950c7604f800103f2061469082032272466c824831d1c523414718810d105e01ba18ecda70406422c16dc10d19ad07e602a8d7a835f0fdc9dd40cb80ca4e745769139006a01542068fa90df6411c0658ea6813f000404f81af030a44e402a806503f20ace778905083f307e42968ceb020a470c27a8773168e1fc46f491b51fe507e60b6905505221ed40828aa319d106be89c800100aa01940c281af20922a8c76e90510eea1f847f28ef2835f0614000809f035e414410187750fc23f940fc426b8b4e02020fcd1391ace44e40fc8aed0b52040401a8055081a01947d486fb208e3a9c06581e71d0107e69a38d12835f0614000809f227201540d78d3521c634da0d7caed227216a4080803500aa10340328fa90df6411c75380cb035e079c0fc40cb959e119c1a982e9019507e602a8d7c83cf117c0868800835f01546684185800206140d7913922aa367a0c2c185000106be6b6881a830b01548aa8d7881972b3c23283f10b3a461c1e1833b201644fc2e6911f0cce08541c09374813f000402a939d013e032c89c926d26fe01ac3ba87e11fca36d2070c203270d032e00080550b3a032c73e815b07de3c2c11091391b3e206c6bc40cb813e000402a840d0b3a079c9ce80cb20a21dcc3f891b51b39032e6ea90251ba502e61b1933e813f00049ce919b00aa10342ce913903ce027c0ad8f0b044202e476e881b1de502e66a5881b1a5d027e8cd913900aa027c7798fe50fce1f8477c87f320a2350c699409f9a8e34bc6a487cd20a100062b58001035e032c05c809f140a332c24a8a052272041467290411a09027e05c856b000206bc89c80e1154611dc0c282eb092a1b9404f885d110a080c434832b063a0c94436886f10e20acc328869506e249c20c2c3b3211636aa070c1af18da000450280b90ad606bc89c92b91a0a282c71840b9800206bc84a8d9880eb44e49d64001800206bc89c80cb00ea38a47f287e71df243b203ac001253615aa000c56b035e44e4202859d00022ddc5bc8e291c1e22241f7928504d6362c2148d05041a117c90b40018ad606bc06580e103f2324467c8e0b0266008c089913922061dc43bb80b91ce239bc3d08e8d1c1a459c044800100ea13ac1108b011756060c0c2833506821ab421480cd06c63854056847505923744302892483f306bc0fc8b0b111107e61f7928500760f1c798841d080a0eec02292c52272032c664812f1fbe3ad416d81f910ba2642070c1af0b3a) (ReplayFast.packedGroup 6 0x119423383f700d6199c32587711ec613847388cbf235a3452078c09f003a0b4c20285a9020216740788f950c0244b42ab89bd11420ec42a9823b037a21940ec8d788aa71674300916d07e20fac8b98f371ec50ec630083f10b3a1f24922806b0eea1f8495940f1813e007400082d3080a0fc42d481010b3a07dc07883b103be21941f58aa308ce11942a98203167a17422a9c1df00d61f3c2a9877307f614843f88f630f1a32ea1d8c3b10df721940ec8d80876310141f8859d07d62a8c233846517460ec2078c0010df603c48f9904119011bee1cd8aa3079a21ca078cb1301e10b4e04f801d05a60fdc1f886d30b520404576847b07521f3c0ff92450dca20e46bc458983fe080c92285891bad199e2d481010a4242642a981d91bad19461f88ed088f70fdc2ce934703fe4914512847c85a7027c1f886d308ca119c0328aa30b5204044cc8aed003a167458982d308f617460ff8203248a37542c4d09908f911ee04f801d0b5204044cc806515462c4c16985530a423e746ce43b18b5204046f78e1f20a242643b98f630fe21e3472b42d380ca2a8c07890411afd03c66f7905104061db480d8779207a3b8406680031db21e9c290842903623d8c1418e57234e094c1b58d8e803b125491982d3003a03c47ca912d04422dfc03587711ce22a1c63540f1892a03c494183f706c24d12078c3f70f124d1200ec0010b520404919860507622a8c00a801d01e212dc29085a902020ec45518015003a03c424a847b03be154c94183608aa7405c80c4545896e2a8c00a801b08c610142ce916d07e2430c2fc87070ab608cc36f853f0cca0f3425084bb1e6112de551801d002a006c202859d22da0fc42e686df0d9a4634119c4630c8a10fc7988427085a0f32078c4050b3a18148b68f950aae08cc4de8a8507861c1c731939b087e3b4c2c6855301e111ee3c4847580d61dcc3f8917518e50ec616984951b1e26fc3ba817f0ef21e9c10683b103be3a2452e80030b1232521d8c9bf0ee61fc48ba8c95225a32d2169c6050016077c7f2852d21761f843ca916e835f11ec2eb409f8002027c0d78bee8197181420280ca836b2c5400541af835e4a0c16983f7013e06d426d937f0c9506d604f81b4845f0fdc76d8410835f0b4c04f81af045e00ac80d854509b611d2117c02b0656406c11741af85a6027c0d784b70762174442c8d9a8ba30fdc6f484c584064d121d8d233096d06be04f82d3035e0cae919800a85a7027c1699283005601c4195802b20360ec426285459bd244b46e944c58056406c1d8840508ea36d48968557137a1c0470e44758c0a0fec8d7864b0fde1fcc0b781ff041a39c40bf8a8714ba08840e78f9504ce357c1c18e00876301c4005822f9bd23e54110822e865739148968e170016406c6f342d3813e00040da82d30ac2077c0fb832b18fe4efc475860309e632ca195c09f2262088440d8d7c85a7000404f81b5065612dc262913104420b4c1d8847510b23872262ce4510b2385a25bccad225a324a195c09f036a0b4c195809f26fe3b841d884f31b0e11543b6447597fe3a7c6f443b1880a1c0489385571b690cae6f3820313aa1db2169c1b505a64efc63f42d3a262088458b8d7c836b48cc63740cb846a1b4c76a84c52185027e00080cb013e06d42b082d303ee199c19283fb07520cac6004325976a41440ed877311d61fc4301878d17890b4e0da809f080a000430283250762151426a83fb0b3a45b42d4810122ee192c3f881ff0ee6175c5e48beb07de0b4a1d8cbf10657139c1fd9105235e1fc43b985d7179243ec5eb4325813e032c0008bb285a74aa42e841f9a1f62f220dac09f019600040da81f9258e0b4c26a8325225a19fc5fd432589aa0fec32842d387f61014169912d0aae304c5fd89bd20e23052169c4e70ca107e65df8bb5225a080c56f8bb8836b027c065800100162fcc8968bea813f032c0fc809f250600042b081f703be06d425683f709aa15141d4864b11ce31ec0ff924507de2e9c28141b5800215840fb81b509ce077c4728561277e239c64084ff079a11d46c341b583be06d49df88eb09de13b43018c64836b077c25b8c54813f07e406584050b5204042ce860522da06d41fb84d5013e15148bb864b00561fc40ff87730bae31ac1f78fed255230fa0dac60503f2077c2b08405000216740da802b14ba40643b481ff1ce22a1c11085f90aba4c320dac1f9019606d42738325080a1674302916d03be16a4080800105a60fbc19589bf0bae01ac3cc81ff0d9e3fb484c85372552312c7d8907686570fbc2ce860522da077c2d481010eea1ddc3b9817f1d1a1fc47448a3f0822000c1e7832b03fe08344038fed0d5a4aa45808c4b18a22254621432b8c0a16743d285211fda173410986ad1602479c08b879885a7158464a83cd008a0cac64e867d13de0b4c52a432589ce077c37d8c5918ba0fbc8319351198e1dd477c810d08be05fc73091e7004e3a2421486ad0762000c19288068df7077c25bd23b22050c960ff9092836b07e40ef80cb1fca14b47c787e50fc2415485d80030f4e1fcc0818113022e07fc0da8a3f0506314c9108afb0db631e20fcc0cb03f20fdc26a83251f2a088425b85dd22123bb233fc3f70ded177637d864a896f135422e8f95044210142ab89bd0de64094300859d114244b41fb84ad0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c744a9454592a2253c390892a85ff247c49482f3128d013e17f804e8a4b24c45ac8b93125912567a992fb13e111ee68584791c5d020e01984052262020c2f690f8884f37a456f8dd685ff0bfc17a91b285ff244417f891a86df148c4a1435f974a49e426389ca8477272c11d85fa8607244c48c82f3060624421a1d3811b150d061a98f3085db253417643318eee1e8458c432b94f603f2176c0451e750b4e38084ff0ea90ab63308ada84b3298c52f871d1485088e4cd898d05de267a076c0ed1ded06d63d68c6c81e31aa4171409fa3aa45da00ec22313c5006e15584452529000e27792288003006c30084050b3a155c45089bd000606d4000849521ba0a84078400180360074000809f06be44b47ca822104b106d600d8f95044244b400e8001162a06d41af8259a5ca01ac3bc87751db21f8412c823383b2093a072c7150a05000e00d8601080a16742ab88a1137a000c072847b042a2bbc8b941b58aae1014032804113322a8c8e74003803a362c106801b0c0210142ce85571f2a44b40008003036a26fc3ba87e104b208cc0ec92e48467083411942599bba3ecc6e84233842a43740de88de836b006c072c01d013f44b42b081b51b31013e02788f2800700746c5820d003644b40008b1525ca000c0ec8ddd15be3742001c4050036155c4de8f9519e62c5410a912d003a362c1068601000226fc3bc87750f4e05fc972804d00061e940d885210b9e19242f78259009f23d417688f68037006c00e8001009e125495281f701ca027c24a84050b3a0ab458588651e29027e00e801b009e03945858aed05a5013e00d8a05009e00740008d8b041a0cac04f92a503ee08cc4328acf08ce11941a08343021601bc3bc87711db20cc4701937b1952290471b433196660cc21a1ca0515a62b5496f434199f232446e88e0d02164744563409f8002007400d8a05065610140728cd70b3a18148b682470502027c6c5820d021601bc3b8842718d90cae00e8d8b041a006c000832b24664a94000923303ee0fc4369846508ce2bb41a0803325bd0d069198215138d0cc657f92de865700746c5820d0036281402780011822383c67c81df2466374456387791db2380c9bd8e14844727cc38c89f48037000400d81f7003a4a94072832b044615ac5f68da7080a21941a1820300d6237c3ba817f19ae043445e833106de14943018a5d07de4e241a0452587de16748b685cd161616f21b7c10d040601ac3b888eb0c060dbc213ca411b510dbe45e8ca1024e109a1a1cce5021a41ec63e4223800200745f680e50002006c0fb801d254a0cac6d5835f003a369c46f83ef20c6167420288652046116c433801d0b52176403587790ee21dd43d38e7102fe4b0c47586030b86171c47488ef0a4a151440d8f57068631b46d48b0d1b624de455f82230d5e0dbc2cd813b0f1515ae00d800103ee00749528553a48a085446f454594ba31f226cc12725990d7e1018d7a86570cac00d835e884f15ac26c84d71ab50d7e020840506be420440d43b18d6e4c5a1afc01d1af50cae00e8daa84a7420474e40e5803a013c6cc40cb879a239200dc01d00022fb400e804f1b56077c202859d0c0a45b41238281065607fc1068d8b019603946cc83ef1fda1b3c3e590af2132006c00a843f1e620e9421340e58b3a18148b68247050236641f78fed2552335c6d38c6d1b5200ac61b40cb8c0a101411a8ed5218604c41af80cb04a60fbc0728e0a86bf0d7c5c1880707de3662195c01d1b5648cc195436b8eea05fc52e432b80d61dd40bf81df14ba31b2129c2351daa032c0ad83ef19f1013e0008545003a0cac2c4855300020074195858903ee4a945028de11a0a41443b88e71009e328c43291ad154638c2027c001003a0cac2c48de120a21dd43f0817f0ef21e9c76c820316ee4a941cf804d009e0ec42148003019a180c0d882531c7a0a0c1b591a71b15162624a8d8b041a48cc03587750fc22d8a195c32b0002151600e8bec86570cac00e85450aa73f943f38ef920a235ea2a2ce29130a3782195c01d24660cac25bd1f318d90ec60328aa315da10141f8859d0f92194429083a10fce3be403581ff0ba6433c2ad900a864b04dc0888b0885a7019478a423395460854449409f892a18142ce8aa308c612dc2a2801b002a14fc29b925704650076202809f0b5204042ce801d0c02155c4de88a101e321fc2a9401d803a000407882d303ee0c941d8934e864b0c945df447ba48a085443443b184062f9a169c0f1013e281400e85a902020004302849505a611ec18b9347076111ee202859d22da2a8c23184b70a8a006c00a925717d614fc29b823384661b3435543b1892a2ef418b934e85a7125400593c11fca2ebc5db87e71df23292078c09f003a0fc4000806515da1b4c9198aa308ce119407882d307ee16a408083a925be2fea169c09f000248cc00e806515460fc4369846708ca03c41fb83a92382300a078caed0b5204046008c2d20824b7c609401d813e16a408080010b3a1014502801d05a603c4256847b1f2a18048968557137a22842a9801504760f0c0de87d910ca0ec443081d9206911ee0fb83f7080a0fc42d481010b3a11ec2c481df0f9e0ea443281ff248a0fac372928318f62aa441c4589940a17442c486fb159d174655e8b3f0056406a2c4c46508ce16a4080859d0b12) (ReplayFast.packedGroup 6 0x4d49b444898e2a000427284cf0dea14241098488899f084c26744898e2a122453183631d9e49bc49289d304cd1b3e35f867f0bc6364235fc5e31b3119fe06c85e31a4119c63fb87ef10621efc367462f87e201ac03481ff0206173c57b92668c4318bc1f546018a12250a2f1c0d90e2a142407544b9880e010437a83f709c21fbc2b5920d0f7e08842a58ed509720f0a0dbc1b719ed1716109841511821fc408187df108249943fa43258a122ae20bec32502224e320a7c213028103ae270894281b3053c6d480eb01b21ebc0a7800102fa363c6e08ad70fe2336c3b98ca482fb03ac0a78001025636746e083f90dca05f48a040eb829e36a40a7800101d6363c38d8dc081d7053c07585c507f21bdc2768db281d7053c000871501d635fa2e2c0011b81169e13b84611a0111fe5728213113d053e06c8715000211fc388926f029e3b522b5c407008213841fe86f50fee1fbc90688310f7e152c7bf83c307a6169a23fcfeb08fd133e0008b87028111fe136847f099d145e20a87f10ee6207c035451189c21c548a944cf800236bc26783f709c2000451b864a899f00046c28715000203ae1098383223a49bc13787150ad6064449b40d981d636a407580d918d912de4df8e990f61036625b80d90276145a1b3c207099d04ee11283fd0dea01cc40d820320a24adc3bc877103ae074476c88311ce209442e285e321220d9c33885110a9e04ec3dd451781d6366206cc0d901d635ea25bc0eb04db00046d740eb81b203ac1368001096e35fc63883f90e2a0004112820320a21bdc3bc8ed90f62094498487230dca08fc51a44cf9ea201aa25bcdf3197213cc9d9426d89c20fdc37b826c8913298c9678a4288ff138433f426d81b203ac1fb84e118ce25dc46081ff248a040c3fa842921ae35e20bec6bf08520a4a075c0d9000203ac0be83f904da320465584ed0ded09b66bf90711b6505f66f98e4920e232e2075c4e107ee03642ee80eb01b21c5413686f509c200041fb88c112ee040c0ff92450f7205f2136c3f709c2000413686f7190d09b600084e1276609a69638dec81d71e040009207082a1fc43b9915901b309b413f826d0002036418480eb1b16083424482691c62422c08591711a0509a606c80eb00020c246c5826d08fe122498f86f500020c246c5820d0e2a0fc4134852d14d628bc31985cb14e6422c0818307153e292a244c0eb18da03ac136931f23e62fb223fc20d0002329c71d91f3183e422c0858d0901b6106c28b803b132509b66cc80eb81d615840058d9d0002036418484e1240e09b42678c8884db13845bf897681d7000406c80eb04da11fc6de93631fc911fe65c93c11ca909b6370800a81d73674075830909c209b423f42698d421c2c767826888ff326c6ff820d12ed09b637a826c81d703ac6098c952506387a184c7150dca1884095821307062bec350901d149103ae1fb84e101d6133c6038c89250637f2075c3f10e2a1b94310884104260e0c3508b570cb2292206cc30901b21c5425b8e0d1c4e03ac3c38d8b115e1adc08b842b091103ae18484b71c4e383471880eb08fd12de18480eb1b1612dc6d3426d84da254a184c0d9000203ac13683091b1e180438dc3f91b6618a627693c28c03388c2f7ce49258e32e2184cfeb061229e4702820d268d09b638a92cf0e163b3c9378fb70c521514777826c8613386c25b8dfe81d7036438a878701d50366184827f01b1160e8d6878522b50c266cc80d90ac2002c18444b7841a160a184c0010f02481c18484150fe21dcc5bf806a8613000438a8781240e084c46081030f721e0438a8da31b3a1bd40bec50314c5036638a80eb01b21c54000871b02fa1c5438d92070612230206ccd8b01b217bc25b8bec8bdf382c2f78e0d0d6e117430040d9841a03620bec17d00150c2638a871b240e10543f887f30ee605fc4df8309180e297464443099c3226fc0ef8c0681d70c24075838300023b3c3c140eb8706084c184800101d51c6e0c9878109c213b465591f31c890c260008309259e25d42ce43098a8a000434488af0611135e2a292cf0b390c26281859a85ef275c26b42f585ea263c50482f7141d0bd617a830905f628e217ac99d05ea265a12cc2590e361c9438f8a708e370964525871b148d0c1618282fb147903ae76380eb11451e0e457850304b11e0627684e11c2d1da67708e128e6b23ac495824b12151c86457915281e303c478b82e08d131c4438582970c521a2238ec3d721491c665768f6e88d711b42354473823611ca357c1d9163d05060a086ae8d773cbc35d46fba45a2b82311c67b10690a8615086228da7019c56c418d831a2b02367c3fd0f011afe1f887c88d5f04b44bf46ab8b523af2333c0011ee500661e280188ca30e344804649874a1afa311c2ab15e518162738b468c07363c39a8d8a8c03045c8f344f189b63752041c0410105135e50d896681db03b430084d709e2354a2c4ca5f0b122982076c0ed203e356a26bc4e509ae3542300c4f90c4613846ae45ef9c16135c70645d191d6174447f45d385921d3a2e8c249121516f699984e320fd16764a789530e2e25422cdca6314c21c6452142f9920623cc17c88f485e3136c49942ef85de0bc418282fb12350bc647a82f111ed0bbe46188bf05de23122c4c71714c5020e20280811652020a2b5c92b129e)) (q (ReplayFast.packedGroup 6 0xce2060cdad0e4606fc38f8781036a1ca43c282050e52348409b87870f3217240b482ab018207cc10c85d1024a49dc87f416982d21edc95f863c8f33086446847879b16087c1b488f71e7e23420dac1bf03421c7c3c081b4820f137c083463d86b61cd2157c2af1f8106d639482050c7a048c0b181b511a204b410f463d8e521e143c3872908d20f240118f9f213a18f23cacf9f213a40440b44787840a150c29793348f0b058c0da88d68f031e047418bec8f0336c438f8781040a01ac3c2821f0792285a3c2c7750fc244ec21490aa8f034a646d5472d8a5e150c1028a27043e44ec2148eea8e3f068438f8da10e3e36dc0df8a790e3e36b2392c40523051c8e3948c6c8847108421180fe8e3f1c7c0df83f71131152e2a58e0e8e3f06846cc8f4b0eea1f847d98da68e3714044a147178aea3bea385cfad0f651b3e9c88a96834306849a981be81731ab405c46b187ae4a120d0c1a11b5907c644392ff015d07161c386b10dba04ac1649314834306840e292a503ee08140f845e3822e1b3a0e2c1a1078e00ec01282050bc63ebc1eb83bd1df6221c0e2870b083a1924902470b8c6e4eba367d20f19e11ac628086dd1609192631690f48bc7086444d454b8a564642141c0d10e5906ce71487311c5906c622e92168343178c0df86b11f323d2c3b883c5034206c43248dae836339c43678fbf193d06867a587771d1a1de441887a7040a0f1403291bf11222164443854b0e1638b422e84d303b233c40138d8b0772049c0d081b30362148414192ff075d1c2e0208407210247b2358c6b117d9178e0df8f99078a14143858fd3080a011490a85570cf6178a385cf4b0ee21c2c6ac84df12851c2e367894309be3542367c5971102423235fc0ed12851ac61e58205265d1a8600387a48cff0fec74941bf837e35fa0f8c219138d06fe0f881bf0cfe36f20f8c1bf0d4236fc2a181f1129614ac70f46a1837e009401d83c7114a3ebc1eb8efb077a1a2628d83b88cff07dc0ed88ea83e314bc0f845358416076c88941bf837e35fa288c437085e20ea0dfc67f0a6a14446d486891cb638843948cb707f61f3c8a081bf085226ba344cda90cfe1ffc6ce468781b60c4233fcf990a6900661f69193116a0e1c9af80188a6b14d46d48db3247a1fc43ef8fb31b3919961e28557080a29644ed46498aae10144ed80450776178e7e5939121b9162627393b28a2335fc6d485891ad2144465b83fb01c114466b487291c42216472c83f90bc6391c2888c2f0963076425845e389de1bda2c4cda90a6a1624105934f268631722cdc3c9126d16263948d9c8a8b3cb49274535878a24da021c3ed078a1fac7e9800d008642fc1d5451187da0f2c01291f50a6a30ca272c3c5264d1246105849086df14141b744d78d62493a248c21911fd0e4611f8a028663082435c8a2c81d705f4866800101d60a4e37a84dd072103ae13680bd82fa03ac28880bc82f700643ad84071e5503961f792c50c923f3a05ec0010e2a02f47678feb01d602f40be817b01ca12447e7417b81d6000438a80bd02f6039436f86871f1207dc6fb86af11d502f60be80bd16d2000438a83310a7605ec2d4810101d614242ce85030cea439c149812b27710ae680983a507cd02f600084e105721c5407280bd09ad0ae638a8a610722139438b897514bd05ee270817d0e2a000415c86f502f60cc45318511a05203920bdc2b90dea144205ec17d07de1c540008ea3017a05ec34388970e3a0a6c14c862d001a111482d83c287231c5453192cf1d9e0e42288c7150002144476789528a23000438a851112a64b3c2a245118d12254a272c71509c90ae615c81ff07ee138432544e58b360e4634489248573000415c8a3711fd0cc63508ecf16d10c260008dc485730c240be83ef0e2a000410982b909c21444284858886130004184851082fb05f46d4817d0662178c19883910dca139441387f10c5f1dcc3ef862e89cb05f46ce433181b20cc40be80011ad634d4267c203249112262df900c866305f46d4848902fa036438a84cf09ca0c946c7836d09f2209c3fc87a306611396267848902fa03640008d6b1a920fe4512841a899f12240be80d90002133c27285e39b1e17160888b3689cb00040be848901b2133c10984e50bc60fe427c85c48b13084c3728af707e21c542508589139a166a2f1c21317520502272cb650281133e6b58d49198e0fe427985c516062302244c17d1b520e460be8391166e044c6d9439181b205f40008d6b1aa635744908d4882fb1afc0be86cf0cfe13942f180d90e2a122437a83910cca0e4c788870b03fe1c54788839308d2476400084ce8e170fc438a80010572292a332d1d915710e462f180d90cfe1b3c0be848907fa1bd46bd839119ad133e52286a11d9e0ada244c0011bca12246848371170e2e142728715099e07fc03587770f420c941988d8a899f0dc438a84cf1b160e4c1038a12899f0fc437291eb024a49542e78a8d0cca40da244cb891d82470a1c8c4e51712118409a92d90f350cc69818b1882fb1b3c06c85e30cfe05f4198848907e24522198c4891b160db42728ccb072207fc98e833100dd0e4624480011b16133c37a836d07e2139438a91d900020ae45228391137204d466b417d8bc619fc36780d90912362c0be8c6c899f0db4272811100d21ddc3d08b190262) (ReplayFast.packedGroup 6 0x425499c92a1192102e601b823b000e082c05c81b50e56277429081cf0046036c188927d03661cb42a541b59c5a44ec3a3842907da1da205cc20b1b1602e408581b50b2e08947a58b950ef20c1c78241b5a1f6342205cc007041613fc0368779111a3b6441881b5044a431445680b904a106d62018e2d08c620345c2803b0806070484a8e1320ae38ec5a88762800f41240038ca706fa0adc6c58387041613fc0368779111a4314356875301b6049c0cc895d1356131c0da4007800e043487d8cd6800f0df46c583870806082c27f806d0ef2223441883a9000e43149ac88ac800f0df46c5838709fe34245c2803b0806070410580db024e0664098814d02a6468c7ac80070a6a38ea1d4c83108de052426686f3115a36ba1bec4030416045c35c806d0ef21ddc4468e8d1d0a43ec684845f090e10a42158e1301b60f1c77d92050aea49f2186c10b188d0b6e2149338856f0434623423b806e102415b823b1c5644e471c82db2082384216dd139004a0f1c77d83ed0ab6333211dc2b7006e1c0427f820b227208ec1c382d31b9a44d435686dd0dae38a44b7852924fa382a11dc2b7006e362c16d803b0e0210248248d99004a0f1c77d8f310ab6369c40783ed108608ec1d583e90b4a33d431142dba272082c01b8ebf05b6042c40e8d0485b744e482b8daa856f00dc75f870109fe44e415b838705a6373489a86d712de49f416d8d0723ca384216dc20b26250ade6d68d8b0d72081c23b80371d7e0d0c89c806d0eee3a3410d82b71b320f1c47c42b78856415c3a4848684e7036c90c42578b4608ea01bc0190002050c01b422f87de10a41d293a48287036c0a141bd91722504228844b129e162c49f414387de413c1e39285258a49f401d84310a6e39941e090c705564ec201bc0190b52095c08080370286018601a83c915da01820a1c037003200040a181bd05b6361a0dec01904ae00040de81e9a40e0ea20dec257003200040de83f907ee410472a41bd8752095a0a1c037003200040de8720806f006412b803707e2050c6c385010db24bb400081e909e231ec9038dd51bb640d46718411091611843f888a707aa176c11741e9800209cc1fb84aa828700dc12b81431b3a095c00c8037056e050e00c8001028605d40f484cf1cb90ade0009207098909ce255817587f605d20f4c5010955050e00c83f709b64d1c20881ff0fe216d437286d913c900de12b801900020df46c38037056e09cc6e98c7b165e008c06d831103d2050c1868ce28287036c011814284e7136c1fb9347082207fc3f887df248a09cc1d0403786fa095c00c8001006e0ade6f98dd51242379a01bc37d04ae0064000847b1ba631ec6ed8b9d0fde00dc01180db056e338a23dc3f7000209a48a1930f1bd10df612b801900020df46ce85ef07f2450c6d9437da6a6095a0a1cfc90116051c0a18a6e856f046c969808f011619a41648adb2191095e15b825707922b2a15bc257056e00640008db105b7140436c9301006a019401180db1e9e04a47be8b971f4e43bc0cb837d0716101c1a98575139d0ade00c825700020adc0de8e14856f006412b82b7115e38bc21584071d9a11ea15bc001037b00d4032802301b63d3c5cb8aed080e44c44248b29037a052c5378ec312e2482c00881f113ee48aa12bc0191b62095c6bd42738a42200a12bc62f05b6140436c930104ae2acc86d42578a021b6498082731b52089428083f10db24bb498085a904ae293467c8855020604ac9b8900284af089428083f10db24bb412b83e51f4e080c66b81032005095e28086d926023ffc9b98521056e3bac12b8f3684e714041f886d925da000471a8b851a122154081827285b709b46368da905b6382c82887711ce200dc8488cf902623f2216dc2250d16169c16d8d0120a239cc82542db8856134c10182db22c91a2e6d3842b09a611741cc820320a23bac8b287710a42045c738908d1b1642442ca86db026217341ec8fb88c5f000438f868b18da36a4112850107e21b6497690a91a0a383c825862f0efd1c7e6368da900021a2c112871f103638a238fc0db0046080c82887711ce200dc848813124222b7c67c468b9c26410471d426984d2321a126c24d1bf6042c67d424d822e28aa0dfce99049900660df80c10e3e378c1fb80191a721e143458c051e9233b40e2910723fe00a464284070102048c7d641c59bc6138c0e290048d17378c69c84e307ee42548028dd900e2282c67684690d1610a4091879480331c7c0608d87037e1e146f184db0a020fdc3c384110fe21fbc32587731ce201a408187990032373a3cccc051bc640148808f77157d1e1e3c390951bb11e1e26d83f70d164d1c214913b20611e1638f80c11bc606fc6f584d507ee425a3b2c637252a3cea38fc1bf0eca1c7a168c12d05a11e061e289328ecb136c3b241c5826e437a00cc501003207123b2c3f7041e192a346c2c90d1a022c3b24723841e25da350c20f0d42468a38fc0c11af519e61eb83df1169166e33c83c087230f8c2898efa834337a489c8dec8183068406084911b4108164db8390836b113c4d340c18e52081463a859b036a030410281bf17ea00ac8348d28836b08140da8dc88c7b4d5c89d45d183b2487a2cdc59b018206fc10283f72382370a102c7ff018107ce65f9139198906d6060871f221606fa0b4c2191cd2))) (q (q (ReplayFast.packedGroup 6 0x1941f986170bda17a41e183531f1902fe01a8407165244c478f8844803f02fc6cd801f017e06d410084cf193506d600f80bf000236841009139036908062c4801e806f138401b41d78856279a0d9ce73212102fe0eb8127000e06cc06d8023007602fa0d9c201003e06cc00093b519624c3c65641b3840606ca05fc1d1079215e49118a99080602fc44382d70151075e10081d70002007c1048cb103e6322a104c01f040247e49a74201a502007a0f9c2072491075e00f8d0f03ae06ce3ff81b283af343c56f41438cd2107c05440318e7e48e200fc00700621c54039801f006a008c06d924a803f080c0a1800700621c54039801f03a3008c343401f8002073c00f413b827636a20a1c00700621c5403991390c3101ce30e80010c3500c66cc80070066050c0308203000e050c0f9856102da080430680731c5e2e346548e430802089495b842b00d63bac0eb81d10ef21dc43bb85271db220c47388e8d04a239fc8488031068a1f0c3c58857102e1f5c2a791290bc217942b285990df1080656f8e2b1c5a14bc39541f38c0e080c56f8e2e8287080c56f826c803f01ac3bc8ed9049e2b346d74007828607cc00f8001000e0364824823b07e2118c27e8d7b041208046c24209847e082211dc1f31af207cc11d92811af908ee00f800701b207cc6ee837d1e4e37420f9c1f30287007c1f792c50002036c0a1927d08061c5a104c9b709e628ca100cad71f221fc20f9c00703e6007c00380d9209200041348209260a08fc5668d8b042a08045014209800e007c06c904918da09a4003801f01b2412411d840307921d8c6d38269003e001c06c803b20923664112800109d210ac11f8a3114660ab491a820884771c5411d8c911946327c9c4852d03b610ac1ce423b84da43ec11d426d866a382a11dd0510eee3a34112881b1c1e08ec682426984da007a11dc10d08be10ac2748482803f3fec00f42098e2a140c2ce840309760ef2102c67d0a5629a200fc01f040a082480283fb000e13cc84b4209803e001c3559364840b007c00381f384064d920daca8b192d06ae2b78f4c806f19c420a401fa24636b2003c007006e412400f8001056e361c9da84cf198906866eb91431bd1043e1348dda80c74a04658401f800e00dc06d81ab1b0e2bfc00f8f0d00c637ac59c803b08060f1c77d927d04760ef42ba8443258a0f644068f59151637a2031c037003e06ac6c3806301b613fc1c381270332054c0a6935f15fe07ca031c01f03562bfc6c3803721f6036c01180072652018c5a08ced08be100c1e38efb24fa08ec2ba84e7075e10a4818916480c706ac01b8007003e361c87d932901b635dc35c8aff1d7601b43bc8777111a3a348b0803b0806070411d8ef519dd007e01b81ab1b0e001c824801f00c6043c6ec8c851bd60fec31e410fa092036c27f8127070e0664098875f18f6374c36e8dcd136e122a031c47701b613fc09383870332054c9af8aff004641241ea875705a61b5c4fe832d1a1e2b7c102401f83562bfc6c3803721f6036c00390491aee043c00f8dd9190a37ac5a08ced07f6118c094810b00d2100c3ba8773101a1f843f8839f082210a422a8453202200444af8f590591007e08780370356001c6c390491aee3aec00f875f18f5007e87d83fb003e338c0318a5a803f0fec01d8403038213fc57f80db004619fc770903d0c96492421484530a4211540d093390cba41dc23181290d921b541ed880d2022004405486451eb20b2400f851f089a0ed44b5410f8356001c01b9049021e37649638c84821f06ac01b800721f64ca46bb8ebb00da1ddc74684e715be043c67141ab800e00dc10481b51e1a06ac6dd83c7024e43ec824858913463142142c38106f20ac20d5c0db09fe049c1c3819902a605349af81ab03e700ec20183c724fa3d641de84c7226906d61048007006e06d418381f31ca213f41424307800e00dc8248209036a0cc482481b521f60c1a0f9d04904160ea464e9299249207ca1d4c3fb11310cc666192c71c490c1e105830707f62b7c64e4307a28633fc08690608413036c7ef82b7006e41240038331060e0822198ccc313ca4d3a104c2b71b2e08240038037209243ec06d806b0eea1dcc3f087f1066204a48ba8c9d18a23ca4085839f08aa2572198d17519650c1e15b83071c4a279456f430788ee1bb41988d96856f00dc27f828581b622e44a18459089e115449b894f128224fc2c583b71e9906ce9a78cae800f001c6bd40b98aaa2aea003c007006e0ea408180b9260a118c6c58fa7036502e61d48007006e0a14717810d01710a1615b810309fe1b6c1c387530eae1bfc3828285209e0c1c1e04285856e1b6c27f83870ea61c143ab8103050a4c041eac4030046036c0cc814d1eb20b24008865b13f90ea6003803707520f546d8447b854a3fd21eac46321110ea66d88037075206d627f81b487830b243be43a9806e362c003800101b60ea41f784031df649f42ba92c487533664103934115890df6086936c800f001c6bd430d87da14f48dc430789fe052406d933c856f43ec1a1423ba2721c0401d84ff078e49f47988045226a110c76141b5870e09ca0d9c10b017343ec68540079b6236b411d80372092001c05c8c9f194e165c0d9913b0e8e10a41f6866d192106ce8248d8b061a412410584ff00da1de444690c50d5a) (ReplayFast.packedGroup 6 0x10c422240e3804e02642ec847701c6040c117868311c508be402808f00821b4c01384070a92489c1e181fd074610c422282a702aa4b0407d40e380822b441fc809908ee148c46040ad804e4a4496490bd01c602b204dc29b0532303204cc849026247a4572838923c20fe42ec8477004e037404c81031eba067c26a845d0a06045c6c986830c22457c41287f10fde1ff43df88b91102438425a8595089608bc49f4099804e2b9414c829b22624784203804100ca11dc0278d930d06303430180210852221c9488e670785013e06e91e9008201fc170838905320a6c8f08027080e010403282ef009e008428d92d71819013e04c809b009e0c0c10e85cb25210bbe46182ef033e231410e850305e60fbc46685bf0d8e10941f54149a506349a05cc3f901720c6c23b81490ca64a1a0a4c31b01720fe40a48ee7220a34720a4c31b017211dc0a4832d219a238a132cead04c902e618d80b91dce16a487b924888b310c483b431d94f63ee205cc31b07f20a0405c8149275631a20a4c3f925061e2425740b98172433463a40b9878a0fe423f848b08060eec22c8475219a0c740a480b889174eac6c7447f89aa433445d864a88eb4eac6cb44598c5243346c9431b8f820c6a229c50b0c2a250a18dc31b07f2114c8828c5288a70c6c22983f908ee441422c821308ea104c90f87ef039e39c45648eed0a1608841328d2d12ea46a223ad1051a4d116618d83d288a70fe486683d3220a31821e9d1ff1a510c6e3e083d30635113e20183a686370fe4140831b18ea31cc20987f10fe61dcc0bf85d700d2040c109802707de2a9461f83b71d12023c87d82df019a00a40548c710da610a47d881a325921474859809e86370a04941802b07f2370c10992b10fe21fbc3b98e710bae01a403b810302622c7466e80271f3e339c7d0909b24ba0c6c066808a87a743341fc8c7507a60c7486690fb1b7d0f4e015838308ee12b426a9177118225dc3f7810303fe39c47768077044204c490e8fa1039e03349c59274863b4a2c66f403f881605443ae803f04623da20f1d037255106be0d79114809b013418e81e307a50f3e10883ce87a70adc695431da466013205fc211017d03be3ce879f0f1e05fc85b80ee83c748cc06741d38c1e11fa067d1e123d2033c3b987f122ee370209ec3f709aa4b6a067c5d719c1013616d83d3063a2c8402640b380560fec8ba8a5701661fbc90e8fa109aa117473881d503c6033c3398077027a496a05cc4ff0806184c1e2846f22ae20342668443087e398c37f8f810b2602e42c7404d80560fec27392b122021fbc3f980cf01a639c40bf8eed00ee01341a681d304521eac592878a817b365c05e8d8e863b0a04833813f063a00046e1413f88a6113a059c02b07f645d452b87f10fde3e8490f87731ce207542eb8077069a02cc09f444f880a0f141dd844e88a7182420483c513b6155c1dd8443087e4e442fa88a10e0e398c7c0858e883f0aa417443d3883e0f4c63b444f8c120f1445586ce884f08442f1441f89ce0f6635a841887ab47742eb43cf8bc60f3c32543d3800231d21e0cc610002318a1dbd11521b2222a1ced1ff1a3d001622e800486fb00046d043358c12155c34a85f685b70cd416d83f924490b6e5f582db066a0fe48828345069e347c3078213070631ac5ce87ef0fe639c40bf8791150d0d3e63592831b3d0d163e08da0866b0b6c183935b276e31aa16dc2db066a0b5c16d4335973a1fc43b985d71a3e47a466a43319516352a196d1d700d10c1e0008da285b748cc6d142d787f2441215bcf2d22050ab68f4926b226109b635483ea84d301cc28386be849f1c5430380188477100c1e49223041300ec3814201869e0d445a141d19ff6001a0dac3c700763bec54c82d70d6102fe77483d30bc5007e36c8501086a4ce2003c01f000202fc003401f803e001c48b8d78800f3bfc003801f1af105d69a7813b8f9e01861fc8c86800f001c039801f00c204ec0ba8d77227610a46c08ee12282343c1fd8001205d05d61068d81269e20748178001190904ee00f8061027636049e0902e8277007c0308001027605d43af900482eb0fec33f9297228104ee6fa820f084d018600f8d7a806f0b6c8a0403387ee05d200fc13b000e00cc00f913100c2088440d8d9e803f04ec635813b000e007c0da8201136e0fec0e88209079218346d18da5006e12dc6ce93051b1108266d190a91b3d0746003813b003e06d40e88201800244e46d08a8b1b3d06d66cc813b803e04ec01d800700664124394913100c2101c424800107e2427c03993250a021b641e1844506a61074250413b8276080c0038209036a18349c193b5027506d60da813b1a1e0802104c13b040641443ba87e11fca11d20dac13b0002343c89c8001036904ee01d801f000e00cc101813b0e520184203884900020fc403993250a021b641e18353210904ee00f8007041208ec127860d1b6236bc566813b096e4c146c5424f98da36ac8548dae8477001c0e8c1d10c2d082689c90411b5504ee09d8c6c84034d3c3ff924919810746003861904020f2433c92230af20742100c3c90076001c30c8501006608042018463072e0ef44068b508403001c1e4803b0046036c094881103a240cc2bc8887153106d69a78c98803f007c00380332262018442481b5000202fa0dac407006a)) (q (ReplayFast.packedGroup 6 0x44c404b823710b20004203804100ca11dc424814b0132461c1e1913f00321c542769152812f025c07f83c5237e2124063814700c22a0a0a3c22f247a040c86a40ff812e0104879914c81fb0e1c78083388167034469c4097812e02cc03084070082212422c80fd0c2e250c37180d481fb2124203804115da019423b828105de0d4c06ad325078502ce04b84770a0a16f40598303265240b2030c47700c1031684f840700822bb4032823d0532072407f40b38082101c594913100821b4c0e1823c812f02cc07e80c5028e010499085a90c2e2bb414080971b0e1acc51f87f1014242d435585b0812f049c013806509fe0e1c4be80dd01aa05a436b86cb12de49ac3aa8b2d012e08641994169870e13fc09381690ea5051e6bb84e7017d03162d4861708ee0a0400c871509da1acc0a38715080e01045768027024e44c4937850314c249cc3c1837907020c8c0f883c3039203120a3c47726521bb4530920b136103f605990fb028a101c02090150b52185c23b80190e2a13b435981470dda047484f80fd227a18ac41941478e2a140c53040b38166051c6fc81af19d9051e0a3818f0082101c03283ef0b424c845768477050211641d382ef132210a41f2845b24d6071c35686db2726120420c41c7824e173430d920909fe0cdc052897c831f4ca40a3840700ca0fbc5768477050211641d382ef132210a41f2845b042a17543568fe7090d051e140811b804e101c0208aed00ca44c44248b2902962cc4992829901ff0f0c44381c68167101c02080b3202903f620380410786221c222847101f902ce9b786d303860d52030c4ef0c990136001804d00c202cc15b8c54816702cc1fd82f281670fec882802b080a00042ec8477050234e45758ae9016634dc1e289db0aae4e4421e80ff1a6a11bc32683cf126635dc25e93a081ff0fec26a845d028d0186026804f220a346a026c061009a03fc1ea8c4081ff000407f404d80c2013c02680ff2512310207fd1750fe21dcc2eb911919d9018603080ff080a17640b6828107ee135422e8c670056046c1e289db0aae0eec21e9391028f01e498d411b95fa02cc6c040799ce21efc03c84b304424342030c04d00c203fe87d8d7e80c3013c26a9096809b4334026404f87f60182026cd812506319a001c2db009a013c919800281e3146c11783c2809f0b6c02680ff0502000c5fb80f1009d03fe14082db009a000c078831b17ee010456880f101fe00247738bd881ff2fd4061c0410da6101c57680c3013743342038041013503c60788ae481f744c4020807f23d22b948f0832c81e32fdc14c829b23d24784203804100ca11dc05c8bf50132109205cc0270d060a6414d83ef013203c2001c00301722ecc8338bf4817300045fb40038502000c1fc910517ad000e00190fb01f5000e05c8003009f11dc5559310800702e402781210006044c5eb40b9809e139c05c90cd24021fc43b9911917e902e605c80fb89ce0fe420a87f10ee6175c5e440b9824e0e0c2ec808f05be4aec3898bf301721cc45fa40b997e611dc1f7809f1e42140c2738bf1178e2fe204fc2130db618442e9833c800711dc0019250809f11dc027809f025e332405c85971dce2edc5e591e317b102e605c83f9176e2f2c5ec8f43150102e605c8bf510ba0fe407d845b221e2324308915f17aa2f947a18bc4813f027c0278be900ce02e42378bf501f7100c23b8a8905dd02e61fc80032785013e027809f9dce2fa2027c04f08ee30241fc831713a1013e87d804f1782364c61784d5022e46bc3f887732355013e08d808f004e17641f790cd015e10e4218804f075a14dc05c80ff023643ec04f80fb031d03fe1dd81e281f7051c013811b011e02bc21c90fb07be03fc7fb880b01f5063e23b8aa10a0602f408b88c681f70e349aa874f031e1a3205cc08f1f3e0cac1ef83ba813f11dc3088aa125d5013e08d808f015e10a41f790fb074a013c0a380b901f641f41f285cd0d5a027c5f840fb87c24e7a05cc4770c2216145508503118e045c6cb91a91815013e08d808f015e0e941f785d921f6023c08d80fb1fee3e7c22d83e507be013c2e684732582401c2b440af804e4a4473690bd015d013e1fc84770c222a84281887b03362524870825d0bb6241a026c2db009a02e41408475009d09b6353826c88eb11fc05c8281242611d41fc82f3a2c64d42170c027080e010403283ef219a0c6c42482e102ca0a944d48021110e0bcc1e1431b8636212223fc281017211d42ec8303880e0104594884900ca009c9298021063609ac06383028637048418d42c786660b1c0cf4475a3c22b9423b85d923d244c4020807f065b0a6414d840700822bb40328127050e3cec04c8011237e0f0c1d183c5065910961fc821710621d62196d13d0be24b4204cc027110e1114010863f0349013e04c83f90bb211dc4248131009e457c3f8877300d2040c664831b82aa101c02088050da608bc181d1bf07860f142a4404f8bb211dc572804f22ee1fdc3f788310f7e085c21e813c809f47a48f08d8f1eba013a179c55f20b6299c81141e387de14fc0f142e18556031c078c3c30abe416c96840e385c61a9c07840998132038c17082f305ae34a2179c06508ee33242038aed07f20e9c177842908b6161a177c3ef0b420e9c5ba8fb085c311dc664812f0a464942117c02703fa) (q (ReplayFast.packedGroup 6 0x84406681d50ee639c40348f93069a08a43d487930206046409c8d1d1a4a2b9c7818a9a837347fc69340b9837231ba049c281027e000404980b918ea3c3400087bd1b7e28ec66f40b9850204fc0498f0d151644643b987f1050204fc8bc8dbc812700046db8a8b1b6901360018281009a02e46cd825d1b4609942038aed079a22448df834507e20adc15c86e51a3e0aec23481250126417a15dc3f901a246dc3f8877300d204141db8cfc857315c468f42b787e2101c032846307d6167c2f88ed5210e071a132d1e1045f0f34117425d9b46366c12e826515da183c68f814f0ae10ab6203804100ca306421f92e3237d09966cd825d07f209946a684f526b6192a132c0091a3d09766d191e103ba0d14307817d1b4908be5728891237e0a6c14c902083bb14040c8c38d0c2601048f08ae500fe1a147fc40b9809a02e41ce8c6a817302e4026834e81730a04001804d1b46366c1a28c6b0c1e04a405c817d1b4a030e307850110aa0e349af40b9a60a02b65bf934e809b013400182810172030c7cc8191015a077404d41fd85563fa20eec40715da01940ee40ad815a085c0d784110fe21dcc034810301ff101c0208027086a3e740fe80ff0786399c76a40ff804e10d40fe905d01fe0f0a056c217080e01040328ae52262212414d838901f60f0c3e785f1227a44dc31c82ad0159085e1fc932a815b07fc45d812b233a1234163409b95da101c0208065004e10d47ce8f150a7e14dc19d80910042026c05641dd95ca0fb401384351f3a04a406e8aad130642620c8cf9915da101c0328463226e0774203806508c6064489b41dda1ce0e9a0e3c463038d073e2cf846315da101c0208065226221242f883c3038f10fc25e833b031f1b7c25040c381720a047cc81c703ba030c107818f00d61dcc3f891b5039d07762d4840700ca2b94424829b01f607741079347039d07769be8216839f2a2c72a41c7880e019423191370b5206465ed8f9c831f2a2c6b8416988c60fb425e84a10cbe3e7207fcf9d08f6494a07dc3532181030e2d483f900124ddc3e740b9850203ec07f80b91b6e2b0c29184110fe21dcc03482e10186332205ccae523d203fc203804100ca02e46db40ff831e36e48f08d2301a20edc6da40fb850236e40048d23249203ec946404d809a000c14080ff032231bc63b83f918ea1f3c1fc840306c24c140b486e511523e7409682b88323000c026819102933e6478691ff029106e68ff8d22832303fc0c792831b69063e8668db681ff051c6378c7708c6165c88a87f10ee60284034810301fd05a60e086410052441a0a3c3fb0e4d02667ce843508b2009c23183ed0806078c54a853f0a6e15b444b90370676191400a887511061b340e3844908ae1284096887710b612ec8dd8f1a809b000c140804d01321f0463b40ff87da10d47ce8e530951026607f80990f82370204cc02b028e0264590906915f2077204cd1150fde39c455f93030131051e0198f99028e16a430a802b0f9e487489081ff2161051e280838d245d03fe0a385a9006631bc0b488af0a06105446087ef020639c407f878108a503fe1c180fe82d3051c01583850066448490e87cf0442073c91841478066051c64588191961051e01584130f9e487c7d091210fe21fbc0b7821103720afc3b98e711b1e2d2c5a78069157e46b43b382ba812f19ec2cd404d809a051c04b8db71f3200cc0d784150fe21dcc03581ff1182040c1f687e9086a064436e8385067212a423382e924d609920a3c0971b6e00cc3e781ff0f7a063a04bc097028e04b405dc6e504261f1c28480ba828f1b941098383233a04ac37287bd027b0fbc45484351f3a30d41f382b91306107a05dc3ef02d2211a04bd0cd04260fbc01984130fe21fbc3b98e7100d2040c04b85050a460dbc30881470f7204f44a48027011e3c847a2938f06ee0c8c99d8567014e02ec93d413d9c96359494f8cb2812f084c1c180bd013e22bc04b40bd9fee1ee436d8338812f0e0c04f813c809b01346db803308261fbc7388c751b7e2afc8d693a8809b01340f18097006602f4117930908261fc43b9932d00d108be26886d90c2215047ff930121ce397a05ec0330f9e07fc01988c102060fbc05e84350db218446b741e3886a2cea04bc0330f7a025c26880af886a04a47ce8eab015e3e1429f85371eda005c0e04097918210543f8877300d607fc04b80bd83fe040c1f784351f3a02bc29f8537002e071c17385c1017a0c1475b82f4809b00cc866804d0f9d071e2548c3503823db20d7c4db09ea35a20c8c6150c01063e0c78f9907060644268812b0066104c3f78e71086a3e7489d8ea30f72185412c8d19198646b472d4191825600cc21a8f9d22763a8c3dc86150322330465b8cc31f1632f20c8c4150fde39c401591992162487a0c7ccaf1c8e28ec688416987de129c25283df10720e941dd414782c60fbc0768507118223546678d0d1e421eb48d48cb2827b00cc28180ff196232ac6568cb303be19f437a8a6514a606444fa40ff8056205488040998f5a2afa04bc61121d101361068c8b25063802001c003009a2f9a030c4b9104d013602680031af10136001804d0132025c203804122622124098806115a248f423b87f10ee61ed4034406180c211dc282923d0fde1efc07f843d078617b44a140ff827a0adc69a4099a3c2) (ReplayFast.packedGroup 6 0xde28086d9006d06e60dc804d03da346c8ff8c6683db01340a480010502079e23183f1081601941f5859f15da21240209325210e071c1e141b9829201340dc80028393118c1f8840b00ca0fac2cf85a1000244c421f835d206e1c3478f823d152a072432d862300a618342c641b9a60a35dc23183f10002197409490fb08523e9c1cf8d870fc21fcc56b8cef02163b8a0a4c04d029235f20d7c7010c0e17d20d4c3fb07ee204a0bdc3f907ee37ca07dc19b01f6067a067c39b03cd013615c80cf00060a0402681a902f6000420381af03da3cbc0dc81b787e20004325841103fe1fc42da87730dca01a48e18111036d07b60f680610b8a209c6c787f104263a2a0f6d2470ee61f7c034839f0742040c08884290a4209546cb41af800218440d783f903730fdc6e041a982f600040f681b91a5600040bd81ed035206e41cd8509079a46fc10b83f115ae21243f883531f21085e9878d72835300041cd86110352085a0f6c0010736183c0be82db05c234b43078ae5113e07b40ff8ee100d6192c214877509a21f84813824485c30fe41fb8e5c848b101c57683f100ca0c4c2df900d07d6155424782450b190b6e307800103ba085e0d783f907ee35aa0d7c6d90956134428b41a9800208ba0bdc17b07362bb404d82ad0c1e20dc2ef8aed055a00041f880650816118c1f5859f0b42421c83b8e4f0c8a07fc2df90650626040c268864b07f2365432583f900d61ddc3d08dcb06da3c220bdc39b15da478404d82ad0c1e2bb41f880650816118c1f58001210e41dc72781ff0b7e0c4c268864b07f234aa026c2810006033c15c804d02f61d7c6df91b50fe605fc1fb84e30c9606a4148417b8ebe05ec6b483f7035e4ddc325417ba4662b9409480dd042e0e240cf817b09a20a1c32591a703fe124a05cc56b081d013606782b90f2e0b6c02680b92466371a05cc3f901710b6e15c800323c20afe3af8d288573000c15c82be858f1b946c7416f82de209a15fc83f000200cc15dd1c10015030e09480c28573033c001883f001600042ef82b905760afc6318cc509f2209c5c887f108521dcc59d91c3189d0afe2b083f108c60e6c1fc91150f9e1fc40ff8f910b6a0f349a688730b6e100c18542bb8bbe0fc4000846309fa3e443f88328857347cc00540a187f6437c8e280a11f250ade6db80011b71099630792a284bb0104203884904d6031c3ee8fda8453077c91f41e78a5e150c1e68934839f0fec3f087df0fe646c47bc419187f60fe465840cf8006033c0009233107d05a6206823500820cd476a4149a502000a067c149009a000c140816903222484067926d1a5506e61cd822e819f06e449080cf0c1e0e6c0e7817d1fc201a488186fb1ad635d44bd92fc839f2484067917f1fc24d420c8c19102d106e61cd8264832324846e3417b91761f3a0b4cdb71b7205a49878db482d30fe40b4817b0736183c0be85230c9610443f887f30fbe05fc1d085210352359410682271a7d05ee1fc8d23270e46dc10687f11b1a1dcc90991c319b105a66dc839b23c208bc57291e107f20e6c307889f02fa07fc32584d1032236ea0a4c04d000605246dc92c702d249b41e04169a28600cc87d81e7189d052600180ffa61e002a07dc131019a4712050c455221a1dfa026c75f000701345f3804d1af203ec02680a1000600040a48d0f00d603fc3b988531be1052642c86ab00d61de43b9888d0fe203fc20983d107ee16bc2958dee81ff216400080fe81f7000c050804d01f504f636288a881f705247cc81f715da101c020813d00ca0a0401388a9086a3e7407d853f0a6e404c7b6833b024604a4058844104d505267cc828101fe02665768098827b3e6454587c11bed03fe020840700ca118c89b91310be20f0c21a8f9d0a2a05a442440fb8c2e37d400c867d03be1c5444b89fa814301340508c67000202ee1fd918a815f0fb43f589db078a003400a867b07562d3433240a1809a319c0508003009a013c6bf91790fde39c47c991ad02621ecc66840a1809a319c0a4800281030f149974003800635f4026c081009a2faa04dc053079a0adc8df4081809a0a04040813f000245745f9409980ca05ec20383ed08c644dc87381ce81030a04026800317de02bc04080a103aa02645fa809b175e2ef46478bb0813310d42018bf50132019457683a6814302040578f9d115204a478680a1176601942038aed202502860948c39178230bc572917901ba12e45aa8c3a810302bc04080bb03aa3e742908f99014203fc081812d272e20844e883f7186102ee23184030b523e747cc8bb300ca2f6c89b40a197862ebc5de8bb102c613d409a846110c62852040c5a9015e3e747cc8f0d01420194020840715ca3a9c040829b1cce03ec1e140a197862efc5de859722f21fc40508e6a815f01c40dc80af03aa08a404c813d02062f24085810501762f6204ccf99013108a661c8be117a208464479114827b435488a9385235d02be0dc87bd02522fd4057838304261b9409e919c815f0fec057831709a2192a0eac1230e1506e67cc8a8b17e504e626d8c228233034427a91ee81732b8c66f4093800234a2026c04d2466024c635804d0126051c1be4093809a000c0008281012631d409f8a8b18e5024e04980b9023200041e9411987f60a0409f85d90372295c8ba87cf23fe3e8490f87f10fde))))) (q (q (q (ReplayFast.packedGroup 6 0x84c000840307362bb40209131109200f45948f8306fe09941e68053077a44f421f86e313ee075a074c12b04261b9457d82d5014a27b2067c213017a1b6c308889d044d02ce1fd80b28173139c09c40b387ee2ef204dc015006e00b4001809b0166000405c40b3816602e68f4883e816747a40599189260a002c0198ff1017102ce8f4811d21f6084c1c180bd001615841cd83cd013e064c975409b8502000c0168037002a026c0678001016620fa067c0b3107e04ac37293050426288c01980b90b6a1fc205cd115082230c42708c3c81670e6c8f09233045e074c0ee91e101d244c411092330ebe30e405c8c3a813700b400180f7006e00b4001809b107e478407480b30141031e09380dd050e453c8298010816745dc97e87f10a5e1dcc88b409b802a00dc0168003050202cc07f809a81670e6c8f081d3045d026e6148bd3021a013200ac0b30002026c00a8037005a000c3b78115008208d476f80cf0002044403487730fe21d7c93140b3805a2fa4016801501662f5c08880690ee61fc406381112621031e8da8c308167026c0858037000645fc41f840307e211a40918f1c813702cc04d8037022a000a059c02d17d2031c059409b805a000c07b8015005a03ec0858015006e00b4001839b050205245ec8c0f0012026c6c941498216005401b802d00060a041cd809b018e01a43b987f10ebe04ea04dc04115da102c231806507e2026c1f582ad0c1e167c84390771c9e0cec42485bf038e46fc1e1857b0ab219ac1449082827730e49578be0821700b40858bee822b000441f410b802a00b4001810b17b24e54302410b802a00b45eb8003022a3c9a07dcbd71792323c5f840f78002069a067c00101871d7c5f0404fa62230a45e1939917c5005601b802d0006013c00a80c3019e1ebc41f40cf8f5e033a074c75f185d033e234811f1f4e002c00080cf0dc214b49708c3c819f2ef49e0800a818700b45f48015009e00dc01680030502031c3af8ec517ea030c5f940c782162f22061c39b0c1e030c0be8bf8802b000c3af804f006e00b40018281002a2fd2059d31117ed00561f884fd08c647840948a7d20ca1cec366842f07e2118c1cd8403072e421c32280b307d614cc289801501ed02ce20183eb10fa14b4005404f809e00b40d3800281431d7c613404f800600b402790fb18123c9c5f7404f8002498403493110ee630a47728c30809b18146144037805a2f9a018c0e9039239ea016c0030736013401b8031035200b4050839b0352361c6f884e10c960e6c0d484130fe63f8c8024031806201340168d87000600dc027872918ce0fec050c52f25ed013e1cd900502de34e2018c003006e01340a4802d1b0e13f43af839b200a13cc05081291eee4402016c04d000600dc39480310e2a05241cd804f035200648a0841325ee1f3c21487f10fe61dcc0bf8069020604ec17586dd094a13443a287330e9602cc2d5892f12b225541a382bd0cde115c1b9910100961f4c553802c816734e40e28df0809f013400180370062052402787db0262031c07d80cf016503ee264846309f610241cb87010502181c21b8216818f052402787db026213ec0268003006e1ca4018839b018e02cc8ca80fa81670e6c80280b3238903ee75d934f12d9031e26487db018e1c0427d860701f61cbc36e816106a21d4a07dc60708c613ec20483970e0213243ed828101f61b5410b40fb894a1d343a9868513b1013e018804d000600dc394804f01f610a41cf8ee30fc21fcc208814d02e634ec5148d38827735dc75d81111a7103ee0a484fb0006013401b872900620e6c09d84a50dba03ec0ba91ff1d7634e209dc003009a00dc394804f0292040c77180690eea1dcc0bf87f1082204b4394839b26ce03ee0db813a806305242808715009a000c01b839b006206a400c9141085244ec0dc824f26721d040268003006e05241cd812901f60f3417885628063000c01b804d0e5205241cd8281006210a40c481cf0c0e45041fd80cf2009073e264841d08c6140420483970e021f6c40781cf0daa095a0e7c41d1d7e1c042048dcd0e9a0e2c32d85a306bd06261cf87e10fe61ca47718103039e053688a8c86806305242318003006e0134280913b029a06e4204880f072e0624303839b050204a4176803083130524001804d006e44ec0a681b90fb6181c3808d770a020e6c25281890ea20f341648939122a249a0dcc729248a05d20a6c149050205340dc4217881210fc2ab8f6a829b1f6c0a6850116d61c0440784090cba04a41ed89cb1e764c620dcc003009a052401b8e090e521b2489d8d7708c6197409490fb07ae20347a088c902ea0bec49141b79d7640120bdc3c30aee0ef201bc04d037205240018037000205ec97b8521228210a4000817503fe3a1c9224037809a06e40a48003006e085c8988221080e00040bd8d87047a34ec35d81b6847b00040bd8ad7017245043f88d3508521dcc8e185c519d247ac6bb4217a26201042038aed00ca06e40008149009a0a0436c81ed213e09aa0f6c3f108d2048c3108b6e806f01340dc800103da37cc0bd8149000604a43d7803719de361c270864b1182450497b81ff021610a429093a71aed07b60268001037205ec0a48003073604a43d780371b0e05f456b914125ee12e43f884290a4233a43b9806900d647c408581ff20e5) (ReplayFast.packedGroup 6 0x3f1200ac02f0102358c27a80150e4632c2040c02f1a56083c2a2403784123bea017c00f0d6a480200ad1550005003e27384f51a45000e0018015005e2faa001c0b507ee0f4404c802f001e020405980b7018600dc06180b507f6000c07f40b3808602ca05bcf0d010102ce8998c2c800702041f68099002a000c123800f0b520194898911b0bd21242040c0b507f60f4404c802f001e02cc0408859016e44cc61240b789ce02ce05a83f7013200bc00780b7016621645458c2c816f02dc0178bef005e02e400a8003001e082c16c40b7802a000c007820b048e16a405b8505269102de0178bef016a0fec00a8003001e082c01780b709ae2ec205bc0150006003c105802f00822b4455582d8816b02dc05a80f701f503fe01784f5176103ee0178bef09ce02da04cc02f013203fc1fc80fa81ff005400182470186003c2d480ff021603de06184d101ed03fe0178fb481ef03dc08180fe81ef118c1f68ea8813300540018247013244c411084e501ed02e608681f88133030c01780150006091c00785a9013202e4085c4f300323e6430b40998216139c7868098821700dc017917f01fe2f240828bd681ff00540019061001d030e1ec800e816f005437b8002816b136c0178bf0813300bc5f74081805e139c5dd4037805e136c27a8bde805f00bc00a8037000501261f6844506a6072a01bc00f0b52030a019c6e30d4900be00a8003001e00bc10585a9048e0202017c0150006003c01784b11e961dcc3f891750eda034462c402f806e0054001800f041602dc0ec85a9048e3d2c3bc87710eea3b64738817f005e0d8c0198c9b009232541278497193901265578f4b0ee61fc4123923d0f1a02d46498c9d0cba181c0e7403387f600ac7c9804912ed00c62f883ea801f003c04c402d8aae4e4430380530031003e007803101fe042c00a8003000200b49a98c30805b003c01880ff002a000c123847700020454112823f0406242c47885c3042a171c48482eb121e00b40fb861b11c21c5430f884b107a0b0448682c9035a2412016c0150006091c0188001047e24243278101001e03fc016810b006611dc2b08683078a1d6c3e2800d0026025c21986c10c8a1a44361884b0fa214c4287850d0bc240e441541158002042c0198015000613145de410b80022fdc00a8003040600040168247047e118c2018bb3044a21ac48588f10b72408a07fc00f00622fbc273801500064ecc5d940fb87f62f0a04cc00f17e900c6007810117ea00b40188099080e2bb4032802703c604f412e403181f600c401680010606000400a8003048e046a07dc00101f6005400182472262088407b840700ca00b40188aed05de42bc3e781ff24ba3ff49564031802a000c92c80fb000244c411080f700622fba07dd0cd005903de00a800307f21abc74f4031802a000c123841320761fc492f8773249900b600a8bea801f003c00a8003048e00c4687821901860f1447c400f802a000c12380b7005a000411f80310202003c0ec81f710ca23ac470861b01ee487c8d08553003e190478a400f87de04041e286830a761d6c006800f00261f1421980970d82191481b833b0d9a0fd42ea81ff0f9d03de63982251b8900b605b802c8187091c687821903b22c9a05bc0150962000a018c0150062368400a8307002a3e5c0014031802a04046d08015000600040f48001002a000c12381e7002a000c8988221006248f488a8e1a8063080c3fb8ed9046500b600a80030002080c03587730fe21f3c20c84e70321005601680310029014e20481ae805b00b40294031875200c400a8247005a3f42050cf310e4a0f32016c02d0ba200b43ff8031005a091c7af409b86d20d9a030d1c3026606ca029c03117e9013e372804c80630004018803717ed013688a8829249100de2678014806300b4000804d006200dc0278037000216a403587730fe24d3c02983c1236a32e42ef88271989014e9a78ee1085200dc1f88001268e197465c4037a22a2d7c92487f103fe081c2da86e518d100c60168203005a01ac3b987f11dc210a401b8041080e01341f88247000200c4898841909a2014c37291eb210a427c231826a80a71f3c1fb9365109204c400080531b1e35ac088811880a7177c6e54031805a01ac3b987f10eea05fc7708429207a148401b8aed009a091c2d4810100020e6c01887cf08320fdc279845505c23d9c18c8e54809f31dc1fd9175243e1fbc12480b6809b00dc2d49281056d00de267802c802b026c00a8037005a000c027804d034e1b941098053000216d43f891b5222a30c2029c6e504262f7c1fb85b50fe2467a026c003005a00dc00a809b009e013406180a124da000a026c04d0a0a148c1cd800b126615841e6404d8002014c0268c231852018407b404da20a044c1fc804c81ef308c615897b0521014e5ee892117c5013e04d8015006e00b4001804f00a620fc0299233107e1d7c5f0813b0fe21dcc8e187971791014e3728213000216d42ef87f1222a2f8c4138c3c809f00b404d8003006e0a0400a80f70142139c1cd83f3009e20fc201803700060e6c0328041046a29b40b483cd00a646fc261843f0dc60fac2f38a4e809f028407d9213009d03ee3af8be102122f4207bc00101ee484c5f7804f809e044c9638bb081ef000407b8bdd179e084461440f7800203dc555804e81ef)) (q (ReplayFast.packedGroup 6 0x13405d8001001e358c1a58d4e800f003c003804d0176000464d804f00c5020600780bb000201346d1404f809e41443b987f11d92013c001824703a2013405d8001001e080c6a780b926ca35d2027c04f017601340008d85010215844ca8002809f013400380bb0002003c0018c9b00aa376a026c0ad0186013c026800300aa02d2026c0c3009a138c1fc86f701b1013606c80ad0176025c0f982c70099025e04080030792013c4488555237e101c01a8097015a019405d85a9020210fc19d86df0099036606180ad0006013c02a80d88187000c027805503a2133c68d40ad815a000c027805507f2003c0708d78815b000c02780550231013e07480ad009e138c1fc80070bb9013e06180ad009e03a405ac3f921724e1a027c00718e2000c05680e901020f2401d80970186100c1de83bf088610fc2ac80b502da02ec0278f74816b02ec1f880810b52040430686d909f6105c54e8823219502b606180b50006001c05640e9818602d613f8080815b07446294081815a020418480ba815b02d404080ad00060154528800303a202ec0008d3b040641443e78ee10ee60fdc21487f11ad61064273878d1ac62a546ba40b58102001c05d800118ed02b607d8081899e0fe400780ad016a020498781a0810302d4056808101b30fe405d84f5270e10440ff87f10b6a1b945cc40b5815a02d2061c007022902b604080ad0006001c0078b7b16c102b6007800300aa001c635408181020fe4003800300aa02b406c80c32286316a061c003000e003c02a8b6107f2008c06d812b03d6450c55b8fe501d21f9c64593611df2030a06cc0d9000e000c02a8c5281b3000c05d80db0252036410986e5021e189206cc0030046036c09580bb03d604a4085903326c2023406c811b09a248043f887df073e1cf4214814c823704a406d80551efa065c1bd816a821713f4231810a81b302ec00180db02522d5402a8007001e098412f8a0101b231e2087c4d11b061cf2056c00300aa001c0078c59007602b46498b9d0fe21dcc0018055000e003c558802301b60a540748c8926c209348d540e98006036c05d8001070603dc09380990c4902b6001803b001e01540038c97156202ec00080db1e9a44ac0948a9f16aa06544598c95033e3274260867d0dea255a003c0e9000e02b403880bb0002003c9da810e800f02b4003816d07f6003c00180e902824c3c08d84f503420f2409e414181d202b400383fb001e046c8828dd2827b02ec4998e4d126d03a6056814901d1046e9d9905104061de43b88ed91ce204f2074c00709ea02b41fd800f0dee35e2056c0e9000e0fec00791051b36001c1fd811b02da02ec2d48101001e13d44608105160e02b466a86e500ce2ae43d98a7f03d9046e05d8007001e184458384f512ee07fc0a08b7e817302ec00093470bbe35aa003c0070172046c0a493b51db9052605d9175269e1fc40ff8e8b2489046e07480b98172001e0a4800681d30fec03882ba800f003c001800700e203a48ba87f10fbe2d8c07dc00f060e02ea074c07101f603a4987800f0006002c00340e981d2003c001800707f6046c0b485031286230408180db04ea04aa0b4c11b001e000c003838d017618441fd85a9020200044bb88c103fe040c87280cf049a2d247c38fc881d303a41fd800f0006001c05d92e1222a4504988934f0a421fc4214810303fe16d412a814d8006036c162812a81d30fec0a680e91182040c4bb81ff001e000c00380bb000202b46d283830dca02f457d82c90a4903a60078003000e02ec26880e9261208349a7414d8176003c0018007029a136c6ce4153898206520a6c6110e3503ee001803b08064c440e08103001e000c00380bb0b52040401180db01f502b600780ac82933bfc001413b8046036c89581291e9a0a7400b90328177000c09d814d0292091c05d414d801e3c8a0a4c0030292245c09d8153190a0fec0a68d0f270d054e0a48003122e20fa0a6c0030292245c41f813b0006074469c4149801e368409dc75f0275051e92189bb094104ee0a3813b0566051a09dc003048e0744007813b22721f046a741478006003c7928147022904f6112909102f2094209dc00f066104e689c8d8482571954001411b801e139c26d8e168233074405c4115801e31aa085c40300760704123827d24d20674265837b0886214207dd269264503de123827d0046024a05cc00f1a3d02d60078d788103000c0e88d1a802b101477d802500760f1c79880650d11003e00a800300ea000c00a8001010201540078c7481270e0c822812701b6054c05c9268810302d49cc80150102003c04940b5802a003c2ec80b5056d003e07b800f0006015400a913918e501463058383056a0b4c02886d712dd03de07b83fb001e000c00a8025227210147fd8efb2232146c3b88e711cde00ec69388b110f2337207bc0fb001f03dc00780031ff60154107854518a503de007800300aa03da07fc13311f9003e0018015000215840598ffb041e003c4bb40fb802a000c89c90951b6903de84a8c6e818732946244051816e0e0c15a84ff00a102e600b914a816f182c1c6870109fe465a05ad095000500560019095002902ce1f692c51f5e0e445cf4099819e140a00ac081002a02646db8099010200546948081002a026416b8dc68133039400140819ff6000a017c03b078e) (ReplayFast.packedGroup 6 0x137c072c0e503c503ce3d98b110dd617241ab82ab03ea077a06dc07102c604f401b800511aa142438a80db018103960d69299021d036e38a8071027a058c46a87450e7e1d2c39988d911b6234c46e864706d20d9489740b384160a0a03bc6b30cfa01da04fcbad0099026e29586a081030414068938d01fd01ee0b3813e806f00dc038883f01d100de0f3808100f6038401b80b3000d00de0898037041e01b201bc01f00461dc4737803704ea00ec77d855b0a362e7c1ee802101120cbc0a6403784ea00da040c07b000a020489c8250810301ec002813900f6001404d8081019a008c0f78310813744e40ca4081a23207bc1e58281013618242c88f3d0eee1e847468007079613ac089808101fe060c1178131026e036423593a10299020608884eb0101026e1e58f3d000a07e40c8911909d6044c3bb87a11d1a060c07f8131026e05040c9846b274208bc040c5b316da350203dc04d01c241bc00381ab20b21dac0a68773238501860e98081023200e688c8f650309007e05a8005803e036c030814d01b601c403d8005013e098c04d812101e60b7c0478067000e01340b5846916221ecc55c86e523d6008c8a39065213a07b42178645007212fc93f92f90a9a09f204dc225013608ba03dd29b000a038404f85d901ca0132002c0db000a01c411285d900f504f6099813c80f708fc687807a81b703a4002c005013f027c00f80d108021fb409980db0299027e04f801e81b7100483a409fa0de001a005d29b01c10016005809f009a030c038800503ce413c06d4005803e165c107800723c6493c3b88005029a08ec06c400b813e030c026807100163cf4070409f836a027c00f80e12536001a04fc1b504ee0fc42b0801f048e098c2ec828101c214b482a816b02060414088814d045e2ae48f58213210e027c7a3850884fb11f48438e86836b09dc144804d07de3f3c01d92c5085214dc13e86d30a36069415581b484fb007c003814d09d6175c7478baa84eb0f5c1f18fae84e711bc7488b4284c705b400fc071003d095e2ec8292849f3a140f3407987fe01e2120c301130d0836000824e840b3a6c34b41df85460aba09dc5010275018e4b980628183091c06041d5848e463a075c4ad01d506ae3de81d482a70a64150409588e2025209dc60d1fb9024e29f8439252101de4a7927312a1007e0278153003e091c14081ab00ee036c09d81df012647cc07040938ac2024c0cb86330c6a10ac296893c8127176402681270706008c049809904e5077e1178117041a422c07040778356091c14081df00ee43340614077804e091c1408401040a049c120802b02d6079c0619119078a1dc477c8e7100ee04c412b814d0cc64e8212bc45f021a217c1474205845e3b9c0f341df9ff610041028277042609040ef818521fa41ec3b58131021a1ff40b5814d21f64e8406c845b213649742698f7a84833fec0264205845e40fc3ba817f030a01320d5c01f000d068635c8f610095007e027801f02a709d4055c1d10099007e055801f0ac2036e00580e08157007c06d8047079a02ac0a9810b23e60682055c2650155054e200815303564c1c0ef91f321fa04c412b87b302d106ae1f88129260a4b2c1178429041a069e77080e082a7069c09dc83f04f9036e027801f01b607440db81152082020206dc04d0252176406d8b5500c6081409d81ab260e00ec7a6812901b62d5403180bb0bb219f40be86f509ba2514131815312ad06ae08781ad038a14b433e8fe50fca1d8401d81aa82770fc409480db16aa4c1427e8a01225604ec39d822f04c6090412f8209041a2782102c5d9034e150c30a883f035208140d940639d964a4c008401f9f320a2402783ed086a100432e87bd05220a5400f829d0176018c0a6429d886a0fb432e80d8852b07ac0f192b502910a4601587312232043c0b98ea50ee10a2684a804c84ff079c3af80e084fb1cc40d942778e62079a0d3c57d034d04f609b813c813f1b941f88385219602f404f42758a7203a2001c0030685099600192a484c3000c13b425b8006096a12ec00307650576001815c84af000c8bd425580062a42128c0031c7d09360018e3a8493000c549424580062b5211ec003170108ce0018b70845f000c6c542278006356210bc003171508460018b0a8413000c5c741f980062e1a0f9c00315e107ae0018e3883d3000c60e41e7800636b20f1c0031c6507760018e4083af000c6ab41d38006378a0e7c0031bb9072e0018e2a8393000c71441c78006389a0e2c0031c6d06e60018d52836f000c60841b3800638420d7c0031c1506b60018e0c8353000c70a41a78006383a0d0c0031a8906760018b5a832f000c5ae41958006384a0c9c0031c6906460018e2c8313000c72141798006377a0bac0031a6105ce0018d0482df000c6ad416b80062c3a0b4c00319f105360018cd68293000c68341418006342209ec0031a0504ae0018bcc8237000c67241198006378208ac0031835043e0018e308217000c6aa4101800638f207dc00316f103a60018d7a81c3000c6cc40d9800636a2061c0031b5502ee0018db08173000c63640b5800636ba056c003182d025e0018c208103000c5fe406389ba160a027c0031a4101360018bec801f100c23183ea800f369c001c003010249b405d8001009e01346dc40038006001c02a81d1009e))) (q (q (ReplayFast.packedGroup 6 0x2bb435e83c5112246fc28d85590aaa03241dc8021050a11648988355066603f419c809d0146407435689d7218a2c040a440398c2e09940fb8981021a05243988172806f1ca4070402d805a03a2017c0c5226100b60e8804d005e080c866802c805f080c03587750fc23ecc070401f803e001c05a80e9045e080c08b806f0ef22234127402d96ce030a015cb29018900a6203804123c244c44248a6706a64bd200fc22f0082101c00381171e4e038486681d1009a03a410182530185006e03281291f3a22a42039012802f1b445954005803e0004002400d8dda40ac0034005803609fc0028017005200b40e590fb0292175c3bb8e8d021a117c5be823d08120f143f585572722011402981dd09d20ec48f38483045e1ab42148127001a3eec38488a10afe232a014c01703d6006c13f8005005a072c0148ffb03d100a600290fb029204348b5401784fe006c015802f000a01c401483c50aae011487d8017000e00dc7a587771d1a053497380ba806f046c03c8d86802f181c38080371f790036006801709b241aa017c02b005e09fa015c01b008600e4016802b018601cc01d81cf00ee361a015c02b000a13fc75f804b023207240b98f4b021a1dc43ba87771ce205fc74681a1045e0e1c093819f0336231406681312481012e01580050076073c08d85d70eea1ddc0bf8e8d00960684066921b045d00e6016805100c200e40e4810102e601e608686b309d227a201cc03900850146021802d0036001402882b50c160e3416986571d7e08bc00186ef0d3216942368771134a1544738933080a3006c028800480870014055802d009a006c002804300c201e41178007017613a405f4079800a01e407d80f680f3001403c80f7024e189c3188675048a0824373810d0d6619f44d94079846603da030c00521f6006a021c0b700a20872016c01b04fe00a678680048037079c00d827f080a018402183c513b619941dd8fcb1f7614840148179038e082c7a58779111a3f5401681c4805319947dd852113b63f2c20283c507764e443f58029087a155c021800503a20ffc03d820b00f23d2c138877104421efc10285ff0c0e1bcc86988af0be501e6056845d09a601e4828407b839e1174269911900f301e43b84061803600140e88061009a00ec061401b84fe006c017c24700f5006e06c808109a611740178427045e00ac61b809b000a04741c183ff08ee091c140801b0a06023c95d820f223209c43b882211ce22afc0988fb9033211c48c287648037182c202808109a611740178427045e0ffc0028247050209fc013808f05be4aec107911904e21dc41108e711d362afc0988fb907ca11c42fc801b0ab63ec479d8faa8103001c123828104fe02bc0178097010209fa04bc09b012e00e4087409b807205ca04bd1ad0b5a1dfa017c27f005e0132040c7bd000901d626e877a80cf049c8a240598ebe079a01dcf4b03c20daa017c40500760f1c7ef83bd005e192431b4005800a013a02bc69b07d50016002801e806711a403383eb210e2cea002c001000a00cc05a40379dae17da019c037013e01d40198037014e13ac0598059006e00cc02b8075014e02cc2758247018204cc5d08081012e0954124802d022a099404d40c184160a0c09540b3806e00cc03a80a7048e044c09082191a1e22fa04fc09f09d6079c117820706d2091c35c80b3048e086a059c8f711f6233c481409f8066001a03ac037048e01d402bc03300ae00dc059809f01c102ce0d781cb1d0602b2053c1cb016602b202bc0570066001c0a6810901c1015e02b8033006e019c1f98a110812091c89c80d709d6029c06081210a1608bc376839304e60b9417f40d7835e072c94c81c88183019c1f98a11048e029c090822f03aa086c1b488fb11ee08043a192a7071e0b0c17c40a7881200ec0e080671d2e11bc0478739213a3c740ab9147056208646879295097a23ea02bc033006e015c89c824704d1015e01983f3006e091c38a820d0182039401d84050a0a019c26f813711aa029c02b834107d5015e09b88d50076101404780670046091c03880a707d603e41a98143252a015c0c68ed701be239a053c87b07fe04dc20285950bce0f0c21e8b45000d01660a4808103d100ce01b803303ce02cc0264033a12a036c01b9139006606cc82081ea8067091c01984090076070489c80d709ee04e4264844301e500ce204803b0382008c01980a700b103ce27b84d1048e001403884c90fb61c0421f8161053e0d6c1a8835701e6199c1da891d127603fc49340f388c610241f483db028d035e204803b038244e41238023000a035c8268059014e03cc03988b3041604e41b8892b037a250c47f8393064e12ec2ce40f38992110c09e40a788c6019c091808f0f66427405381bb02ae29ba06bd1390076091c00280d7006603cc798813d00e625cc105813f06e224ac4a188ff07260c9c39b859c827f06a440e8100827b01c438a84fb0fb61c040b0894906a20d5c494891f01ff0da42fe40f3848e01c402b80f300e625cc07f813911ae253c099867d02e504e60d49299020103fe0b0835b06a21cd2079c4fb0fb6239c0b0835b06a2037e483824b125100ce06f80d7081200ec0e0913908c6008c0338123011e1ecc84e89931d2e0ac434e855d252a068c333843f0065036e01b824700e211dc89c80f301b6) (ReplayFast.packedGroup 6 0x154026875f01a21ecc091909d008204c405091ef1fde0444117804b00d608ac0f5409180020afa046c04300aa06ac04682470502182c11a8e9b081a021c0388041014211147f7863b0e5e471a046c04300ca11a40448071048e0a0409192f1011a07cc0eb840700821d7c07083ed226e129c25186dd0d921b5421686450a324c2c851408d808601c4044846902464bc401e8055009a034426f81ab0f662c4409881551fee47bc088822f008601c402a83850dba1cbc3a98fef0c260dd201ec043007a078a044c043028a0e34789800b023e14040cd408780860a6c1538155010d0216021815516e500e60ad8085046a00e2040c4d308ba121203ec849008501ee10c8d0f12f101e6002804e80ef0c848034071a2fe010a036c04100850196032804280d708a47f240619492213c387405f822600aa02ec26d05d100a636c802880b7478402140518c7e024491b403f8e2a01cc4e340399ac20d6421d403783163f0a01ac4dd105900a607381ff00d642143ba83e50fc2409c2e64007800e0742012d09f00fa09ac7ec80f50386008200ec04101a9005624a82fd0039001e02a8042800b01340218055000a080c0744005809a001421481a7002a0134002843509d6001a00ac04d000a10a400a8053086a069a00ac04d00860014012822f0002245c0708435002a484c00380050852474c22f814c802b01340218001122e0054070402580520134012804300a6000448b80e100a6005600a8042804b014c0b680390a161c040218001122e03840128065081a00d402a800505d6087c01f80370cc21cfc758869f0b4a35842fa812f0a36262404e8020806f0004021805505d6087c01b8035173605b448b80e1004a001421c8051025e0904052904324f9014601a88791ac23b7c1718639215900fe01a8b9b00aa0bac1c78f07059649f201cc053008600d45cd816d0002245c070802500aa0bac01c838f1e0e05da01cc16d0086014c0008055000a0bac01f86ed0cc23ac437e869f0876332401b821f025e088c4c58039131100fe021800100aa0014175805105d605b46648037043e04bc01f405193fe358201fc2411316263401cc0a50302256a014c029009900b60328f5a8053001421a80e10086015401b84290071008e2038032800b0144021805d000a00a4016822f0046040c01f8051008601540e8803501c2013c01b891700d21de43bb8ed90f422cec0a6805b01b2102c54a80bb09ee41e202dc04300aa0744083804e805b008c09680528047014407080050052010c48b802d0122022402d803500ca008c5cb805503a20fc4032804f02d605348ef80d90816118c1f59065206d00b6002805b004600fc021805503a202a4066802900be245c02780b5029a470c08287770f42472c05d8a9501b20ff4016405f80a2038202dc005008601440148b3b00b500fe01f804280bb000402dc91701c1014e002802880a3001402880430692009401a8029081a0f1c1d583af07b6017c02d805300b9017e0028025078e0eac1ed804300aa014401480011a1e08641d7840d00da01841a4803500be01c42ff85fb002a2c6c901815f008a01cc25e8ba50cbe0bdc16685ea80e300d402a82371ced017e0128eaf0cb225bc02f406f80de259450f8457143101be037896308a22872037c44b089225a2036c3c7000a010c0128051005219dc1a4805a80c30014028802922a2010a029c58122d901461f6928480971b7495e8e0702c9010e00280b8807f0154074402ba2061ddc3d0802a807b06e4004819280770014000802880730444562401181520044046936a806f081c074402f8c2e0062016c4df026a01a43b887770f7e1e845a984471dc500a605c800b800e002c016802909d6044c01740298052013a016c055009900ae2758f32805347a4016802b006e091c140812700ca01042038ae5109244c414380dd018e00448df83c3078a0e8c2f8802907d500de347800323c208bc13088490262036405a83fd09a600dc1ca8148806f079c2cb935d0d3100ae0168027005600dc09382470502102c3ae8151007a054c547823102d60ac201bc1270706091c14080cf0a06453c572402b8d1e00b48f08003045e02d406c83fd029a019420390cd109200a409890230b2a3e8c3b8802a805b09fc0168127070600dc0a290fb0132066a01bc02d024e0e0c1238281006e065c0b4810d007e065410980cf017a140c0d688af135a06a201bc127070610ac0a6847909a2134c87880d8805b1a3c00180e11f661f8c74692ab23c20362015cca50299002e0058006803f081c8fb400b81d2007c05a800b006e00b4015804f09d600e4909850503ce082c08981210432263201cc4eb0226079c105802300da1de43bb888d1d1a423c290814d175610a41e383ae806f013c089804d09d600ba015c037001703a4015802d009e002c275803b1f9d00ae016804f007213ac01d802700ca01042038aed0d7a44c41d3802a8077080c92787771d1a044c0498065085210c40d891651756036422d825b0816484c8118245206d00e62758113253606dc017c0d122061ddc3d090ea805b03a4117815d009e081c03687770f4213ac424813103c9007e003802d003e02d40748037004e00e418781452426339c16e802e8073343c03587771d1a1de4446812703a200e46878219006e009c09380650082)) (q (ReplayFast.packedGroup 6 0x3402d800b002608bc669825d194a1ddc3d08ab50086003402d8055009a013c06880bb09ee061a009c043001248cc006816b00a6091c140804307e200b48438adc801b010c004923300a6004c307800d0db200e402180092466014c8148012801b010c00d800d0012004c307923300a60fc41238281007a010429d871d0b9e00dc53b82a90cea082412f8060806f010c29d871d16d20fc4873884d094200dc99b4041807a0024009860f007100f6021800d0012004c9198053048e0a0401ac1290275006e0218065001a0024009860f2466014c1f8824705020f7c1f2846500362da42e6817d183219d432882088037010c00480130c1e48cc02980d90db2123400d400d80860024009860f2466014c1f88247050205ac00683e51e6e00d42e6400d80ca010c004923300a60fc4006840707d500360218009246605ac0298247050200d4843800c806b010c00480130c1e036491980530db2142400dc0eb0175003602180090b2a48cc0b580130c1e036402983f109421344814814f01c208bc12e83991d2a003401a8279044d00360218055009a002c0068cc68027010c57680092466014c1f8824705020154009801b00630f34018401380ca010c004923300a62bb40208407007a091c140800b01c23e7421a8093004e14dc7b6833b016201442208299054a08b4009403d808601541cd83cd001248cc02983f10063010c0328407237e2244898884906a600c201cc17d01750036068809080130034004805b01b1002602780390086079c00480b48073010c02a804d03ce1d7c070823510b23b5409880390092017a01cc04303ce0154026803d020a01a43bb87a101a208d476a8131030613443af80e110b21de44468aed048e0a04011804b004e00e2025c00d03ce0124087403980ca0fb4231911b169a16541864023841e079a006c043007a1184123828103ce00e4919875f15ca014c0258195001a008c0d4404b807212b4021923300a6101c0a9804100fe091c1408ae515da079c0138f9901ba04a421a8f9d1cda083c5aa80111d46221c10e806e807300f401c804e8093010c02a87d5009900e601c8042807b002c0a640238a02008a01cc10500aa01342308f35026a03ba01ac04300aa01340688a06804704a48a74017a262010a009cb230085003602185970082101c37a80348017010c0068017045e004c00580010046038415f811100d21ddc3d080390262056c3af81dd1612078a01cc043002e08bc00580010046003407082bf0222015402680690eea05fc11a929d14d9008e13d80428017010c1238281001605140b580530072008c02440398086014c006800b028a03840b5815b0262005c11782470502101c019803d057e04449c68b0880670fc4019400b80861ecc005400d808600340a28f130f5e014a006c1ab00860034000800a801b005c00986ed045e00e400681dd03961adc83640398086004c26880ed081600e2006c0130a16004c00b800d045d005e021804b04f6010c02582350002005c009805500823b7c031850701da048403580e1079a0afc3af8a75134101ae0218247050208d42068aed010e010476f805501e21b4a031c04b024a010c11a80411dbe010c00985090002005c02a81ab00c603841e6875f03c607ac03a81dc8097010c00b801300a60494038804b028a01ac30a8049007a142426e8257049a19f40318a5e80d7010c025814500a601c400983248097014c23493a0802f010c1238281002e403c02980430f5e005a024c043002605bc0448188802f010c0208407012e05ac0358013048e0a0402a804d00e214240248243237e0f0c1e285730aaa15642bd80e1011a1c4400b804b00ee1d7c78c81dd03ae29248e680d1059a22da03bc06503d9012e032816b048e0a0424e84990a21005e03880130e2214240b582470502113404a8017083608bc8de803d0096096426f816e8093010c035801300e2142403b860f109205542228fef0c5a18ec04e86e9024a012413f4077808601c444380130a12101c0b5806b048e0a0404d8231013e027403b84451cc6021459a842301324cec1374085824601aa03bc04308d2055404280770de1027e021888708d23fbc0aa80850de2049424d80e28137010c0388887080e05ac03582470502021c76a84451fde0564731809b0ab21c64050809f0139028659d806a813f18ec31680130dd202648ed409b80ca010c0b582470502101c0438ed502b2398c31f862d00d611a444883c5013602742dd8546813b004c03885092695026e316806b002601c4284816b048e0a042c6833f059e099c9a580650c7e122404cc63b0c5a1ba418f8642812f010c00982350c1201042ab8ed50e4a3a842fb408d8086091c140829704621c62044c00903b901ae035804280bf072402f810a8027010c009806ba466014a009c089011a13440d580e1012e004c117804b8f6604c40218055009a1d7c0eb80d1022247ba009c043012e02240d580e1009611a40388247050201541c281250dba1ecc588909d05be1d7c0aa9111047a075c03586130026127a035c04d00d607aa009c0430082101c73186810d0a0ac4116855904ce0f0c0e6828b002607c204bc04302d6091c140802387e2008a048c04302224c748f7404b8356010c04480e10122091c140860b046a3a6c206808700020234268846900e2) (q (ReplayFast.packedGroup 5 0x3c25e843f210e063c81b4007800a038401d80588007000c0038001012e09fa003c05300063e6413f81290006016c0368013000e05ec004801b00fe01d2004c3f11fde11148f8842100a9001e0018f9900b605f4003800100a60fc400482170a0200a2004c00100a604a4001816b10aa02ea003c003219a016c0be8001033a06a401a8052800b000c04b8f9900a5000e003801f000600140388009002e01f411081310046002c0068e9d00bd003603080990055002e0278e9d021500260018078800f01b4009801f00b2000c0708027000a01f400b808d0142494c38a8021005e00640e180830bda0a6c1e180510889000e00f805901c2001402980690bb2007c0118007009a05ac0138091001a000c1758127002e012c0248f3b002210e41d183a5002a0174016808f00ca022c03380430ab6026c00582c9062a25844e089c50012270c4e4803f136a034c14687d702e100560b580270122001402980170092012c79d8003024e0044218800d074610e403785a300d2001c02d801f013a015c7b886a3004a0e1c1c08063115e140c01c801901360052012c00b0671000e00b822f003e008c003804d000a08840518003004a3a7401e402580b607240f5810f0d720202006c027000a014c02d800d010a01cc02281a50125007e01d8005807a00dc0b68005008e007c1f880310002005c03e801302d6009c7ce88a9086a0244035809f0049007e020803702da005c110801300da023403e816b00b2038403d822f06d2080c0df801e80f7009c048808905a1010601b81d9000900de01b8041000e076c0854041813600de101807b009a00dc0208027019501ee0039095021641040704041808e00dc04880cb006e237c0b5800b010e0102032c02d0639010e04a80388013002403d40258012010c0328024803b002400e804280bb019402e405180ca014201fc009007d00be004802e80af019402b400f80ca003a051c693008502860048268813f0194227401980120062041c083008502769b7804281370024132409980121ed204bc8590085025603281ba812701941dc40918d7a010a046cb29008502260328a9a810f019478a4085a37e010a03fc009213d01de0048b31008501d676a804280e7480c021406f80ca429a035c065202501a6206804280c700240394061801235f202ac06507d5013e0048174809708e40214049846e010a020c009042900f600480e8807300240fd4037801207da010c065004100b60a280428037052c0214013880e010a006c8910085002e10c8009808601940049233001a05ac2058053048e0a040058fcd089d002e005814d01c2010c004923300a6) (ReplayFast.packedGroup 0 0x844001807d000a038402c800707e20004009816b006601dc00e81fd06a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31634 : (runProg 6 (evenMask 217) (s31634,get4 s31634 0) p31634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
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
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h21 h36 h38 h44 h56 h72 h74 h82 h85 h99 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31634 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1106 18),Z5417,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1974 37),Z6824,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2886,Z7719,Z2886,Z2886⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4035 u8 8) u56 56) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5965,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),Z7113,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3089⟩,⟨⟨Z670,(R (R Z4810 u8 8) u72 72),Z670,Z670⟩,⟨Z1512,(R (R Z6405 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2477,(R Z7371 u104 104),Z2477,Z2477⟩,Z3245⟩,⟨⟨Z796,(R Z5084 u56 56),Z796,Z796⟩,⟨Z1644,(R Z6620 u104 104),Z1644,Z1644⟩,⟨Z2686,(R (R Z7574 u21 21) u85 85),Z2686,Z2686⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3811,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1148,(R Z5490 u56 56),Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R Z6862 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),Z7760,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4542,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1384 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R Z7147 u104 104),Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z703 74),(R (R Z4843 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1536,(R (R Z6441 u21 21) u85 85),Z1536,Z1536⟩,⟨Z2541,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2541,Z2541⟩,Z3277⟩,⟨⟨Z830,(R Z5150 u36 36),Z830,Z830⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6674,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u101 Z2734 101),(R (R Z7594 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3866,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1198 u85 85),(R Z5716 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u99 Z2211 99),Z7056,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2943 121),(R Z7816 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4755 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6166,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,Z7170,Z2418,Z2418⟩,Z3182⟩,⟨⟨Z749,(R (R (R Z4879 u8 8) u56 56) u72 72),Z749,Z749⟩,⟨(R u27 Z1554 27),Z6484,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u82 82),Z7441,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3305⟩,⟨⟨(R u91 Z971 91),Z5316,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6745,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2790,(R (R Z7625 u21 21) u85 85),Z2790,Z2790⟩,Z3578⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z3982 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,(R Z5848 u56 56),Z1240,Z1240⟩,⟨(R u37 Z2291 37),Z7079,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z608,(R (R Z4785 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1494 u85 85),Z6289,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2443,(R (R Z7330 u21 21) u85 85),Z2443,Z2443⟩,Z3202⟩,⟨⟨Z771,Z4937,Z771,Z771⟩,⟨Z1603,Z6548,Z1603,Z1603⟩,⟨Z2647,Z7476,Z2647,Z2647⟩,Z3326⟩,⟨⟨Z1008,Z5362,Z1008,Z1008⟩,⟨(R u101 Z1896 101),Z6790,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),(R Z7663 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,(R Z5439 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1998 101),Z6833,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2892,Z7730,Z2892,Z2892⟩⟩,⟨⟨Z406,(R Z4150 u36 36),Z406,Z406⟩,⟨(R u74 Z1349 74),(R (R Z5980 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2355 u38 38),Z7118,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3100⟩,⟨⟨Z675,(R (R Z4820 u8 8) u72 72),Z675,Z675⟩,⟨Z1517,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1517,Z1517⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7375 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z806,Z5090,Z806,Z806⟩,⟨Z1649,(R Z6625 u104 104),Z1649,Z1649⟩,⟨Z2692,(R (R Z7578 u21 21) u85 85),Z2692,Z2692⟩,Z3403⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R Z1170 u21 21),Z5496,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,Z6872,Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R Z7804 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4662,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1389 91),Z6124,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,(R Z7151 u104 104),Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z710 74),(R (R Z4852 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1542,(R (R Z6446 u21 21) u85 85),Z1542,Z1542⟩,⟨Z2553,(R (R Z7420 u21 21) u85 85),Z2553,Z2553⟩,Z3291⟩,⟨⟨(R u18 Z890 18),Z5169,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R Z1759 u97 97),Z6684,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2753,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2753,Z2753⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3875,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1202,(R Z5748 u56 56),Z1202,Z1202⟩,⟨(R u44 Z2226 44),Z7062,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2948 57),Z7835,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z6245,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z7296,Z2429,Z2429⟩,Z3187⟩,⟨⟨Z754,(R (R Z4888 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1564 27),Z6496,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2593 u82 82),Z7448,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3309⟩,⟨⟨(R u91 Z980 91),Z5324,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 Z1854 99),(R (R Z6766 u21 21) u85 85),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2796,(R (R Z7631 u21 21) u85 85),Z2796,Z2796⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R Z3990 u8 8) u72 72),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),(R Z5857 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2311 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z628,(R (R Z4793 u8 8) u72 72),Z628,Z628⟩,⟨(R Z1499 u85 85),Z6301,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2447 44),Z7338,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3206⟩,⟨⟨Z775,Z4963,Z775,Z775⟩,⟨Z1620,Z6558,Z1620,Z1620⟩,⟨Z2662,Z7480,Z2662,Z2662⟩,Z3351⟩,⟨⟨Z1025,Z5372,Z1025,Z1025⟩,⟨(R u101 Z1903 101),(R (R Z6807 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2836,Z7674,Z2836,Z2836⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1115 6),Z5452,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6840 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2900,(R Z7745 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4250,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1369 27),(R Z5998 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2367,(R Z7129 u104 104),Z2367,Z2367⟩,Z3105⟩,⟨⟨(R u6 Z685 6),(R (R Z4826 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1522,(R (R Z6425 u21 21) u85 85),Z1522,Z1522⟩,⟨(R u57 Z2499 57),Z7385,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3262⟩,⟨⟨Z819,Z5100,Z819,Z819⟩,⟨Z1655,Z6653,Z1655,Z1655⟩,⟨Z2698,(R (R Z7584 u21 21) u85 85),Z2698,Z2698⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,(R Z5555 u56 56),Z1182,Z1182⟩,⟨(R u74 Z2152 74),Z6876,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2935 121),(R Z7808 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4718 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1393 91),Z6132,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2398,Z7161,Z2398,Z2398⟩,Z3167⟩,⟨⟨Z724,(R (R Z4858 u8 8) u72 72),Z724,Z724⟩,⟨Z1546,(R Z6461 u104 104),Z1546,Z1546⟩,⟨Z2562,(R Z7426 u104 104),Z2562,Z2562⟩,Z3295⟩,⟨⟨(R u18 (R Z904 u2 2) 18),(R Z5188 u56 56),(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R Z1763 u97 97),Z6733,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7611 u21 21) u85 85) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3546⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5771 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2233 44),Z7067,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),Z7841,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4769 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1428 91),(R Z6261 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z7320 u21 21) u85 85),Z2435,Z2435⟩,Z3194⟩,⟨⟨Z759,(R (R (R Z4899 u8 8) u56 56) u72 72),Z759,Z759⟩,⟨(R u91 Z1585 91),Z6512,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2620 u35 35),(R Z7462 u104 104),(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3313⟩,⟨⟨(R u18 Z990 18),Z5345,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1880 37),Z6776,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,(R Z7644 u104 104),Z2802,Z2802⟩,Z3613⟩⟩,⟨⟨⟨Z300,(R (R Z4006 u8 8) u72 72),Z300,Z300⟩,⟨Z1254,(R Z5870 u56 56),Z1254,Z1254⟩,⟨(R u101 Z2320 101),(R (R Z7102 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z642 u5 5),(R (R Z4799 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,(R Z6320 u104 104),Z1503,Z1503⟩,⟨Z2451,Z7343,Z2451,Z2451⟩,Z3210⟩,⟨⟨Z780,Z5026,Z780,Z780⟩,⟨Z1626,(R Z6608 u104 104),Z1626,Z1626⟩,⟨Z2675,Z7484,Z2675,Z2675⟩,Z3372⟩,⟨⟨Z1035,Z5400,Z1035,Z1035⟩,⟨(R u101 Z1939 101),(R (R Z6813 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2845,Z7679,Z2845,Z2845⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5473,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6858 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z7755,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z491 74),Z4307,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1380 91),Z6016,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2372,Z7134,Z2372,Z2372⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z694 u10 10),(R (R Z4836 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1531,(R (R Z6433 u21 21) u85 85),Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z7396,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩,⟨⟨Z826,Z5127,Z826,Z826⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6662,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,(R Z5594 u56 56),Z1194,Z1194⟩,⟨(R u74 Z2163 74),Z6881,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),(R Z7812 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z6150,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,Z7165,Z2407,Z2407⟩,Z3178⟩,⟨⟨Z739,(R (R (R Z4866 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1550,Z6472,Z1550,Z1550⟩,⟨Z2578,Z7431,Z2578,Z2578⟩,Z3301⟩,⟨⟨(R u27 Z941 27),Z5297,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u99 Z1811 99),Z6738,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2783,(R (R Z7621 u21 21) u85 85),Z2783,Z2783⟩,Z3572⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3890,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z5793,Z1232,Z1232⟩,⟨(R u44 Z2242 44),Z7072,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),Z7846,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z596,(R (R Z4781 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1469 u21 21),Z6270,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2439,(R (R Z7326 u21 21) u85 85),Z2439,Z2439⟩,Z3198⟩,⟨⟨Z764,(R (R Z4903 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1592 91),Z6526,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2630 99),(R Z7466 u104 104),(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3317⟩,⟨⟨(R u18 Z1001 18),Z5352,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1891 101),Z6782,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z7649,Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4022 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5902 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2333,(R (R Z7106 u21 21) u85 85),Z2333,Z2333⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z648,(R (R (R Z4803 u8 8) u36 36) u72 72),Z648,Z648⟩,⟨Z1507,Z6343,Z1507,Z1507⟩,⟨Z2455,(R Z7354 u104 104),Z2455,Z2455⟩,Z3234⟩,⟨⟨Z787,Z5073,Z787,Z787⟩,⟨Z1635,(R Z6616 u104 104),Z1635,Z1635⟩,⟨Z2680,(R (R Z7568 u21 21) u85 85),Z2680,Z2680⟩,Z3378⟩,⟨⟨(R Z1039 u82 82),(R Z5408 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z1961 37),(R (R Z6817 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2855,Z7685,Z2855,Z2855⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 (R u6 Z1107 6) 18),(R Z5427 u56 56),(R u18 (R u6 Z1107 6) 18),(R u18 (R u6 Z1107 6) 18)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6825,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2887,Z7720,Z2887,Z2887⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4038 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1307,Z5966,Z1307,Z1307⟩,⟨(R Z2351 u38 38),Z7114,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3093⟩,⟨⟨Z671,(R (R Z4811 u8 8) u72 72),Z671,Z671⟩,⟨Z1513,(R (R Z6406 u21 21) u85 85),Z1513,Z1513⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7372 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3246⟩,⟨⟨(R Z799 u8 8),Z5085,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1646,(R Z6621 u104 104),Z1646,Z1646⟩,⟨Z2688,(R (R Z7575 u21 21) u85 85),Z2688,Z2688⟩,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3813,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1154,Z5491,Z1154,Z1154⟩,⟨(R u121 Z2106 121),Z6869,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2925 57),Z7761,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4550,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1385 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z7148 u104 104),Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z704 74),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1539,(R (R Z6442 u21 21) u85 85),Z1539,Z1539⟩,⟨Z2542,(R (R Z7417 u21 21) u85 85),Z2542,Z2542⟩,Z3280⟩,⟨⟨(R u65 Z872 65),(R (R Z5153 u36 36) u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1749,Z6676,Z1749,Z1749⟩,⟨(R u101 Z2738 101),(R (R Z7595 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3475⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3868,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1199,(R Z5734 u56 56),Z1199,Z1199⟩,⟨(R u99 Z2214 99),Z7057,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2944 121),(R Z7817 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4756 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z6233,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z7171,Z2421,Z2421⟩,Z3183⟩,⟨⟨Z751,(R (R (R Z4885 u8 8) u56 56) u72 72),Z751,Z751⟩,⟨(R u27 Z1558 27),Z6485,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2590 u82 82),Z7442,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3306⟩,⟨⟨(R u91 Z973 91),Z5321,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6746,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2792,(R (R Z7627 u21 21) u85 85),Z2792,Z2792⟩,Z3579⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z3983 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1245,(R Z5849 u56 56),Z1245,Z1245⟩,⟨(R u101 Z2304 101),Z7080,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4787 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),(R (R Z6297 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2444,Z7333,Z2444,Z2444⟩,Z3203⟩,⟨⟨Z772,Z4957,Z772,Z772⟩,⟨Z1606,Z6550,Z1606,Z1606⟩,⟨Z2649,Z7477,Z2649,Z2649⟩,Z3327⟩,⟨⟨Z1009,Z5366,Z1009,Z1009⟩,⟨(R u101 Z1897 101),Z6791,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),(R Z7664 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3756,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u6 Z1111 6),Z5441,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1999 101),Z6835,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2894,(R Z7742 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z429 u10 10),Z4163,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1355 u82 82),Z5982,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2356,Z7122,Z2356,Z2356⟩,(R Z3101 u108 108)⟩,⟨⟨(R u6 Z679 6),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1519,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1519,Z1519⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7376 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3258⟩,⟨⟨Z807,Z5091,Z807,Z807⟩,⟨Z1651,(R Z6626 u104 104),Z1651,Z1651⟩,⟨Z2693,(R (R (R Z7580 u21 21) u85 85) u104 104),Z2693,Z2693⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1174 u21 21),(R Z5503 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2128 44),Z6873,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2932 121),(R Z7805 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4670,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1390 91),Z6126,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z7158,Z2381,Z2381⟩,Z3155⟩,⟨⟨Z713,(R (R (R Z4855 u8 8) u56 56) u72 72),Z713,Z713⟩,⟨Z1543,Z6449,Z1543,Z1543⟩,⟨(R u18 Z2554 18),(R (R Z7421 u21 21) u85 85),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3292⟩,⟨⟨(R u18 Z896 18),(R Z5174 u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1760 u97 97),Z6697,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2771,(R (R (R Z7608 u21 21) u85 85) u104 104),Z2771,Z2771⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3876,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1206,(R Z5749 u56 56),Z1206,Z1206⟩,⟨(R u44 Z2227 44),Z7063,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2949 57),Z7836,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,(R (R Z4765 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1425 91),Z6249,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z7299 u104 104),Z2430,Z2430⟩,Z3188⟩,⟨⟨Z755,(R (R (R Z4890 u8 8) u56 56) u72 72),Z755,Z755⟩,⟨(R u27 Z1566 27),Z6509,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7449,Z2594,Z2594⟩,Z3310⟩,⟨⟨(R u91 Z982 91),Z5326,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1860,Z6768,Z1860,Z1860⟩,⟨Z2797,(R (R Z7632 u21 21) u85 85),Z2797,Z2797⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R Z3994 u8 8) u72 72),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1251 u72 72),(R Z5859 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2313 101),(R (R Z7097 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z2998⟩,⟨⟨Z631,(R (R (R Z4795 u8 8) u56 56) u72 72),Z631,Z631⟩,⟨Z1500,Z6304,Z1500,Z1500⟩,⟨(R u44 Z2448 44),Z7339,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3207⟩,⟨⟨Z776,(R Z5018 u36 36),Z776,Z776⟩,⟨Z1621,Z6562,Z1621,Z1621⟩,⟨(R (R Z2668 u36 36) u56 56),Z7481,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3352⟩,⟨⟨Z1032,(R Z5375 u36 36),Z1032,Z1032⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6808 u21 21) u85 85),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2837,Z7675,Z2837,Z2837⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1136,(R Z5460 u56 56),Z1136,Z1136⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6843,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2903,(R Z7746 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z443 65),Z4254,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R Z6000 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z7131,Z2368,Z2368⟩,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z686 6),(R (R Z4827 u8 8) u72 72),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1525,(R (R Z6426 u21 21) u85 85),Z1525,Z1525⟩,⟨(R u121 Z2516 121),Z7388,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3263⟩,⟨⟨Z822,Z5115,Z822,Z822⟩,⟨Z1656,Z6654,Z1656,Z1656⟩,⟨Z2699,(R (R Z7585 u21 21) u85 85),Z2699,Z2699⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R Z5568 u56 56),Z1183,Z1183⟩,⟨Z2160,Z6877,Z2160,Z2160⟩,⟨(R u121 Z2936 121),(R Z7809 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4726,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R Z6138 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2403,Z7162,Z2403,Z2403⟩,Z3172⟩,⟨⟨Z726,(R (R (R Z4861 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨Z1547,(R Z6464 u104 104),Z1547,Z1547⟩,⟨Z2568,Z7428,Z2568,Z2568⟩,Z3298⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z5190,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u99 Z1797 99),(R (R Z6735 u21 21) u85 85),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2778 u38 38),(R (R Z7618 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3550⟩⟩,⟨⟨⟨Z181,Z3882,Z181,Z181⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5773 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2235 44),(R (R Z7069 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2954 57),Z7843,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4773 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1429 91),(R Z6262 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2436 44),(R (R Z7321 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3195⟩,⟨⟨Z760,(R (R (R Z4900 u8 8) u56 56) u72 72),Z760,Z760⟩,⟨(R u91 Z1586 91),Z6513,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R Z7463 u104 104),Z2621,Z2621⟩,Z3314⟩,⟨⟨(R u18 Z992 18),Z5349,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1885 37),Z6777,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,Z7646,Z2803,Z2803⟩,Z3614⟩⟩,⟨⟨⟨Z318,(R (R (R Z4010 u8 8) u36 36) u72 72),Z318,Z318⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5871 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z7103 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z643 u5 5),(R (R Z4800 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z6325,Z1504,Z1504⟩,⟨(R u44 Z2452 44),Z7347,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3211⟩,⟨⟨Z781,Z5029,Z781,Z781⟩,⟨Z1628,(R Z6609 u104 104),Z1628,Z1628⟩,⟨Z2676,Z7485,Z2676,Z2676⟩,Z3373⟩,⟨⟨(R Z1036 u82 82),Z5401,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6814 u21 21) u85 85),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2850,Z7680,Z2850,Z2850⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5474,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u57 Z2074 57),(R Z6859 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2910 u104 104),Z7757,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4354 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1381 91),Z6022,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2373,Z7135,Z2373,Z2373⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4838 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1533,(R (R Z6434 u21 21) u85 85),Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z7411 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3270⟩,⟨⟨(R Z827 u72 72),Z5131,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1712,Z6665,Z1712,Z1712⟩,⟨(R Z2722 u21 21),(R (R Z7591 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3469⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3859,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1195 u85 85),Z5606,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2164 u108 108),Z6882,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7813 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4748 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z6154,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z7166,Z2414,Z2414⟩,Z3179⟩,⟨⟨Z742,(R (R (R Z4867 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨Z1551,Z6473,Z1551,Z1551⟩,⟨Z2579,Z7432,Z2579,Z2579⟩,Z3302⟩,⟨⟨(R u91 Z964 91),Z5313,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6742,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2784,(R (R Z7622 u21 21) u85 85),Z2784,Z2784⟩,Z3574⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3974 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1234,Z5799,Z1234,Z1234⟩,⟨Z2276,Z7076,Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z7847,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4782 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,Z6273,Z1470,Z1470⟩,⟨(R u44 Z2440 44),(R (R Z7327 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3199⟩,⟨⟨Z765,Z4906,Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z6538 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2632 99),(R Z7467 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3319⟩,⟨⟨(R u18 Z1002 18),Z5356,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1892 101),(R Z6785 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2821,Z7650,Z2821,Z2821⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4023 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5930,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2341,Z7108,Z2341,Z2341⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z665,(R (R Z4806 u8 8) u72 72),Z665,Z665⟩,⟨Z1508,Z6345,Z1508,Z1508⟩,⟨Z2464,Z7356,Z2464,Z2464⟩,Z3235⟩,⟨⟨Z789,Z5075,Z789,Z789⟩,⟨Z1640,(R Z6617 u104 104),Z1640,Z1640⟩,⟨Z2681,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2681,Z2681⟩,Z3380⟩,⟨⟨Z1040,(R Z5412 u56 56),Z1040,Z1040⟩,⟨(R u37 Z1962 37),Z6819,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2856,Z7691,Z2856,Z2856⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z1108 18),Z5431,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6826,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2889,Z7721,Z2889,Z2889⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4042 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1330 u10 10),(R (R Z5977 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2353 u38 38),Z7115,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3096⟩,⟨⟨(R u6 Z673 6),(R (R Z4813 u8 8) u72 72),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1514,(R (R Z6410 u21 21) u85 85),Z1514,Z1514⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7373 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3247⟩,⟨⟨(R Z801 u8 8),Z5086,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1647,(R Z6622 u104 104),Z1647,Z1647⟩,⟨Z2690,(R (R Z7576 u21 21) u85 85),Z2690,Z2690⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,Z5494,Z1158,Z1158⟩,⟨(R u121 Z2109 121),Z6870,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z7767,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4574 u36 36) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1387 91),(R (R Z6120 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R Z7149 u104 104),Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨Z707,(R (R Z4847 u8 8) u72 72),Z707,Z707⟩,⟨Z1540,(R (R Z6443 u21 21) u85 85),Z1540,Z1540⟩,⟨(R u18 Z2545 18),(R (R Z7418 u21 21) u85 85),(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3283⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5156 u36 36),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1752,Z6681,Z1752,Z1752⟩,⟨(R u101 Z2740 101),(R (R Z7596 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3873,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1200 u85 85),Z5737,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2219 u108 108),Z7058,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),Z7833,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4757 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R (R Z6241 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z7172,Z2424,Z2424⟩,Z3184⟩,⟨⟨Z752,(R (R Z4886 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1559 27),Z6489,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2591 u82 82),(R Z7445 u104 104),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3307⟩,⟨⟨(R u91 Z977 91),Z5322,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u99 Z1847 99),Z6747,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2793,(R (R Z7628 u21 21) u85 85),Z2793,Z2793⟩,Z3589⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3986 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1248 u72 72),Z5851,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2307 101),Z7081,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z618,(R (R (R Z4789 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨Z1496,(R (R Z6298 u21 21) u85 85),Z1496,Z1496⟩,⟨Z2445,(R Z7335 u104 104),Z2445,Z2445⟩,Z3204⟩,⟨⟨Z773,Z4958,Z773,Z773⟩,⟨Z1614,Z6552,Z1614,Z1614⟩,⟨Z2651,Z7478,Z2651,Z2651⟩,Z3339⟩,⟨⟨Z1021,Z5370,Z1021,Z1021⟩,⟨(R u101 Z1901 101),Z6792,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2831 u56 56),(R Z7665 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R u6 Z1112 6) 18),Z5443,(R u18 (R u6 Z1112 6) 18),(R u18 (R u6 Z1112 6) 18)⟩,⟨(R u101 Z2000 101),Z6836,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2896,(R Z7743 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4242,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1364 27),Z5986,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2358,Z7124,Z2358,Z2358⟩,(R Z3102 u108 108)⟩,⟨⟨(R u6 Z680 6),(R (R Z4823 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1520,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z7383,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3259⟩,⟨⟨Z809,Z5095,Z809,Z809⟩,⟨Z1652,(R Z6627 u104 104),Z1652,Z1652⟩,⟨Z2695,(R (R Z7582 u21 21) u85 85),Z2695,Z2695⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3822,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,(R Z5504 u56 56),Z1180,Z1180⟩,⟨Z2148,Z6874,Z2148,Z2148⟩,⟨(R u121 Z2933 121),(R Z7806 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4710 u56 56),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1391 91),Z6128,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z7159,Z2382,Z2382⟩,Z3158⟩,⟨⟨(R u74 Z716 74),(R (R Z4856 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1544,Z6454,Z1544,Z1544⟩,⟨(R u18 Z2557 18),(R (R Z7422 u21 21) u85 85),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3293⟩,⟨⟨(R u18 Z898 18),Z5177,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1761 u97 97),Z6698,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7609 u21 21) u85 85) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3542⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3879,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z5754 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2229 44),Z7064,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),Z7837,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,(R (R Z4766 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1426 91),Z6250,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z7301,Z2432,Z2432⟩,Z3192⟩,⟨⟨Z757,(R (R Z4891 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1570 27),Z6510,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,Z7450,Z2616,Z2616⟩,Z3311⟩,⟨⟨Z985,Z5340,Z985,Z985⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6771 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2800,Z7633,Z2800,Z2800⟩,Z3602⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z3998 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),(R Z5863 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2316 101),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z639 u5 5),(R (R Z4796 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,Z6305,Z1501,Z1501⟩,⟨Z2449,Z7340,Z2449,Z2449⟩,Z3208⟩,⟨⟨Z777,Z5021,Z777,Z777⟩,⟨Z1622,Z6566,Z1622,Z1622⟩,⟨(R (R Z2672 u36 36) u56 56),Z7482,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3353⟩,⟨⟨Z1033,(R Z5376 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1936 101),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,Z7676,Z2839,Z2839⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5462,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6847,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2906 u104 104),(R Z7747 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4271,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z6005,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2369,Z7132,Z2369,Z2369⟩,(R u57 Z3112 57)⟩,⟨⟨Z687,(R (R (R Z4828 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1527,(R (R Z6429 u21 21) u85 85),Z1527,Z1527⟩,⟨(R u121 Z2519 121),Z7394,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3264⟩,⟨⟨(R Z824 u72 72),Z5116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1657,Z6655,Z1657,Z1657⟩,⟨Z2700,(R (R Z7586 u21 21) u85 85),Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R Z5582 u56 56),Z1184,Z1184⟩,⟨(R u74 Z2161 74),Z6878,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2937 121),(R Z7810 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4736 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1397 27),Z6146,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z7163,Z2404,Z2404⟩,Z3173⟩,⟨⟨Z728,(R (R (R Z4862 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1548,Z6469,Z1548,Z1548⟩,⟨Z2570,Z7429,Z2570,Z2570⟩,Z3299⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z5193,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u99 Z1799 99),Z6736,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7619 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1228,(R (R Z5783 u36 36) u56 56),Z1228,Z1228⟩,⟨(R u44 Z2236 44),Z7070,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),Z7844,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4777 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1430 91),(R Z6264 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R (R Z7322 u21 21) u85 85),Z2437,Z2437⟩,Z3196⟩,⟨⟨Z761,(R (R Z4901 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1590 91),Z6522,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2623 99),(R Z7464 u104 104),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3315⟩,⟨⟨Z999,Z5350,Z999,Z999⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6778,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2804,Z7647,Z2804,Z2804⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4014 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5890,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,(R (R Z7104 u21 21) u85 85),Z2325,Z2325⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z645,(R (R Z4801 u8 8) u72 72),Z645,Z645⟩,⟨Z1505,Z6328,Z1505,Z1505⟩,⟨(R u44 Z2453 44),Z7350,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3219⟩,⟨⟨Z783,Z5033,Z783,Z783⟩,⟨Z1629,(R Z6610 u104 104),Z1629,Z1629⟩,⟨Z2677,Z7488,Z2677,Z2677⟩,Z3375⟩,⟨⟨(R Z1037 u82 82),Z5402,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1958,(R (R Z6815 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2853,Z7682,Z2853,Z2853⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5478,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u121 Z2093 121),(R Z6860 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2911 u104 104),Z7758,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z495 74),Z4526,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1382 91),Z6026,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z7136,Z2374,Z2374⟩,(R u121 Z3137 121)⟩,⟨⟨Z700,(R (R (R Z4839 u8 8) u36 36) u72 72),Z700,Z700⟩,⟨Z1534,(R (R Z6436 u21 21) u85 85),Z1534,Z1534⟩,⟨(R u121 Z2532 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3271⟩,⟨⟨(R Z828 u72 72),(R Z5134 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6666,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7592 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),(R Z5659 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z6883,Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R Z7814 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4752 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z6156,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,Z7167,Z2415,Z2415⟩,Z3180⟩,⟨⟨Z744,(R (R Z4870 u8 8) u72 72),Z744,Z744⟩,⟨Z1552,Z6476,Z1552,Z1552⟩,⟨Z2581,Z7434,Z2581,Z2581⟩,Z3303⟩,⟨⟨(R u91 Z967 91),Z5314,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6743,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2786,(R (R Z7623 u21 21) u85 85),Z2786,Z2786⟩,Z3575⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3978 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1236,Z5820,Z1236,Z1236⟩,⟨(R u37 Z2278 37),Z7077,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7848,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4783 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,Z6282,Z1476,Z1476⟩,⟨(R u44 Z2441 44),(R (R Z7328 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3200⟩,⟨⟨Z768,(R Z4917 u56 56),Z768,Z768⟩,⟨(R u91 Z1597 91),(R Z6540 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2639 99),Z7474,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3321⟩,⟨⟨(R u18 Z1003 18),Z5360,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1893 101),Z6787,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R Z7661 u104 104),Z2824,Z2824⟩,Z3632⟩⟩,⟨⟨⟨Z343,(R (R Z4026 u8 8) u72 72),Z343,Z343⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5958,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2342,(R Z7110 u104 104),Z2342,Z2342⟩,(R u44 Z3069 44)⟩,⟨⟨Z666,(R (R Z4807 u8 8) u72 72),Z666,Z666⟩,⟨Z1510,(R (R Z6401 u21 21) u85 85),Z1510,Z1510⟩,⟨Z2465,Z7358,Z2465,Z2465⟩,Z3239⟩,⟨⟨Z790,Z5076,Z790,Z790⟩,⟨Z1642,(R Z6618 u104 104),Z1642,Z1642⟩,⟨Z2683,(R (R Z7572 u21 21) u85 85),Z2683,Z2683⟩,Z3382⟩,⟨⟨(R Z1041 u82 82),Z5415,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1972 37),(R Z6821 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,Z7693,Z2857,Z2857⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1109 6),Z5432,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6829,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2890,Z7724,Z2890,Z2890⟩⟩,⟨⟨Z352,(R (R Z4046 u8 8) u72 72),Z352,Z352⟩,⟨(R u74 Z1345 74),(R (R Z5978 u21 21) u85 85),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2354 u38 38),Z7116,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z674,(R (R Z4819 u8 8) u72 72),Z674,Z674⟩,⟨Z1516,(R (R Z6412 u21 21) u85 85),Z1516,Z1516⟩,⟨(R Z2485 u104 104),(R Z7374 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3251⟩,⟨⟨(R Z803 u8 8),Z5089,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,(R Z6624 u104 104),Z1648,Z1648⟩,⟨Z2691,(R (R Z7577 u21 21) u85 85),Z2691,Z2691⟩,Z3401⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3816,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1168,(R Z5495 u56 56),Z1168,Z1168⟩,⟨(R Z2112 u97 97),Z6871,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2930 121),(R Z7803 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4659 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1388 91),Z6121,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R Z7150 u104 104),Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1541,(R (R Z6445 u21 21) u85 85),Z1541,Z1541⟩,⟨(R u18 Z2551 18),(R (R Z7419 u21 21) u85 85),(R u18 Z2551 18),(R u18 Z2551 18)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u18 Z887 18),(R Z5168 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1754,Z6682,Z1754,Z1754⟩,⟨(R Z2748 u85 85),(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1201,(R Z5747 u56 56),Z1201,Z1201⟩,⟨(R u44 Z2224 44),(R Z7060 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2947 57),Z7834,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4761 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R (R Z7294 u21 21) u85 85),Z2427,Z2427⟩,Z3186⟩,⟨⟨Z753,(R (R Z4887 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1560 27),Z6494,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u82 82),Z7447,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3308⟩,⟨⟨(R u91 Z979 91),(R Z5323 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u99 Z1848 99),Z6764,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2794,(R (R Z7630 u21 21) u85 85),Z2794,Z2794⟩,Z3591⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3987 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1249,(R Z5853 u56 56),Z1249,Z1249⟩,⟨(R u101 Z2310 101),(R (R Z7095 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z619,(R (R Z4792 u8 8) u72 72),Z619,Z619⟩,⟨(R Z1498 u85 85),(R (R Z6300 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2446 44),Z7337,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3205⟩,⟨⟨Z774,Z4959,Z774,Z774⟩,⟨Z1615,Z6554,Z1615,Z1615⟩,⟨Z2656,Z7479,Z2656,Z2656⟩,Z3341⟩,⟨⟨Z1022,Z5371,Z1022,Z1022⟩,⟨(R u101 Z1902 101),(R (R Z6806 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2833,Z7673,Z2833,Z2833⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 (R u6 Z1114 6) 18),(R Z5450 u56 56),(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6837,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2898,(R Z7744 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4246,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1367 27),Z5990,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2365,Z7125,Z2365,Z2365⟩,(R Z3103 u108 108)⟩,⟨⟨Z681,(R (R Z4824 u8 8) u72 72),Z681,Z681⟩,⟨Z1521,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1521,Z1521⟩,⟨(R u57 Z2493 57),Z7384,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3260⟩,⟨⟨Z810,(R Z5098 u56 56),Z810,Z810⟩,⟨Z1653,(R Z6628 u104 104),Z1653,Z1653⟩,⟨Z2696,(R (R Z7583 u21 21) u85 85),Z2696,Z2696⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z5505 u56 56),Z1181,Z1181⟩,⟨(R u74 Z2150 74),Z6875,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2934 121),(R Z7807 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4714 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1392 91),Z6130,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z7160,Z2392,Z2392⟩,Z3161⟩,⟨⟨(R Z721 u70 70),(R (R Z4857 u8 8) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1545,Z6456,Z1545,Z1545⟩,⟨(R u18 Z2560 18),Z7424,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3294⟩,⟨⟨(R u18 Z901 18),(R Z5187 u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1762 u97 97),Z6732,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7610 u21 21) u85 85) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3543⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3880,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5770 u36 36) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2230 44),Z7066,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),Z7840,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4767 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),Z6254,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z7303,Z2434,Z2434⟩,Z3193⟩,⟨⟨Z758,(R (R (R Z4898 u8 8) u56 56) u72 72),Z758,Z758⟩,⟨(R u91 Z1580 91),Z6511,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2618 u35 35),Z7451,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3312⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨(R u37 Z1879 37),Z6773,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,Z7640,Z2801,Z2801⟩,Z3603⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R Z4002 u8 8) u72 72),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R Z1253 u72 72),(R Z5869 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2317 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z640 u5 5),(R (R Z4797 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,(R Z6317 u104 104),Z1502,Z1502⟩,⟨Z2450,Z7341,Z2450,Z2450⟩,Z3209⟩,⟨⟨Z778,Z5022,Z778,Z778⟩,⟨Z1624,(R Z6605 u104 104),Z1624,Z1624⟩,⟨(R (R Z2673 u36 36) u56 56),Z7483,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3359⟩,⟨⟨Z1034,(R (R Z5378 u36 36) u56 56),Z1034,Z1034⟩,⟨(R u101 Z1937 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2841,Z7678,Z2841,Z2841⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z5469 u36 36) u56 56),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6857 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2908 u104 104),Z7754,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z488 74),Z4303,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1379 91),Z6014,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z7133,Z2371,Z2371⟩,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z691 6),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1530,(R (R Z6430 u21 21) u85 85),Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z7395,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3265⟩,⟨⟨(R Z825 u72 72),(R Z5123 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1658,Z6656,Z1658,Z1658⟩,⟨(R u37 Z2703 37),(R (R Z7587 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5587,Z1193,Z1193⟩,⟨(R u74 Z2162 74),Z6879,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2938 121),(R Z7811 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4744 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),Z6148,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z7164,Z2406,Z2406⟩,Z3174⟩,⟨⟨Z733,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z733,Z733⟩,⟨Z1549,Z6470,Z1549,Z1549⟩,⟨Z2573,Z7430,Z2573,Z2573⟩,Z3300⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z5206,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u99 Z1800 99),Z6737,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2781,(R (R Z7620 u21 21) u85 85),Z2781,Z2781⟩,Z3566⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1231,Z5789,Z1231,Z1231⟩,⟨(R u44 Z2239 44),Z7071,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2973 121),Z7845,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1450,Z6269,Z1450,Z1450⟩,⟨Z2438,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2438,Z2438⟩,Z3197⟩,⟨⟨Z763,(R (R Z4902 u8 8) u72 72),Z763,Z763⟩,⟨(R u91 Z1591 91),Z6524,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2626 99),(R Z7465 u104 104),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3316⟩,⟨⟨(R u18 Z1000 18),Z5351,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1889 101),(R (R Z6780 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,Z7648,Z2805,Z2805⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4018 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5894,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R (R Z7105 u21 21) u85 85),Z2329,Z2329⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z647,(R (R Z4802 u8 8) u72 72),Z647,Z647⟩,⟨Z1506,Z6329,Z1506,Z1506⟩,⟨(R u44 Z2454 44),Z7351,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3233⟩,⟨⟨Z784,Z5039,Z784,Z784⟩,⟨Z1634,(R Z6614 u104 104),Z1634,Z1634⟩,⟨Z2679,(R (R Z7567 u21 21) u85 85),Z2679,Z2679⟩,Z3376⟩,⟨⟨(R Z1038 u82 82),(R Z5404 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1960 37),(R (R Z6816 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2854,Z7683,Z2854,Z2854⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1147 u70 70) u82 82),Z5485,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u121 Z2096 121),(R Z6861 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z7759,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4538 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1383 91),Z6112,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2375,(R Z7146 u104 104),Z2375,Z2375⟩,(R u121 Z3138 121)⟩,⟨⟨Z701,(R (R Z4842 u8 8) u72 72),Z701,Z701⟩,⟨Z1535,(R (R Z6438 u21 21) u85 85),Z1535,Z1535⟩,⟨(R Z2537 u97 97),(R (R Z7413 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3274⟩,⟨⟨(R Z829 u72 72),Z5141,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6670,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z7593 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),(R (R Z5713 u36 36) u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u99 Z2207 99),(R (R Z7055 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2942 121),(R Z7815 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4753 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),Z6162,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2417,Z7169,Z2417,Z2417⟩,Z3181⟩,⟨⟨Z747,(R (R (R Z4872 u8 8) u56 56) u72 72),Z747,Z747⟩,⟨Z1553,Z6480,Z1553,Z1553⟩,⟨Z2584,Z7438,Z2584,Z2584⟩,Z3304⟩,⟨⟨(R u91 Z970 91),Z5315,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6744,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2788,(R (R Z7624 u21 21) u85 85),Z2788,Z2788⟩,Z3577⟩⟩,⟨⟨⟨Z191,(R (R Z3979 u8 8) u72 72),Z191,Z191⟩,⟨Z1238,(R Z5847 u56 56),Z1238,Z1238⟩,⟨(R u37 Z2285 37),Z7078,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7852,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4784 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,Z6285,Z1483,Z1483⟩,⟨(R u44 Z2442 44),(R (R Z7329 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3201⟩,⟨⟨Z770,Z4918,Z770,Z770⟩,⟨(R u91 Z1598 91),Z6546,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z7475,Z2642,Z2642⟩,Z3322⟩,⟨⟨(R u18 Z1005 18),Z5361,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1895 101),Z6788,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2827 u56 56),(R Z7662 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3633⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5960,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,Z3074⟩,⟨⟨Z669,(R (R (R Z4809 u8 8) u56 56) u72 72),Z669,Z669⟩,⟨Z1511,(R (R Z6402 u21 21) u85 85),Z1511,Z1511⟩,⟨Z2471,Z7361,Z2471,Z2471⟩,Z3240⟩,⟨⟨Z793,Z5077,Z793,Z793⟩,⟨Z1643,(R Z6619 u104 104),Z1643,Z1643⟩,⟨Z2684,(R (R Z7573 u21 21) u85 85),Z2684,Z2684⟩,Z3384⟩,⟨⟨Z1095,Z5416,Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z6823,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,Z7695,Z2858,Z2858⟩,Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31634 ok31634)
