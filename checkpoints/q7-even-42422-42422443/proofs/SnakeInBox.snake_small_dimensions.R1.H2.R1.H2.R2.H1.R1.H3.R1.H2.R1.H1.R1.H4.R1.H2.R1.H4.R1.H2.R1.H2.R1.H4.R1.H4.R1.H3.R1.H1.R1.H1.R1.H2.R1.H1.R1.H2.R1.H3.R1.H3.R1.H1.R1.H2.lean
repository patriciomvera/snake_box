import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 87970057289736) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 130855172161606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458762415) (lf 864790096044884020) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 7231970431693979353102) (lf 13893165199) (lf 13893165199)) (lf 8121131109)) (node (node (lf 14429642887) (lf 131954482937896) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 1153019920025387016) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 122055723565076) (lf 16711950537) (lf 16711950537)) (lf 17249050813)) (node (node (lf 105014166282383) (lf 1035944475614822484) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472861) (lf 13153894451) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 8707863092075386617892) (lf 15504023779) (lf 15504023779)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 138550948364346) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768226848834) (lf 7305793433487435923464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438291503) (lf 130856782774366) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1216014783430770703) (lf 13087653934) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783085) (lf 131956429127776) (lf 106114751783085) (lf 106114751783085)) (node (lf 963886882651390098) (lf 9530114062) (lf 963886882651390098) (lf 963886882651390098)) (lf 16443547861)) (node (node (lf 10805780631) (lf 878307492130979886) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 1112496870032703508) (lf 3825639449) (lf 3825639449)) (node (lf 16980287693) (lf 7231970441589584003104) (lf 16980287693) (lf 16980287693)) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 1035953271707844708) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 1071965574978715718) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 999895880608383024) (lf 130307497681061) (lf 130307497681061)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 828759099802173576) (lf 16107880534) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512069) (lf 1152996279988125704) (lf 13490512069) (lf 13490512069)) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 878294296514854936) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 9371900858127027437632) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 7231862348601457147924) (lf 14295802005) (lf 14295802005)) (lf 1693423836756623416)) (node (node (lf 102265185861778) (lf 1116999922052169780) (lf 102265185861778) (lf 102265185861778)) (node (lf 16711622825) (lf 87966299349024) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 10738073632) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361)) (node (node (lf 1008911880453062808) (lf 105563317338136) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 16577708126) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400238163494748198) (lf 129754989428796) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506473))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1116987276057837596) (lf 1433647) (lf 1433647)) (node (lf 1679557) (lf 6936696425724523053070) (lf 1679557) (lf 1679557)) (lf 111830139851395718072385586)) (node (node (lf 7822122132367603810436) (lf 1116999920441557020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 806222407751811080) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 882786896194338836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171)) (node (node (lf 1548445) (lf 131954483134528) (lf 1548445) (lf 1548445)) (node (lf 68723839311901) (lf 846773490995847216) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922144) (lf 882795692287361060) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 9482770506747171700928)) (node (node (lf 95119098552483) (lf 123156577386536) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728433) (lf 8190993954647226564616) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960235) (lf 8781650085962545086532) (lf 16040960235) (lf 16040960235)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 138550143057966) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 7231862342004387381256) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104396091565) (lf 9445804931310846591046) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780697969049742) (lf 864793394579767354) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1071978770998018190) (lf 882783597659455502) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389566549)) (node (node (lf 18143619768329) (lf 107214062059566) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466535) (lf 882803942785318926) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227720) (lf 140747421515796) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980484285)) (node (node (lf 12819095695) (lf 1144030866671910996) (lf 12819095695) (lf 12819095695)) (node (lf 139100905906333) (lf 1062957276212330564) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 9445795905419894161444) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 123158187999296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 8781532959386884407304) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503584176538181550126) (lf 140753327095916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 113260302033030) (lf 13423370312) (lf 113260302033030) (lf 113260302033030)) (node (lf 132504104607919) (lf 139654084264062) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304900) (lf 122055320911886) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 991351)) (node (node (lf 10805780629) (lf 1035935128356700206) (lf 10805780629) (lf 10805780629)) (node (lf 8120705081) (lf 999897533499818004) (lf 8120705081) (lf 8120705081)) (node (lf 123159531061404) (lf 7305793446681575456800) (lf 123159531061404) (lf 123159531061404)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516225564) (lf 1144039662764933220) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 655411) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 122057602613296) (lf 130307497435301) (lf 130307497435301)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 163834346553390) (lf 16108011622) (lf 163834346553390) (lf 163834346553390)) (node (lf 110514207752328) (lf 129751499767816) (lf 110514207752328) (lf 110514207752328)) (lf 141303419363565)) (node (node (lf 29139004497941) (lf 954870333587488792) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 1135039060378615872) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 8781388850795878055956) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 12483543186) (lf 900827140340645946) (lf 12483543186) (lf 12483543186)) (node (lf 11585104751533025091634) (lf 16577200160) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 122056528871456) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969585)) (node (node (lf 811043) (lf 105563585773596) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 16577822828) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365720846502) (lf 8191246189211708604484) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 1080969474154692636) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465223) (lf 87970459942926) (lf 5436465223) (lf 5436465223)) (lf 2007219)) (node (node (lf 7822230220957885309060) (lf 131954482855966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 806232303356608520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 8781532965983954173972) (lf 15101255881) (lf 15101255881)) (lf 68727732019261)) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 11658900734477227950108) (lf 12013928496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101321377) (lf 8781532974780047196196) (lf 15101321377) (lf 15101321377)) (lf 9482761497348356702400)) (node (node (lf 95119098552453) (lf 12081004596) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695649) (lf 9445372551661757775880) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 140750642741316) (lf 16846282987) (lf 16846282987)) (lf 3506487)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 8707601867903835865096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497500845) (lf 1153043558988234832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 1116998272247857216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184723389923400) (lf 8781532962685419290638) (lf 184723389923400) (lf 184723389923400)) (lf 7852433461)) (node (node (lf 10330320810210796666888) (lf 116561320181844) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2023615) (lf 9529876494) (lf 2023615) (lf 2023615)) (node (lf 1117015867253129368) (lf 90170691190816) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843072142) (lf 1135024766928781398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 108863664291910) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745918533) (lf 882802289357127728) (lf 64328745918533) (lf 64328745918533)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 138551351017536) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 108860778528776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735783)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 1080969475362652206) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 140747018862606) (lf 14295916741) (lf 14295916741)) (lf 2040055)) (node (node (lf 101715631349897) (lf 1144021519413788718) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 1071955127537877012) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8781532972581023940640) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 106113677910169) (lf 1144040762276560998) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 129749620490291) (lf 12819325087) (lf 12819325087)) (node (lf 1062975421309026468) (lf 140749300564016) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 138555109113976) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246157188972610) (lf 9445795890026731372552) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140753663541484)) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 1117024664016584800) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 8191147083631627206676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615675)) (node (node (lf 4093911069) (lf 131954483085370) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 1112496871106445348) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 140748226822176) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751857)) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 16577839214) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 9445624786226239815748) (lf 1925227) (lf 1925227)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 4228243471) (lf 1144046257217454108) (lf 4228243471) (lf 4228243471)) (node (lf 6375989319) (lf 90169483231246) (lf 6375989319) (lf 6375989319)) (lf 2056419)) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 466967) (lf 891787500996575240) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 108861583835156) (lf 14430052505) (lf 14430052505)) (lf 14020102025499227619388)) (node (node (lf 52231030448159) (lf 1035937878545055816) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115557187741) (lf 891816092325429308) (lf 106115557187741) (lf 106115557187741)) (node (lf 2105569) (lf 8781541981979301953572) (lf 2105569) (lf 2105569)) (lf 3318163)) (node (node (lf 125906229502117) (lf 15033794656) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545760) (lf 7305577260705321746440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 1062958370958999622) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 96766150443016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368015970476) (lf 1071986461069115472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 17985404932) (lf 13087522846) (lf 17985404932) (lf 17985404932)) (node (lf 167129056133160) (lf 131954818515016) (lf 167129056133160) (lf 167129056133160)) (node (lf 6107603027) (lf 108861181181966) (lf 6107603027) (lf 6107603027)) (lf 16712114357)) (node (node (lf 10330428900450345582600) (lf 136352529481848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653869361316282518) (lf 1071955127135223822) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1558312547588464722) (lf 8191147090228696973344) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 141304358887615)) (node (node (lf 35736342749209) (lf 131956429316192) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 13288128563) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426180) (lf 891809488611885104) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391763))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 999873890375827464) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485287)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 1080969475765305396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1745093) (lf 87970862596116) (lf 1745093) (lf 1745093)) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 954870335466537012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526441) (lf 846764694902824992) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8707755003485306273824) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 1008894837821505688) (lf 1135043458626453624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 135805658841168) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 108864268189756) (lf 1892455) (lf 1892455)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 129754184655012) (lf 1080959578281459736) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695939) (lf 7305577264003856629774) (lf 1695939) (lf 1695939)) (lf 140753663525040)) (node (node (lf 83418980840616371656237060) (lf 878297595318222876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 1144046262049292388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038103) (lf 7305757411287486660628) (lf 14967038103) (lf 14967038103)) (lf 16980599019)) (node (node (lf 12684894365) (lf 954870336271843392) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504349) (lf 11006828580) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 96768029491236) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250849)) (node (node (lf 10773348927599102173218) (lf 11544100904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197744801) (lf 6051171642093026263048) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255299691) (lf 1071964470836330564) (lf 8255299691) (lf 8255299691)) (lf 3391797))) (node (node (node (lf 9740061028098481635332) (lf 3473785) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 1080987067146305576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989263) (lf 792711605111881742) (lf 6375989263) (lf 6375989263)) (lf 1728691)) (node (node (lf 10671546515) (lf 963877533915988008) (lf 10671546515) (lf 10671546515)) (node (lf 516119) (lf 12013600776) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 9932767252) (lf 15101239449) (lf 15101239449)) (lf 139105067180221)) (node (node (lf 12819112095) (lf 1144024269602144328) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138589) (lf 1112497972765573188) (lf 106115557138589) (lf 106115557138589)) (node (lf 1859683) (lf 1062939679261327396) (lf 1859683) (lf 1859683)) (lf 3424519)) (node (node (lf 8412490009117514285188) (lf 16912842876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 8781316786604770230280) (lf 565315) (lf 565315)) (node (lf 200119438647396) (lf 8707863110767084290118) (lf 200119438647396) (lf 200119438647396)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 2751782947) (lf 123156980039726) (lf 2751782947) (lf 2751782947)) (node (lf 1728707) (lf 8707583853505326350344) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 140750776959046) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221903) (lf 1026919682630516788) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845519) (lf 7305757407988951777294) (lf 16040845519) (lf 16040845519)) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1153057303420731400) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 8707863083279293595668) (lf 15101141145) (lf 15101141145)) (lf 16980549869)) (node (node (lf 122606352326799) (lf 131955624009812) (lf 122606352326799) (lf 122606352326799)) (node (lf 103915996946589) (lf 13154803780) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 129753378816036) (lf 15772459235) (lf 15772459235)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 109964048269376) (lf 31339370061833) (lf 31339370061833)) (node (lf 98530627489893313900199942) (lf 882780299124572168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538450182222) (lf 140752387571806) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593105864873598982) (lf 13087703092) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849709) (lf 131956697563236) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1062927584633421838) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 10268893321) (lf 954870335063883822) (lf 10268893321) (lf 10268893321)) (node (lf 8120639541) (lf 891811142442729492) (lf 8120639541) (lf 8120639541)) (node (lf 16980287645) (lf 103364830920736) (lf 16980287645) (lf 16980287645)) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 131956697751652) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 1153030368271532102) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 11811815472) (lf 125909316706469) (lf 125909316706469)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802157192) (lf 16107962464) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 122054918258696) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762365821102)) (node (node (lf 1728659) (lf 878297595049787416) (lf 1728659) (lf 1728659)) (node (lf 417827) (lf 1080987068756918336) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 738671708118220820) (lf 16443416773) (lf 16443416773)) (lf 17249018101)) (node (node (lf 10604478610) (lf 1135014320561684532) (lf 10604478610) (lf 10604478610)) (node (lf 16711622809) (lf 135800424103968) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 1062937480238071840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002353)) (node (node (lf 1335331) (lf 16107372568) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 1062971569863491678) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526599) (lf 130854501072956) (lf 131407143526599) (lf 131407143526599)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 4228259887) (lf 1144008873822109724) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 7231844330904412749838) (lf 15906480325) (lf 15906480325)) (lf 2023669)) (node (node (lf 7822230220957885309074) (lf 954870333990141982) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 806225706286743560) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255893) (lf 8191237155624174780436) (lf 15101255893) (lf 15101255893)) (lf 1144052860663447738)) (node (node (lf 10805813397) (lf 1116999922857476160) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810909) (lf 96762392371248) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450596896) (lf 8191237164420267802660) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770506747171569856)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728417) (lf 78074452492296) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726115) (lf 9445732872617296904260) (lf 15906726115) (lf 15906726115)) (lf 3408183)))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 139649654702126) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910847266882) (lf 7305649318299359805448) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507057627309) (lf 14898937936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731410598) (lf 1135009372222488634) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53331750412361) (lf 8191237152325639897102) (lf 53331750412361) (lf 53331750412361)) (lf 8389566517)) (node (node (lf 18143619751945) (lf 107214464712756) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466519) (lf 891811142040076302) (lf 1466519) (lf 1466519)) (node (lf 1008923978503880856) (lf 9445795896623801139220) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445872513900345131196)) (node (node (lf 14966579343) (lf 1008923977362178134) (lf 14966579343) (lf 14966579343)) (node (lf 9298023808194401697948) (lf 1071964475467087940) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 7231970450385677025328) (lf 59930162520133) (lf 59930162520133)) (lf 3260685))) (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 125357211287616) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 9445615746041636225032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507192090855) (lf 140753461313646) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 113261375774854) (lf 14228676692) (lf 113261375774854) (lf 113261375774854)) (node (lf 106114751766697) (lf 1135043457082949752) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304852) (lf 8781650056275731136526) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1040503)) (node (node (lf 101715094446217) (lf 131954482987054) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 12013699092) (lf 3825541145) (lf 3825541145)) (node (lf 138553499222172) (lf 882793493264105504) (lf 138553499222172) (lf 138553499222172)) (lf 2105473)) (node (node (lf 10625756967207516225560) (lf 131956831969382) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 1466448) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 8781650074967428808752) (lf 134705543946405) (lf 134705543946405)) (lf 3211553))) (node (node (node (lf 882795696851320965) (lf 3359079) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 163834346553378) (lf 16644964472) (lf 163834346553378) (lf 163834346553378)) (node (lf 647235) (lf 130851011411976) (lf 647235) (lf 647235)) (lf 132507192107185)) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 1144046259633373248) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 7231916391796985692180) (lf 52232641372183) (lf 52232641372183)) (lf 2056315)) (node (node (lf 1286173) (lf 954870335869190202) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 1062947929088426016) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579551) (lf 8781650066171335786528) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969537)) (node (node (lf 11208532131) (lf 109961632350236) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 15972810803) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108012517094375590) (lf 108864805060676) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408175))) (node (node (node (lf 11208351879) (lf 3506547) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 9371810766343270563868) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005711) (lf 7231862345302922264590) (lf 6376005711) (lf 6376005711)) (lf 2056439)) (node (node (lf 1677910035) (lf 1144021518340046878) (lf 1677910035) (lf 1677910035)) (node (lf 9002839869819446395028) (lf 882803942382665736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 9445615752638705991700) (lf 16711950551) (lf 16711950551)) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 963880284506996808) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696718364) (lf 11812134960) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 17248821471) (lf 891802891542118436) (lf 17248821471) (lf 17248821471)) (lf 3162371)) (node (node (lf 125905692598437) (lf 12886310976) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197630113) (lf 5903624711100845686792) (lf 141300197630113) (lf 141300197630113)) (node (lf 1126030764565946594) (lf 9445804930211334963268) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 123157382692916) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 8781388844198808289288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167116) (lf 15838576720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17985404932) (lf 3441023) (lf 17985404932) (lf 17985404932)) (node (lf 1450033) (lf 1135012670757371968) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 9445615749340171108366) (lf 184724396580942) (lf 184724396580942)) (lf 16980582645)) (node (node (lf 10330428900450345598996) (lf 123158389948512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1368215) (lf 12013649934) (lf 1368215) (lf 1368215)) (node (lf 1117015867118911640) (lf 8781388857392947822624) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 115457138711704186634616894)) (node (node (lf 1318945) (lf 1144031966183538774) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 135802974240838) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918501) (lf 8191237171017337569328) (lf 64328745918501) (lf 64328745918501)) (lf 3211535))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 139650862661696) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 8707754990291166740488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544936) (lf 1080987067548958766) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916693) (lf 7231844334202947633172) (lf 14295916693) (lf 14295916693)) (lf 2089207)) (node (node (lf 10805780617) (lf 878304193998700596) (lf 10805780617) (lf 10805780617)) (node (lf 12416622761) (lf 1153002877057654804) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 9445615759235775758368) (lf 69825498701915) (lf 69825498701915)) (lf 70927023808609)) (node (node (lf 123708011454623) (lf 136355549569144) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 129754385449040) (lf 17114325179) (lf 17114325179)) (node (lf 1099004218327990436) (lf 7305793462074738245692) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 139654620758136) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695949) (lf 9445804897225986129928) (lf 1695949) (lf 1695949)) (lf 132507124990128)) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 1135039062526099552) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038163) (lf 96766955749396) (lf 14967038163) (lf 14967038163)) (lf 8523833435)) (node (node (lf 4093878293) (lf 1135014320964337722) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 891811143516471332) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621381278) (lf 9445804910420125663264) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 141304224751809)) (node (node (lf 55528894275619) (lf 138548935098396) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744829) (lf 1153051258992459884) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449976939) (lf 999906875724660804) (lf 7449976939) (lf 7449976939)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 810742502201393192) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 8781388847497343172622) (lf 7449731143) (lf 7449731143)) (lf 2056403)) (node (node (lf 84023517438318590189256710) (lf 878307491728326696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 74772159815688) (lf 516147) (lf 516147)) (node (lf 16711868569) (lf 8707754996888236507156) (lf 16711868569) (lf 16711868569)) (lf 141304224768237)) (node (node (lf 52228882882575) (lf 131954818703432) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472891) (lf 12616958003) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843361) (lf 9445624768634053771300) (lf 1843361) (lf 1843361)) (lf 3514795)) (node (node (lf 125906229436549) (lf 15302230116) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595480224) (lf 666607517010395144) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 200118431989860) (lf 1071965570347958342) (lf 200118431989860) (lf 200118431989860)) (lf 3309885)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 7231970428395444469768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 1153051255569743952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 167130062790702) (lf 1117002670294368328) (lf 167130062790702) (lf 167130062790702)) (node (lf 6107619411) (lf 8707754993589701623822) (lf 6107619411) (lf 6107619411)) (lf 16980549861)) (node (node (lf 84122774184073) (lf 138551552737404) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 1153019920428040206) (lf 1515577) (lf 1515577)) (node (lf 16980386005) (lf 96767761055776) (lf 16980386005) (lf 16980386005)) (lf 141304358756543)) (node (node (lf 53330676293663) (lf 1117015865977405536) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 13289021510) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 8191246178216592326704) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802173604) (lf 138551887888456) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453641) (lf 9127460872) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463)) (node (node (lf 1220755) (lf 16913031292) (lf 1220755) (lf 1220755)) (node (lf 1080969475564880040) (lf 9371810779537410097204) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 2007253) (lf 8707583860102396117012) (lf 2007253) (lf 2007253)) (lf 1693423836756623476)) (node (node (lf 10671595667) (lf 1008913530995081268) (lf 10671595667) (lf 10671595667)) (node (lf 12953526425) (lf 882793492458659872) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8781541979780278698016) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 8265006124671624773784) (lf 1144050657881211000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 140749501890640) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 8707755018878469062716) (lf 61029808365639) (lf 61029808365639)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (node (lf 129754989985965) (lf 9371810764144247308312) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925327) (lf 666610815545278478) (lf 1925327) (lf 1925327)) (lf 958515)) (node (node (lf 99516339658901) (lf 878307490923020316) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 1135043461646352504) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430036119) (lf 103364025614356) (lf 14430036119) (lf 14430036119)) (lf 16980598971)) (node (node (lf 1319069) (lf 1008913531800387648) (lf 1319069) (lf 1319069)) (node (lf 68723570860085) (lf 16577232932) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 7231970443788607258660) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250817)) (node (node (lf 10773348921001831055364) (lf 95668786282536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171377) (lf 6936615357632695353352) (lf 106115557171377) (lf 106115557171377)) (node (lf 909419) (lf 1153029265336959044) (lf 909419) (lf 909419)) (lf 3473717))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 131953073684526) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 8191147080333092323342) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 16577003528) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 1062930883168305172) (lf 16711852233) (lf 16711852233)) (lf 16980598973)) (node (node (lf 14966595743) (lf 963886881576763476) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472885) (lf 107764152664132) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 1071946878650286116) (lf 6913040483) (lf 6913040483)) (lf 3490055)) (node (node (lf 8412526037914533249156) (lf 17047060606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 6936696422425988169736) (lf 581699) (lf 581699)) (node (lf 132507057873125) (lf 8781650087062056714310) (lf 132507057873125) (lf 132507057873125)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 16107552814) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 8781370829800298774536) (lf 1859779) (lf 1859779)) (node (lf 132507057823917) (lf 8781713137456840015942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 1135006073687605300) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 103363622961166) (lf 14966972559) (lf 14966972559)) (lf 8121131061)) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 806225706689396750) (lf 2023609) (lf 2023609)) (node (lf 16711950489) (lf 129752305074196) (lf 16711950489) (lf 16711950489)) (lf 139104664527037)) (node (node (lf 122608365609119) (lf 1117009268907638868) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 13154312260) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 130852890460196) (lf 15772475619) (lf 15772475619)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 116561118134336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 8191237149027105013768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 9445804944504986124382) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 113811198828687) (lf 13087752250) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751783081) (lf 136355549380728) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734814781461) (lf 1071934784022380558) (lf 46734814781461) (lf 46734814781461)) (lf 16443416757)) (node (node (lf 88520954912905) (lf 1008913530592428078) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543145) (lf 98416223453204) (lf 4362543145) (lf 4362543145)) (node (lf 16980222109) (lf 8707709967489032486944) (lf 16980222109) (lf 16980222109)) (lf 9445881521099733975230)) (node (node (lf 10625612834976808796184) (lf 1117018065000661092) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 1153057307581481030) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 1062946276331094064) (lf 134706081079493) (lf 134706081079493)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 163831125229602) (lf 139653010145376) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512009) (lf 8707863076682223829000) (lf 13490512009) (lf 13490512009)) (lf 9372026984762097385646)) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 9371954901322555981888) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 8191093040436098662420) (lf 14295802005) (lf 14295802005)) (lf 16712114361)) (node (node (lf 12483543196) (lf 1144021519816441908) (lf 12483543196) (lf 12483543196)) (node (lf 1531963) (lf 10737836064) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1071944679627030560) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002337)) (node (node (lf 303139) (lf 11544002588) (lf 303139) (lf 303139)) (node (lf 70922862567457) (lf 1112519964743286878) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143297191) (lf 140750105870396) (lf 131407143297191) (lf 131407143297191)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 1080959578549895196) (lf 3288719375) (lf 3288719375)) (node (lf 1941709) (lf 7305631307199385174030) (lf 1941709) (lf 1941709)) (lf 2056437)) (node (node (lf 7822230218758660702340) (lf 1008913529518686238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 1112470480947937288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868629) (lf 107762072190996) (lf 16711868629) (lf 16711868629)) (lf 2072701)) (node (node (lf 12684894365) (lf 1135014321366990912) (lf 12684894365) (lf 12684894365)) (node (lf 11658630518499585720348) (lf 96765009854512) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843423) (lf 107763145932836) (lf 1843423) (lf 1843423)) (lf 9482770506746634698944)) (node (node (lf 125906229436579) (lf 16107503656) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 8707502788712033533960) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846266603) (lf 129755526299716) (lf 16846266603) (lf 16846266603)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3457353) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 102266661453876) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 738665111048454152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127590605) (lf 1062971565098647632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071953480082833550) (lf 1144016571477246010) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1513262256791076936) (lf 107761669537806) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852564565)) (node (node (lf 31338296188949) (lf 107215270019136) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564839) (lf 1112497969141694478) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227672) (lf 7231862355198526914592) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2089087)) (node (node (lf 122606218043535) (lf 1026938375871692886) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 1112519962998456388) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520101) (lf 103365904662576) (lf 59930162520101) (lf 59930162520101)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 16107700288) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 891787498379329544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203907735787)) (node (node (lf 113261375897743) (lf 14362894422) (lf 113261375897743) (lf 113261375897743)) (node (lf 132503030833321) (lf 1144050656337707128) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 129751902421006) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974951)) (node (node (lf 10268876937) (lf 1116999921649516590) (lf 10268876937) (lf 10268876937)) (node (lf 8120639529) (lf 1062947928283119636) (lf 8120639529) (lf 8120639529)) (node (lf 138553499156636) (lf 8191237162221244547104) (lf 138553499156636) (lf 138553499156636)) (lf 70927023841401)) (node (node (lf 10625756967207516209176) (lf 1117019164512288870) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 974928) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260036) (lf 129754184122416) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 16913399932) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876623) (lf 140746616209416) (lf 876623) (lf 876623)) (lf 141303419363505)) (node (node (lf 46732801155093) (lf 1026927927625547800) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 1080989269256601686) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 7305703368091958116372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523849851)) (node (node (lf 2214830101) (lf 1008913531397734458) (lf 2214830101) (lf 2214830101)) (node (lf 16845873339) (lf 1153009474127421472) (lf 16845873339) (lf 16845873339)) (node (lf 1144037465621446862) (lf 129753110380576) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 141304358904033)) (node (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 15973376110) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 8707755023276515573828) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 1080987066340999196) (lf 3154436111) (lf 3154436111)) (node (lf 7449747535) (lf 738668409583337486) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 2080579607) (lf 107213927809064) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 891787497708085256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 891794095449096212) (lf 15101255833) (lf 15101255833)) (lf 14020102025499227619436)) (node (node (lf 52229017165847) (lf 1008916280780783688) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187765) (lf 16577331248) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 108862657576996) (lf 15101321377) (lf 15101321377)) (lf 3227907)) (node (node (lf 125906229469349) (lf 13423181896) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 6936642379230459625480) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941613) (lf 999907975236288582) (lf 1941613) (lf 1941613)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 125356405981236) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 7231916385199915925512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298240007368016167084) (lf 15972810832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2195460) (lf 13087473688) (lf 2195460) (lf 2195460)) (node (lf 35737416622121) (lf 1144019870012129344) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580936) (lf 891790796914212878) (lf 184724396580936) (lf 184724396580936)) (lf 16712114405)) (node (node (lf 10330428896601853558792) (lf 125357413204068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023591) (lf 9530433550) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 7231916398394055458848) (lf 6376087635) (lf 6376087635)) (lf 141304358985951)) (node (node (lf 18144022470681) (lf 1026943873429831776) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 999907980940656710) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 107763951239216) (lf 59930162274341) (lf 59930162274341)) (lf 3293455))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 101716168319113) (lf 123158724870216) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8781541966586139164680) (lf 1646665) (lf 1646665)) (lf 140203907735759)) (node (node (lf 5570207763) (lf 1966147) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320616) (lf 1135039059170656302) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 7305631310497920057364) (lf 14295916741) (lf 14295916741)) (lf 2023655)) (node (node (lf 12416458905) (lf 878307492533633076) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 792721498770374688) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 891800692518862880) (lf 53332690034719) (lf 53332690034719)) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 138554572824700) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 129750358917200) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 107764756545596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 139654889193596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679555) (lf 6493920524759159963662) (lf 1679555) (lf 1679555)) (lf 1153054011731837104)) (node (node (lf 83418980840616371656237074) (lf 1144021517937393688) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 1144046261780856928) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 8781442893991406600212) (lf 14430134471) (lf 14430134471)) (lf 8523833403)) (node (node (lf 1279055281669775380) (lf 1144021520219095098) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 35738222026781) (lf 11006271524) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915261587614) (lf 7305703376888051138596) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 141304224686305)) (node (node (lf 55528894308389) (lf 123155906297886) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 5460875831733246869512) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 13153992772) (lf 8255283307) (lf 8255283307)) (lf 3326257))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449468943) (lf 900814494748966952) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 7231916388498450808846) (lf 5302181903) (lf 5302181903)) (lf 2056371)) (node (node (lf 10671562903) (lf 900827139132686376) (lf 10671562903) (lf 10671562903)) (node (lf 417831) (lf 74774777298952) (lf 417831) (lf 417831)) (node (lf 15101239497) (lf 8781541973183208931348) (lf 15101239497) (lf 15101239497)) (lf 17249050875)) (node (node (lf 10805829783) (lf 1117002671837872200) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021045) (lf 12617932860) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821409) (lf 999889283538616356) (lf 17248821409) (lf 17248821409)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1966252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933327044768) (lf 81372987424776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 200119438647402) (lf 1153030364848586822) (lf 200119438647402) (lf 200119438647402)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 103363220307976) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 1153052355081388112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1216014782356905990) (lf 1597612) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 167130062790696) (lf 131955623821396) (lf 167130062790696) (lf 167130062790696)) (node (lf 5839151123) (lf 9445624756539425865742) (lf 5839151123) (lf 5839151123)) (lf 16980549845)) (node (node (lf 10268893333) (lf 139651064365182) (lf 10268893333) (lf 10268893333)) (node (lf 4362543157) (lf 792714901700608020) (lf 4362543157) (lf 4362543157)) (node (lf 15101239453) (lf 8707655924293503942688) (lf 15101239453) (lf 15101239453)) (lf 140204578824415)) (node (node (lf 35736342732825) (lf 1135030264486920288) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 16577511494) (lf 4228341791) (lf 4228341791)) (node (lf 13134604253569890156580) (lf 108863462883376) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 792726454291169416) (lf 139651399532616) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120437257) (lf 1062924286098538504) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863656) (lf 1080989266974900276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1745045) (lf 8781370836397368541204) (lf 1745045) (lf 1745045)) (lf 13872528070710259515448)) (node (node (lf 12550660253) (lf 1026927929504596020) (lf 12550660253) (lf 12550660253)) (node (lf 16711688377) (lf 891811143248035872) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 9445624766435030515744) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241)) (node (node (lf 1008911880453079196) (lf 1144052856904466556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356260897) (lf 140754065293392) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808136231) (lf 12617121852) (lf 61029808136231) (lf 61029808136231)) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 129754989961380) (lf 1080989265095852056) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925315) (lf 81373390077966) (lf 1925315) (lf 1925315)) (lf 1007667)) (node (node (lf 117110136316053) (lf 954870333855924252) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 1144050660901109880) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 8707709960891962720276) (lf 122609976631495) (lf 122609976631495)) (lf 17114816747)) (node (node (lf 12684861589) (lf 1026927930309902400) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977629) (lf 1062947929356861476) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329633) (lf 103365099356196) (lf 70925010329633) (lf 70925010329633)) (lf 141303419248833)) (node (node (lf 10773348927598900822020) (lf 105564391079976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 7231763262812585050120) (lf 141300197728441) (lf 141300197728441)) (node (lf 876643) (lf 122058944790596) (lf 876643) (lf 876643)) (lf 3506485))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 1144009974407479342) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972615) (lf 96766553096206) (lf 14966972615) (lf 14966972615)) (lf 2007157)) (node (node (lf 10671546503) (lf 1026927928699289640) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1062947927477813256) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 1071938082557263892) (lf 14295834777) (lf 14295834777)) (lf 17249050869)) (node (node (lf 88521357582479) (lf 1008922877850550356) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 135802840023108) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778806307) (lf 1153011673150914596) (lf 6778806307) (lf 6778806307)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 98967723868206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 7305631303900850290696) (lf 811075) (lf 811075)) (node (lf 139104396091627) (lf 9445732873716808532038) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 136351119769646) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 9445453616455050592264) (lf 1613893) (lf 1613893)) (node (lf 139104396091597) (lf 9445795924111591833670) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458745999) (lf 1144013272942362676) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 7305793436785970806798) (lf 16040714383) (lf 16040714383)) (lf 8389566565)) (node (node (lf 18143619768341) (lf 1144021519011135528) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564851) (lf 806232303759261710) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 130851816718356) (lf 16711753881) (lf 16711753881)) (lf 16980549821)) (node (node (lf 10671546511) (lf 1135023667417153620) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971869) (lf 16577495108) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007331) (lf 140748495257636) (lf 15504007331) (lf 15504007331)) (lf 3195149))) (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 117660629778496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 107761266884616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584176538449985582) (lf 130857722298476) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95668115988614) (lf 13087801408) (lf 95668115988614) (lf 95668115988614)) (node (lf 132503030849705) (lf 138554572636284) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327135043605) (lf 1152999578523009038) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040562678857908)) (node (node (lf 101715631349909) (lf 1026927929101942830) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 135799618797588) (lf 4362543129) (lf 4362543129)) (node (lf 138553499222220) (lf 8781496943784004911136) (lf 138553499222220) (lf 138553499222220)) (lf 9445881518900173848766)) (node (node (lf 10625756950164884652056) (lf 1135032463510175844) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 135804584968272) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 1071953475720052784) (lf 134706081079461) (lf 134706081079461)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 163834346455074) (lf 16107995236) (lf 163834346455074) (lf 163834346455074)) (node (lf 13490495625) (lf 8781650052977196253192) (lf 13490495625) (lf 13490495625)) (lf 9372022478413690945710)) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482931) (lf 1117024661869101120) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 90169885884436) (lf 16443416725) (lf 16443416725)) (lf 17249018041)) (node (node (lf 12483526802) (lf 878307492936286266) (lf 12483526802) (lf 12483526802)) (node (lf 4228358203) (lf 12013797408) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862871) (lf 1153009474127659040) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002305)) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 35737953509409) (lf 15839158380) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846534) (lf 891820483728162884) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 9371756723147742019612) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 720654011073822734) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 7822230220957683957892) (lf 1026927928028200990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 720650710592782344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 8707745989688981749780) (lf 14430150809) (lf 14430150809)) (lf 70926889607277)) (node (node (lf 12684861589) (lf 1144021520621748288) (lf 12684861589) (lf 12684861589)) (node (lf 11658900736126696767540) (lf 135801497845808) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 17248821471) (lf 8707745998485074772004) (lf 17248821471) (lf 17248821471)) (lf 9482770504547611443392)) (node (node (lf 99517413531813) (lf 11678351406) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695665) (lf 8781289765007005958152) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943843) (lf 130855037943876) (lf 16040943843) (lf 16040943843)) (lf 3473719)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 105565196386356) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 90169080578056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 1071978764487606352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176731410574) (lf 131954281644096) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513262256791076936) (lf 8707745986390446866446) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852564533)) (node (node (lf 31337759285257) (lf 109964250415176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564823) (lf 98415820800014) (lf 1564823) (lf 1564823)) (node (lf 1117010369560772760) (lf 738678305187987488) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023726687)) (node (node (lf 122608365592719) (lf 131955758227542) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 108857020432435) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 55531981545509) (lf 7305793455477668479024) (lf 55531981545509) (lf 55531981545509)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 136352327729216) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192090799)) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607917) (lf 1144052855360962684) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 130851414065166) (lf 1745107) (lf 1745107)) (lf 974935)) (node (node (lf 12416393365) (lf 1135014320159031342) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 1112518860265586708) (lf 8120639513) (lf 8120639513)) (node (lf 138552693850268) (lf 107762877497376) (lf 138552693850268) (lf 138552693850268)) (lf 70927023841377)) (node (node (lf 106113677910173) (lf 1135033563021803622) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 2023504) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 130853695766576) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326241))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 17047617662) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 8781713103371979554824) (lf 876635) (lf 876635)) (lf 141303419347121)) (node (node (lf 46732801187861) (lf 131954482806808) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1080989269927690336) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 792714903646765076) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389615707)) (node (node (lf 33537319477269) (lf 1026927929907249210) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004373065261234) (lf 882803944261713956) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926440472734) (lf 130852622024736) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 141304358904001)) (node (node (lf 1017911383462019235) (lf 16107405340) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 15972884590) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870067985174806694) (lf 8781541999571487998020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 1080989265364287516) (lf 7449468967) (lf 7449468967)) (node (lf 5436465167) (lf 8191093037137563779086) (lf 5436465167) (lf 5436465167)) (lf 2023603)) (node (node (lf 5838675991) (lf 878297596123529256) (lf 5838675991) (lf 5838675991)) (node (lf 466995) (lf 891811141637423112) (lf 466995) (lf 466995)) (node (lf 16711868617) (lf 8191246162823429537812) (lf 16711868617) (lf 16711868617)) (lf 114852675792889672658419772)) (node (node (lf 52229017165839) (lf 1026930679290298440) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 1112519961656279088) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490593) (lf 8707755005684329529380) (lf 141302345490593) (lf 141302345490593)) (lf 3252619)) (node (node (lf 99517413499013) (lf 14362706006) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 7231790284410349322248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792478821) (lf 13288210502) (lf 68726792478821) (lf 68726792478821)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 16107601972) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 792708306576998408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 17180917840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2195484) (lf 13087506460) (lf 2195484) (lf 2195484)) (node (lf 1369129474381430824) (lf 1026930677746794568) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167571) (lf 8191246159524894654478) (lf 5839167571) (lf 5839167571)) (lf 16712114389)) (node (node (lf 10330428900450345598984) (lf 126456924831846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023575) (lf 16577052686) (lf 2023575) (lf 2023575)) (node (lf 8255168603) (lf 792721500716531744) (lf 8255168603) (lf 8255168603)) (lf 141304358887647)) (node (node (lf 53328528793629) (lf 1035951072684589152) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 1112511167039520838) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 8781532981377116962864) (lf 64328208785445) (lf 64328208785445)) (lf 3326223))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 101716705222793) (lf 16107765832) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453701) (lf 9445624753240890982408) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727)) (node (node (lf 10109185075051545919507) (lf 1966275) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1080961229026328744) (lf 1144046258425413678) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916693) (lf 720657309608706068) (lf 14295916693) (lf 14295916693)) (lf 2023639)) (node (node (lf 12416393353) (lf 900827139937992756) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 792721503333777440) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 108862389141536) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 864779649745649816) (lf 139654084452478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 130853897093200) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820014244) (lf 8781532987974186729532) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 103365905588388) (lf 1080949682676662296) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925325) (lf 7231790287708884205582) (lf 1925325) (lf 1925325)) (lf 140753663541424)) (node (node (lf 83418980840616371454885892) (lf 107213927710748) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 1135039062794535012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 7231970434992514236436) (lf 14967038151) (lf 14967038151)) (lf 17114833147)) (node (node (lf 10805813397) (lf 900827140743299136) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311931) (lf 12013830180) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 792723699739787300) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 10773132748219717271556) (lf 16107421726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197744817) (lf 5903597689503081414664) (lf 141300197744817) (lf 141300197744817)) (node (lf 893035) (lf 1062957271447371844) (lf 893035) (lf 893035)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 131952939434024) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449862223) (lf 7305703364793423233038) (lf 7449862223) (lf 7449862223)) (lf 1859763)) (node (node (lf 14429659287) (lf 954870334661230632) (lf 14429659287) (lf 14429659287)) (node (lf 417815) (lf 999897532694511624) (lf 417815) (lf 417815)) (node (lf 16711950549) (lf 999880487445594132) (lf 16711950549) (lf 16711950549)) (lf 16980599021)) (node (node (lf 10805829775) (lf 1135017070347386952) (lf 10805829775) (lf 10805829775)) (node (lf 139100906021037) (lf 891820490371940420) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821409) (lf 11006509092) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 8412526040113757855906) (lf 16644407416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602263833815416992) (lf 8707529810309797806088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399517284) (lf 122059079008326) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 16107651130) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630687899719) (lf 8781496930589865377800) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 129757271130206) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430647814) (lf 11677491246) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524526761) (lf 1026943871886327904) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 999877188910710798) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 88520954929289) (lf 878300895061114926) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 882803943187972116) (lf 3825639465) (lf 3825639465)) (node (lf 16980385949) (lf 8781442900588476366880) (lf 16980385949) (lf 16980385949)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 1144037463741677664) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 1062958375723958342) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 8781541988576371720240) (lf 130307497681093) (lf 130307497681093)) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 16107864148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477224663142154248) (lf 1071931485487497224) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 9372026984762366017710)) (node (node (lf 1237139) (lf 878287699444989976) (lf 1237139) (lf 1237139)) (node (lf 434227) (lf 1080969476167958586) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 9445453623052120358932) (lf 16443416773) (lf 16443416773)) (lf 1693419988264583224)) (node (node (lf 12550660243) (lf 131954483036212) (lf 12550660243) (lf 12550660243)) (node (lf 12416524441) (lf 1112497970349654048) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 999887084515360800) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 1008911880453079192) (lf 92369177608216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222010401) (lf 14899634270) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208400242012121219110) (lf 122058407919676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321))) (node (node (node (lf 79187223900077411688054791) (lf 3309935) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1062952877965025444) (lf 900814493943660572) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128656686547138) (lf 6493974567954688507918) (lf 128656686547138) (lf 128656686547138)) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1144052859924365436) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 7305793440084505690132) (lf 122609976631447) (lf 122609976631447)) (lf 17114816699)) (node (node (lf 1286293) (lf 1035935129564659776) (lf 1286293) (lf 1286293)) (node (lf 68723839311925) (lf 1071955128611618852) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 7305793448880598712356) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171700960)) (node (node (lf 10773348927599102173188) (lf 109962437656616) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557105825) (lf 7305550239107557474312) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007723) (lf 8707863109667572662340) (lf 1007723) (lf 1007723)) (lf 3522869))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 837768498280611892) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714439) (lf 8781442890692871716878) (lf 16040714439) (lf 16040714439)) (lf 8389599349)) (node (node (lf 14429708439) (lf 1035935127954047016) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1071955126732570632) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 1153002877057892372) (lf 16711852185) (lf 16711852185)) (lf 17249050861)) (node (node (lf 122606352326807) (lf 1026937276360065108) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 999906881429028932) (lf 139101174472877) (lf 139101174472877)) (node (lf 106993846205060452603936802) (lf 122056797306916) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 102266258800686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 720650712538939400) (lf 1614019) (lf 1614019)) (node (lf 132507057873069) (lf 129755660517446) (lf 132507057873069) (lf 132507057873069)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p30993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35be2378c9908da35bc23584671e7a3d0c236846b1ade119c7a28f471e7236ec6fc4f479b76381a7a2cdbb1c093d0e6178c35186e3ce638b85670aa535be2268d6f0bea215c41b878d08de3ce479a80970066052c73b8c589e7311346b785f510ae20dc3c684671e723cf479a80970066052c73b8bf09e7335bc6ddc02b1e6935be2378c9b1b760f0c6dd829308ce3ce444087d105360a74130821b015e006c009801d00c230cc015821f012a35bc3c688370fe63cfc7a0c14b02853cfe1b582cf04b607d279cc4671e723cf603080a89e77054404b4f398f0e214c22685f518663cde01580949e6b11347904f338d6e1acc2aa448b8916112c2ab852d0a5634a42518edc9e4b1adc359854c9e270c2433b85c89d231acc3638e909a531184694846b08de3c4c2af8f251bb93cbe0b281c09e4b155c792845309ae153c0c18c8c9e4b114c7928c629e2734a4789846b08de155c2298c931bc63c9626b818b0a9d34a67928f1308ca11a4235848b08da11342ab845308c237346e48dcf1ba2157c69481830aa6153c38f84d901522ddc5bc8013003a0134030806b18420c6409a8f2f1b1e0f940df4f2f805602543c68787106e220442b877f0bea17cc03e86eb0b12086c10f8db31e5e357a798c02b00f93cbe16e81fa9e4b11a42378461190d3c4e2308f251e2611a4236846f0aae114c6438dcf0e2e062c2a94f2d897a059c2954f2b89ae1532794c7170aa53c96789846d08de155c7924f2780860232792c45508a6135c2a687171e4a01b473884411bcd3c962308c909e471b1c2884f219e2e0252789c4611e253c7e12782b29e3b17d471e80969e370f641f483189e330b3416580269e2f38f42fa4f15815618cc51b4f1388d63772788c21b05393c3e41b87d29e1b060c2a74edd806e3b72785c04708c2131420a4f09806605340494f0782fa060418c4f05840e07a2781c03301323c0671e85f29dff20dc42b463588b6153a316c6350c5a117a746c6b307663a32392c6b30e493bf605d80269df70b1c06d833505d138ee0e28e3a9df312f42974ef78ad214b240ac81508a13bd640088189de700dc778c0951ddf123c776c78f0fea207a775c5730a593ab604a878900fa1e064378780911b3ab44464ee99102214a773c6970d913b961d6874f07e93b8e18083f486930b041a4488f911e2232770c30f07e93b7e76d8094900322044004edd8126103476dc78f0fea201a76cc12d01113b5e06682d88fdb223c3f646c18d521b0276acda31b3a10dc6ca4ed3841a172a766c3a91d993b460668ce49d9f03c424b84ce8a8f1acc2a38725061e1382749ce9305b13b3610582a505113b2e09980888fef1ac43fb4ec989ae153a763c13303753b16257867a9d870edc31b820b05213b0635883410fed3afe1db86409d3f1a6c74f4ebd861a0bfc1204ebb86720eb415883ee9d730c3411d46c98d620d043644eb78d621b22724c0dd0a5120ae756882a8fbf089417d8e490f711dd63ba87de85b30afc16c4eb58d661b5c3904eb3910e208a758cea902293abe163837b06621a7c1744e8f8d6a3a3a756c88f10e13a9619686a91d491efe43187be8ff31fe443ac87710e93aae08b8ea98f4a21ea176c2c705d93a9e36b870a9d4b08a435f8ea38f7e218c43c4ea1858e0cc41744e9f8c061c2a3b9c4970ee6209c2554e9d834e1eae3c388810f551fee3ba87fa9d37021c2244e99905e213e431884e9d2f1ac434a8e8f06021b2274ac6b10d320cdc3644e939d26044a432c8870f451dde3bb88650cc11e8656e87a09d271f643d14e9186020bfc39186710b913a3e2c085ca8fb3221c3ec4e8d8dbe1c923f0c7770fc20bea3dec8770f79212e447884a9d1701dc5fa47f78d261b221e5c7f707953a2613e83189d0f04cc0464e85886e2bba3d2c7730f493a0e16486b30dbe19ea173c2c705cd0bae16382ea9d0304b40464e7f9096223c3d04e7d9096223c3dc4e7b8bae17d256ec88f10550a3e36b8722851b0a34186828e95b715cc094879d82c60702333c1cb043116de42e879c85cb0b1c17243cf872a0f3c17d8e490fed16c635a82110b0e17221fbc5b10cce16da1f9c3f705fe0fca11fc2ff061a08fa563cac715b61cc456e4e7982f639de05d81429ceb1a842d64e738e321d9a1ebc3e707ae0c62738c4d7085939be42a880390de200a736c30d07dd134635784d09cd709e417d87cd10ee1f92217c401085d090e10685cc847b08f418082429cd308542c085c89ccf00d4732c0950532398e3c388810fa1398605480ab0116022407f83b5067e38ca72fc87f0f8539760a5852e8edf02543c4876f1006103a72dc33107e139661fc8595081d1f1e1fc8595007a103a3b8c7710f8d395e2f0845e8f6b20dc3da47c591021f1272ac26b013d38fe71f87c49c7700d471d80949ca700f410f843900aa01f2728c5db04ce091a727c88710cd202643f88089c9b175c2f94e4b85f61f5c724c88f0fc1391e119808a9c8b1f0c43f87849c87016c04f474587721b5c3a24e418f0a1e4643f8790823f047c18c4e3f91021e4a71ec857106e1e3271dc1db0f671e2443787b29c730bc417c83cc9c6f125c26647458d6615243a287249c6b120c3224e338d6a083418c4e31890e02ba717c6b30c76173e10a85ce9c5b15ec2cd41e98af616fa0f0c1e103d2009a35dc6a90d75) (ReplayFast.packedGroup 6 0x1ad42e745c78d6a171a2e4c6b50b91173635a85cc88631004218442d880210b2209c3ff0825106e1ff841a88330ffc20c441787fe105a0e7c2cb039d138635b84e09e27121c7c5466f8cde3c4a785c3ff1e151d463a88ec09f9b128c2944fcb888a0222093c319024e0b7c06f4fc990021dfa7e3c5731e953f1623f845e9f8710042208f0a9f8308dc117817902ea0c627a5c4611e953b2623e8ec89f7f114c294466784f6199a7dec6e50a553eee0bb8143037a006c05f83d507ca029c7dcc27b0631217e41b885e9f6f11841ff84b908353ed62eb8f029f671c3c3134f0d890a15a47864fb1850619027d7c14b026607027d6c04308c20ffc25c844708293e760928f9c9f570f947d04fa980b60fec3bf8793101601ec03e809d013e108c07783a1040a3e7a7d3c0370b2a1dba7d2c77f0f2601ec04e810502d206e27d0c0631f413e8e1ea828105753e8603283189f3b3e740704f9f9e6201ec19587de9f3b006c0434e7d9cfa0892737ce6f0be53e6e21b80371f2e12423c1c7f50f053e6626481050a153e5e40c878701253e5621d84909f2736fc2ac8dbc81231564249408f811e004c0484f918d361c2a7c7c3ff08c212e402484149c9f015479841ff85f6198472787e283ef07fc00b81f69f1701ac14280aa9eff061c18c4f6b9ed611c42398e0e8fd70bec3fe87ea9eeb00840724f438316310279fc77f0f0f22043c34f338806117a78ec3ff0092105a708c3c91b8933fe4ad89670e66258a620cf7f02852eee0bb8e7690af0014123485380c200fc04347d58e320a1c321478f87561e3c0c847d3815a18dc2a9478f86060fb2245c3c10535112e2458469089636f238ec71d0a99112e245844b0f1d1e6e09981be8f1f11a423a8ca08897214c0bb848b10a6215c238846908961e3c0a5879b02a639dc67b479b8faa119c79c87d30f351f560a581531cee33ea3e9c467089a1bac2fa88590fa61fd43ea47d382960a6c13080af0036050a3cdc14b02a633fa3c7c4671e7a0f0c708836107861e3c6dd8e0c8f1f119c79c8dbb1c35112e23388531e7a122c234885708e2112c61c8c3d08ce3cf42268f3918821bac78e444b8916214c3cd846908e2382c23488570526119c22585691e723ccc5dd8bb30056025c3c6878f106e1fd43e987f3100e0a6c14e82610436087c0578d790026007479f86e50102375c21c840f0b123dd25ddcdbb00aa11a4149846708961b943758bbb0056025c040878d0f0e376c41b888108721f4c3bf876f00fa0a6c7298589043609846be8f43015d1e6e245885310ae119c79e83c308e211a4233879b1c2330e479c8c408f370f0c1dd847108d23e2c7068e111b7600ac2ba80970dca1e24437879b02b614ac0a181bb094602c405d810501a633da7c5c3c308d2119c22585691e723ccc70d8bbb1b7600ac04b86e50f1e02043fa8ddb100e10e420684a318cb056c295485788e611c42348e0f0306215c0a5815318c9215e226846908e6386423384711c1e060c79e8c3f005602543c6883710ae17cc2c4878910de1e6c3e98dbb05263e2c14d829d04c2086c10f80af1e8635ea7c6c49f0cf53e2e238847308d2383c2b483bb06be056c0a181bb18ca02c408280d090a7122c23488531b79219e43386609f1309841a280af1f0f006c0a44f85803a07e27c1c01d03e93e060a48f7f803602a267fce7719fd319673b8cfc90a7122c4298c649efb1c2c7b7c6db028d319623a8469089a31947b78ca318ce329c3758f171e7531962388469089a384470686eb1e2e31927b7c46908ce3dbc2268d431a8e1bac2fa8857106e1e3404b814b02a632d465b4c6588e211a479d8d3e90a7122c23a84691942122c23884691c1611cc234846718ca119c7b78d44896b214c44088188917122c6dc408188c212d203fc081000201fa25ac3ff096a149a261c4b90a4d12d626184b519053dee06b887590de1e6a41cc87510713de6105828a869f0b241a74f7786860c627a4c5710a591ebe3fa87ae9907117c42ec5e90bce19ea245cc8310ba122c7a48def08d637e43758dfd0aea1b9464d4f498dca3d062b48c9b82b614b2245cf4910ba37bc2b4829308ce11bc236848b193638140c180ad0aa618dc7a7448b88de326423381831e7a02a400d8f4109153d0e009801d1ee9122e233846d0a62320c37581831e86025c3c787f5103e119c0c18c830dd61b942458f391c053dd612d81f89ee30984124448b88da11846e7843d092a056c2454f6f87823dbc79d4c6583163ce242ec85d08de37ba42ecf491ee221740a88c649ee3326469b83c11ee13dce12d89ea9ee3119c04b8f6f8f1a20dc3e9829b04c2062c0564f6d85be0c627a4cf491bdd3dae4328df308ee37b2432c46d08d637ea411c86510453da60b185289907320c6f74f678046117a794c56f1e513d9638f85528c5f18bc22f4f638e2e190a7b0c0bb028d3d7e36d834e9ebb117c7adc4050cf53d6619d83ec9eaf0b7c0724f559e3606fa7a9c12501113d460bb8f3c9e9f096c4fa4f4d80c202aa7a3c18b015132d60c58e7690bb062c0a5815102a639dc65a47f190ba1fc26b7c7f50f1d320e226846f1ade3d1c64d8c830bea11bc2358c971e9a05ec6324f4d90ae20dc3c68f3a9e9712e42944f479e8e3d262358df69e8f062c6b747ad90ba1eb27a2c7d105351f0e3e1887f0f9d)) (q (ReplayFast.packedGroup 6 0x43762b28526a1b7086c0eb50d9826e048c18c50d78f0e3c227aec6f720d23d7286ac69b0b5d434e2d39068a1a309fc0534fb981523ee405550cf866a0ba2866c021016207ec16780d0a1970a141438318a19312dc83450c780c23f4a862c18d031e0c627dcc3b51f71430e02080611c8d3d860af8f6094bf117c0a386e1069d137e26f84a08fdf097452f41e583ca009a330c3490fde1982860c5710a4d41160a6904521013d5e0978f56a17f0a1c05650bd8bb6091a85dc487015142e6034806b0631421e23190869eff06247bf508b8176422c73b50b7904e1f9a845c1470312422a73ec2071cfa2112416c497099a12ac759882ca16b02f484b50b39d9e0522858c047215f118c2608414a15b00740fd50ab8fc21ee411450a990ba3fda853c12f023a0c62852c5d70496391404b50a39c7e028283ec40120f942860b4809c9d0300fc7404f1582be3c5284fc041011142760388318a13711e40b7809ca13302ec01f84bd025a038284bc4d309414256813809ca127174c2f9509184ea0282847c4650e06131c297508d8bc23fda845c8370a5d42261d88836a10f16a480950858b523f3a841c04f00f541be8378092a103042c03d507f8a5e3ffe2c48ffea0fb17847e245b78b6e1e2a0e9c1d301ad41ee8368e42a0c7007483150798306121479e5077890e3c4c7838f3ca0eb15d42964fa7890e3e9a839c1331fa541c604a906f9db6103a836c79320d71e1c04a50698bca419e2f1867aa0cb1a8c176506383ea07e42d382e8a0c3109413085b90c813f8e2ed81c51fc5417e00e8086a0bb176c79b8d6f1029416e33d85e508bd41661ff846308bd415e25185730a51415610d807c9e3b118c78e505389fe0702820c02103f13c762d48f1c81d3087c8208e4e81c703a400a80e2a0a33cdc79f8f30a09f01b42408887015609ec78383e5209b04d40e0504788ca169c2d09046a097015401587850f1220243c08803084a393c207840d0af6081c2df868d109a203c2cd504988ca184c799c7030dee3ccc33d50478a5a14a437b8ec4a07b40f404950459e7e024a809c5e104a2404a821ce5320833cfc79b503f8f4e212281ec7890f0201ea81dc7850f22407a81cc0490b523eda81bc4871e7940d67208e42a067111c04450318dfe184a440c78d0f0a1dc43c88880a05f002c04f502d806a071404c8e451ca13dae1288f6aa057407c3c98787012d40a602485a90835409e7208098a04b0ecc36f8728a04716042e450218b3620cc3f2501f84ca390a80ec47b04ea3d0a80dc45308b6185a3ccc84f0f3140667228246a02f02a40348318a02b1784809c64b0c2d404602080610466403e0998086897f12142a944b1896212fc33d4f6b8082192c11982b71f460af413e8f6b023f04c408f500d900e402e6b78092a013162421a840ea00f03e407e8026a00b1e4404e500382f2051c800c8371dd53ffe37285f69ffb028c71f82469ff7006c0444ff9838a091a7fbc48308bd3fd635085ae9fe7135c2154ff19f92103a7f7c43908193fb6099808e9fd73e840434fe987d606f27f3c3eb037d3f96409884c9fc709d41234fe1890201b413080ae9fbf072c0134fdd87d6193415d4fdb808e106a2d5c1571e29168e2d185ab0cf53f6634a85810b5d3f5e3fd8660824f01140934fd380823f4a7eac5b90e1a188a7e9c233010d3eae1ea8faa9fa300ac0494fcf88c2011c262841a9f4f0a0c0554f9f809e02727b5cfab010d3d9623f842c9ebf0a0c24380ac83a7074c3b54f43809e027a794c48100da02ba78ac0bb01c13c1604a8001013d3b3e36f83b3069d39c61358e429cc3008406f4e378ba609ac3134bbb845e08dc18c4887890201b40544885809e1e143c8809e9103027c43fc00b048d21de0158f9e8fa7121c3e9486f890e3c52436c0611cc11dbe01b876e90d711a47ca486987f23e9a3eac4870fa9219e2418f2890cb120c7b248638d5e3b3a422c6ad1e09210e23e8e7083d31ab40f445c18d5a17022dfc6ad0b7d10361fc840c88230fe4208440b87f2102a207c3f9081d133635784cc907f1abc71b46bd8d521af235fc6a90d7d133e35784ce8e271aac38947118d561c42210c3fb0841109e1fd8426884b0fec21242d7857e0b5a16dc2bf05b5108e1fd84229077055c5dd483785923d7a3fec7fd1ed520d62428f428ffb11a443247f589063ce23f7c7fd0fdd1e9e3fe87a68ef721dc3bd405f90ee017a3e4c7f50f911ede3fa87b68f2f1fd43cb4451910211423d8c8810f61146641d85188edb20ec3b64831907620c2413c83b104d1ea641d87a89067218c422480d90c62032409c88710cd02de44380b69023221c442480f910e210a2bfc8370afd1fce41b87f281e721bc079401190de00423cfc87f0f3d1dae43f876a8fd321fc41a466190da19823f3c86b0cc11f9643486608aff20fc2bf451990661462228c81108a11f8e40984508f3f203c22842fb8fd20bea3ccc7e705f51dee3f282fa8ef31f8c17d40f38f3e03ca05bc799016d017e3bc805e8edb1dec02f40118eda00423b5c76b0021390e23a8e429f17010c20b4ed38d6a3b4a147c6b3051d3aee3a78eba9cd31ad473442438d6a090a219c401086510ae200842a8e431acc39047298d661ca2391c6b30e45128620184a0882b0ffc20a47278d661c9a174c2c705d1172e35a85ca8b9f) (ReplayFast.packedGroup 6 0x47b638186fd1c5147ae0b380e2a3d31a0c35e51e78a9247961dc8726a3ab31c464685951959168e2d18a889517285c5168353143d2a26024841a950b09448b14a8185920b1c8ea438d82ca0e3253fca7f15262a141a98a8a94ff29fc544835b150129fe1ab835f14fd47865d7843717393fc60188ff123c1478e37e85aea3c310f4018807aa3bf00dc04a51dd88de027a8edcaf9087a2e0a8ecc16523af1c0429551d582ca0f8c380838aa3a7052c29551d1902e12428e7c787103212428e6c64922c541be01b906e81f703ec01351cb81f2009a448c81111210f3e14a8205079d472623780a0a38f11bc24851c58076103287dc68521f5470e3ba888aa3831fb444151bf806e3b7c20651bd88d212428ddc6b50d6618f28dcc04501bd1dbe1fc876ea36f3e84046442989c210a428945ef8bde11846b251b58ba611b43cf5005809e40143c251b382d213242a245ef8bde35da7dec1690a9d17be7de8d1102b617ba7ded1b3198e46d42ab855b0abe35fc6c385ef02963c243c388191f7a11b42348d85235e35b27dec4911f363ef28dad1b52366331c8d08f08a36b114c2378c7108d235b4036846b1e8e35fa7dec43d1f7946ce0af85eea33310f421b8fbca32f43f46b64fbd9ada2d5687e8c0e8bdf11942308d771b0635947de8b551aee17bc6c384611aca00dc21e8437181e35b487e8d7f228b1564877d13509252d566bb845508de11ac2348c711afe35b403690ef16a917be6bb85ef08d611b42348d7f1b0a35b45acc567235d17be23284611aca35dc2298b55086a10f421b8c0f1ada15c403390fd0bde10b42178d7f0e023cb42958cc709ce46cc8a2881909252d562308d6508ca360c7de8d7693a7139421649d188de3e7a3f7c0c3094117be2308d651aba35dc8cc85ef1ada10dc3f7461d80b610922f7cd5d233211846b28037012a1e1c40c8d7708aa114c0338843085a35fc23584930ab615646888d87026617bc29585130ea607022f7cd771b0611846b280371aba02543c3881908d6124c2ac8789100635bc1fc8b5916aa128c29084e50822162c2c889d30bde1ba440a8515102621cc30e89d0a28b156c2ac8d111b0e45148cb51b38f0e44c28d8c3b5051546be26b913ea33b1e1c3c8919d012546b6044808b041643628d5c5db0c4e02646b788609e2f3c5c04c51a982b6050a8d3c05b08454696021844310d9468e053827b023d46867768492a007400c0a1519f8f1a1e5404a919d800202728cdc5d7049546660a581532132331a8cbc70107c614ac27287630ed218c43294fbd806e02543c388190f12200c20684950922128c2ab8fbd1e69465602a8422a3273bd42065191806e024a8c7c089011603d45dd518d8f7e1f928c5c445011a13cc2165189840e089a8c3ce9503e9187634086ba8c2b185422b861ca30b01dc7525183841608ea8c0c1170ac642be3d3883c841f009c78c820f06311c460238441215d0e8e1d18710a2ff0a1c0c080aca2fb099c124517b886e123a8bcc3ff08c2117a8bbc3f9087a1dba8bac6850d7d45ce0da837907e145c60368481015545be3668710a2db1a24193835f1dad45ae033842d09da02223a1c743076e18dc1474ea98d06044c75486bc879b1cc41cc83cca2d318b43914efb870e3bea8b3c0cd02251fe639d83290d7a1fe41e6516588de12443cb809ea2c7178430c4e598dae1c92405c7890f0e200c72c880b081d458637b8526a2bf00d404a4e35892211342f948898e2e38d23dec7bd111145761dc8728a27b15c489e515b88b618d631a854d22b30ee43914e7d838e0824123480b80aa1dfc405807b00fa10941958e7c9fcb3f9442250eda1da39da8abc055208a00c41fc877f1016206403d8423091e04242ad819f01263b743c4882d10061a342075155830606fa73fc1131cfe211281fd03f0b353eee0ad8fbaa2a7056c29451518ace44fa840c02d2101453e25784bb20d145368a0848ea29704d40908318a20740143be4e798f8a1e1c2eb8095000a440c0a3415782ae39e2833c17703711b6630e86170db2419a008c0110f1145262428183015141d637f9074a28f05ec0de514587d607028a1ce4120391e5e3cb881e8f6f1edc42c51418f06207a89fc7170906153205bc0b70ef141160159044a27b1bfc29341db838a076a89dc4850a9d44e62ab8526a26f38f404a51359dda0252899c033226201543c48781210144c60198094a25f1e443e7512d88f205bc050512b80164412641c401190544a63c880a0a24f1e4488a512580360232886c6a32219448e2818f4a9ca710e40188e52a24304b4429511f873639aa88ecfb9223706340544e539ca616547f851198b0219ea88bc03d0b2a104288ac05b08ea0272889c4db085944462ab8512a21f3a54286510d83e20b9a885c5d708a1438e26090e2a2133cf41da8f4c990711fc641510784d60282882c5d7048d440e1a2824aa203051c8448142a1ff1114436c48100ce10bc436842ca1fb019c20084451085395623d8e54a1f70c8c35e50f984ea390a3dec7bd045143de189828aa1eb135c2e48432a1e714b4294869d0db219ea878c4d70aca10cc31c854c87671b7c1d98722a1df10d442150ed8762051a875c169034d43a62c481dca1cf167c2d2867aa1cb12e4871c441082943862ca9092a1bf00fc2628fcf01c2039c351812b05cd))) (q (q (ReplayFast.packedGroup 6 0x2d840ad8b1d02a6415c7bd531da26a48c62ad9230a637119438481651dd54bb616082c3006e4bb298cc43522792c7641d8b1ca4af3e2c0af9256a62f468404952efa5de2f2a98ac485030602b2989c177014d4c4600c802503e94c3e0bb8886a61b0b740fb530b81760522984c45308b6186a93fd27f09294c1e05f814285cf1a8c17353058cca19c42d950179e0e405a981c7090c294c06257852ea5ff1adc07f8318a5fb119438481651ded3ece23b8fb2a40b481415e51cb80c22eec04191caa5f71c3c527529597322c42943c2e103ed48a63979286879f0c941e74f0588de3c12851c27521453fc621e8ff0a317019c8c5507588ca41d2754c32f1d5145ae222916aa1eb11f487a50f188fa43c28d3c475234d1c6e2b7871aa3e300ec8f85173805648a22bfc33122e50ff61fe857ea5170c8c94a46d587324a2a30ec4750c390e7e1cf86d4a3b315d48ec5175864645d28bfc48722fd438e02390e290cf05ec4334e6f9cde103a97cc485031e0edc057529386f64a4a77dc69f1df54bde34a86c8a5eb116c30c52f38bb6092a52ac5570a59294e5298a330e76295294ccef5092149d62329274a50b0f7c15e4b99806e4a1494c877117322f2c978c5db25d52e6623285e11f8a2e62977c03705820b0c2ed92ed812a39141254ef59dea103a942c03707f20b14161805b25094bae16082c304954ba60af9098a5cf03d40c850db8f6a436a7bdc037058a0afc7bd9190a5cb0f2414d52e38d4616b2008c2c5058600dc00891909d7f3afc31e528f80824a3a970c17907aa06f296fc03f25bb100496dc0bb248a009a797c1331e5d4b662b48528a5af1114740523b808a48ea96ac2c3057e00d40ee4f7b9ef61e227e6d2271f9a4642969c3f91db94b4608580d09f17057c73b444388863e2a967c2c1057e05441e08364a59b11a421d921ea5971194964c709258f058429752c582b20d2c0bc8140a5872eec04752c182f605640a14f53807e3d4a723c0411c8d4afe86c808ca57b018476552bb807e3e7295cc47d08bd44ae40b879110321f14132912b24713e960278fa4a56f03b443b52b588ca14a2950c46b25413db67ef8f6ca567013c84d52b188be3d6e2018f5a896b12d443552af8b12424a956c06d10854aae2a48724a553056c7e352a7882a004c421502988c640a2952c04308861052872c46121c94a8e3e29104a543156c24751a78872469a285c4d70a154a7e23c809c8c8b01847d3463f8c8a116c31f4fdf880201c47ef454f89b2153a94ec6d10de14a6e34782d8a19f14e407840dd8d4a037486751e9865e47a294cc78d01294a5e34582d8a52b1a1416b529386624a4634f82e6a51f08cc0fc43498da20d22946c3b70e4d4a2e39887138d9a1c4a944c46f200b40147e852878d9a1dd444586f0a14711ec8518fe28f671ecc0ee47f98cfe1fe2942c01101294a0e2b481baa5031c04296527fa1ae206236ac6d50e252a163258a84a4fb0ccc35181ed05d51dee02b80590ef549ee19b82e8a4f30cdc34c82e6a0c311d483047f18fe21e2a93bc26105751ee644787b8a4eb1c2430c5273915e009a731c29b1cc6026276cc03f1db11c6e38d81850aa549c61be83f2a06f05dc81b526f80820b7411a81f4a4db155c2a9526b85320c9414d5269838a3942933c6fd24a94996383867aa4c701b4013526189b6171418c51d1a4721e448e8525fa47244bc14c525d8cf621742028ff6a4b7099414c525988ba191a92bc1890176297a8bec5db22f9495637a867aa4a70cd4172523380da2074919885f089e188a7f9c47d1fe5494626b9210a49f00540a3524d8a5e13d4296524b850645c2924c3b10631491e02b816b0139440e881807a9f0b004c7c25245803a16c4217486188e6487a3e4c7c910c1490e033842e9cd70e54735524180c208dc117923f9e0e029a797c3df1e5d05d605f8175028548f619982e4a4770b840fa523984ca027a91bc233057948d62d385a10cf548ce240881d102e217c3f485430a8205a426480af086609842dc8628a46311ac2494d29892234a424a515788da11ac6f047eb88d2455a1cec2c1073a1faa2e0c2070af61702917c48700da170c217522d88da124a7b3c34d1ecd3ef623a8fbc9f331e243c0878510120154239807b1f32108a810c5d30bb24082449c8930e25418602d87911012418404f522b87820a72914c151013146b62eb8493096b12d42f95109806210f42064f4d9e9a44248d65227806e1032912c4b923dd3ef6404879100b6469c04e84c91f7939f673e81e8a44709fc13d914b1e0e06fa910c4650bfa14ba90fc05508493f360a58fcc8fdf392c8b644dd89ba1fba90ec183110d210e20084411085459e036913d8802210a88fc46522790bc688f824a82330c848b340f181e220fa088c11905e2044284ec06f2139486e019809324333bb48de52178316052243ec87d0d7d48567099213886e37fa692c153029a3492908c47d0a9945368a6807aa41f015421c807a9eeb01147ba81fc9d47089475186bea41b125c2554eef9dde024a7e2c4011f89482e2bd81fea41301b4240842ca40f10f4624520586760fc27b3cf67028d480e2208412a40310f424750ad802642b28ffc46d092147f621a91eea3f7118420d51f9808a03948fbc02103f547d623a91a6a3e711bc24751f182a6024a8f7c4610825) (ReplayFast.packedGroup 6 0x46fc3c384a31032124424a8f3508961b942ab93029a7300dc69c93c91c0a3ce689a91fe9a7300dc9e78d39226a121c9508df903163ce470393d38abe12529e7c469090e01849e780a8a7a309644f653cf83164f366a68e1f2797156c77953c9806e4f1e89a91bca78b01b4240842f22e208548d853c380824af29e0c485030602ba9dfc5d30c494ef678d81bca777175c7374f558aee3d52093c12705be47da9dcc3f7148d4ede35b86b30aa14ed60f380e2a76700549d553b182c603829d7c4330c7615429d6c747051d4eae0bb91a88817200420540dd81ba0ba434f852aa75301040989320a74f0ea41f753a5a5fe4e8e3588510a7430ea4145539f8786351a9cec1691f154e6e0a780d2a733174c239879ea72f0eb439350b580f601f4082821b23f112ce25990b4a3d712f48f55395808a3db23f3c46d1b5d146628c87e6a727098431f539183161fd292ec6f50dfa497273ec83f1d3239f21e6d1950d5e4bc41e6538f843e360a9c6c51703fd06ae085908100fe002c8828261052a06ac79451d388d636fa0d5c169035606942ab91d2a7174c9c2dc842ea71347fc7135387894647e29c2c46900aa487c03e821d1c594e0e03684d708654e0624b90b724194dfe2e985f4a6fb0d147b0537b83163ca28bec0e7004207f27ebc0c70ed521e64278878879b174c133917d0f3e17d414d926b0c4e1b441ab84991fae0f329bcc2e123f138b671681e9109621029b6ce151aee174c9b65377839607ea9bac38303f543de18790f6a6e73bfc2fc4e5f90a2001472f9104a6e31654688536f968e3dfa9b6c03d0b2a39ba9b5c2c7059607ea9b4c50309fa149a9b3c46908d6366a9b2c5951ab14d8e0f3833307060b929b0c57114854d7e23684691c094d769508e1ea6b708d41168f7ea6b3156c70f5357978e43629aac2c7059619a433b85ad03f503ce01f811b01720382059c235045a0c6202ec0b300ba041c26580f2849b0d141265353898e19ea9a8c15d028d4d3e0fc81fb269b0b8412d534b81ea0c62796c7011e594d262eb8ff8a68b174c73743af875e0a2a993c5db264d38ce2408061088a10bc2e2842d09b6100494a8041217e023411a8e331efe4d127f0c1691fc14d1e236933aa3d70b848f55345850e3ca27b6c15f1f1602ec073818703123db288ec48122394d0e2ca93419dfe39327c0c48503163e0299fc031043e16540ed533d9aee438470a533b8ba6217c7878eff04ce17d4313862505320a6c93586d50f72462299cc06d087a10d4599923118011ede2eb81db0f6e17da99bc55509da154a99ac2670c4d4cce6f8843918794c1e07a9306a6630a1c0c78e30a65f0a1c14290d8a65b0f242ae81a8a3af05842b891d6a4db174c40c885b245a189c386926ca17f04dc86c8f7f217d4cae3878acaa653138c29751b1910e46c48b8532784ce1892981c1610a554bd66f7843918754bbe0a881a8a5db0f140d452cf82a2054c65b529580c2010478c524d88a649320f9c27f015a0eac15c41e583e60792820c0152081488616382cb03f9472e11882df03ed415602690551f09446e034911a9f0f062c7c38e30a373100422488a8a27301b4443817d1f71447635a86b700da10ca85ec1770289416e23286152442186a800c6451c023f262228f629eeb05dc0ad8143028a006c77a90009db7026476d840c9ec704cc7754ef584fe06040534eeb8106023a6a9c46d08d230d2429c12510a5352e12993029a7700dc5ccd1350921136623684691a7506362a4854b0a19040e034818d09b202e408e810296e7354c2ac8d4a8b631ad42194083a2e209fc44384810c8a018411b85b1010610bc216866f01fe38ca2d8c23722e209fc13d88870902100432280611e3221b497f84330d6a16c48e54b4d886e34da5a2c25324e92d060e290bc9673119482d4b33a27a310a58ec4650a4d204622992f48f9b11cc8ca47cb8c9e121414185e11ec51f0677a92a08edb0b847ba81f7020a086c03f46ed886a30ec21c91671bdd197e08590810012034232ec2312619196e8638137091f1214030911c871f0b1c164838e86d30b34164814686cf03e407a91b885ef10f402281f703fa086c01091b901ce0414251807f1f92442217ac0a9030e3ee202fc05f25290bce21b849085df20dc0a3405fa5da017c01b80950f1a1fcc1778b730dfe1b9416082bf259e0da41b3815307862d3441d8b3285df00dc04a878d0fe611945b992cf04522d1213cc437237908a60ad8eea80bf4bb402f8b1d006e0fe416182c5012a1e143b5804d1f4e4bba02fc037012a1e1c40c83f905860b143c2876b0f1a1fcc3b892ed08ca2e6417b82ef05ea0bcc32d865f05820afc2f6824b048a4bc422682790f9a1f2c408865d0452017c24784a30aae1b9437f86ed06d2052c29446ed9672157c6e2465d8cba196c16082bf168236f40a8836906ca0f14376448f806e02543c3881907f20b0c16287850ed60bdc17782f50cb6197c15f8229094644e402fc48f240210dc02f4229806e02543c488030f1a1ed48df9109082210dc3b687c1108e08a40eb859aa5db4bb42268161006e02543c388190e121194296855709262ea2992c1771c613d1e2428f468fe302643f88364a647056c0bb8c40a64308d4043531f8e064ac27bdc0bb02ba3dea82bc0bb1ef7011417080e696c33b7c2084b1d88ca)) (q (ReplayFast.packedGroup 6 0x16442c5851510261ddc44186e91f1633e40a6816d06ca4cb410d922b0de105b60b8816d0a7a14d431382690ef20f1c08681ac8dd301840b486e8a01300dc04a878910061e343b880610356446c02091af1c622ebc5d58261050e175c12483450292051405f81610166096c04690092081446e01b80950f1a06ac88d52078b2a35da8d7c037012a1e244018061008246bc2078435011a08b411a91d397562ebc7bf51af82d201845d78bab0dd34d6c1b2c5890082074401b80950f12200c3c687f300e6023421a92270946089c67c91f9059e0b846de815107824df41b2422789462ea45d6858b0b2200dc04a878b0f5a1e343f98f0f029a12949968e1723ae36f41e0829b0782069408680cd06d61ba414e8813040a1eec11347b9952e01cc0d591af1bde2ebc7058bab090a02b413087b91c2a0a1c14290d923a51ee601b80950f1a217c7878eff0ba611cc87086270bea49ac14d862505321b542de87b9044d474e1308485006e02543c488030f1a1dc4787806103560a1c1429349220a35dc0e18041240e023421a840f0b124d3c67c814d23a5481e10d8298a3a701045d58baf011a10d483785890aca07ec0fc854f04b60b7418c51af8356062c705511ba68635da2ecc5d90a2e1e7a81bd1d71b792a5e0d58e1289174de467d41ab835610f42458c19152e12047a881ab091640dc21a8a97223646bc3c388192462346a8d7c48100c2346c78492df19a5446e87e8da8a07f15cc0dc50378916121c54b8f5121fa36a401b931d1a3538ce3c38c65903248c254bc48b035610dc6ce44ef8d3616d2245c1ab086e10f421a8037080e0fe42458a971c6601b4240842f227a16e481b80950f1a1e143c3885f103213bc6258c4308da174c8da8c65245913be240843500da10b426d913d085e447462185c523b611ac24985570ab2313478d91710c7618cc2778766a06f10d421b8a97240d38ce0d5843d086a10dc2458c31152f00dc9e18133011e086c54b917104c2399254bc21b00c200dc6ff80950f1a3bfc787829904c202ac2438d6d21c23802245c1ab006e02543c3881909164ce454b4e0588da4efa54bc48b03561f4e21b843d1861122e24587d3152e00dc04a878d1c0a4dc49a04e05a1fa00dc04a878710321e3491893431afd2a5e0d584350fa61204030842f0b7200dc24580950f0e20643c6885f0f0a0fe454b90fd1a9211ac24987e71a9e174c8da8c658a66188a54bc037091602543c3881924621f4c0e881ab21fa1e3421e8a97268e388254bc7d30fcf44747194519825a47aa05ac0b50a311f4e01b848b012a1e340d584370fa64d0c6b647d3886e00dc04a878710322d349188df7090a2e745cd80610f1a3c3c21a8041031602b413087d3053211b410d8e01265e02323e9c819086e124c2af8e030fea49b4700448b835610dc21e8037189202543c388191bfe43f470f92311a9906ae0d587d30fce121c01b8d3b278e02542358787103212542ab8d9d091636a2361c46d1a7513be26a84db090201b427786c70d8610bc42e85c50faa0c6251bc80925991f4e0d587d30fcf1f9c69d486f88d2202a3e9ce05006e02543c38d1b1032125495085570abe36a48d78db0835721bc01b80950f0e206424a91bf09223cd43728557094631940d5448b80da40da121c1650a5506ae4378037012a1e1c40c8495237e124479a86e50aae11ac23391ff0f1a3c3c25182430356122c8b8826105360eec39e8e2122e2221c1da911d00da446c26b84332422194c5e68e2b042a1da4748831889174c0c22541ab806e02543c38819092a46fc2488f350dca155c2358467237a1e2c3d687890f021e343b88f0f0946101c81f87d300da45c41308a971a9206ac245852b1a02059c8e947d38aae11ac2248df7146e062c3e9503f8aae310c618806d22e22a5e26b84330c761532437c24310de2a5c01b8c491b064e3c8af878d0f1246fc3da878109463cc403f800b020a075c16780cd1a0a058c0714a9790de2a5c92a8037207d4956240806d006e025469d878708d6206424a85571c3e40de0c184d7275e4f0254bd0370486312430f81d1006e02548df87850f1220243c08803081e1a349c28dfe90df090c01b886f24aa2a5c81f52559892360c8218dfea3db0cc418c486f806e21bc81fc0950f0e20649c45037a6be34ea5b6d1ed24a921be121886f152f45c41308037012a1e343c38f0f10320a6c248849508d6155c6a68e1f0792135c89f8e2890df187c0e880371bfe11a4624904b0129090e437903704862db422293c3080e0fdc9b28259152d2db681b824316da00dc9b2907096db40dc4378b6916da04cc03093a9207e0104043822d20f24d9c01b8f07014e36a46d78261051643dc1d48f55036e36c484cc14b0e1e46aa81fcb6916da41da81bc86f0266018401b824310d202543c687871e1e20648de849108ce02ac13082990436023c0438445008235b2121c86f048611149e193d08487090c437903726be124440c878722be360a121c86f206e4d7c099819300c201cc01b81d10082021c32982431386124452488190f0e20040499227081e032c346857b207e044269cc4450802010494a886c90df34e487e8037012a1e1c40c91ff092211ac7108481088a0184437842e9a7334e46ce84691a363e6c0a5814d2132334a702d3c91b3934e601b8d39012a) (ReplayFast.packedGroup 6 0xdc54b843d181e165404a904ba6821e3254bc64d006e02543c3846f07d621a454b8c0e90db043c43681d1006e0a4c5e5843d18962f3e13a8e52979702543c487810f0a1e442378f391796312c5e7804f206f3d0c04e807b04da09c495b486d806e02543c68eff0c9a0fac2038575205e10f421b91db15f630c4729847f04c23f741158fd722961c64321845710d940be01b9021812a1e1c40c91c6a013054c066835300f6002c852410f821e3d4a7fcc40d190a128c8ec410f8c3e3d5c1f58293006e2c4458a8be30bae02543c687890ee21e0456d8c5d1ff2086c03e807f00160144029810f05e244127fccb17162619342ba83eb1fba3e8c13e914b1faf056c0e04f57887a2f8a7a9c03717c632bc786c43d1e713bf638087649db7175c7fc81db04c2086c7ee4ec588f639fe13a888191020252729c46f1c5b02543c687850ee21e448179104996b464c248479d824a1e725dac11f1fd52ec612782bc87430a0438c863e84ef03b41d0827710ed21be01b886e95eb11c44054af38f0e20047e64a97809e1dfc3c98f311e86220e10d927690db17442f385e90bea1b94430c52710ab12ec762484180da10b2417c0370a4e14b4251814b1db51aae35586ad0c450ff60b0852c839307241fe47a382be14ba3b9c037081e489c2c493868dd31b94121442780c24ea483b43cd82be14aa1b9c15f196906ae10d82cf03ed034e1309348818f06ac6d180c7261e034a111c15b028905b61f181590375034e0d5816d187606ac0638e13006e02543c687710f6a45c4130806d080235042eb933f048e35dc005800f0386034c67c80451df9034e01b80950f1221d43c68eff01a63932089c573097a14aa075c3a706e620da063c1ab1bde1dcc2138193006e031c04a87890f021e140d586e90872394c02a88410ede46fc03d82230b2204141e680c5022611cc0758d7a822720248ca849701de044c3d18eb309550f36063877308721dbc2c58591006e02543c48781237e394c21381930f0a06ac37483f9079a20bc6bd43cd812a1e14404878d0ee2217c7878eff08e60f32417c439237e128c01b8055108206ac1fc8cfd0f72070c2b98589043620ba3b9c6e9035605b40638037012a1e3477f8c3f21c22bd457983f9185a1dcc3c240d3806e042c0a690450812034a10ec21d19f11dce2e984732732424c2fa86cf0b22162c42f8f0f04ce4c9c99d829924d6462428a918c8dd31dcc063816d03561ba2423c15b217902e605c84e081d700dc04a87890f021e144048045018a0fe421c805510821dbc8df807b0436088c2c484a323f24d3c17081c308961dac21280eb1cfd1f9e09484bd27611dce0b681ab0fce30ec01b80950f12013400e80130f02109c0b681ab25ea1dbc8df8f310b12128c10d85730ee51f9e01b80950f121e040b681ab0fce086c61d8def108310e472747e782da06ac97a87e704c2031c8df84a30ede162401b8427012a1e343b891050ae6070c417d3b30ee51f9e99284268f733f5c03d477383f207ec12d83850485109e063816d0356109c374d2f50afb481c3b74427835605b421344cd808a3d5a213c037012a1e243c0840725ea11243b791bf13da37bc61d821d0b12128c02a8cf9269a42d210ecdef1a8244cc61d40c782da06ac9998c3d1be2031c70c8427006e11cc8218bb517620fe479b91bf043a1e143c484a5094e202440188610f9a103c2bd84c92042166c786879f10823834245c5170eed109e61e80551a86411410ec03720863cdc8df87850f12202440188610f9a103c2bd868d0b361dcc42340c79be2410c6bc8055006e0fe430f8095237e1e143c484a310121e044018e4f00f6103c825821b043a04142c4868d08e2112c7168427092e03bc266882f1066166c2be876b018e122a0b6c16d261e05b40d586e90fce2ebc5d587b88fcf06ac54b86e90ca605b40998061006e101c1fb920714ba4db421a8f531c2a424c42a8859100635bc2088099019633e23dcd0790ffa04cc03080412752021c1168f07014e098401b90f705163d541d48e0b1c2a385c84c81b68dd32a5c20381ab02da1ba41fb920704d11ba603084871e7a05f48bf81330082021c5d58baf01650f1e89b9092850b3dfc794416d82da11140d58037050a384c04a878d1dfe4cf42408061085e19bc020886c844f00dc2c4822719f10d963c6885f264d0a1654b81ab02da1f9c903840707ee09a612c89f282db06ac0b68d40844f05348664171880a0734013416d8f7200dc54b80950f161eb43c6885f1dfe1e140d583f902e204b411381691bde2ebc5d58bad175233e4238814d04d238542e99093273217642c8858b0a2a204c0b6426980c2121c7188285217d089e54b87b902e204b40828037012a1e2c3d68789100606ac113920706c9089e09681050a6200dc04a878b0f5a1e2443a878d1dfe1e1403983f903a209a470a87fd1bde2eb45d48cf921264e642ec814d044e16442c585150eee069406c87d7078e0f0416b4269825a041401b80950f161eb43c4880304d20d9620884a319f2053499681a51c2e0f0481b4269890e01040e8812d020a00dc04a878910ea01cc2c48baf175633e40a6822701b242fc167822d26ed05c62988037012a1e2c3d6878d10be3c3c77f878500c206ac1fc90091c2a4cf43fe8def175e2eac5d68ba90ba6424c9cc85d90bea)))) (q (q (q (ReplayFast.packedGroup 6 0x1f42f68407179610d421b8e6f00c241e43228fc92186400477a86511bee0fdc7d78f2e9cdf10f421b930f18612f2e03e8bcb050645c498a89f31a7611a46fb4bcb8d8601f44f98bcd1c424c5413f856d03064edc8a4806b090a2f2a5e7c32d1d452f2e8a5901707ca4552567c3df1e3d27ce2358d3a891b156424647b7989a10e470145f98b2a361a1c6c17b1d9109c613a8fb2821f16542f740dd8b2a361203ec0dd0f6e385c3db85f900fa10d44368c3b021e17e403e87b7086a21b42eb92f5006e32845d78bab009e3cdc3c687850f123bfc3c8878110ea27cc1c6821b046201e40828bcb1b7a446c56785f70b2210242c58270979715cc0b281bb02d2027423c817b1c150e3603e8435021e1edc2fc886d25ea3cdc3c68eff071927ce23f83d507ca3f5a138cbab175e4bd421a857304e211e4705913d09ae484438f909c84e31e445d48bad25ea00dc1fc88810f3e02744f9826d04e205a408281291d9233e470580d90a2e14540b982d103fd2b3e7ce9102953f3a540fd49f38f2202740b4857302b606ea093c2ff06020c0c5d58baf0296440c0228126871b2eac5d785d708fe17cc73d85890dca446c5e583df049e15cc0b2838d1f0a1974216842f09ce136c2e2924903751ede2fc807d086a037421e87b710da31323dbc07d087a17e421a80dd006e21b485e809508de175c3c687871dfe20642f98e7b0926162437286eb0e721cf460e83df049e090c25d8a910cba3ada2fcc0dd0bf2385c4f985f9240e00dc54f8acf1b7a1bac10d87b6959f17e46bb4a9f93e6086c2fc9207006e35dc54f91171cde201254fc4a30bf227cc6bb821b240e00dc5e587b693e701f421a89f31fda17e461d49f38bf2481c06e8d771c2e426479b87891006445c2518a9f223627ca54fcbcb13e7175c2fb45f980fa10d42f68407086e10f41fb85f91f5e27cc61845f9806e2a7c04a878710321e24401878d1dfe11bc2f6840707ee01f421e843501ba2b3c2ca9117094617e44f9c13313e6023c1568a468bf331342fc86e50dd6090c60e4acf981e361c87e80911afd2a7e2f6840707ee01f421b843501ba475464c8cb11eae43f40998ca9011e15642b98acf055a2a7a087d07300fa10d4436810f1876043c85a8ca0821f41cc03e8435086e10f45e78c4b021e38025e7c07d20e600dc5e790bd887a394c5f15073a0e6385483985d3006e42f42ca90990be542f67628c6ca0e703742f68407217a36142ca9072a17b00dc1e385ed006e101c5e791d4a0e719449dc4f53a6e61e3257dc01d15f53cbe387872715b12bee00b8088952f019c8394a6180ce10c2195c6fb0e0e19ec25784d51f7e128400d842c80fb01f485e80dd006e19b410190211b7a0cac70b466d99623174642832b8bae42fa171cf5319490a061198f8520e501f67978a97049e42f406e82930bda00dc2038afb05020cac0b2807c8503093c1ef8233056609f4140902105c62ebc5d5866c8657408461d4203a04233e203ec1d1006e0fe40278f3720e21dbc8df87850f121e1c2c485910f02206403e821b065607dc74a913701961ee453082031d4544de8e38cf89e5f328401b8d3b237e3cd42518bcb8dca090a57dc24f07be074414985ed0ca248dc5e58c3b175a2ea413b8e148cdb047c00e8fd285c70104119928f03ea0b1c171866d15f52ed62b98f2e95f701041198bb495f32bec57c8318a2371bac6de50bd952e3e7602290bc952f2a5c7ce51039b7a054c67c50e1809e440a866c6b30c7d3e762f6840723aa1dba121c5730485202e01b880a9107005417747c782c63e720edc5950f8e20143da87712692220c0ed50bf8dd6054c78b50bd81761f9a405c475101541c679b8f3f210509de13b8f369ff3093c9434bb187be2ec276dc58920e1043e0338e4681bb0374087843507d600dc2bb813303823f9c047814b01321e3477f8edb0b2a393276dc23316b63b6a7d7c595240e3e8e21b8d6c9db72d5c7e04e6f8f6a076a729c43510db08cc7f641318d621acc3b340dd81ba2a5c01b85ed01ba101c8ea93ba81bb04c4326810f01ba21b2336c66d0b59037601b90211c2a03747298dbc81bb00dc2e98e6f0b1240845d58baf07d60d442ba80dc9ca715d47974bb5a4de2ed2436c1310c9a32bc08783eb0aea3ebc1f5810f0aea00dc9a28589162e2c4c04c878910063fe41a880dc826304c44368a978afa11bc43491bf1de617bc251855722a521b609880370bda101c8ea840f100a1dc43da934518e23b6c6574131821e0fac11982bb152e394c1f59237049e00dc5d78bab0bae15d43ce815b01ba33e40e085891f4621b206ec23300821e740ad81c125c204c408f80dd26ed394e13080371ca52a5e1f5810f246e093c01b8c850bae15d43ce815b18ba07040a9886d02431b9478b410f952e043c0908c3b0c9a42d670a91431e6d09de23d804f0f0a1e243c88781013a027c13b807a82432a5c0878120a13300dc89b500b88fe1da43b286c70e323f5e84e842d24c210ba7d1c6e50e0217dc6de885902a6402a436c86d0a553a2684e913c82430fac01b8c3b1e6e15dc3c287890f221e040278bab175e3f5c0828121026a01e410d82bb04c23a247a1847b1c293a267d18e88952f043c650486d89fe1da2087c86d006e043c14980950f1a3bfc54b9099087a312c8708c0ea13300dc4348bca952f) (ReplayFast.packedGroup 6 0x191401b88691e7236121bbc161028e0ddc96347bb80a20a4c3dd80410466093c081886f0ede16240fc81c315ea00dc04a878510121e443c687710ede16448df80730bae1f7c88284cd1c2a09b46f7844508fe29d48c58ea515352bd6817886f994200dc04a87871032040c9508f3927a632a46578cb10e2e159c326886e820701f40818d4090df0f8477e480b82ba39da3efc0371d891eee01b886918e240846bb4773888a430a3b6c2c7059607d226ec14d02a22fb2168c40f081a162425182d0899b11d402d861d23ea43e4923909b1cf90b8e41783870a510b46022824f05c2059c8be41c787b60aca069c77101a505f600a801914bd03767c58f6121121e8a029c2c723d9014606e8c3b01ba01f414980371a822eb45d488690ede02542c487890f161e0443a87ad02fa328416885d71c2a071c14182e3043a33e4794814d0216411432f816900fe06940288053063e39aa171c17d19420b4470a8487050600dc04a91bf094602b405d8e1510d235dc5d78bab0526062c70587bb099a13746f742d1806e01f46a088690ede162404a87890f0221d45d48bad0526174c0e3827304de0b4467c814d0216411432f807f00a20c7c3ef42d1806e01f46a088690ede16246bb80950f121e0443a817d1942174c3c291bf0946162c2c8829307f20b8c6de8f8b17522eb40c582d11c150b8e127876c838f02543c487810f1a1dc46bb8ba9175a0a4c12482470016071c8228f3100f633e410d81091ff221dc1a38dbc84ef042c57a41ab835601fa0bec07d1a8200dc04a87890f021e143c8878d0fe646fc251876f0b1221a46bb8ba9175a0a4c027827720e2202c822909b1e6238540828def19f2382c10d91f909ae3fe41678dbd02a205f48a88e1681bb037403e803718023ce404a8c4b0f0a1e1c40c93d32542313462182e327222f8a171d2a11886120c9e98c4d23e6155c89f8fbd09ae30c206ec293006e1b0c8df80950f121e2c3c3886f0f0221d43d68819179603741718b1127a64a8458a8e6f049e3c7c0b48ea31e5e1dcc73a4f2f890e37146dc8dbf0c9a1c5c03690f10c853a8e14986c3006e0254437878710322c449e992a11d463c7e7948e031d5b1fd46fb4ea39796011401b80950f0e206495082930d8621bc8df84a3031637dc5e08bbf1ed939be01b80950f0e206458892a117961e243c082930d8621bc8bb858920aa2e9c7188e6f1ceb062c6804e6f808a472c910818b1bee2f0426ec4dd1efd2c5601b80950f0e206458892a105261b0c4378e0126f63882588c037012a0a4c361886f00fa45c469b44dd80da08ac2e2866685c7037401b80950f0e206414986c310de46fc251810327a64a844f98cb119520b8c5898b171932193438b84830c86115c26e856724ba20ba081c037012a1e1c40c807d238e31a206ecbcb006e02543c388190f12200c3c6877122ee1624361886900fa098406e8b1104f60a0c13f8bcd17a2353c2eb82472542002c71090451d5a341c10d8102962302543c487810f1a1dc41498b11162a31a42eb8249048e002c0e390451d5a01ec62e821b02123fe443b834719092f2e01b80950f0e206414986c310de45dc434807d1b0a4dc46b693d32542361c5ac8d7e804301141708ff9247600840e68e7501cd2e9e01b814d02163c2483787890b121e0443a8af580fe06ac32f4a99a3d604147f849f3832a471a097c24f02c241040a14103825e040c18c47bb806e2bd2168c15108ee1e7c2ec851510261ddc3dd88210956042c822865f00fe014c1688224910b20243c248058f56024a3b9c14d0216197c80481a4825f0b7c09787728e5302ec26645f98b123e120cac46f1032205c40d87870f221e047e88f9f032a420a1b5c10523d505f63758127878a0daa06ec03708de221404a407d80fa037421a812722e217e40308ef5014e05f421481331fda2eec35b86b10ae614422fcc07d024e45c406e81db8fa64bd2093c07d01ba10d40ed8f6304fe09ec09383eb02663fb42bb8fe7046e0a9c09880a5202e10a65d583e5886e2e6a093c5ed080e01f406e843503b6430c1fb8283024e17e43288aa3053e3fb20edc07d04fe0a0c13d80dd024e10d473786ed25ea120488e888700da2104217817d09aa19bc2e48319229619c41f287291c2e15dc363904f0852148c3b140dd80fa076c030931300fa076c808807d03b619141308037174e03720dbc159036d076e03e88051f4e01347af817d050645fc78989f307d619347ee821b03b608c401b8ead15f1076e10d803703b600dc7568c0e93e701f44028283262a049c70b89f31c45201654c807d0526385401b8c4b012a21bc4024a9980fa049c5e586c317562ebc54c4bcb8d86385a5d3c76f006e3ce49034ad9a646114c7ba4a998aea3eea402d30f1c01037606e840f100a1dc49a48d84824f1cac03e85ed080e2f2c54c8435024e018483c864521863bd432883f7240e1c9c5518ad91c2a2eac7f6870f045e08dc14f8ba7247d049e54c843517961cac03e85ed006e4bd4240917100da10bc1418e690ca2291c90381271c292a665e5807d15321914808936c95332a6403e8bb182ee3d7a54ccbcb1c2a2f2c9b6872b0bda194403e8037080e174c9a28589024e112454c824f1b7a42fc41d8cf8824f2eac5d78481243a45c489c8e0b04c208c438784771762049c8d54bcb8e56)) (q (ReplayFast.packedGroup 6 0x7546ae481385c609fc13d81bf00b2204c5a6c29f13d9204e0478bc926ad0b8e171866f845e08dc03080ab08ce029c0df80371732474a265cb4926dd0ff638483fc85c7018476c80ab090a119c0df84cb05c633e4779855b1a010b8e265866f00c2022c00b808f026e041476c80a7015612142339171218606fc01b8645029a2e64169c05f006e38542ed8bad1aee2ebc5d58def162e382c139826f05a60b8c7bf44cb80c23b6465c866f00c2023c055848508a6119c0df80371a82123404c815309951de637f882e8997348c38492cb09f20ff2246c7890f0e200c40c840d0946352488f848d1aa110862658d4d006e053404c87871032384c210935922f519be0308ed9037e0164055848508ce00dc2658d4d029a02643c3881926ba384a265ccfb19764f2c68144219be24a846fc42d3806e0fe404c87850f1220242ec879f10ea200c21084250a2a103c20684cb00121a342c780d110260b4c3bc424b829a3c0a0dfc1bf086a430c03086451db2092c130827b04fe19bc01b8b17086e2d346788e011ada2c365868f08962f33e46a08d771c2a053404c8b0d9c8a2d02125c43500c23b640df80ab22e2029c242842923c205a41258437169a33c46fb814d1e12156c3c587ad034e04140c481872585092e8b891e10852018405384351db206fc86180370c8a33e46a08d771c2a05345868dbd0132176c0e2878d0ee2092c0c48161068a493c8c74b0d837e35040a68061086a430c6bb917123c210a4053803705aa02643c687890f6a21d40c481871776023c08280d901a2102400781dc8cdf44742408eeb085e19bc86c4b0b8df64992335c2c9069e19ac86c41bf80c23bd421a8f63085204cc7f68237045e15cc0df80a7274a49020dfc2a5037e4e9491144dd89ba2ea45f547f3896e02f407042f785c20bda333c4651ed10e0e027908086970e0c072422b9a4a32ec0a88cdc844f12bc2504203846208ac18c412782f20d2c111407580ea199c2328227006e080c5868b17012a1e343c487f31006103c2c48d4b19f22f441288b0b0bc2184c37286ff1a8215f46de8d77024e385a5e8c465202a2c2a58bd02f00e9080e232803704062c3413b80950f12200c2078589205e36f44fa8251161617843098d770e060b541768a1694270bb44f447b990321e1c40085731f99080e01b820280ff2bcc40c4075844e317403f8c69029a01d433383f91e123b743c384a3103232849508ca921fa447c64c87b91961197e207840d07231624251905a84ef05941ef82530e120e446a5927d250901fe6508075162e2c4c1138c5d0cce11941fc8bd1190a47c40a987871dba20642518573163a1c0c37f86f719623d6c8ff8caf0bc23dac7fb8c7105da32a416a8559142501d61138c5d0cce00dc5f1807518d205340858f0920de1e242c4878110ea01fc32f81d518e2094413b407597c632841138c5d0cce119401b83f917a232148f881530f1a1e143c4878720de3b743da878110ea20642c491ff195e404c03a8c7097a34c6c3334bcda1fa37fa5e5c0590f0e3c248f88d4d176a37023dcc55f08d245ea093c2d5024d083e1078213063101d60e282d50f72075c004807501a12ea626e815317f52c560a6815318c12c4615a829186020a42113c0370cce089c76d87c7161b00dc3259021161719b470a4af58cda312a08dc25302350a4617f8290844f328401b80950f0e206433382270f12200c20785890f8d29d62ac8ef290df058c96c450b8ada142a3e3c4651ec23e2c1d887c68fbf157c77947c79a960d3c41b85e50c251dbe5858b0d0cf51c5e2368caa8ccf0164333902f1c2519b62ed87de8ccf01646564591807e1f1a266c0591b810efe6a58b450bc6423c2d943bd828e0dd407342e38b720862113c64b23fe32ba095c70908ca186a08dc70920b5040e0b7911480b30b8c028807d006e01643228061020636f46a0815101321e2443a8803081e481c5d58baf008208cc86190c7224204141138171088a04dc2e3866721b23dfc868410380a201643228037020621a404a8f3917a22f346c2878710324a8432d8e208207014402c80610c8a0b8c03e80371a462d1c5a48d4f0ba64d149b882332186431c8908cb902a63c5c09b86e505ea114c9b4405985c6014401b83f9020619b46de815101321e343c287890f1635bc3b887911012200c3d6840f081a16442c5920709462eb45d48ca10bae046c67c84a5099a37bc033844521fa427c705810502de11e484d81a5248e205402c83bf077a4e3208dc0bb00822ebc5d58f151f163d8408d812b02d20ec418c91151fbe37ba336c0372042014408180371e7202543c3881925424f4c434876f237e1e143c8880914ea1624020823326d62bd4588878d0ee20b8c3368caf195232642eb864d0ae2120c38b846910de1532588c0410466019c22290fd213e38845e08e23024611fc3268571231610bc2e290d907ae39ca57ac051237e128c01f812d1e292a6e03392d694eb4a846388d7f23e61eec8cb487f806e4084634486f8992108c210887f0b724e4a3ddc61d23ea4454721820903d23a648674773875a190a32ec3b1032115f69678dbc85c71dbc3b980510afa093c3dd823300821db486390c30b1219740fb8061175e13f409185031f72114c171477380a215f43dd87730c8a00dc79c93c71c0115f62be80510f76) (ReplayFast.packedGroup 6 0x300401a8463165e1c2425c92c6965f11cc0ae84dd01261e1c40c882f09722c5e88f8c4c961b437484b8b0a943b11cc0ae8b0d097228745fb8c031e121e1c40c882f23ae314250ec4b9006a118450e814b0a52155c2654b0d89ba312450ec4b9006a11842e98f1701321b943c68eff2126162429384130aae30045fa843524fd27b60e293491f12466a0e3c15d038e30246b08cc1110634320e3c1c70cde34bc21d913319c9220e21d9132902710ec6ea476d887244ca369d1731e7e4202337c66f1baa00f426cc0950f1a1dc49be84d88cdf37543358439083a057410e466b82ba30ea331c18b2615196e21c80588c8b07142e98eff0f6a1dc42fb81dd06b6136227ec595007a0f1a17ac4bd05a7057c294427f949e479c4eb422f82ba30020e3cc2702bb05748618447045e0574861844704fe0574863813302ba430c223815d0466010417a84fd038e057400b865b1bb9071e0e380171a5d071e0ae823322420b4c0ae90c3086a4a8440c87871e12431c00b806119ce04dc09181c689fb13f4169815d218610d400b806123fe20643c38645012e052c05d8e788c8b1e1c7a3866a89fb05741199121002e0b4c298846d0cc50bd63b6825126a9071e0e38fb885a705748618447102505767d6815d04ff005c5c3415d802e0184322815d04fe08dc5c5427f8da60574117c0170c8a379a0aec15d00c208bc11bc3ff00863c62117c0171705073e01a809882bb13f4890822f046e00fc03080bb1efe0bd4053845905a609fc0138e77039e0574338834e89fb19bc27e8ad88bd7160c2f586650b5d20be2af84928f673eb46b2466f8cde1b4e36980610f651b4e030827b04fe010c22386d28f67029c02187b28cdf204c23680170cde01840558485002e198a409c0171ba91ece0c48447231d1b4e86c80888cdf09846728d65161a34ba335cce31e1234b2331cce51a5e3774300cf090ab646822bcc90b03aa24522a1c039029e0b5406844fd87be018477a8177234606da26cc1c525e5132e04a8eed2459123e16a81dc884300d40198cc08723054c16a87b301310b9e7d18d7685c72cbc5968318853f10dc700426f80821db20fbc44f0a85071e86190c709fa140c128823308ca3efc9b4911f0e123bec0fb8603038e48120ffd253011d071e030827f014e0eac15d41bf8dee1c0c30092b0802f005c5da8ad8836f05dc0db417d826615dc7f341078d6e143200bc01705c606fc02c864500c21114709935f1e8e07fa052c70908ca071a041c0370f0e2004049840f081a052c1c84017810608cc12880410eda005c89090c704fe09ec17181bf21b204dc331826f006e0ba476d81f6810701847a38083002e098417181bf080e19140be8445014a448415383be814b1ff408380a4838f4b1c27a83fc82fb020c00b826105c606fc01b8645088a1ff40838dbd014a054401f812d2242026411b82a7053e1e241738803081a128c0e340a5806e2c5a041c01704fe09ec17181bf0c8a05f411b80831a8213645a3848f084202921dfc167077d123e5a4848e814b018405242e785ce4a4430a40a5814a132c054417d80c23d1c0be448d88ca159c3bc417d85c619146a0817d088a1ff4210c1bf0e12119401b848d105e026427a8e5c82fb19140df80171a8209fc1718061014a11143fe8465006e123404c814b02fa1084294417d89fa05f4043442189ea140c2978883010d0bbe2b886ff0ec902966a0803708ce02942468099029627b441b814485a702940a4426f89fa4b2a100c81d10be188a00bc061015612140df801704660804890866a840301840538017218e08cc1718251056e0acc32783ab067613f496583f083ff4f3470940178cde005a0e3c0bb01c9043625e911e802f448403080ab090a119c0539171037e016400b8237045e474c21084cb020f3bcc2ad855f1c4646fc02ec4a3223d005e03080a702d202ac242846722e206fc322881305de005c69d8cf9038e34ec18d805f006e15f404c878d0f0a1e2442f8803081e10343468e15094a176c3558e15006e0fe458b8def1c1635dc137827300ba17642c781fe802f45c417181bf00c202ac23384851026116c0538017056e0acc32783ab169a0fc200bc2ef22e20b8c32281bf00c202ac23384851026029c01b825305ca34ec2be80990f12200c20684a323a60c3450e864f0c121c9c03080ab08ce45c401b80990f12200c2078e150bb61e3442f86ab090a029c67c91d307f21e143cf820106120c5420684a509461a342c4805f08b6114c9b4882f249a021c28084e9027604f400b86a709421b8c16982190cf6043408385b90af2189431182730da607fa50ec2bb223e0fc2177d17105c606fc03080ab08ce12144098a1d05fe04dc043801505de071e12981c685df119c01b82ef013212346a042ef82960bbc4f64a1da2e20b8c0df80610156119c2428813014e287415b82b30c9e0eac1f8845b169b04ac01b85890c06103c4038d6f13da026250ed17105c606fc03080ab08ce12144098a1d061a35041298467006e123404c89ed0c121bfc1f882ba943b018426580a693db052c926481380b21082335c0591c26353470f8d0525422f2c40c42e385c601840df9313169a3fb2171c2e304fe09ec86181bf00c23b644098b4d006e023c09b89ed012a277c15082530f12288c33582e510062874508840f06a6))) (q (q (ReplayFast.packedGroup 6 0x484028806d0902174c236913d09ae159421a8433242212442dc870d0401048602884d90c3e04840ae86510cd620643c3915f181e100403680451e32447425e8f6c8cd748c46214651869a00ac26585bd8ab63772006c00d23690d3621e805880a3071c6f780510cd5043e05d834d26a10146036815d021e210c028913c821f01b4240840109b2187c087804708824b6a090c481088201b402392dc821f136401585d30242052c0a88dbd097a415c04a8f210f1a1b9477f87a30be6043c6ea4121805612f488e85d30bda187c0af8f6102420b248128571272a382c32883f714e229bc38792071bb504860af81210a55014621a80511ba913662e981c702ba13642de86ed0fca2fc4784878d0f0e3bfc40c923123fe1fac61747e58dda071c26c85bd0fca201e2e9802b08c212e42b290dd1e961b940a58f168fd710d43c1c46109721e0c86e47e58fca00ac98e8cee8fcb3c243c38819246237da376c5bd09b2057487280290dd91f368f185268ddb1204220806d085e17b423084b91f1e1bb48f781050b0216bc34a869b0a26155c297922d02963e5a376c06d0902110421785b91082136c2f6861f08c212e47c791ef204616042d783010d2a1a6c09c85130aae14bc0a586ec8f073ffc8f746eda45a207440f87af10be069c7f08e048b7b33e42de866a8cdf0124872465f9e121e2c3d6814d21d516f60e385bd1bdd1916994852c8b7b042c26c85ed0c3e05740a68f090f161eb4036848121ca12e4220804923de21042178e690b0216bc26d90231e521a541808169027244440d3459b901a1f9226cc1c702ba13642cd85bd17de3084784806d0f0e206491891ff263230922dec15d17ea0574618815d00da016478484350f0e3194599459b8b3633942cd81c71b96166c26c846d09023c243c38819092248c421a8ddd09ae21022cdc4d902ba10f402844d989b2375490385d3049633e226cc15d1876375467c814d09b236f41278161138913660ae80510dda382c085814d1e121e142e983f908ee1e7c3c587ad09b21e2443a878d1dfe00ac29a800f1e06102406c8353214914d69cd80d108120d7c2fb44d9834a14d40d642f789aa089a0e3c01102ba30045d48d410023071c26c8011086a3c2a008c4d90022071c0ae82f70b3611cc6249039181e16ee01a8b988b3747fc40c8ee9255e3f3a26cc01102ba0bdc33784731a76309a17bc0110cd50b468918f1480232ea40084249820a3c5205bc109016d08be0d18078802300440e3829305a20bdc11784ab018a36f48b9878d0ee24bc41248435216112ae23181670e12131429742f7a10a3752168c011038e0bdc168822f1c2600ac2ed80950f1a127677f816706d713147e7846120fd0b46015809502ce093c3c4878105a200ac170804500aa393c03d821b020a398491d434785c2059c78584c508c2038c281852885ef00440e38dbd05ee08bc7098293018a45cc3c6877125e2092421a802b008e35dc3228589068d09268b987890f021e14404878d0ee200ac02a847307f609243e684251c9e01ec0e28b410d5e16f411081090ed609cc24e80b685ef004417b81c6868f130420c42f783a236f4149824905a310d47858dd48493176c02a8473005645cc3c687850f121dc4404878125d6487c03d86ad0b7a042443b8273068e0922008c0110872071c23982d105ee094c018816708ca1c2432f88031036295490042f78bb60bdc0188439018a11cc1fd815d17d601443f5880108a2442420784990d1a12ac1b988251b0220cc950859b102e15ec51b42f7849e01540b382f70b122a62168c1c700220b44018843902ce0dac12987091dbe197a1b5c0310872071c0ae805109b235e2168c03108720b444038783006210e402a836b00f500465e88010891712142b28f25096500462ed8031087201540e380c508e60fec6de815100223b748c8906f0f0a1e2434688090f3e1e0490f87cd093201ec35685bb241a0424410848b105912ce23284bd096643743818f5c98130154435914121010f9e1f387688cdf10dc613422f8cde3582113c0c3044d071e117815d038e30ea2aac55309c6155210ec18b015d071e117841d02ba071c97a821c838f08bc0e38d4119f201546ea8c612089300e0248fb68c6b116c2b284d30c6928760c5913a845f300c21b8407083a05742248a1d1812287411745438c9e150a65cc64f17ed287601b8a1c81071c240414cab8186425a601c1c702ba300c5d48c271812318621a8f8e981346f440c87871e122fd2601c15d18022ea621d802b1e71071e0ae81c71752300c6618d0f0eda3032601c15d1a22303c5e8c037086e2f425d4c1c7080e2ea43374bfb8dfe2c725fbc5710dfe119458e914f0c252ea60e38ba917d605742398bf5029a3e6a5f5c437007a2f4683587ea9753071c0ae8ba918012f2e23283fc9753057401e8407083a112450ec43708e646fc04a8ef30946155c7cc41c7838e35dc0ae8c0f087634448998cc6838f28745a481c6969b1c2486e4b49805e10ec2398b988da712e488f45438dfe18520e3cd41038e28742a18dbd19f212e423092c9029a12e4230802f00aa02643c687891dfe1e04840843523de162470985d30bee1b9496345438972015467c91730f1221d43c687b5005e042c16a86d30a8610d400790e923dd2cbe85b84a8943b071c3358a1d02ba) (ReplayFast.packedGroup 6 0x52c73c453580da120421744c382c604a407144958b724c9a226d1ff10322e643e28429800a39421f2c46f1e85038e25e80e2802f005c03a430b84a216ca184c04f23a10b2e16582cd0802498a171c04b0473056c1b442378bc211947fb415982ba031a0a0c2c9059a05dc0ac8140845f0b5453940d38f860a62025c309060e0bf4185804b05261f4c3e780c701a62d2c5c483ff0be22bf41178f190092011c5ae823905c604e410f87e4845f1f4c06987cf00960a4c0638b890be22bf45a5804d00da2e7c21d9133101a2cb2069c04b05261f4c3e780c701a608bc2f88b4f252a10045bb85350f0e2064214422f80960a4c3e987cf018e0b1c166822f10321e1c04b91311e6e02540a58ae315d600a426080e6845f012c14980d30fa61f3c063822f23fe12548de84911a52155c11b882515de36ec37284c2846f119c226840100da45c478c82610052025479a878d1dfe3c3c2f9926b05360a64343823707ca18bc16482c7143e285c524835305ae21143c1c84f0fb50f9616482c70c6618ec50f8a17149e0d4c4df422f80960a4c3e987cf018e10d4117840100da45c4240842f1e3209842dc8029012a1e34787885f0532381411b863313ea476c0248258846f0f940248b8a845f2e6c21487ce81a71f3c8af878d0f0e3bfc40c80d313fa45c441289ff086a08bc4358ae924622bdc3c184850ba245e2117c0d30f9e012c14989fd22e20bf40e883090472457c3c388190f121e043c68f0f006a2cf411b8aef24620a745ca83c9090a2e8c2b580ab13c2013411749ff81a61f3c025829313fa45c417e81d1061208e48af878710321f4c8de823704b22762412c04b05261f4c3e780c7104a46f45bb49fd80960a4c3e987cf018e17c45c140d3a2be034c3c647cf9626012c13287ce9123206440b87870f223c123e8d165000240823e7c04b05261f4c18483070512279c12c81d104b60d4416389fd140a286c54c872b0f9e280c3ac8755140e282433f832325161f6443986bc8f9f1f3c1a8804b0526279c16489ff058e27f417e855b0fa228041bf8ee51412282c19a8891073d1f463e787d10f0e2b8254cca1b0f9e1f443c3804b05260c24183828905fa0fd45008ae115311f3e3e787910fa21e1c7828b0695c3068404b4a998fa6012c57083c916962a645834ae18fa6012c5e98b1b153311bc89584929437012c14d87d300962d1c5e38b130bae11bc440912b000a0004249819b1ff926fe91482d68fa713643e94429883a46f4184830705fa0c2c2148b9b170610ec2f88af8852f44bc14b47d380962d1c5ba83c1052626fc18382fd07da1f4c3048a2c937f2dd40258b4705260c1c17e83ed078227aa3f5c3c1114d1f9608589be8fa70b2416387cb941e286c1ad8a3087cb2bfc10f8b5e846f2bbc10f8b5280972da40258b4707ca08dc58946779032467440b4237846e016c23783690296025c3c287910fd6027211bc23706d2052c3f282c9059a1f4c9444237846e1e1429ac3690296025a11bc2370cee0c1c18590fd032108de3c8846f05920b341b48f6102960584591814900663c240b4878d0f121e2c04e8eff10ea1eb40268009046e2ddc03a843516ee2dc45cf85d70a6a041484f8b5304ba1f2a29ac5350349123e0e28039091d2a0e40b922c871f059c1c74a378086105233bc2c9059a05221f2cb6900962d1c51b830706160b241668369029605240b4819107ca19dc5418a9916323c242368787103220bc3698b1a953311bc78492890f0a1e44050809d009a08dc13a8afe95072c245c5846f006619e613a85db110119de420867900ea10f478487850f2219dc87e8ae08cef19dc184846f013a013487a4841886e01d23b7d0d70f2519e633b86750cd219e43b7866d17410f9616682c9029205a42f08877090645e4420807507ca21065848b7710823c22137c25104dd28de1648f6108ca0b241668b0508de0da40a5814902d2025c3c28791222a0284591827520fa2cc2420d1270f091fae16482cd0fa705a40a447cb8bda19dc33482c703a20b542ca85b51505198e21e807484df08cc137404b968e2da43e9804b177e4ab433187eb08762e6a331c15d05921f2c420866315ed21063e583ff008e3c64026880d808e0b1c166802b098203940738105029640f23e5cb9b0f960044164913316522cc41418f868f97057457b8ae3101a2bbc0a684690dda157c9c88b0080971f4c5b4815d1082012c4128a3715322f4457b80590f962bf254cc2c9059a485c5ca4a37904a2bac58f913316ed20964128aeb08762dda412c43d1d09012e0ae840105960b340368027009628dc4128a5580da3d1a1c7c709071d209657b8b7f165220945d38251178528de0ae91da90831f4c42047df8f0e3cda3e5c15d101a2bbc3e58469086e1f7c580487788ca41f2420cbbf0592198a412c34d15ed20360ae8aff00222bba3e9c7d316d11fae0ae87e586120c1c17e830b15f11f4e0ae82c9059a3d841b4814902d22cac0a5855b06120c1c17e830b0066024c3c587ad034e042c57c46ed80663bba2f8c061046d13660b08368866b1a2c94e420181c20cd4073412188ca1b64381861480a3071c26c8051024208042f8466ba2be194671e90928be305742f8834d1b9517c661087d300b1080623685d31e1613147e78461086a162424888191dd217c437287a28243)) (q (ReplayFast.packedGroup 6 0x1ac13d80a689e313c421784e096eb019c0998fca832b00ac0ca4b718c6e0a2a5afce4121352d7601b906d21352d6e6de8db516ae36e2563c1e7158d1b7636e87208ef311943bc4b57886e01625aac4871cad2d4e328809683bf115c29441d983be00140ec4b4ba6e2353211fc23f05752d1e0ea803a967b1bdc2fe931e90df12f4437417f82fe0614059465d9f163d840af806f0cb92a0e8da8a8296633a5428940f3898612f40b1857301e61fcc270910e965b0eac1f7438d8ada0e3256dc05515b52cae099903e965312ec86e4b23811e022c03290d8850f0a1c7184ac786664a424f9c20b13e528061d581b3032127fe5008ac713fe2b2a3cbd2a10f2e426a58dd09b0f2e48c258cc21f00752c4e2ca803a95df15dc5774a018e1a28022f7c4610bdd0cd61ad833485970b2c87f401183260042584c47b1c6d278619e89e08be302ec87642db8d220b6a210c037084117762f891a4839317740e4411382c6044a583c2e317652c1623a8fa883a700e40e94b0188ee48ca57ec6dd08bd1eae3d5919095f305bc94445ab808e04a426085aa8f771e4440487ba95ef111476c45398a7236fa577c3e920992bae21b902e95d300dc21b93c695c307143b54adf892245048414adb88d210ec8a64a9987763c42539c47b220d02fe3198e6880df01bc05f842d01fe050a51bc437244d286e0219032941700547fd41f9a6ea07e2504c637140f0edc3914a0393fe2b1a500cac7140227fe39a89fe94031cb456449ff8e762b7a4f9c3b525fd1f361528339274d1ece5478aa70e622aa2208c037201a1042153c2a723050a5e14b9238807700ec6bb4677829a3a7478445ef808602ec0af84c521be0ef61de92c68b0f1bfc7a4403b8f66303c9748cc7007635fc3e68d111f5a35942c385ef02b231c40b7814d0cee48c22f7c7b3181e3eb46b280370f9a34442f789f313fe20643c380931e12052c77c8cc693ff00ec6bf87cd246234424f9c03b1afe1f3468887b3181e3eb46b287091aba054471991908f9b1ecc6078fad1aca00ec6bf85870bde2d6c5ab857302b614b429486e5094612ec25e84af198e27cc3c687890f0e3bfc4018819238a3e8c6418d8526fe360c37f87cc93e73eb48ef8d6490fb2b6c0b184c32526044a3d9c7b30fbe206241ac4bd25911ece01d8d7f0b0e1ecc3e6c0911b0d1ece4f9843d1aca17bc21d8d6d21c6331c21a87b31b0620d46c2847f087a35942f7843b1ada10d42b884b921ca104c009842f0b021f3241ac03b1afe17bc2e992311a2212e420991d90b1235740a98f028f6727cc21e86d31ac91ea61418fdc896b160421744ab84ca38b2221c40125710efe9828612807735dc2218c0f007636142558c71077e20643c38fd1029620d21dfc3bf13e512ae01585db0b0e39fa221c4430f650efe2218d65077e1ea224ecf0f0535110e22191991aed110e6bb80370b0e2e621dfcd77087612cc6b643af9e8e062c7c0806b075e02b20dfc17b235100ee0df803b1ab2110c688814d02a2331c6ae849d1b06192c25583be893b06fc2218d1102a235740a68cc7101605a40a5883518e2161c25a85d71aca12748cf4443837e052c01d8d590ad2110c6ae83df228d110e0a984428967210c00990e4837f06fc6c184b51aca17bc5ad8b57096617a42f380970f0e206443e8d6d1aee27cc21a843b181e12c451b487d8966360c25a8d6510fa35dc4f9c587092121f62f385e90bde2d6c5ab843509624a9a383c013082912d601d8d5900b235dc173834d16a912ce01d8d590bde3fdc7e2801f07fe35b47d38d65108235da0dfc03b1ab2120c2f785e10c9606fc30985891f8a41646b282e720dd06fe25984830bde2d6c5ab81be896717842f7889d1fed110e0ab8cc6807700ec6888293090617bc2218257113a117c84685d10bd2360c25988671b0d12ce6ae872b0dd627e479089f5006e00cc74f8d651f9e331a221c03b1a2215a414984830bde2d6c5ab81651dee14a438486fb0e0e09647ad89f508be18b42f390f3093e153201dc4b518e227cc21a85871aee00ec6c1805da256124201dcd77096a31c42218d6513e610d42418b5b16ae178443e84011ada12cc2b28cc7115e3ef401d855f0ffe103402e8d8690fb17bc22f44b5888635944f984350526120c2f78b5b16ae3c4c063908d003e00648dc80a9101a43642b290c5112a021c45783390346229a221c3ff13e610d424185ef211a3fdc6c185d1088631c443e8261015645c40308d6d181e35dc60484b50972331c2c48fda90fb0ffc2f78483211a360c5ad8b5710fa206440e8ee91e1e39ec97286e51b0e159c04044438bde0ffc7fb85e7211a360c2c389ff2472407c0278d6d0886303a4ffc26513e610d43c987c5220a002c8b28d7693fb1e14132912893e721f440c8787012a3c2401b8cc71e16359243ecd770b0e124c24885570abe361c89f84d71ada0b9c21d8d650f533eb460745878b0e31c42378d768887110c7fa92a48b0f161c6b684691aed161e52a8d7f08d635da108c2110b0e172a1dec16701760ef21cec0ed073a21f20aac2d902aa1ea43ee49e18eb63ada16dc321019a0b6a4e9c6ad0af63f924dfc72d146121ae27d89d2909f4a8c3c9482587fe11847fb480d81560ed405447e588ca1bfc8e647d3805610ec4f947cf809e4a7a3e1c3ad074e1b8a317c787012e) (q (ReplayFast.packedGroup 6 0x117422a87f71d6e1a54309466985fa19a475b4eed8ada0fc2775c45d08aa101422c8f329dc3094c44e495f92be26ba76fc8f30e76240a4afc9ad0e76257a76ec9af1c9f264420f8dca9c0f43647e94d3d88aa13fc28285268f87117419e87c307e131464da89b30e7625825e8c01f08b20a840554ba5933226d439c89b2974724ec39b8944960726dc39889b48023004444e4a37806e21fe132907a86ef11d412341ef804a006400f802324e500460088455004607bc251837683df07bc43f91df0f12200c51b8e1690ff21fc008840508022e8c5d2845d08aa11645818f6710a92c0e0b0801090ff0044202840308022e8c5d28b0b08aa4b1a3f5c459266d1ede02d8b5c80ff45cc79f8e4e802310047018e17002201fc76e8db107fe21046f4407f80fe0ffc6998d3d10fd004603f8d511c2e01fc6e2815100221fac6d84011812e1e14404845d07fe1164200815d10a21edc6e88c2b00224b346f585b91f611ede04b87891006100401b87b7081e01645814851803e11644284b038b1201fc0258e0717a22c0c6284e0788ba101422c8401174a41247034c5188ba101422c904918a13b766e2807f05261faa765c02311b60d8c88089648fd70fcc3f54d3d80fe0ffc2008d3d086e34ca0ebc00f03ad3aae23a8f9a8e0b117422a82530e0901fe00c801f00fe3b6c7658019003e403c0398193010a140427484f5112a22e445688ab23d20cbc0778eaa9db70ffc2008ed9902646e203fc3ff1bd211542008e171c0611a421b807f05e507be1ff8de883c7078c0f780269d6303bc1978eb10d793b161818ee09d7309d48e441cf82a6073a754c4610972480a751d0af02210b3616680c324693a7e7208e8f0c79128600a84d509413a760a98ce49d27365c742c265192139fe358850896ff2dfc63e4aa1954a2aa43998aa09cfb180c2e6c60f13e916162e585cd0b0a1c7c2418642869703941a592789ccb16cc12885ac96bf0c3438c85c8842f019c10b85ca8a7b14f413580011cc90ed65af8f08867f0cfc1da47418dae1a4c3a0870a925f033472b492d86720ac47724857925e1cec496482390ae0252256c0ed072e1f8208ac497022a208c2564e7987520a941fa4e778642032434583631d2539d61bc8ea09ce71d4c3d0411981de0462563c46b10710e161c28ac69cdf0ce415583ee93c31a544f04e6b897214aa730c4471e4d20c68e7809689a31a5c3d042fb8d5e0bec41884d09cbb42e40574e5786424a5a728c0cf01962312722c87322e90b8617086650f41390631e82150c8538fe982915c9c7b118c20a4e378422172c202802699730e541028325215512ae37f84650c9e094465c86190b4e41a4257911e848f099425585d7000a00041238e3f24712ab61328d9495232a445564e2d8d6e4e8a6ddc5e108ca121c8dd8f5b16a9361e3c6915e876b082c1da4d8584aa1852632c70924ea20ac6324ad388de43ba568cad115a61cec56142438972090a6c1c5752501360622285c3248535fe8d0915e9af311ac8a24d6d894635626b2c2651ccd2aae35b86b508550b6606782d895270cfc1a0851095232aac549872d15212aae39a873115552ab65578a950e762ab2673c70918c90d2e1a580e0877b011c23084c507792986198833903f51c1630c86f98df21c147ad405d88de0172174c69f05d1036e06d925289e303dc2784225840a0a5411247f9872a1fe2314c70f1f6618a422785b90a8213245304851854602aa419c5d308de09d444080050002339c882474ba126214442c87911ade395400080948c5f057c7c585f1032112de05d862e81d310ec07442e18e961c8a05ec0bd008a059c17084b701cd20ae84790c88b8b01c42e2842e86cb0d9404a40d381a649a21e3c589078d10a603384451c8d0be62f0864b16890ade214809483e702ac03482b703e6080a078c68301e220ac35e419d833a032c39d87f905f23aa23d0c33d1d6d0ed61da934a85af1a2c1af82d6822f03bc08b42eb8d3249ea080c699066e0baa07dc10101f50b6e34682db0b3b167441987da822b03bc08a44cf81de125c06684cf0f4204526aec6dd1d6a1862185c30b0c2535662c48b609a5b10e490f48158bb611cc40a4d298f224aca692c275006a22023e7ce410f9d348e2b58f2a815306cc0544183890a15a40c1855291273f8c71f901c8ef71e343b88fe28ca3194479b453d84d611ec92f400d88da174c355879104d62c2472a80a1053649ac3668399001a14f43bd8892909b17042bd884d101e1672688c3c30535340e45e8cef8e6a22e2673ce3f23b92eae1718baa99bb09843c891dc998f11bc2554a2180562e6250cca1906a628822a5c54b077203fc392867309c11b0639c86c096c300dc5b04cbb8dc63d6a638c2b11d720fd24efc81313bd31965ca9274981f21c46074c2587520aa41fa4c0f865a1afa604c3ad0e492fc61d6874b07e92fae2ca8dac95bf11bc56f4bd3829a33925e7c45508ba186a41cc43d1a751c4e29d83a50e25158641c8560978f116492c4bc380c2029a5d9c4530a5d2ea67c98dc484270a2485d828a80a70ea41098052974f37dc0088e209743057400b8c8c973f08145e74b9b88f6174c73f4b9588ae14ba078c53f01e12dde35886b30ebd204e0ed8b771026372a5c5c3ff1713180c2d64b7f80ea32325bbc1db184d09ee1d3834e80d7) (ReplayFast.packedGroup 6 0x2bc1ff8de50dce241447888fb057e147427588f711f21abc24b84a9104220a43bb87750b1a0b5a482c0af0cb2236e156889c89df13cc44b80af0022241420283ff0a3e236c27789950e7e269246dc40508061ac42da89950e6e236c4d44905916202bc2da88b911ff0044479c4f30e7622ea279c2a3114d0d2e1ff801900461a5c4c384f311a60d2c76844f3880a0ffc200850709e63b4c76e89768b6b10141ff85b485b702bc20283ff05b623be34a85ac85b7074401280191d2a07ec20283ff08021b247698697135e0b6c28384f31c9e25da16dc9a70af6261c4a182db11a516d634a85b491b72eac585874091832c7c585437b86f6396a424c45d08b21dce1d48772901f0abc1f945498a923a32151c2a306df22741be802306de051a151c8b705460abc44e46f9880a100478142a3815e0a5e12d889c836324144d38b47128502be14b80af04360a8c1ff8019003e10040d8880f07e506c600883ff052e23041d481b117062e1c057821b05461be445d88b70c6e22f439688b9067a21241fa48c185460ffc00f8459015623bc450484987fe006400f8401101f403c76c41b18362203c1ff8de71092323413588a09093007c78c81b187fe2e0c5c38297101e02bc10d82a30752212414583011cda0fd40d88c271632095444e41b18032116479e81b11fd52126151828c8153007c22c80a88b9f101420086330b9d0a5e14b88a6901f0a8c1ff8d948b67081c752429785460ffc14b8d9486170c2c4de873713390c2e39e8731133d0a5e00880af052a203c1dd82a30b660c2c490829718a116662cc89b90e7e2672185c5b307fe00441e18db5015e0a544078e950616212439e88c08617117422a840507fe186430982550615230674a88db1182228a46dc5050686249475b86651411230674a80af04360ffc00c801f118213ec27b808d12da232c03b8c2691830ffc00c802301ca339445580cd112916ce00883c307fe36d4057880f0032008c58185b30d0a3a54424873d0e6225144cf84f70a0a03944c48ed111a9212648d89430c0a09545a389a6901f0a8c00883ff170e2e0c6ca86f9078636d22d9c7350b662472342c9bb0e6226e22d9c73b0e6a26f430489b686830ee414742a79d2609d41338c74847708ec6c583c91a4108ee1e183c51a2908561718b7a815f02bc10a82a706820eec11d43418022314477c8900854f0ffc5c18b871dd508ee480833912c1085615183ff1b2a2e0c5c380110476085437c86091b6a0f0c4864215847608545e782a706374bdc2d942a7802222ec48682418e7622e210ac23b015e08542f680110c0a09041a0833312be0a9c4dc89a712861a142bd831a854f02bc11d860504820d0400882a70b32258c353c73912b5166639d873d13350a9e008823b015e1814120834106660a8c1ff8d95054e101420183c312c624d4396836306b6259c46d89470a3a1a9c74142a7802208ec10a80af0c0a09041a0895f06660a8c1ff8d950bda36d412a803b1aca3234153895d0af624d44b1868b063716644078e44854f0a8c008801f08b21cec39889bb01560a5e31b8656848302bc18d821505460ffc6ca85ed002223fc5e888f3120a23f474a834307861cf42bd868711e2230447d859909ee212447b87751dad08ee0578339113502be10a82a307fe36545c18b87002202bc37c8db5078608ec30488ed121a245c77687cd1d76379c4848621123908ee00882a307fe36545c18b870df236d41e189610546008c74240af842a0a8c1ff8d950022117422a82411dde18643098ba518a20a5c186823b015d0a5e151802307ea06d40d9c1b30285090610a83ff17062e1c151889b1e0a37541538edf052e082c12090771e210a5e1dd83ff0802372c2348d951e3e323402d8aad052d0a9e78282a70c6e0ffc1518d950802372c6ea84691e3e323402d8aad24bd3c7e00f8f1988b202aa153c3ff11363c146ea8215054636545c18b8700222f1c153820b04823c442138d2f0792229a788c26107fe10046e584691b2a323402d925e9e0b0a8c32b4e8587de0eac1d3814891df2ab464640af91fe0ffc00f845907520eb41d588ef120e2f1c05786211d09085620284011da6172c10a88ef07fe0a8c00f8459155a02ac6464f038c62171a736c3011cd93bf6202840113423b4c47e423b83d608ea77cc3411ddd3bde35986d71eb50b5e18e82d69ddb1f3475d8bc69dbf117422c892d0672309432341158642033408a492190ae24825e8cedf120921462248503010d16ce20283ff004a00648c3830b8d2a16ca151cbd106160ffc20082a302ba21442248813121d0a8e1ff86d9113a0a8c4504ee18a0e021a5e8c45d1dda2f4477084591df93bb61ff8b8297a3117422a801106162f4430c8eeb1dc30ffc5c34e65a5ee07d25e8c40507fe3994307869518a23bdc5e8892b0db3379c13a8c8c86173b84008845d07fe1164200864b23761b645c18ef91e063a7c775830b174a31443328c09075a3bb2781c3ff1706116422e864b23763bf620290489df30ffc36c8b8308b2117432591bb0022115420284010602172c3208f331def117422a861905423142185c45d08aa10141ff8f5b0dae0c2c30c46d988b2117432591bb08aa10141ff84011d2a19a4777830106821b142e58f5b0db218f436b830a8db3115420283ff08064c442d986d89ddf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c1608393241512b60cc80af048219d20ccc011080a100c20092f70d2a3a5c282831b1606260c48088cf135613ac7418689064a1ab4103898f12a203bc160839306ae1f843eb8ed71d2a24fa076c23b002202bc076819909ee152c2568b030a020c6c15f44ad815e117422c840109d615248f384ef0d96141428084ad1d2e0c6c32044ad8c3e12b44b988f512d225bc4b589490c621a2424b82c113a625c2256c2410c621674204892711fa2684466898d095a253a2cec92311ee2604464897b129612b614a86ad00ee03bc256454b815e4bdc28082bf09de199436442bf92f226a420489888333004439e80af080a100418589250a960e544c586af03324bdc74a86c91da6265449d8697132e0afc18e897d041210244b68507119603bc3f7419980220f2c1a540ed8476004439e81990696249447280ed07970f2c4ca831b8b3a0c6a256c2c119710f2e2c488fb004a006474a81fb168e24ea076c39500221cf4057840508024bdc74a86c91da6265449d8697132e0afc18e897d0d5a0824204896d0a0e03b446541998cd20662076d16d01da392a0ccc23b002210142018b03125623a427b84eb072a260c4c786af0cfa268c97b8695120214147418325040a0a54467895103320b041ab84ad079519f605784090ceb14044b94669847616b628088a909ee02bc44e88ab081222c42cec60505b51666473840911c513be1dc92aa86ab03bc73b4241934610244c1423b848200420fcce511272032446440af83f2052c11d80af06a90dd6185896712ca1cbc4ad40af84761ac420284030cd208ec34981f9029602bc0118f7c86ab115429684f70a5d0d2e4da873d13310a8e34f8ef68477008c0fc814b028e07e40a582a3015e00441ff8019004613bc2cc8375095208ec28d80e706aa26144a080cf06ba0d2c66b437580220a8c277859903f2052c05780190046258c4b3872d12ca08ec28d893501ce0dd22ccc74119fd13be1518011080a100c74184ef0b3a16644b186a712c916760fc814b08aa1a7429444ef83f2052c27744f3806a2b4a277c023028e15240a144a98d0a1cec39a89bc870f1acc36b8bab1eb50dd600882a303f22eac0a583ff06ea259c399895b0a362564067834b1d96335a1bac6d70d66052c22a80231eb61a741c3852886ab0044202873506aa146c3a086b30dae2eac42a435583f2052c008845507fe14a4254837519ae0f141ae83551966251449985691d190dd60a5802306e912a622a814b0a52008c1a5837586ea0e1e3a2814286eb26240678944869710141ff84031642230211dc69f0db60dd438542258046051a0fcc1f904760d2c0e884f3054602bc008840507fe0e1c2d686650d363144254894113721a1418e82d714121f6c42b87bf044a2f440f58918895302bc1ff8011070e10142d6869b11e50e1e0fc823b069613cc44b82a3015e0044012801903f607f41c384a918a20ab432c44a98e7e0ffc28f838913320ab44108db4870f07e41a58025003207f40fd823b09e6225c0578011070e147c1c4899b0cea0ab412d4387880a10041a5801903f200940fd8ed3047626b44d2857b12821a3c0e884f31372167416b41f98696225c057801107fe009400c8de5070e12a437584ef03f236d2277c40507fe4b8a254c23b015e225c27784f2870f02bc008823b112e13cc1c3834b03ce246c39d891884770d2c0578025003208ec54f82db880a0ffc477423b9d2a004411d84f304361ddc97b834b03a2225c16d873d095108ee33e834b09e6004422a83ff0ea23a5436486550d2e0ab42938573047519f633e8897069602bc20283ff004a006447781f88cfb0d2c74a8655049e02bc32c92f709e6004444b86e706963a5416d873d03a212a649f899913461a3c16b851d09d61f744c1898f104e125c2544655804a006473281fc8697225c1a5865524f2059c0804655869613cc44b80af002222e439d84ef91760e1e008851f070e1a7c75387408697225c15180af00220ffc277834b0caa31446f2867d13722504375891902c2356c0ea88d317a119f647f8655869613cc44b80110a3e19544cc86758e7e26ca32ac01109e60d2c44b851f0e821acc29184ef015e10142018bab1616195439f89410cfa075433a891911a70ab412f467d88aa0ffc6ad83c522a6343232acbab00221d0435986d71eb619f43a1893b1336249432a88fb03aa0a545cf46558e8624945d586b30dae3d6c33e80af080a1004769899704121952410c3c31b29195620284011da6265c18e86bf10e2212c0f4861f12260ab432a47418e82267c39a899a8e831cfc39b89ba8ceb23ec39f8902869713cc44b80af00220d2c28f86930cea1b9c3a086c911f61cdc48347779d822402373c6b1080a100c334c669161519d61a58693112e147c277858909e602bc00883ff0dce19d45a7870b071215e2373c6930d6210141ff840316163d6c3a086db174607546ad8353129a1cdc4aa434b89de1624373894303621a3c279831d112e004420284030eee14744c38905160613ac4c88497095220a43ba891b069634f474188d312a60d4c76b477788aa3b9c29346e78dce004405783ff1bca1bac277889711460ffc0ea81611ab51b9e277868709e6004439e88970dce24fc4cc84eb0a3a263c4c18497095220a43ba916d0a0a233a373c4ef0d0e13cc008873d112e) (ReplayFast.packedGroup 6 0xd7c43d889d11461e940f3833305ca031408840db9d8601dc3a48019003e3b6c04488b9114e22843fc835106c20d7c44e88971146079c06d420b840a116400f80ab04160c8445e41a3914e49cc0d1889485431d3c45e4205840a236c45b4205840a0a8445c42059176081403b889b05261ae433f833b0ec20c94196433b91360a4c20284010c9a171c76d88b300e616ca102c2a1040a22e2150c019003e3b6c770808a840b226c149867f113a0a844508205065b3a940398eda864b10142008205040e228471788b2807300e41c84321876e2dc2185c031241d0bee0b28d8285cf1a0c90642d98d220b620cec36103390b861fd881485b70eec50142ab806e103a14fc72f0e2509be23f8d8084831594764423b8d2639ca112c47f0b8908661d693ac80ef1b9403b41fd80562c120fdc131201502d616280b483ab19cc31a41b5806642fa0d9c4691f3500b601692d0835f11b44174051832601420ccc4770bb1046614f8e1481db09bc7b54077802201dc07680250032007c01188b90e7249ca076c1990a06046445e80ed116e06bc0cc892d07fe006400f84011d35066645b807701da06bc08c80af080a10045d581b306720ac44968ed31cf20fd44dd89b112620eac1d381990d5219fc10488eb12aa06d415f86a5128a0c8c1ce81d4836b0ac419c8c710b4e19620d9c07701da06bc0da889b11521be41d686b3175602bc012801f03f60cec2768c251dca0864149831901ea22e433f84f9036607f456e8c0e83fb3a9421c88ad1132218c45541fb8df222e433f832d03f608140fe8ee507e60cc444a86bf10e61f641a888a3113a395c1be80c9112d07f61499185112907ee33f81fb05260aa44618929040e46120fdc32d0cfe3b941f9833106a207ec48f88c30d7e21cc48487d906fa395c06488d883f73b9418083ad16e1075627c88d480ef02bc0ea84f700ee07e618d850103dd01de0ea84f701da0cf435881af023202bc03b87c307e20c1c1d68f5b0d2a140415f407783aa140403b40e18af223b203bc1d509ee03b408c80af080207e40708a3d057e26244a292f71d2e13ac28289071362264c46a831f00ed07e60d780ed03aa0cf45f886b1015e2eac38284f705b607be45888a9081222aa0eac0ed09a207540f78973035e03b419e8119136e2fc435883ad07e22eac382802503f216d412792f72476195434a84050806008c7418e75028d07e612080ae83df13ec22a852683ab03b40d7811908aa07540f781b1147907be49688a907fe006400f84010a0e3a6a0eac0ed067a10d40f781f906362eac35880ed035e0464057845d057e251434b81d5197507e607681af08aa0eb41f888a306f214b20f7c43501da0cf40d7831b023202bc0f784a308120afc77282af122907be07681af023207bc167843506360cf405780250032100434b82bf1dca24b415781fb11ee15e417341ef8f4203b20d9c205040e24a20d7c0ed036606ba0dac119117906ce0da81b2835f07bc08c840308b210040d7830f060e0eb41d583a703320f444cf895511d6154c34c84e1128a264c1ad8538835f06bc0f7833d07de11540b2852c835f04640fe89b707aa07bc17081fd03de117422a8459080206bc15086411d2e184c0f7840103fa117422c81af0542190474b802505560f7c00c8a9f04b906be1ef81190046247476781f9035e05220fcc3df023207e20fec3df0232008c15781f9035e42cc48e41f9844a3b3c48e40ed81da229a0f7c0ed114e004445c8739004a006400f802324e6004439c81ef029606ce01181b283df07bc0da88968233046445d80110e5a22e20eac331074e0db41f8419988ba0c441d38cba82331c34008823b023206640ea80e189ee0b1c07041d5802204640cc84f7130602bc200893f09d61404282898f12e6233c120832125ee3a5c48089ab00ef01dc20f84ce833326d43978998823311540ea831b023206644bb411986362eac11d870d00221cbc08c899509ee0384282831b127a140427b80190046039427b897f119a03344b7840109d626340fc8efd083e33c20fcc019003e086c0468e8a8233115408c81d58a0206c627d852682330044397823b02320bec0d884d112f906c65d5823b0e1a13dc070850509ee24e400c801f036207440ea891111ee0abc044823c836313dc275897b0032008c072831b080a009420081b111ee0ac47698981083e00ec67881fd03f223740da9270836324e40128019043606c217dc96d09ee25a208cc0110e5e08ec0578409023225b2070c6b108ba006401185050d323d6c37183a706da15fc07082ea823302bc20486870a0a3a5427588c7126e25ac06681191052483208cc0af08121dd43d3892f0232243c1a88193101d08ee38680ed015e00441ba84f712c2256418d850112ba10244ab40ed815e00441dd80ed0e1a1cc41ba84a91606140427b831b12ee261c20489a681db03b445d41b183f62d1a0ccce95134e02bc01280190812261c34b86c903f606c2076c0110e7a08ec076819906160d2c50486650d920f2a0ccc0ed047602bc27b8199095a14042e782bf09d60edc31b8a0923ce1c9c33286cb0dbe14c428286c9072616641cb832511ee2604464897b05f6252a192c40911fa2684466898d129e0bee192820701de107c16082fa872723d44b4896f118e25ac4a48971064a081c34480ef0d5e)) (q (ReplayFast.packedGroup 6 0x13c237881710361e443c0903683f3071c69b40d384ce087c06941ef85860b143b541e9841a3a3a0f3c6a11f1903666c980c718f50356398873514a1000e06c800301a906c623280dd0e121e8a0d1c14d0ab64c5a0d0cf97035d067e50f89cf06b2285a0cec011076608dc74640f180222bf439240e18d8e3e8206fcb191b5100961af802481b70f8c3b440c9a59a221479b40858cfe0212057c6b71cfd02a62de8d2e810b0ca435e888d0da901de182831107dd009634582d723861bba011c26b006e41ea00fc30506220fd200ccd37086e3502008c8b7003e00642d6802311562eac03b869d1dee037c00f8d030021008e251801f015e008c00c80250a0a02140f740258046006401284eb0152021425180df003e02bc00888b1057e102439a89748153007c00c80770806100436b8546810b037c00f801119de01dc34d80c8804b008c25188b7003e00640d1850e8047037c00c850109d2140c011832706522342011c077004a008c34d88b08047037c45b801f002201dc20283ff00461cd45c489a480472eac03b8ef7004626a2012c01900ee009404280cf019a147c45f4085804a006403b808511a2032c28f88e0810b037c00f80110e6a02145d58077118a0a8c46a4085803201dc065851f112d00965d58077004a22e404280e11ded021600f801101be1cd445e402591721a3406f801900ee1afc43987d91d664a6c1ae82e70a3e237a011c8b700ee10145c5401f803201dc3aa88b6803302a445380250032007c0119273010a01dc06d873f0361021603b819d0a4622ac202840300221bf437a819f11460c740428353114a0b2409e8e830cf6226445e86b70d6222b407888b8810b01dc37a86fd0e0202120cec07708aa225c294869d033a004438086f5033e228c1ae8085975602120cfc0770dea1bf4380840508060b1c33d830505d2067c25e81078d62041a0cfc4551df639220cec0db115d038634f88a281bf02a445340db8152229c03b873701930e1c45e4085804a008c00c801f24e601dc202840308b23bdc33d88bd1e4a02146df40a9819201dc1b780a90662037c06d83ee81bf01dc0548eaf033a17c2054c36f00ee02a445580c908aa006422e8405004a007c22c80230a3649cc06f80e106220c1c799829681bf00940118019003e01dc05488ab01be146c93988a303261cac3a388bd010a15840cf40e186de01dc05488ab0d3a032400883ef05fa0cf477b88b90e6622f206fc077015222ac34e819d01920dbc202840301be038433d82fd03410386182831107d9032603b80db0191037e0118f6e819301dc5d581e70d3a3bdc45e81f908b222dc15882af175601dc0f3869d1dee07a40088019033a0094011873311720c6c27f84e5230e153494980e101be225404288a3112e032466241f9915e07a605480770a3622aa0f3c0a91155067e03b801121f61d4c45c419d80ee02a429188aa815302a403b819d0432067c45b41b18d2622e20cfc61f00ee1b5c359840508062eac318867b11661a6c349869f116222e4451884510f245d20cec8bd116e01dc20283ff033a1a6c5c4419d894606740cf88af015e02a410d83ff0032007c200885103dd068e0fc80ae833f004403b8733047622e20cec07701b71d5c45b4085810a067a054c89b015222dc03b82b10eae195a054c89b00ee101420080db17563b4c3ab87511dbe004445c80a903463bda054c8bd178e1ccc76680a9115d036e44d819d109206c419c807708ba101400f845908021d1c72c83f522923b3406d41b188ba101422c840105620a9406d41a380ee1a7c34d840508023b4c10c8ebb0e86187c1a8838106fe245c485890911ae2454191820905b21e0c0f441a1860e0fb2042c5310a6e0214456407780ee006400f8edb010e022c22a9368833f14ec44c419d88ba006400f8459004610047208e370c79045e35886b30ec10446133827518f101de03b88b681b73b4c320407780ee22ea042c403080203fc2704077822e044406d870d00ee115404281b10ec5021606d8111114e0e6408b8085112a0ffc200844900e601dc395820508ba11543ac84e909ea22e445688ab0cfe47a40ce8eb110e2225c06280cd111e228c8b7936324fa187c30d8652822f036c20284011da62eac386845d07fe006400f8459080222cc4548edb0112045c0cf833f0c8e228431081191bcd067e459870d0806007c22c840111321fac27888ad083e14fc6fb411788021adc456841f1739044606d86cd0e1a01dc395840508023b4c5d580250032007c22c802306721d6c3ae81171db6022445988b924e619fc35d8871111e0a7c0888899114227cc19f88ad0a9a14dc5e0411780ee1d743ad833901b61b34395840508023b4c5d5820507fe009400c801f004611240428073116622e49398895065e1b04438887b111e1e9414f8111113222841d589f3115a14dc08b839f0326067c45283ed06e2225a088c6210745036e03b82a1041601dc10280db117a1d243a68ec30222021445380770e560ffc0128019003e008c20088a9117249cc45083290cfe066c0d083951daa1af444c8897078221c43f6813d06922292042c3ff08020212088c0250032007c01181a2810b021422440db841622f403b83ff08021d243a68ec301b611240428073004a006400f80231172229c93988a1112a0ca43fc86c106a2) (ReplayFast.packedGroup 6 0x5e424482c505d217ec13b42bf80f606cc15f903919c9086630f8400836702e430f807b083a06cc2d4840305e610140a9814d1b1a078c10c8657021d101603d8f1d086a486a179c2f300f5100e669807b03660bce78e8435017211a422641b3883a06cc2018153029a078c179931b1b690bce20e814d03c6119423484370f720bca201cae919c906ce201803301261e1c40c87850f2202e40d9846505c601ec020841d170e365473891ff191a10d41ce81e3034248c46f48ddd223e0cec24284af20d20b12201c1b319c910060ae839b08023aac01980930f0a1e4436c8e4288033394755839a81733eb405c429f82ba100205cc0b902ba0a7c200c8411bc90a7e03d82c9053e100415f8de6880301ec119840107fe0dfa200c07b0bc209443259275083a0ebc0f183d182a2053466d429f853e0f440ae82bf19210f467558de6853f01ec119841d053e0ffc1e881e287ff12f42c843d183260dfa14fc07b04a21784325927508ca0e6c755805b083a0ebc0f18ce5076a0a7a1d7c25104660104076900f060a418a1cdc15d174210dc64640b99f5a2ba46f28ae900f6010420e84651bce36541c38c8d0736078c98d8db502660ebc6728163058221bc05c87e6875f054c815439b870e323402d82371bba0ed49748ce487234a84711437f8bc21194172801086cf04948f5435d86e237921a5c32903cb0fcc516410f8e12361207ec4c7219102f605e8f7b021e4d4a07ac3bd01b900462f0846502be3e2c05d82c5064217c40c880fd01ea0d9c8f5801103ca4404984432f8a2e0cba19ecf1d09ea40a2192c487264508c67898f5f0c9a0fac2bb81310f5208c478342f58e3a12c2163c4650c920dfa160c5730226130c25e86ff0e060b7c75b850c84f300548fb42498bca0b12110c5db266908662ba8bca83a7119417a40e999964ba460a40c98266286a03dc07b23be01ec3c3827880f701ec01d40b78fea37a205ac325032101ee20e81d303c601ec3e980b5006a3eb425c80b71892447c1ea8c4c816f12e47d68461006a11a48af90210f1a1e143c384351dfe1e4440c841302064454417858906ba05a462690930fea0d2a05ac0350fa6309c02d809b08d20fec9748ce5029a3c241da90950f0a37740b487911c8602d46f28465063a1b6205acf090f0e20643c488750f1a3bfc6ee8785029a2e145c0882f016a37a43fa8de680f7074c074807b043202dc21d8035278d02de230833d038e0c841a5407b81d2074c10c841d03c600d47d684b900f632b462481c71106389c6828283008e0e4470f855b04922b6a03dc0e903a6086420e81e3006a11a41fd915f0f1a1e143c487871dfe1dc44048781103207142eb934923361e7c13082c107360b1c21d805511060324828919500f61dac35682070442126c05b42c788d210740f1882f09723eb423080e9067a31340e390c106961b941c885f706ba16248fe92a0843310742348c8d02ba204c2dd41d3a55200d49e380e9083a10d440992e91fda2ed4672923d1b6a0b540a9815b138d03be10d821881d311a416380e901de36bc01d81d301d22d2460c41d39f5a03a46ca40b5a36a424c9bf86cf0b1a164c1d780b503a50ebe24c8b2e81d300ec8af878d0ee249a401d80e901de0d2a15bc7870f8a0ada0f7c033173103be1d78469083a03bc01d8d95191a00d4074848703de078c1e88ddd21de157c9c88de887a3156c87741ef9ea2309a077c3af007611847d683d118fa306407783211b5903be02a843b16d600d430f846907f6457c3c687850f120324828877110121e041038221232a01ec07781ee87a33eb4230846901d20cf41e8832118910f468af878d097200d45cc843523de16249a043af80760ebc1e88d94875f00ec02d841d1f5a0ebc1e88c191b5a10ec1ff82371b510ffe3cb83f0875f3eb401d846922be1e1c40c83af1f2a30621f8d2a903c50fbe2ac8ad287ab157c56943d1a076457a1e5c25f13e90ebe2348246874715646c9439f8f2a099424e439da57a32321cccf85201d09e640c827881731fcc05c4397824a4ed495d424d890609321cacc6b23d6320210ec48504390e4e326888880a70074031805303e909362f482c48387070c1264391890e12e423090dd104a179c86a91fb002608721c3c46506410dfe2f0903086fb145433043798abe290a1bac855223d0dc60638cac8413082441f8e990b7d0dbe37f8b7717ed0ca61948db1078a36321b6c48505890d766218fad1bb90d6625c90c08697312c7d68de6867f157c2ad8e24867b2f8c7d68c8c86771c0c5944333851218fa105c55b148507be0f7820a86630a0c151432f8bbe1142196c01522490ca61e08e10853f0c746ee41e3853e34da008c01103c50c960089006841f004410740fb802203ea190c01116a90c76008908c846f004411b41e58022079218dc01125290c1e008925685fb004459c42f1802245a2174c01114bd0b9e00890a885cb00447fb42d9802218b2162c01108bd078600881e0804f0044013429f853e0b12164c4471e390b1e21b8d3a858b2ba469742c3878628b20ffd23d03fd0afe21b801685633d2437a88550a510a7e7d6829f18010abe24283ae805f00bc5cc42a38d6a43320fcc1f91a9d0a8611384b90b461bec297429f9a6e0a5e21d802b278d08661e1829c841b40e401d420b838a175c1789348840b))) (q (q (ReplayFast.packedGroup 6 0x1041f68f59264112a65168a4b0e6a293a24eca4d14961cec516449b957e2ae41ad8ac888ab089422a44998eca1da438c8f76892f11446de44899bd210f462640d594a603544df8a2e88d306e459681c088bf28e43968a3c850f0624143445d8d6e16c21d1c3a31b6111666ee85591bd10d7e72082890c850d5e3e58a1906ae0d7c506445188a2307215ecc4d0cc637a20f6c2510b4e07b475082bc88ab4bfc84e8f6488a310f46da443b80da14d4274843287e3061438f8550805f00bc00888771bdd00be017803a81af05bc0a882e4805f035c008802f10ee30c2076c6051d5100be43b846501ae0044017843510263c2c67882371bee0c8464c804f076a0fc2017c02f01d910de3698e02805f11ac01740ed90ee0044076442589921502211c6330155035e1c380d6883f086c42940d790ee035a202c79104ca4722200c4451ec90ff62b881fa87ab019c57b439f807e009a1cec16f0ced0be62af855b1bf9035e0088def05f2035c00881e3193200ec6ce8265006a457c1ea87851c061e448e4816902de3ab217cc0111bde035c0088c9905f200ec00881e31b72054404b878d0f161ed43d692e9046e33c46fb848f02de0b942c482c71c050dfe132889081af21dc0088def0022035c7d68dcb002215cc5e5803719320e747018ad30ab203b611b8df680330b540a9801881af3eb401d864b0bc22d14008803506fe21f46dc801719e202540e280d705aa03b21bfc0111b950d1e747863e858311ac2378c9680a708cc02080531c0d0766384824283af11940d9c15b200503b686d878c81af10d47f640b184aa4c3200cc1d701ad00460ec864b0bc22d14008802103b202c45d5864b08ca404c54285a70dee36ec6504011846e016c01081d90162421c076846520261624008857d003234ac6e983b519c1006602d84750042107401b906f212a00640b78e0a81db076412890871756008420e84650ae6404c076881302b6454c0d9904709461ffc9138b7c81db03b409983af0d6e0b02058c1d90c9617845a280b085cb157497640b18bc2119419082e50042076432580b106fe0d1c650437f829615f43e38f610be206c41a784c526090d1e010834706fe1e1404c8fd1006a0c742f78c0c86ff016c010837e868f016c01083470f0a0dfe3c88d412136382a0cec4170826005429191008163119419080211b7a040c0ce815301621e141bf40b180b600841fd8791222a05a47c591a9063a330c0588ae0833b00840ce878501320d1c2d5831c833b016c0ad90750bc21194162846703b2192c3c88809222a390c0b482610446067431f85b9084a4aa420e8b2b10250dfe95491df0042457c6b04347a3be026401a8d60863b00d40198cc285db119417686a50e0614ba106c169068a088a0ecc20d068e07640108fad063a3752192c4650c2635b4293431d946e040a106c32503b208340108fad1ba908361a38021070e0dfc106838700421edc650420d870e0d1c0108465063a08321cec2570fc90dfe51b8c6685d3119438492cb1ada184a106ca37193d07660108da3004230ec1ce820d03a2119420e85e1043e08f44ec82e505d201540ec805508ca00846a08cf91c160ed41bf41d9897211947858fdb086a16243078f310efe1e1c3d88fd103b2052c1678e6b0a06038a1cec20d00420e748218c3a873b4aa4200437f86423282106c021041a30ea089c5730226130c09484bd0dfe2cc2106c021073a083401d8d410eda0dfc67c439d841a15cc1cf8387080e1074224843908ca008430f8a35073a10148f883fd1b79101621c80210f0a1e24401922705561eec6504403964e2c9433d420d841a10060108dd4873f15cc25e8666873b008467c435d80ea37521a3c0211b450bce1cf9238804f02ec01342d185a236f2174c44913bd0b46194939f1a2d0a5e61d8b191b45040e0108ca080f70c347478ebe80430a5c081802118c201ea166c83318950afe26282d285434a846224021a432008213bc5a9021d008603d810304ee025c010814b00923c2c26282d08043040c01092a909b909de04b80952262000413b8103068e01ea13bc469237a205c4048423099200845728ae30296040c03d84610541040e08182770876486214fc5e510a909de79b810283e746ec0f9410395d2040a0dfc059189106ce404861d0b721e4488a81691c8609842f0864b20c218fc80d88110d661b5c16681428207008461340b988c2131406e40219f5a008205bd0351e1100860d980b900f608cc2f6841d020602dc0a5802116b605441ff81e28043093c0104103817206cc5ab841d04ee02dc0df81031d3a2d6a0dfc0b7017206cc5ab81be816f06cc03d8469083a02dc0f18e531061040e0d9805b00f608cc56782611ca6459205bc277017206cc5ab815d08d2025c3c287870f2220647219115020620bc36c8169016e377213bc39b036508666ca80c718f906ce9748fad0432365405c8469048e06ca10ccaeb036506fe20e8bd303c506ce03d804108d210740df8435086e06cc5c18b8719ca32340f1803300c243bc2ad8ddd090a3d320dfc4691a7607bc67241b3886a10dc1ce40b99f5a06cc14f8fad036636b40d981bf017247fc40b87911ce20d720dfc4371bc906ce97480b900f606cc15f9039083a01ec30f825102ba08cc23280410432052c0a681e3201e006c7c28143037e) (ReplayFast.packedGroup 6 0x2ad2161c66d1ac50b066c9866d18f50a561468a64839b004439582e300ee073413cc4650e1e1564395857315aa3ad464d423b856e20620e6c46b0ab235fc6b48c73033f00dc56941258f9e3cda075c0eb1c161cac5d5807701d6004498d819f03661c3c2328125039a0d7421a8112839b36f467c815b05aa054c1768a668367004470a419f8e562eac03b803a81d700443958bab00ee03ac0b18e210cda32a20b1c5590ae6290a075c0eb191637846b181558ef6457a075c0eb1bcd049636e87211d6a0efa075c70f01d504862ed82751fc604563e4862681d7293c39593970e423ad49468665093a1b2415d40cf847a0a5c4f24087954a2aa43968aa680ef01dc11d81b300820b245ba831480ef06cc020823b0022045475a8087019e049437b87090e06058c3f980770cf648d40e68121072e146c3ce8a6108d101de03b84a8819f0a5408a81b3010e004475a82791d5e03ac0c982c10a36147c4e78a4b142e291c51f819f0d020c8c0678154852b173408a4279822a06cc04380111d6a12a2043c2791d82021a13cc0410c1e4bdc3fb8e9505e506ce11d81150e1206cc0b18573098604a416f846883670454384823b00220a344fa860f036636c46e282791d5e03ac0ad819e84f30a541c28ebd106e2a2a0d9c0111d6a0ccc384846509523b0474a827903650a066ed8e1d0cda329a11dc251207208ec1408e7d022908ee08a83210476004475a82c2866708ec1614321822a0044128832100223ad42b98aa085030a0415e8e1686433b0458887f6852b2794516829514090c566d88e030042329c51b8dda85e73e0c9d442d98042380a163c7270e420bfc3328eb6858715cc160ca4314961ccc5274285a23a0a1205ec4d901790a962b8836e85472c646254167871e059a144c33f16e509f623e8d2283cf1adc0f3423788ca161a042c735010908a618d8426842f120421d42118c9a0e820f9c465067507c623b862883d71abc9c041e997562cf20b3c16718c9045e88e939481830c342c240b18bae208a017c315005d014e1608ded08f23252017c31105120a8a012c0c109bd00460088877022e009437f802f2072004443b8117004a08a4017870900a6121c0f8823707e607cc05886090a1a01841cc87cd015502c643b8011022e0094029823703e600bc11481f101621432029c237002221dc08b80250e121bdc2328229047600bc604805320260fcc0f486091c0627dc2b989fb0e6627c20f4c01110ee045c012870904521194017805320260fcc37b8c090bc2185c70180eb03d20d7c23381eb1cde0eac11141eb808207ac21a82c683d70eec0458d9d1932013417941e99c06141c1634053802221dc08b80250dee08a460487090c0607ac0298e6d042d014e0088877022e009437b82291812180c017870903d20b0c02983ff075d02c624385e10ee646ec21380b083e7183419041f1890e17843258251050607ca029c02f04660104128864b0452004443b8117004a16240f58e5906f607d4108863f00a62de48f081f083d307a4152863e845309f401784652026004443b8117004a1c2416c86091c0608a46dc42d9802221dc13e802f08ca404c08b80250e12380c6dc8d9d078627aa043c0411d2a1fdc8568343010d0b1e6f78df71b960b0453a42c38a0e13c213ec8770022045c73e802484530b0c6ce42179d1e0cca0f8cb7917262e5c59f80370f81045e1718b9081630fcc05883f4804b08dc01240d583c634d2012c0d5058e08a406a864910ee184401281eb0642045a0f5c30d075a0ea41a34117805e08a4128825504fa009406a85a1022e1e3c32483ed0036019410b8289216618fa08bc0d5005e08a413e81eb004a010432483d907d215dc0998b771fd500960088877045200bc12a8db903e2035432481d10bda045c1ab8ecf0eca1d842808024822f03543248117045200bc0f5827d008210d4045808f1646019403184990e3214143b0427d81aa0b1c01788770a0e08a412a80110b1216a40f88db9089228ec5088dcb06c641ba114c7e501ab0e1c06a41379b3215646cd40d5805e04dc12a827d002221dc70180d507e60456232822881ab09f409b850f00e611942f08011005e21dc16c861304aa36746dc83c3145628c406a8a290e721cbc5178a331d2a3a341ab40d58786119408a8a230a02035208ac3c314621a1c23280d51d2a13dc28284eb141e28944e08a270812045216cc2550b4e07c430281eb1c06367429482d9145a0f240f182d08a532ea41e1851515923a343978aca85b3380c16c857315a10b6675b857306020bfc53c8ac305120a54559413788ca004443b85e10c36380c09b916313c20b6429441378bc2004443b8465005e186c70185a722c6143c09b80d585b203521ccc041073114a64fb89f90e5a27ea09bc04125ee3adc8c3813720bd14561e1849a8a1f004443b802f207214366f78c311bee2b1c6e540259476284451e8a230d9a1cc40124507886a3c74409445f88be28ea13ec02f08ca2a12029c02f04a209f40294503902613c207dc0fb09c113c603a8dca89df11141fe435f8ee60d7a274c067088a3a1a19cc47f00ce11742228225257d047e23f806708ba089408f808c81630ce405844c788fe089455584c6884711fc03684230a6913462448e16899f292c527872d1499131e84e9113063112b60208b7487db)) (q (ReplayFast.packedGroup 6 0x8ec75a80a5003e118c0b1870907e612a42e680cc814b156400880a50e1e03ac00f872b1f5a0cf40088a4f0e4e4e5c946823e814b11ac2ac801f0022085c19e80a48477004400f846b0ab21cac5218279047615642358a4304f2133a13dcaa70e5a2a9213cc4b908c6140420a80290a5e09160a5931681d71cac075423ba72e1272066c4f70a02104a052c021092620643c38095226200d466487111ae1007e05280cd00ee004400f8e0f1a7e36840f2c3c901af099c15b8f44803f029403b872b01ae0d2c0f2846d019a029406b84650abe01dc0258709003e4b2c5e5816104aa128c98084bb09ee0c4483486130b122d846bf8d6283cb033405280d700ee012c39580111bc236ac5e283c903c9079e0a88120814b033470580cd01ae02946df8151019a035c00880a51b7e079c0908e2083cf0f142af8de102a206bc0d0881f00661ebc671939d25dd02965d5870904a62d146a592cb047620442f285e303ce1ad4052842b00422e5a11dcbab04a609e2090c0370341035e03b8d49019b091409084650476157406b80770e560044174870f04fe36f41f98329064203343958acb0e4e409436e833a819b36f40a8872b06520fcc232801105da033439390250dba3ad413d40cd8e560fcc535815f0a3e147466789ff1582141417580cd14b50bb600882ec8643119439580111aba2a5213fc70925962f2c27b831109b209fa188c72b060a0c4435983f513fd007e5e592cb0e5613dc26c870908ca00446ae8279003e27fa066c0cd15750bb656286dd1d6a0c92174c0111b4e0f245dc8bb70e5607960f2827fa596453c174427988ca1c24965816124ea185498086a120d1048611d80d700ee09140908dbd078a1574008827f04f2071c0ae803702a202643c587ad25de06b40b48f8b110e33b40858c2c827b2a54531857f0a3e04f45438aaf06b62a3213cc0d70476091403b812104f236f2163c4c90b7210c213cc279194109fe1e2855d02a209e4652815d187e46443c587ad25de06b40b4810b1f1633f2090c27f1756352c5a285e50bc604840e392cb014a079c42a9209172509fe0908d4b168a178c2f282530e121194650827f029605346739301097a1a84201427f82de11dc01b80930f0a1e448484121968a178c2f28bab00222ee4090424581ae375211dc07701ae35020f8c81d102e217c3f481f0839b00446a740d7848a035a08bc70f0441035e03b80d7052600440e683c904fe012c08b823b2461045e010846508d615646e78b8d1afe12049188d6910321e1c7848ce902be045c41582c484ff15643958011148628b476283f3272e280438484cf149e275c275853f148107362358559058e07340f1855904fe34c2163c46b0ab207346318d3104d62244916427f82ce48b213dc2ff0c2644341e2849a842f156452140d788d615640e680d682cf1204036870f08d6156417640d781ae11ac2ac801102ce365c38780210926363c40b806d09020b1a0b3c46b0ab201dc395801102ba09ec38781c70642124c40c88170f0e1fa47848167042e01b4240831504fe2c0210bcdb322e630820b3c1c708ca00441298d5d15aa085c5bc816719bd0c86387846b0ab2078c036848109260bb640b82c7862a2c043f4827f84c216e479491b3086509ee6988b8d185200ac98b8151029a36dc674825302cd035e2358559039a01dc13d870f0ab21cac00880d718ea3454521816f04fd035e387846508d6156403b872b058e0bb42498819102e207c3c387910f5e3c2406b8c8118ae05449ce82e481af4acc06b8c1b25d2335a176c46b0022124c40c878722be343412882ec858f1c3c232872b0022094c176427b8ab200441228d3119222c6c0008ad284f3035c0a887aa8243215496540eb95aa4e5c75a82c715a101de0758e0b00ee20ec008884727564c6c19080eb002a05dc13c802104f611b4090803710723ce46218435257909ee4438dfa84f31cac1d9931b1b7e056c2328cd102a629c42b98c9b14da1bdc39b827b14d1048601091571bc2372422682b700da120421a885b271503ae090832304f21c3c3958011263636f41e180ea86773ad417f8515221a184a075c29304ce03ac9468acb1cda0a4c13393a1156d0cce15b885a86470c8c13c8da2864701dc98d832188ca3dd218ac48100da156423b870f103a205c580885f0fd216e47d98433089e1092179c4452789085e58085b9042d09e6008827902410606393928d03022f0a176cd5d155108360ae8d94824306cc090807700224c6c10642c388d615646bf420d88d6156410682458ab211ac0e64215886a4f0a106cdb70786124c40c881d0f0e3c3c79b9131053a30a420f8ce8839b00dc8774121836601dc00881cd024236ba0e6c021261e373a090c46b0ab201dc0ae80111896045621e8ef280ef073403b80111c1e327c3368dd281d72adc9cb8ab080ef0734075820d0e1e11dc122812100ee04442ed811524d101de395866d161e01dc6364121841a11dc38781cd0e560854644807702423582122c0eb039a31e4106866d1b2108360e680eb0e5600445db8da7194a01dc23c8d7b22be1e143c8878d0ee207141328245041a0282160c28d14090736075872b05c601dc0e680111c420b041618c6f05bf457c3c6877124d10b0e236872b002209ac161915f1afe1e347878d1105362ea439e8709051a) (q (ReplayFast.packedGroup 6 0x1e443558e71171e015a11cc26b0472054c14a423980e608e417d8e7125d233b217dc26b0f261e547748f0f26fe0d8414d42dd95662ac452c8563064e20f48c087fb1c710b6670c8df306ee329211cca6d0472295a16bc1b320f243f443382639b62386c6fa8377194d08ee0ab81b284733a8c2b1422d88de1c5a0e0c26b08f6176c15b88810f2607020d9cfad045a06cc222802700224f140088de91c5619b465841b3845a0b640d9422d82ea009a105c0211b95072e2bb87788367009c70b81758aee04fe23286ff1935047e033840080bb11841ac402780ba00346d88027023e04fa0b8c0c71b2904fe2b8820b1a35047e7a7800d064236c207cc45305f5033e0108d9c81631ad4218403d808208b2013cda3001b033c01e8de500ba033c01e800d01f202c40b8811f02ea45c4443806d13ea00840938f4f009611ac12c813f278a46c421a81cb173200a40158033004e2fba09fc187027e432a0b8c46b1a6605c4615413f85ba285c30f81d102c227d41a888b50e020f74526838b145a0b5c345813f0fae1dd40f0884b1116279437886cd0baa145c52787e30c763bfc52488450be505d6010846b03c630840b8c55b0675047e7a7846b13ea096408f855b048e318a058c0f900ba11ac006803d019e05c47a780b1185600ac0ba40b188d600840588c210056204c5cc402f8aea00ba0bac489173105c607c803d019e01747a7846b0642091c649416d9e1e217c3c88056816301b48ec80db090221aa017d1d901b613fc0b6400d836603e402e803d019e3d3c017800d08d6124c40c87c51dd21e1c1a890ef000a001c8d68e7b065e02c48cd86870de2098c8e08348824f44745bc411f82e205841ad400d809611ac2ad8d331676078c28c8445062232cc69891310066174c3c687851e423c3c42f800d18c602ce29a85b906c900be7a780f9004206cc01e80cf005e34e41908dd0805f3d3c0d980f900ba00f4067846b06ce049c0b28175047200bc898824718ad00be010830900821e343c38f0f1032124421a802f054e08ec14c402f808200bc059811e8613091c643419f81660ce20b8c46b0926205c3c888190f0e43bc89880011966426c62b40bd817605c405e40f9819e00f46ea40b5816a3e2a01ec0f906e20d1c07c803d00ba11ac6248089887a0c2201ec0f906e201741a380f9160e00f40cf8041064a019c22283d5011234146a682b1820a08d62ad839c833f38a4192804109d208d40cf866d1c4d067e2228575026638b4033826f1eca131c26a83d9056100f61a3805d01f2033c1fb8b07007a291c5a5855b033d00f601e8e2885632db4277403d864a019c2ba846b179200ec01e915f17321e343c284351e1e1e4409983631c4e0c447b2822504be0d2c26d84091e362a74277815b0a420ac21b1ca7302d20d521afc0c717c50bae0108c9881f30d1c06380f900ba0bac235803721de156c63440f985d60d1c02e80c701f211ac41c8be285d70d741a340f985d603e41a3435582b646a40dd8a99065903e6020802101f22dd4701422d845a13a207cc15b047201040108b7513ea2e7407c410181b61c048ec8165032604cc25e84e507ee2c4c0808a5d159a2b5c537835515790d7601b8cc686b70d6c7c54347868e384a1adc5f125ce47aa05ac04502be17c405a42b180ce15c4137847f08ba0ac21abc0451e290d2e1fb825f154508b6116857502b605d40598f1b02f23b1a1a3c0c71942021402e4103820632520e0c0011ca903e6099857715de06e40e083d91f423fac0f080f901650bae06782ea81f7144c288849f01f50d0e2408f50867b43bc40c8329800e442a192c0211bfd033e7d680cf2552008402e846b064a0ca40f18c3705f20cee01590ee8653017406792a9064a11ac1948c070ab643bc01490e4865311ac01590ef0ab63542192c32503c6156c9b0432593ea19bc12f84b923ad0c862ba816507c6036c82991d885a708f44ec40cfa552033a075c23d13c9036e2ba870101b5033e0758fad0cde033a075cfad08c2385c6a08def187600ac79b80550f1212e42b8878101d60b4c67c40eb8216420403c84351f1e0a5a06fc08518b5014e0298246810b11e4123405d9b52387c06f808500ba382a06fc0df1c1600843378df681bf021411e8c4301be2792042ce1f1c1600840428df701d6010422292bd04f103ae7058021064237dc22283f71c1600846fb80851c4637745df803b0aee2c4c27e8aa31c4203ac12f86e507c607ea190ce0b0642387a191c37f238d0c860108df70bba09e202ecddd1886031c21e805d19510bb61758ddc810b387c705808505d90c46222870109de0f741e984c685db37740638037198e32a2175cb132771021670580211f5a02141758e211bee32a4621853d08823e3c58c42eb9bee0ba6220917104ff3aa47348534810b382c0428279995208fe2378246810b382c7d6802100963c4c2438e231bee310c220806d22e2221c79b842f24122034130878d0c764bfc77f8f0f149e1b1c73d829b010a292a11dc21b09d1081e2b88f2c80af174c135847b0e9614f472a8b091ce229cc9358625040e170402b83a50f31085e08589c2836709644fa40eb806e3d4c04a40cd8bae39ec1328e5f1e41029606680a503661c3c075855d1a82058e954801e81d700443958eb51489033600f84b91639029610b80110e56) (ReplayFast.packedGroup 6 0x1ed46c48d0b091e05846e04147888209fa079c14703220bac010820d1c02008407990391bfd083601088071c0106462598147828e0bac077804f25522c6c0f14147975606445d58ea9028e32bc2c48650828f20cc9548e210882439400984b9094200547c78ea91f8611840a385891e6e1e343c287b50f224acc65e8d13091e349a0f8c14d262d07be25c90e508823aa42b984a1015d02c635b80b0832307bc23081f1097243942208ea9002a004c250814782c24b1c0a181470762064418b80ff1616160421841f182ca12e487284411d52090c2b9820c83df07bc7e192a9045607c20f7c16d005612e47e190e508823aa425080af0aae15cc98b81ef162a3172107c4c5036102be25c8463015e4584873420d815e3efc00984b5065507c66a68e1f15f232b20f7c02b15a506ee2c48e4c81c34b0407041b782ce06ba0d9c441278903e623780f8830b008461a40c9804230c2038c0c900e1060e148820e830330440bdc5db1a4905e64198bda81f70d3c37082c480e3110423e884309ae15b47f98aab00e217243388ec90a9a06143918e8922963c8a079c893007501ae1ef8177036e01ac8a58ef500364b12070cf811d9e060a03cc1930376041403c83cf14d1032624180c908822aaa064c441044a11fc2b684d71fe60fc42e1914b05ea142a032cdcb26323772031c3b30291010e9258dca807f1e143c8901d191900f6011804316ea008c01f80e91756111c09985771c5a010c0648afb00ca018c7aa817b02f2038407d4023807a03cc0c080f302b2008a079c0f30047008c6ca40f381e6008c6d18021095a36720bfd021173203e62368c7e81e7008c01d80f322be00443c68dad17d64d02079cc7d0cda36ba01ec03d0046033a01ecda3004703cc07c8d3920f2008c01e82150042049c6e4822908d611346e740f9807e03a42ba817f01e612b401180111bca00f401080f8807b3754011c03f01d215d40798023007a05fe09f8652807b019c01f80e9175611fc22e803c82eb1e4c251840a82db11ac116411184ce32ba079c111068605b40ba817f01e631ac16f8c9081e705b40ba80f302ff00446f2823f191905d66ea816d82da00fc07481750ca505b60bf8111007e004412c803b006e02543c2879108fe00440b6837121fa111427982651c3e490c8e486310c6614ec53e417f822205fc063818180220bca0bfc17f1c2a19b4650417f802235dc709816d8b2a4d046c341118046082c6ea4023807e03a42ba8023027e031a011c0370046008464c866d198e0c94029c0111c01008e011801100a5040e16a815301a100663da8875003104060108cf081e707046f340db8ab2036a077c0211bed03a632c80110cad03363c6816d0f09015e077878c80a7384c0668dee807f3eb401f805700a601da06fc03302a6398a011c1031baa37bc0118e14807f3eb401f40cd86ee3282046c2a7058100fe04680cd007e015c39580df041a31d206fc07308de00846c790fd0746124c40c8787226203a2066c08d007e086401b80570042367487e83ef1b510236046803f00ae037c02080cd0042373487e844509d2377c9e1821b08d615646478493103a03be787925a81bf023401f8057019a359c0108dcd21fa0b0c6ef40cd807e023402b8371064a43f401b8ad30ab2387a046c133007e0084066808d06a2015c06f80ef03a203cc87e84452786322c6bc8033072a315a079c72b16f2321c83c82291b92060497d8dce81df00846e590fd01de0b2c17680291af103be63582c31915037e11f803e81b707c424940cd807e056402b80371af2033487e8278819b008411f8c98811b00fc04683cb00822dd4105408d807e015c11c804102b200848ef878d1e1e023464c8c8501de13a2046c35d007f368c01f85730266056c8338ca0807f384c01f90fd010a382a01fc03f00a715b4099817b02b606e201fc03f00a633ec019887f1be1014e01f80cd0dca014c1bb8dc680a702340ad85730a56128c04d8133226246fc3c68785086a3c3c3c8835502d24454029408d8136037c67b403f80ae1cac01f813301e5015e02b81b301b600440808db10222010c0109079026643f41648447193a38240468d72822341e487e8021002238246e8866d1939040602b802102020b5c0d941018366015c06d82e30202111c2318043082e167c71e856f026638b425887150de61d7c3b286c707b23e8450d4101836643f4080408d84d6457c733878504361e44046804d1ca9040602b802101b600440d9907904760404088848d190d044623781ef004233d483c8c590cda337a080c1b300ae008406d801120f2098c0e08c9881b70b647d680570366044402b81b320f243f414a8057004206cc87e907901b603e6643846f0611036e0d9856d02660b741f181311502476406d80f902ca040494184fb0d8e1c6c020817f236d0b7602b8021036643f483c844b048e326214ac02105290b660d9805700420b5e87e8d9c852b08fc64e428188de4252131c1191b9d08e6589834a822300845e6405780ae06cc83c81111f5a0044140411188ca1bfc7a040579b460b5c0d9856d21fa04cc83c8531032601cc02b8351051a098c16c83e302220b7202bc1b321fa41e470a8057194637c40118fad1bad015e0d9907921fa36f470a856d026614c40c9844b1942174c11c814b012e1e343c28f0f10be))))) (q (q (q (ReplayFast.packedGroup 6 0x33a06cc0d9107103ce00a808301de031c018843d02fd03be0418015036a020c00880ef027a008400a80f31b3603e40f1855b022903e600880211b3e04f4018843d0ae604fc6d88137041a32d40a584a3256903ce041801101de04f400a8031087a03cc07c911f094632d207cd17104c2004409e8031087a36c407c8289022903e6008813d030232d468c84a303ce4b2c6c640f3810600440778015080e15cc09f81731b6103be00880210106005421e815701de347c6cf848d1b62157c07980f918fe065490040f380222dbc5d5809c81df055c2328083002a10f45d58205042a11f407980ef058a09242f181bb021a159c88f8f2510a906ee62a848d029a06ea10ac021087a078c10a8c7681e700440794215891a04360ca81af1b6103ce23281130482043425e80f281df00c421e8b35166e317c44980ee840b11b404181570042005421e8373040a078c666848d029a1bb42af8db0840b00445d58190837704846d8415788ca00440108083002a10f42b492fd1b1a055c0dd8cd51b3e12340a992d30946149c37b811322b209020ddc56908ca005421e8af3103247fa0dac031087a00440bf40d988de11ac06c41738cae007a09ec46d08d636aa08dc64f0dfe150c2b8861916ee149c2c1829e810704f400a8031087a2eac0b9801108ca06d4102802101061ff40dd82f9240220643c38801081a103c251858923223c240a581510236037466c41bb80221ff40dd4083840a06d4008821901060cfc10a8114810710f411681b703ce06bc6df881904a6020a116c031087a08b440c8390845b1e1c4009191081a103c0a581510946162408d8dc4843300440dd846d042b11ac7104205836a081400887fd10710816008930f1a9e080e0188f0c837710f43bc8557022906d62328011087a1214162848d0aca07cc0ea8f2520d1064688e809c82e7005409e8173032210f41a68e1f08d64f2a0c8c191069a0c920c8c34d261e35320c0c31523fd05ce00a802102e60d346ff417394aa04f20b2c4d7143904f6331801481e70d0486e40ef840a47fa064c1c52032477a00ac0c9002a3062064c0c9002a3652064c0150192033c0088dad1e6e1e3477f81bb1d51039679b878710321e3477f8f0b1f9e10d42c48e348193032400a82e9019d032600a8c7d0042367402784b31b522c6c9548d1a8087013498c4015802a309c00a8043019102be1a28f70813f20cc5ef4043802a010c92592a917c619bc0088fc308fe118422090e509723aa40098589085e170c86a8c0117ea2ccc01d83b5001600e49638c1c810331245fa8c4d183a175c0da4043802a010c1748be280872eac00a846f0086110487284b91d523e3c0098029094202c404080af0b4a167c873855705fa1bdc1228bb28103060462740798bb609c2021c015059900fe2ad84f2805f12cc6234025909e027a00ac03f00420054021802e802b00fc0178283004200445d580790102078c0128461097200546fc846b0ab60684679810b029a19dc3768169086a1c1c7184025975600fc01780790102078c243802b002200540d080ef08d6156c0128f8f086a3bc2012c0211e6e1e34678803b0ee2042c32f89ec802b118414184870aca00540c58f8710ca03ea00ac461049a121c2b28f25104a179c7a584b921ba0a0c5858701161a0e041c484d3004a005400d854d08364cc417890d504060ad2040c283090e0044036911d08823ca4217922f044a0a1c14280e501e6118425c8ea91f1e162486a8fd922f20204860852f258e18ac31c814b0322370412e82db04f604f2079c011088248bc243846109723aa47c7858921aa45e429785d102963c047e840e5808e130485380bb01e6106407286a30b5d01e60088164805f008401f82151b9600446f28c8d005e11bc69782191f3e4a240a68793096e3392017c0210a0632342b9804f08de00ac79b87850f122e045c287910f020f947cf8169048237741f78173057a19341f5815b1f163394017807902a636d210ac021007e4aa410a81e3193208b40108f370f0a34a46fb422d88de00842b28f4b02963f44944878702d220643fa882f1c05085625c92a908823aa42598fc31f1e162410a8f370f0e20643c687b518d232a462e803b08d6123c4178c8523ae32c210ac21500223cdc3c287911a9a4acc70f4215a0963cda0b2cfa70026118425c857323f608542f485e703be149c0b290d50d3608c43854215890e45e20d0c4c508c2057c1de908a81e71304394403f975603cc01f80211b96379c987821508ca12040108127005634bc17b82c50bc6179483488550e06447c5ca814b034237a204ec4650902027210acd2f00a2379204ec249058a178c2b284d710aa447c8ad403f81e600fc646809d004234bc10a8dcb08ca08649448151029a36d441a8ce4843305a40b782411bb902760108c911b9e34c4237804f04320274115c7df0f2508660b4816f04823782089c56524a100fe0798de701e608646468573179615cc01f8fd1029608ac21a849702263a72115c04f08da00ac8ff8adf102e04143c890a103710866646821590663792080c3ef1bd503ce079821500424aa410c8e0103c60084015822b020205340d08436845711b40158bab09163c2c21a80211bee08a62ad8ef08433078c0108e01004201446ff421585d203ca106c46d262d06460a58fd10f1a) (ReplayFast.packedGroup 6 0x48c45cc8e0303c610d48ec8f8f23de097c6dc823d163200ec832822e812312e423084850aca43747a591790dca052c2e88f16811b010c00a80830bda0232044d2311bb901960368043002a008414980830bda4c64032802708da059c04840838042020c6188021010637fc00880210106380404f80ab1e3a10d404440ab802200840418e0100860054069803a813f020c02180150042027c6af80111b9e11b42838a20813f004401080d31b9d020e055809f010603bc33782e30106027c07780d9002203ac6098c4722be1e1c40c8011246207bc60240eb85c6020c04f80ef00860054149801101d609ac1468a0501da279a075c0ef002203640b68bd917c235fc2ad81ef17ad036600880eb01b23c7421a808901e503660088043002a03640218015002203ac149828d08fa2f8c1358a0513ce17fc82c40f3808600541918be681d7010c075801481df010c00a801101d72f740e08c2881b32f9c60982a31ac902fe249922d08de2f9a055c0831891027e0418c490022010c00a80d90022010c00a8c29013b0ccc04e408d8cde03aa041c043002a0234041809f1959020e021801505260234008828d0106110478e8b19047a276c1328110811b020c337808300da02340218015090203bc2208ea90a6a02fc05540ef8526096458c823d14ed03ae149825916320b4a06fc043002a036614981b2811b010c00a8293010600440d9408380860054041808d191e027e13280d8811b010c00a82930106004414682a7113e037c046846d056e070482e881910b6027c645408d80860054041801105260234153828d08fa279c2ff860b0589037e14982a719220366027822b23b9020e02180831bc9027623680df0899020e02180111bce010c00a808908da10d404185348113010c0798014810716e4015836481030a4c58c80ea8087010c041835d013a02046244083813a020407780438042020406c8043013a04f2040c083010211bc0444081813a020c0408293018e00c421e813a8103020c149809d022a031c01080811932159414984d7195e31a489f8cb101d20de208ac43d0062020c04e8293018e045409b813b973211ac6544129897a04a41ab887c826f15cc018843d071a2e648df8f350896128c3744115813a020c1498370813f0884299922c8103027404f8293018e0084101808108da00dc08a85d31732025487784350f1a1e14787885f0f221aac09b826b019a29cc14d819b15cd04de2368bdf17ae157c2ad8be917c209f47ea8ff2822b027404f8293018e080c3368be4813f00841018081013a03640218c3303c6014404f410d82be02ec02285f11fbe080478a930706310206040810d0cda0274077c29306bd02ce0a68120813b027401080b31861037e21a84950a6902ce008809d1896010c236809d006e1b0c21a80b301dd02861e180de813b020c0108011013a0434700409d8106045409b82e3223a004404e883908d6028209bc10d01050456086843d006240840088cae821b10f4079c46d089902860088e208087020402180d9010600545d580f3021a00dc08a8075086a3004050847f1886156c5f181610cba2fd40a683ef139a15c462640a1814200dc09b855b0276081c0f88bf4827700dc09d8c5307de2f9a09dc55b006e132a09bcc4517c220cc6234115a23a00dc0868c01022a10d49048c4308d613540bc922f161604dc6269135105d04de1f0864d07f9045601b8059188a11ac114410d802200dc6008c430ab64b2c25e8bf51896053410640f38102010c06c8083002a2eac08984d70aca05cc0799151021a01d4203843509a23fcc600855f0c62290a086c06d263206fa079c1730aca0594120811307721acc2b284d708fa01d421a913d1fe63a240b0806f0036004c1ed8e911526060c28482b30946093c5b0803b0b2a3122050c46f08d62f82040c04301b2020c00a931b01e5010e01080d9010600540218011027a010c008810d01b2020c00a8407027e0454600847f0022054403a9191086a1e143c5878717c61e443d6881908de055c32e8c430102156c0b7909b0c9a15c497789d5014204dc02689cd0776098412e813b03c20aea0abc82f16b2313208ac06d05060874600806d002205448c887871032045421a92311665045602c82a0808700840418c31021a036404180431802055c60f8115010636fc086801502fe2f6c0b78eb90f261e443c38817232206bc0a582371b8905fe2328dbf0ab611b42038481060e2fb426e84510dd9055e5d580150106036408680431802055c0bc8af517c505e662580511891055e600815702a246443c3881901de48c462341579802312c2328481058a17942f1911d03ce215458b4043821a036404180151756055c0218c1f02e604566e0805102f1010e0ab811517c609040b4803702a201d4021828082e7119422185e308fa044c17b81f30d660bf208ac1570042064408a415794aa2f5c3368c04827f1144266413d9866076c02c4115989201640288114826f02840d4826107760ae208ac43522ce30d2086c0d90106005407984651eea2f8c0088af481e701f462440ef8cda2f8a06ccc190107005404180ef01e6101c06c40f38aca020c0798db1021a03a4521855f1a350436041801501de031c1c68021006210f48108c7681f3194c01340f381060054077840701b203cc8a8808309ae)) (q (ReplayFast.packedGroup 6 0x3400880291b9e2e3487e8de100260402014c87d005e1084237867880332ed450581d6802700bc0038023001a0b8c008864f17ee0fac0be8e3f05dd003e0e6800d8032010c009800721fa003c0068e1f005248c2021c00d0649004e0078007052600f4025400f801a36b40078007001a010a007c00f1e121e1c40c8007002643f400692311c3d010e9748d048027004c006800702b2484c03a40198026001c0ac800d1959003e003801302b200340218075001e00646a6403981b6001a00cce53000d003e00680191a99000e16a803700060344204800f00710066009800702b2010c03a8435001a00bc01d8fed07ee485410d83d51a0a2ed421a80371b8207fc8f882d5142a1e343c484090031012e0068d4c80870034003803d1a39004e006802f1bc90036021800d000e0564009804b00ce022487e8445213e04b462e80831e110226003804b008600340ac8013007643f48af80839c6632a2025c021001a001c0ac80131931010e003800d008605640098c68808700bc003807d0045003601780430042004c0418127000e0184149803d00960224020806f0902111421684db001a0a1c0cf400d8156001c03790fd0112023401780430042004c041812700c20a4c3298de1001a48c46bc881900661e1c0548ce881130234003802f00de43f40578089005e001c8af92e9198102be046800700de43f401780891e1102ae00380430026020c046806f21fa0a4c017861f0ca600340db8ddc811b023402140838042001c149803d005e321c63190fd07aa322c041860118ad02a60038041005e3cec05e8db680cb00bc6464043805e001c021815d02e1010e0178c8d002711bc12380070086019c0328013007a346c04bd0fd088a0f546d4909f0562334a009c0650086025c057800700ce016421a807d213e3d9407b8225175600dc23780a90162004c04a8787103220bc24980070ab602ac71140af800e019411980431536001c5d5804300ca025c01b807d00b210d40548067213e04144198d0721fa08d471040a9800e019c84f80b10466010487e81231a9220cc6a7847f1eca089419c826f085e462c27683ef1aa219341eb8b5f0ecd025e00380650466010c05780971536001c033802f088a427c0828ce5032600bc054839d1bb902be0328043005e34bc54b800680cb010c0328007007a00ec68d915f0f0e43f440c92311b51023e0178d9480cb010c0478059086a11bc03e8037000e2eac0398b130076457c3c38819015e20bc8af878d0ee21ed477f80370bae03241368064815f19ac00380670162353c08f822521fa136c6a483ef1aa202ae32683d7023e1354137926709dd023e04b802f011e00ec8af80898f0e2064044408f9756010c237808f22be1e1c40c84930086001c0338097005e2eac22280b1015200bc0038fed08b23f040be408f805e001c5a88d0d02661114505808f013f056c7e08142812f001c87e8043819e010c0038233012e01bc02c807d03c610d401080071bee05bc2ad8b5d009a3a0484f8cf1020a19da04bc0431756001c1198041004211bc04b81e300de00dc02c843523c219b42eb8095110238043c38261103220bc701864d072603045914043804200bc0218d551b1e3b544344043812e078c0108043013e2c4c726409f805e372a04bc021005e01f46e540918c460b1c2a2408d800e00bc149803d1a5d020e017846b08de322a038c21d02c2062c057814480df00bc10540658bee071471d919b03ba0c7c3de8334808711bc42c8eff1ade20748cf8097032e124a017cfad000d00a640b816f080900560bd803a802743f4003c00700860194613400780ca0084618800708d601942598c42800f01940108c31000e020c2f6844108fe118487284b91d523e3c0098029085e43bc2e1855721aa149a003c08d00860054010808300ca001c5768af1030a2f7c066826b22be1f446308c0a800f020c00390e51d5200a41e34007800e019402180150526020c2f68aff005e3014038806e805f001c032855b005d0236048846d011902460468091013e052c7e3409f810620c45a984350b124892048c0070aae0084041806501be2ff42ad8c2f08c212e40488f4b0052052c20a8435106102360328043002a008461a80070526020c2f692ad00df311c2ac80f8800f0194003806f08da11ac6a992ad188d01be003808300ca43bc6bf849300de00cc40c881d089e1e1c7748f0f10be17cc2fa80970b121a1c0a580ab011a0984010806522e2300c6054007808600540418065017e206440b87871dd21e448988095012e000400380d915062f9c237809e81b3052c22780ab1caa0dac5ea40ab86d62fe204fc08300ca02fc40c878706520252046c043002a00840418299109a3812037c083067a124a032c043004202346e58043002a019479b87850f2200ac0468c8d170e2e0c8108ad307ca09ac4e884350aae379c0b4822508fe027c054845902b601bc9de409f80863cdc3c2879100ca023464689d102d20902032c0650106010c00a802b011a0a4c2f6809f1bba11ac6bc8b99004e10d4211409f813e019602180150106023414985ed0ca6379c015808d00ca3ce204fc48122e24e0c31d8112811b020c02180150056027c0468021198e326204fc08d008600540108083052617b40158f370f0e206407284b919e202446fb846b1af2) (ReplayFast.packedGroup 6 0x34b42c58208801705c40028031009e002c04a878706ee014c5d5812f0122023c23c81250ae605a40ad8223028206e40de83a7086a04d4263400b8016023c03e809c8017013c0974005812e037c0b8800b000a00f404780531e121e143c88e4304ca0272002c09b00ea002c90a807d011e014c04d8075242a015c2b284831e121e143c891e1175644540b4854f10ca1fd45dd808d029a00dc2eb8fb5000a162407a8b1280af014c02d812e800f0fdc003823d13c5002e04b80df02ae002c1fb8057162609a202bc00b013601d40b8807d011e11fc22292430b722c4c20e8f09029a1e342088eff0f6a1dc425284a700764b542eb81c50392466c2fb86d102f2166c0914041844a19342b883d724ce07ea005c19d012e002c077812121fa0214075400b801600f487e8131025a049c09d8f0908f205bc4fe400b8082019c222808b0436002c02b91de8017047c0338445213e139c08284d508fe01048b5826f21fa00dc22e8b69017a0034054814d1e120ed40b787890f16002c00488750f5a03c485280d1034a0d4c0ba419d8852025a078cb0b260501ee74f807b01e103f616280fd0361066e1e082931ee504be1da809081eb04bc0ba40b5898a118407a402f816a070c7b04025912600ba002c1510dd63c5a000c47b04ea2e6c0028001004905560aa803a832f05fc04c4195a4d200ba0a0c02b1f490206039808080d7050403540a58a6202920c8c461057d0616230819c8207181c0f44003839e16dc0014035806a040a003c007052d060e003831c8303001c168417f800e15f20bec0071c3105ee0038e1482f3001c5d64175800e36f20b9c0071a8905c60038cf882db001c5de4167800e2ee20b2c0071685055e0038e12827f001c61e413d800e37c209dc0071c1904de0038e1a8263001c6a1412d800e33ea093c0071b49048e003843e8243001c6c8411b800e369a08ac00716c904460038b628203001c5b340f9800e34fa07bc007187103ce0038c2281df001c6eb40ed800e371a075c0071ba503960038dda81bf001c6ea40db800e34aa06cc00719c1033e0038cf6819b001c67e40c1800e2fca05fc007196d02f60038cce8167001c6ec40b1800e383a057c007187d02ae0038e1c8153001c6d040a3800e351a04ec0071b45025e0038c3a8123001c705408f800e3502046c0071c2d02260038bae8107001c6f94079800e37b203bc00719d901be0038c2c80cb001c6b54053800e37ba026c0071b31012e0038b928087001c6fa403f800e2ffa01cc007182d00be0038d748053001c6ab4023800e35f2010c007181900760038d0e8033001c6614015800e35ea009c0071941003e0038c78801b001c01e8d16800f004c0068011000e003c657815d007a353c0108e01005e379c8ef878721fa20649188e2080270064009809d002a00dc0098021000e0a4c01e846d03c600746fb855b262e05349748cf0803b004c0108b9d000e0a4c01e81e3001a119400c801505c612142458249058a00e42f183748033005401b80130042001c149803d08da003c6348c9907aa43f462e81a319510056009800f005e323404e806e802711b40068011000e004c01b801500c2057401e8d1b0042367487e8445090236a4922855b073e07c466940158026003c0178c7d16fe10d400a800f000e00bc1cd8c9921fa32a401b846d18d2156c97481f118b90056006800702660062009c00700260574047401380ca003e003802307aa004c003802300ce111484f810521fa003c00e800d0022388411a8d06801f001c00a8293007a00740074015803a00340088daf001a119400a8023000e004c0338445213e04b408290fd003a0b8c008825102360cfc710839d1a0d008e010801d0051005600e8013000e005403384451c8e00340088023000d0056010801d001a00440178dcf1b3e00540f14023807a347a00ec1c1004600740108013000e367403380968047008c006801304a2001c119801d00420b8c232811b007e146454d80770242380a01fc023013601d421a800d05c6119400982510236001c00e80210072019c87e909f020a00fc09081af029a2074680885f00f100fe68482351c4500e667880b31c05008e00e8021001a0b8c232801304a2046c029800708de124c40c881d102e1e1c42f87e91e124ba400e802100a611bc017800719be33ac03390fd088a012c671401d803a008c0e08d1a804700740f18013000e019c22280b121fa11bc00682e3095635246a882750071007600e800d005e001c011801304a208cc010804105c621b45ba8435201e2de48e3804d1f56205c66e82b2803b00dc006802f000e008c009825104660104237886d086a403c2fc9298802b004c006800704660944020900f1f0a169c2c4801d03ea21b421a804d08de11942b983ff176a3a840f682b30f36180c13081690a4e05d40514013802a001c009803b008643f40068011007e3882021c043002b11bc00a4077a5d20f42025c16f0e1e012a029c02f000e156c2af8dd121fa378a025c1f70121004e01d801308de0034008817b1a9d010e010802980a60032009c02f000e008c010809b001a00445da887d008600a401d801300ea38046e18d071c5610d487e82d500ee07fc7f682ad13d1004e2b9802f000e008c00680110c9e0fac0e58131002643f408c4043805e001c43e84210042))) (q (q (ReplayFast.packedGroup 6 0x15c403b808f0026055c000806d1756014402c817b086a0a1c263407780ba037c03e8077026201d406a4077800215c4045807d02ba025c042812d00ea01da045c4bd079902163b6805280fb2eac327911f054a08dc25184b90b12052c20880de80eb00040ae865b012d01c60008303061e061c72e404f80020c343ea804f042101be0fc803100cf01440bd40638002012c0e3833102cd018602581c702cd00c6018800080b70abc000401b8292006c97c404f8bce172a026ca8f14f60ea477193a0808f09dc00f4007800e000201ec78d10be088201cc72b01d229da01bc15302a232fa011c723031e008a010c021007900d624280008053121412440198032034c0664023876e02b2010c15d0001004e36383e6801b00e404b800100c20574009802102ea0034242818b043a008c01480df02b200d47bc8555179613d42b5832d00c500d60c5848500c24be42aa402982ba12140308e610aaa4be47bc402389f2139c50e400d812e000401a804d0072025c00984a3004205d402780df006e003404a91bf0f1a1e2c21a8f0f0ee21eb402392e902c201f411b8023019a02ac0a683c9265a0a740b4821b065a050a006c00102ba046c0068028809f3eb404b404d812e000401a8097004205d400984af04aa0b24000831b02ba05845e582370aca03a400f810f24ea05b48694039812e0004008803582b2013a010c09700420004009805b007200d41e080d700260004008804d097612bc21a8f1d01be119418d816720d20b142408118809b004c026801309460544969404ba23a012a02dc159009900e6000815d00520f040098039009b12e406f40398002057401481590022035c00a40358002057404e402182a2025c000815d25d23eb406f81590022008416a80cd205a02f2010c1d106a2095c01080130976284a010c0af205a00e2001c10b0006073c8228789001221d401a40139f5a0004009804d004200040ae8fad0242056488f80671b6100860008fad02ba0134090815908ca04045d58485223e0084162404d9f5a000402d80b302b21194037804d169a05d2026c06f00023eb402d80b302b201340558061036208740668261014101be000815d00b63eb40598159009a02ac033c0e9003d016e026808d03ca099c2ed804d1f5a00040ae803d01b6056423282b701ae216c0c08fb30e12437407c40238bb6099c0f2802301920392026cfad0002057401e911f02b2036c05980d70782475c0ba40138022056406f400f83160242000c00100250036965800d0ee21e3425c91df0241003600081c50bb6003c030800d2596128c5e5835125e601c41a28f61017a138c02684b902410136000814d001e04441fc841125a63c242c78597086a1e146b79209009a045405481c516824bcc170819904e60df201fc12d00ee00440e380cc806703e402880b0805f178c2f285fd10c1009618b83050272041a010c1d5006500161d98144800300940028021000215940e9402580ea055a010d2e9000b00140b84001800a0004067802100de026c01784bd00ce01140124001804200049ce8124800300bc010802b00de001405f92b30f261e1c01f8001025900fe00291df01b212e49658196805f01bc00292a9025219b406c4021800a030403780210b5619b4079402180de176c13a8005018203dc04d803f02de44b4851879300421f14017403383e641a2002c00502f600cc02d407d979613e4965405b80b6023a019c66d00fa09d401980b701d900ce042807d01e6053401990fd01d6409c896408580b6022c047407d810a01f404f82c9012d027e0aa8085000a3eb40574085810a1e4c3e2807d000a016c25c9029011605cc7f1801c81171dbc042c005203a05ea03ec00500b601d40be81311e121e143c8807d203a04fa03ec131000a05f413a912d1c862f3409d4075800201ba02dc00502f609d4037805b0002055a037c00502f5016e008817b002e11ec7a187930f0e15cc02d80df23e22f2c0ba405b83b212e40ba9029039e00ea00bc017012e013e7d680de802f025c01e804f086a005a027c57302663fb45058e2d1756027a023c195016100c60be81c70279002e5d380f8800f452400d80e0800b0014954808f000e002c0028bab006205d40a88483000a11842b284b30972437412680dd1e4a32ac17385a30d36060c8f78099086a1e143c48fbd0f0201bc1c18076806315940b08f4a8017002c00284c1008e026c033400b811e0244003800b018200ac83692b2801705bc23c814d200a025a003cfad000b002c06f803101360014027805b0176004401b84bd02be3d841b4834500fa10d403a8007008a3dec08680e702ea059408082cf02a20f043f8407d82be17c41b48f8b097a11fc55582250cba11548538113031a0cdc07140679e2a0474317404f8022013c029815706ee027202dd2e90009013e06f8005013601d49748812806300440ab400b82520012003cb13000d001600880df02ae05c4002800b090600c42b6807d00b60e3402940318a62013c30f808f00621594822810b029a3c240298ec9086a1e2c5ac811302d23fcc3d6808d034e18e43188443034a1cf45268525139d016e21c837710d2045408881fd0f0e20047de9191244e1df4065830a80af16240a68fb4806310e423a803102160e0c870877f0efa05ac40087911012103c2068e43234e) (ReplayFast.packedGroup 6 0x2eac017846500560b1400c84b909460024003823702960052003c001175600bc23282c5003212e423380370022005c296814b1fa2006c07580e501661c3c003401b80022eac0178465058a002400c84a3002e14b40a580131fa21e24401878d10be00ac233803700223fbc03c8083022e010a00bc001002e006401b80110e12182475a852302ea27bc4f889fb138a14dc0a980548033006400040178002005c00cd11f0059005e2328001175600bc1628009006e12bc2708033061e0c4c07f803e802b3f443c4880301be3fbc029400d802e0082003c03d0025000600f808d0022001c0098001008a012c0068267003a0062000c011003e001c0098465002a05cc00683c9029a042c7e8878b0f5a06b40d285570aba05a4058805f0052000200ac01b000e009400a800c804b001c047401d800e007c008801b0e12119412a8047009a29ec01483bb140e1eca00ac01304ce004400a80d3140a27d4012804104aa00d410b801c800f007c046800702c5006e00d801f8ae22fec25184b901be2eac6ac82a48037007c0c9801302ea0f0400d8a2c806f0044001401f803e15cc047401f803e119464d808e803f1bfc046817500260f0c516801f014a1bfc00d80070121007e37f851f003e371400a85730036016401b89c8803f1bdc37f80110aca1c8428d8573003e016481480130036015c006800b1632277202bc01b00b203e40b9932b0145003e1c4800e804b0c0417f8024806b01cc09c400b80e6002a00cc015003100c6018807a805f115c0174001806a000201fc057007d017e01a855280b700540b84055802a033a025c0150199011600a80be80773e3c0404021801a023a00ac01500a6005402580090042057c1b480548043013c7e180de802b004c0228021011e0034062801501be3c2c21a803b043e01fc1de81748077011401d4015801a00ac1fd804f0872017c8218011002a11cc03087850f1220243c088031a5a46541858fef055615ec084868d00b5018679b800c80b720b40cc81ea808b0114008804f016a037a022c05b01be477c010805b01be023c006804500561e243c0880306163fbc08284a31e29016e010808f001a3f3c84280238b1205ec328815680433e742d580df0042025c00990430075000e001805a8003008c000404b80960002026c003009901761b680008073000c01c402980520002013c003004d0166001818080af000c1094051a7220002027c0010006031a020c00321ed00fe0538000806701a40004031890e0002016c00301d10096001828a8037000c1f9401380060272007c00304b5002e001823c80131204000400584b2000e000800502ea004c0ae80970056000c004808f02a2024c3c587ad001600040b4808d05ca003a005c0011ebe000a004cbb10001000e000800515b2000400d815d012e00ac005800502ea037c0bf8025102607e40188059007e024c837876d0006042c82287890b120194004878110ea09440d5802c804b019c02b8001004a120423282c5009e001400581750026062c0c491e5003e03ec02881030bfe29fc74a8a90804b004c046401b80022eac7c58177009e006c02080330902015200dc0011f1605dc027818b02d2057404b802b000a05d45d5801b09020154012808f02a22014172405588ca03f200dc00102be002c7c58177000a05d40ae8449102607e40a889ca80174aa4002800b0172017402a808e8017000402e8461000a05d4009815d012e17b4008820f03f2010401f83c502fe042c8b9878b0f5a06b40d285570aba05a425c85270016006c25f405d80020014009815d1f860174046808f012e05c40008175029e042c1e2801122e61e2c3d681a502d2051c794405d80260234000801300da0184141821d08c2120416285e9050e1c945d580050002118424082c50bd201b4143911d21ca3aa417b844100923e446418535098e0974362862b010d015e4438000800b00040028bb100020014008815d00ba023c02b81a100c5015e02e800500220156000815d012e014c0ab817100aa01d482280df086a12e402b91ee80c7037c409805902ad0176000924b000b000402e8177000a019a030c001090243947549179009217aa002c00100ba05dc0b08005002647940ae846517961c249658645097213d427b80df2412076c22f804080bb00040ae880b00c2116c240805d03f2018c2f68253259604ac01f84b90b12053406f881320dd018e037800080c300040b08c40800b00040098485031615940028552803700040c583b300360a3a02ec001011201aa020c0010026010405540338002004c05180330155014600082a922e1013e03080008083071c021403380a204da012c001006604ea009c0010ae2004c0bb815b1fd1004e000857102ba010406f84b903220094000804101be004c37e86f51756013c22082f71d52446429a404f800201f4037800102ba025c015804101be15c47a5814b08c2004c37e870100fa2eac243864d009e45e407d85d110ba089c06184c9029202643c687851dfe202402986e500ba11c48ca8157086a17dc2c4818480bb003c0004041811e01dc031804080630004018805100ea020a020c001080e01f45d5815d02ae017402c8487050610d44098071245e0bdc020407780fa193402e401380fa004c3268067811e0176000806702ad004e03e805d01be)) (q (ReplayFast.packedGroup 2 0xc395802d000a00ec54484410b1200c42e8815700b6092c0474009a552001a002c0010006003458c800b000a00e2001c0072552000c0474007800e037a001c00701be12e42308013000202340018571004e149c00087010eae066c0ba400380a2000a003c04f0003000400385710059001e044800d0002) (q (ReplayFast.packedGroup 1 0xc00280df009212e4011841a8007000c3958001009e037c23084b9001201742b290dd03be00b400789f4801300340048001009e037c25c84610026) (ReplayFast.packedGroup 0 0x13000e11840068001009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30993 : (runProg 6 (evenMask 217) (s30993,get4 s30993 0) p30993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h38 h46 h52 h56 h72 h77 h85 h104 h108 h110 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s30993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6789 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2788,(R (R Z7792 u52 52) u116 116),Z2788,Z2788⟩⟩,⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1183,(R Z5432 u22 22),Z1183,Z1183⟩,⟨(R u101 Z1997 101),Z7118,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z558 91),(R Z4300 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z6026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨Z1542,(R (R Z6553 u52 52) u116 116),Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z7558,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z4847 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1786,Z6839,Z1786,Z1786⟩,⟨Z2824,(R (R Z7844 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3996 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1229,(R (R Z5490 u22 22) u56 56),Z1229,Z1229⟩,⟨(R Z2112 u109 109),(R (R (R Z7148 u52 52) u104 104) u116 116),(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z598 108),Z4380,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1397 27),Z6196,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2372 110),Z7434,(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3258⟩,⟨⟨Z793,Z4676,Z793,Z793⟩,⟨(R u27 Z1570 27),Z6594,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,(R Z7662 u104 104),Z2574,Z2574⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u116 116),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1846 108),(R Z6862 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2855⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5724,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),Z7205,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4460,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1429 91),(R Z6317 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2403,Z2403⟩,Z3291⟩,⟨⟨(R Z829 u72 72),(R (R Z4740 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,(R (R Z6676 u52 52) u116 116),Z1620,Z1620⟩,⟨(R Z2618 u52 52),(R (R Z7727 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z5099 u22 22),Z1148,Z1148⟩,⟨(R u110 (R u101 Z1936 101) 110),Z7071,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u57 Z2929 57)⟩,⟨⟨Z507,Z4180,Z507,Z507⟩,⟨Z1350,Z5958,Z1350,Z1350⟩,⟨Z2222,(R Z7249 u104 104),Z2222,Z2222⟩,(R u121 Z3149 121)⟩,⟨⟨(R u110 (R u77 Z707 77) 110),(R Z4540 u56 56),(R u110 (R u77 Z707 77) 110),(R u110 (R u77 Z707 77) 110)⟩,⟨Z1516,Z6449,Z1516,Z1516⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7523 u104 104),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3312⟩,⟨⟨Z910,(R (R Z4792 u8 8) u72 72),Z910,Z910⟩,⟨Z1647,Z6743,Z1647,Z1647⟩,⟨(R u101 Z2729 101),Z7761,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4824 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z6796,Z1726,Z1726⟩,⟨Z2794,Z7796,Z2794,Z2794⟩⟩,⟨⟨(R Z189 u72 72),Z3876,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1195 u85 85),(R Z5443 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2009 u104 104),(R Z7129 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2952 57)⟩,⟨⟨Z570,(R Z4316 u22 22),Z570,Z570⟩,⟨(R u91 Z1384 91),Z6130,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2270 108),(R (R Z7289 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u77 Z764 77),Z4620,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1546,Z6558,Z1546,Z1546⟩,⟨Z2541,Z7565,Z2541,Z2541⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R Z1014 u52 52),(R (R Z4852 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,Z6846,Z1799,Z1799⟩,⟨(R Z2831 u56 56),(R (R Z7850 u52 52) u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4012 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1236,(R (R Z5505 u22 22) u56 56),Z1236,Z1236⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7163 u52 52) u116 116),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z604 108),Z4404,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1401 27),Z6214,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2377 u109 109) 110),Z7444,(R u110 (R Z2377 u109 109) 110),(R u110 (R Z2377 u109 109) 110)⟩,Z3263⟩,⟨⟨(R Z801 u8 8),Z4692,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,(R (R Z7678 u52 52) u116 116),Z2586,Z2586⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6878 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2887⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5748 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z7213,Z2170,Z2170⟩,(R Z3100 u116 116)⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z4476,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R Z1470 u13 13),(R (R Z6336 u52 52) u116 116),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2418,(R (R Z7479 u52 52) u116 116),Z2418,Z2418⟩,Z3295⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4757 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,(R (R Z6692 u52 52) u116 116),Z1626,Z1626⟩,⟨(R Z2642 u116 116),Z7736,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R Z5144 u56 56),Z1155,Z1155⟩,⟨(R u37 Z1959 37),(R (R Z7078 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z511,(R Z4240 u56 56),Z511,Z511⟩,⟨Z1356,Z5970,Z1356,Z1356⟩,⟨(R u108 Z2254 108),Z7255,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3167⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨(R Z1525 u22 22),(R (R Z6478 u52 52) u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 Z2465 110),Z7529,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3316⟩,⟨⟨Z921,(R (R (R Z4800 u8 8) u22 22) u72 72),Z921,Z921⟩,⟨Z1651,Z6747,Z1651,Z1651⟩,⟨(R u101 Z2740 101),(R (R Z7765 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R (R Z4828 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6803,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2798,(R Z7811 u104 104),Z2798,Z2798⟩⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),(R Z5461 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7135,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z587 u44 44),(R Z4336 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1389 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2274 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3233⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨Z1552,(R Z6570 u104 104),Z1552,Z1552⟩,⟨Z2558,(R Z7644 u104 104),Z2558,Z2558⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R (R Z4857 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1815,(R (R Z6852 u52 52) u116 116),Z1815,Z1815⟩,Z2837⟩,⟨⟨Z406,(R (R Z4028 u8 8) u72 72),Z406,Z406⟩,⟨Z1245,(R Z5538 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2145 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z608,Z4420,Z608,Z608⟩,⟨(R u91 Z1421 91),Z6226,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z7451,Z2382,Z2382⟩,Z3268⟩,⟨⟨Z809,Z4708,Z809,Z809⟩,⟨(R u91 Z1591 91),(R Z6617 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u116 116),(R (R Z7684 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R (R Z4901 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6882,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨Z1319,(R Z5847 u56 56),Z1319,Z1319⟩,⟨(R Z2195 u44 44),Z7233,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z685 6),(R Z4500 u56 56),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1500,Z6364,Z1500,Z1500⟩,⟨(R Z2431 u109 109),(R (R Z7485 u52 52) u116 116),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3301⟩,⟨⟨Z883,(R (R Z4765 u8 8) u72 72),Z883,Z883⟩,⟨Z1635,(R (R Z6696 u52 52) u116 116),Z1635,Z1635⟩,⟨Z2700,Z7740,Z2700,Z2700⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),(R Z5189 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1969 37),(R (R Z7091 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),Z5995,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3181 u46 46)⟩,⟨⟨Z734,Z4572,Z734,Z734⟩,⟨Z1529,Z6498,Z1529,Z1529⟩,⟨(R u110 (R u108 Z2473 108) 110),Z7537,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3326⟩,⟨⟨Z927,(R (R (R Z4806 u8 8) u22 22) u72 72),Z927,Z927⟩,⟨Z1655,Z6755,Z1655,Z1655⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7773 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4836 u8 8) u72 72),Z985,Z985⟩,⟨Z1762,(R (R Z6825 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2803,(R Z7815 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R Z3984 u8 8) u72 72),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z5469 u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2070 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z591 u44 44),(R Z4360 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1393 91),Z6162,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2299 u13 13) u46 46),Z7429,(R (R Z2299 u13 13) u46 46),(R (R Z2299 u13 13) u46 46)⟩,Z3246⟩,⟨⟨Z783,(R Z4660 u56 56),Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z6585 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u52 52),(R Z7652 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,(R (R Z4865 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1822,(R Z6858 u104 104),Z1822,Z1822⟩,Z2843⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),(R Z5604 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z7198 u52 52) u116 116),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3052⟩,⟨⟨Z612,Z4436,Z612,Z612⟩,⟨(R u91 Z1425 91),Z6305,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z7458,Z2389,Z2389⟩,Z3276⟩,⟨⟨(R Z825 u72 72),Z4724,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R Z6624 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R Z7701 u52 52) u116 116),Z2594,Z2594⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4975 u56 56),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1894 101),Z7044,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z485,Z4136,Z485,Z485⟩,⟨Z1330,(R Z5859 u56 56),Z1330,Z1330⟩,⟨(R u108 Z2203 108),Z7239,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u77 Z700 77),Z4520,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1506,(R (R Z6387 u52 52) u116 116),Z1506,Z1506⟩,⟨Z2443,(R (R Z7508 u52 52) u116 116),Z2443,Z2443⟩,Z3307⟩,⟨⟨(R Z905 u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1642,Z6734,Z1642,Z1642⟩,⟨(R u37 Z2714 37),(R Z7746 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3564⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3862,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1173,(R Z5399 u56 56),Z1173,Z1173⟩,⟨(R u37 Z1973 37),(R Z7110 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z550 91),Z4284,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3193⟩,⟨⟨(R u77 Z753 77),Z4588,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1538,Z6536,Z1538,Z1538⟩,⟨Z2488,(R Z7543 u104 104),Z2488,Z2488⟩,Z3343⟩,⟨⟨Z932,(R (R (R Z4811 u8 8) u22 22) u72 72),Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6762,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7788,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z938 27),(R (R Z4819 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6790,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2790,(R (R Z7793 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z183,Z3873,Z183,Z183⟩,⟨Z1184,(R Z5437 u22 22),Z1184,Z1184⟩,⟨(R u101 Z1998 101),Z7119,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R u91 Z1381 91),Z6028,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z7284,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z759,(R Z4608 u56 56),Z759,Z759⟩,⟨Z1543,(R (R Z6554 u52 52) u116 116),Z1543,Z1543⟩,⟨(R u121 Z2519 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R (R Z4849 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1787,(R Z6840 u104 104),Z1787,Z1787⟩,⟨(R Z2827 u56 56),(R (R Z7845 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4000 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1231,(R (R Z5495 u22 22) u56 56),Z1231,Z1231⟩,⟨Z2117,(R Z7149 u104 104),Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z600 108),Z4388,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1398 27),Z6198,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2374 110),(R (R Z7440 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3259⟩,⟨⟨Z796,(R Z4680 u56 56),Z796,Z796⟩,⟨(R u27 Z1571 27),Z6598,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2577,Z2577⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u116 116),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,(R (R Z6874 u52 52) u116 116),Z1848,Z1848⟩,Z2856⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4068,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5734 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2160 110),(R Z7207 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z4464,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u91 Z1430 91),(R Z6320 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,(R Z7465 u104 104),Z2406,Z2406⟩,Z3292⟩,⟨⟨Z830,(R (R (R Z4747 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨Z1621,Z6678,Z1621,Z1621⟩,⟨Z2632,(R (R Z7728 u52 52) u116 116),Z2632,Z2632⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1150 21),(R Z5101 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1937 101),Z7072,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z508,Z4220,Z508,Z508⟩,⟨Z1351,Z5962,Z1351,Z1351⟩,⟨(R u108 Z2250 108),Z7252,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3155 u109 109)⟩,⟨⟨(R u110 Z710 110),Z4544,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1519,(R Z6461 u104 104),Z1519,Z1519⟩,⟨(R Z2460 u44 44),Z7526,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3313⟩,⟨⟨Z914,(R (R Z4793 u8 8) u72 72),Z914,Z914⟩,⟨Z1648,(R (R Z6744 u52 52) u116 116),Z1648,Z1648⟩,⟨(R u101 Z2732 101),Z7762,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R (R Z4825 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1733 u38 38),Z6797,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2795,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2795,Z2795⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1196 u85 85),(R Z5452 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,Z7132,Z2016,Z2016⟩,(R u57 Z2953 57)⟩,⟨⟨Z576,(R Z4320 u22 22),Z576,Z576⟩,⟨(R u91 Z1385 91),Z6134,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2271 108),Z7291,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3206⟩,⟨⟨(R u77 Z765 77),Z4624,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1549,Z6562,Z1549,Z1549⟩,⟨Z2547,Z7633,Z2547,Z2547⟩,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1016,(R (R Z4853 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1812,Z6847,Z1812,Z1812⟩,⟨Z2833,(R (R Z7851 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4016 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1238,(R Z5506 u22 22),Z1238,Z1238⟩,⟨(R (R Z2140 u44 44) u46 46),Z7165,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z605,(R Z4408 u56 56),Z605,Z605⟩,⟨(R u27 Z1402 27),(R (R Z6218 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R Z2378 u109 109) 110),(R Z7445 u104 104),(R u110 (R Z2378 u109 109) 110),(R u110 (R Z2378 u109 109) 110)⟩,Z3264⟩,⟨⟨(R Z802 u8 8),(R Z4696 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,Z7680,Z2587,Z2587⟩,Z3470⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3784,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1878 37),(R (R Z6879 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2889⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5749 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,Z7228,Z2188,Z2188⟩,Z3105⟩,⟨⟨Z671,Z4480,Z671,Z671⟩,⟨(R u77 Z1476 77),Z6338,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2427,Z7481,Z2427,Z2427⟩,Z3297⟩,⟨⟨(R u65 Z859 65),(R (R Z4758 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,(R (R Z6693 u52 52) u116 116),Z1627,Z1627⟩,⟨(R Z2644 u116 116),(R (R Z7737 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5147,Z1158,Z1158⟩,⟨(R u37 Z1960 37),Z7085,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z515 27),Z4252,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1357,Z5990,Z1357,Z1357⟩,⟨(R u108 Z2255 108),Z7256,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3173⟩,⟨⟨Z729,Z4560,Z729,Z729⟩,⟨(R Z1526 u22 22),(R (R Z6479 u52 52) u116 116),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2467 108),(R Z7531 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3317⟩,⟨⟨Z922,(R (R (R Z4802 u8 8) u22 22) u72 72),Z922,Z922⟩,⟨Z1652,Z6749,Z1652,Z1652⟩,⟨(R Z2748 u85 85),Z7768,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R (R Z4831 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,Z6804,Z1759,Z1759⟩,⟨Z2800,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3883,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1201,(R Z5462 u22 22),Z1201,Z1201⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7136,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z588 u44 44),(R Z4344 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1390 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2275 108),Z7409,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3234⟩,⟨⟨Z777,Z4648,Z777,Z777⟩,⟨(R u27 Z1554 27),(R Z6572 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2559,Z7647,Z2559,Z2559⟩,Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3739,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1027,(R (R Z4858 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1817,Z6853,Z1817,Z1817⟩,Z2839⟩,⟨⟨(R u1 Z408 1),(R (R Z4032 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1248 u72 72),(R Z5568 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2147 108),Z7192,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z609 108),Z4424,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1422 91),Z6229,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2385,Z7452,Z2385,Z2385⟩,Z3270⟩,⟨⟨Z813,(R Z4712 u56 56),Z813,Z813⟩,⟨(R u91 Z1592 91),(R Z6618 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u116 116),Z7688,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R (R Z4902 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1889 101),Z6883,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,⟨Z1321,(R Z5848 u56 56),Z1321,Z1321⟩,⟨(R u108 Z2197 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z688 6),Z4508,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1501,Z6366,Z1501,Z1501⟩,⟨(R Z2432 u109 109),Z7488,(R Z2432 u109 109),(R Z2432 u109 109)⟩,Z3303⟩,⟨⟨Z892,(R (R Z4766 u8 8) u72 72),Z892,Z892⟩,⟨Z1636,Z6706,Z1636,Z1636⟩,⟨(R u37 Z2703 37),(R Z7743 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u21 Z1163 21),(R Z5314 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1970 37),Z7093,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z534,Z4272,Z534,Z534⟩,⟨(R u27 Z1367 27),(R Z5997 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2259 108),Z7262,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3186⟩,⟨⟨Z742,(R Z4576 u56 56),Z742,Z742⟩,⟨Z1530,(R (R Z6517 u52 52) u116 116),Z1530,Z1530⟩,⟨(R u110 (R u108 Z2474 108) 110),Z7538,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3337⟩,⟨⟨Z929,(R (R (R Z4807 u8 8) u22 22) u72 72),Z929,Z929⟩,⟨Z1656,(R Z6756 u104 104),Z1656,Z1656⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7774 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z4838 u8 8) u72 72),Z989,Z989⟩,⟨Z1763,Z6829,Z1763,Z1763⟩,⟨Z2804,(R Z7816 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z300,(R (R Z3988 u8 8) u72 72),Z300,Z300⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5470 u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2076 57),Z7142,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z593,(R Z4364 u22 22),Z593,Z593⟩,⟨Z1394,Z6166,Z1394,Z1394⟩,⟨(R u110 Z2367 110),(R (R Z7430 u52 52) u116 116),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3247⟩,⟨⟨Z787,Z4664,Z787,Z787⟩,⟨(R u27 Z1564 27),(R (R Z6586 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),Z7655,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1037 u116 116),(R (R Z4866 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1825,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1825,Z1825⟩,Z2850⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z4044 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1252 u72 72),Z5607,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7199,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u77 Z645 77),Z4444,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1426 91),Z6309,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z7459,Z2392,Z2392⟩,Z3277⟩,⟨⟨Z826,Z4728,Z826,Z826⟩,⟨Z1606,(R Z6626 u104 104),Z1606,Z1606⟩,⟨Z2606,Z7702,Z2606,Z2606⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5011,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1896 101),(R Z7045 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2918 57)⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,⟨Z1331,(R Z5869 u56 56),Z1331,Z1331⟩,⟨(R u108 Z2205 108),(R (R Z7244 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z4528,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨Z1507,(R (R Z6388 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2444,Z7512,Z2444,Z2444⟩,Z3308⟩,⟨⟨(R Z906 u22 22),(R (R Z4785 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1643,Z6737,Z1643,Z1643⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7747 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3568⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1180,(R (R Z5427 u22 22) u56 56),Z1180,Z1180⟩,⟨(R u37 Z1974 37),Z7113,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),(R Z7269 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u77 Z754 77),Z4592,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1539,(R Z6538 u104 104),Z1539,Z1539⟩,⟨(R u57 Z2490 57),(R Z7544 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3347⟩,⟨⟨Z933,(R (R (R Z4812 u8 8) u22 22) u72 72),Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6782,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2780,Z7789,Z2780,Z2780⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6791,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2792,Z7794,Z2792,Z2792⟩⟩,⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1193,(R Z5441 u22 22),Z1193,Z1193⟩,⟨(R u101 Z1999 101),(R (R Z7124 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨(R u91 Z1382 91),Z6102,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2268 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3202⟩,⟨⟨Z760,Z4612,Z760,Z760⟩,⟨Z1544,(R (R Z6555 u52 52) u116 116),Z1544,Z1544⟩,⟨(R u121 Z2525 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1011 u52 52),(R (R Z4850 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1788,Z6843,Z1788,Z1788⟩,⟨(R Z2829 u56 56),Z7848,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z346,(R (R Z4004 u8 8) u72 72),Z346,Z346⟩,⟨Z1232,(R (R Z5503 u22 22) u56 56),Z1232,Z1232⟩,⟨Z2126,(R Z7150 u104 104),Z2126,Z2126⟩,(R u121 Z2982 121)⟩,⟨⟨Z602,Z4396,Z602,Z602⟩,⟨(R u27 Z1399 27),(R Z6202 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2375 110),Z7441,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3260⟩,⟨⟨(R Z798 u8 8),Z4684,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z6600,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,(R Z7664 u104 104),Z2584,Z2584⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4888 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z1853 108),Z6875,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2857⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5737,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2161 110),Z7210,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u108 Z3094 108)⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z4468,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨Z1447,(R (R Z6333 u52 52) u116 116),Z1447,Z1447⟩,⟨Z2407,(R Z7466 u104 104),Z2407,Z2407⟩,Z3293⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1622,Z6684,Z1622,Z1622⟩,⟨Z2639,(R (R Z7729 u52 52) u116 116),Z2639,Z2639⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),(R Z5111 u56 56),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7073,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2931 121)⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨Z1354,Z5964,Z1354,Z1354⟩,⟨(R u108 Z2252 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3158⟩,⟨⟨(R u110 Z713 110),Z4548,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1521 u22 22),(R Z6463 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z7527 u52 52) u116 116),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3314⟩,⟨⟨Z918,(R (R (R Z4795 u8 8) u56 56) u72 72),Z918,Z918⟩,⟨Z1649,Z6745,Z1649,Z1649⟩,⟨(R u101 Z2734 101),(R (R Z7763 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z4826 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),(R Z6798 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2796,(R Z7809 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R Z1197 u85 85),(R Z5453 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7133 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2954 57)⟩,⟨⟨Z577,(R Z4328 u22 22),Z577,Z577⟩,⟨(R u91 Z1387 91),Z6136,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2272 108),Z7401,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3211⟩,⟨⟨Z768,Z4628,Z768,Z768⟩,⟨Z1550,Z6564,Z1550,Z1550⟩,⟨Z2548,(R (R Z7639 u52 52) u116 116),Z2548,Z2548⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1018,Z1018⟩,⟨Z1813,(R Z6848 u104 104),Z1813,Z1813⟩,Z2834⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4020 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1240,(R Z5507 u22 22),Z1240,Z1240⟩,⟨(R Z2141 u44 44),(R (R Z7167 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z606 108),Z4412,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1403 27),Z6222,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R Z2379 u109 109) 110),Z7448,(R u110 (R Z2379 u109 109) 110),(R u110 (R Z2379 u109 109) 110)⟩,Z3265⟩,⟨⟨(R Z803 u8 8),Z4700,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R Z6880 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2894⟩,⟨⟨Z475,Z4100,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5824 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z7229,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z682 6),Z4488,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u77 Z1483 77),Z6345,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R Z2429 u109 109),(R (R Z7483 u52 52) u116 116),(R Z2429 u109 109),(R Z2429 u109 109)⟩,Z3298⟩,⟨⟨(R u65 Z866 65),(R (R Z4761 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R (R Z6694 u52 52) u116 116),Z1629,Z1629⟩,⟨(R Z2645 u116 116),Z7738,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),(R Z5174 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1961 37),(R Z7087 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z518 27),(R Z4256 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1358,Z5993,Z1358,Z1358⟩,⟨(R u108 Z2256 108),(R Z7257 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3179 u46 46)⟩,⟨⟨Z731,Z4564,Z731,Z731⟩,⟨Z1527,(R (R Z6480 u52 52) u116 116),Z1527,Z1527⟩,⟨(R u108 Z2468 108),(R (R Z7535 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3321⟩,⟨⟨Z924,(R (R (R Z4803 u8 8) u22 22) u72 72),Z924,Z924⟩,⟨Z1653,Z6753,Z1653,Z1653⟩,⟨Z2753,(R Z7771 u104 104),Z2753,Z2753⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4832 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,Z6819,Z1760,Z1760⟩,⟨Z2801,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R Z3976 u8 8) u72 72),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1206,(R Z5463 u22 22),Z1206,Z1206⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7137 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z589 u44 44),(R Z4348 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1391 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),Z7424,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3240⟩,⟨⟨Z778,Z4652,Z778,Z778⟩,⟨(R u27 Z1558 27),Z6582,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,(R (R Z7648 u52 52) u116 116),Z2560,Z2560⟩,Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3750,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1029,(R (R Z4861 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1818,Z6854,Z1818,Z1818⟩,Z2840⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1249,(R Z5582 u56 56),Z1249,Z1249⟩,⟨(R u110 Z2148 110),Z7193,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z610 108),Z4428,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z6301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2386,(R Z7453 u104 104),Z2386,Z2386⟩,Z3271⟩,⟨⟨Z819,(R Z4716 u56 56),Z819,Z819⟩,⟨(R u91 Z1596 91),(R Z6619 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2592,(R (R Z7693 u52 52) u116 116),Z2592,Z2592⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,(R (R Z4903 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1890 101),Z7041,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2909 u104 104)⟩,⟨⟨Z482,Z4120,Z482,Z482⟩,⟨Z1324,(R Z5849 u56 56),Z1324,Z1324⟩,⟨(R u108 Z2198 108),Z7236,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z4512,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨Z1503,(R (R Z6385 u52 52) u116 116),Z1503,Z1503⟩,⟨(R Z2434 u109 109),Z7503,(R Z2434 u109 109),(R Z2434 u109 109)⟩,Z3304⟩,⟨⟨Z898,(R (R Z4777 u8 8) u72 72),Z898,Z898⟩,⟨Z1640,Z6731,Z1640,Z1640⟩,⟨(R u37 Z2708 37),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3551⟩⟩,⟨⟨⟨Z149,Z3860,Z149,Z149⟩,⟨(R u21 Z1164 21),(R Z5317 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1971 37),Z7108,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z544 91),Z4276,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1368 27),(R Z5999 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2260 108),Z7263,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u77 Z751 77),Z4580,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1533,(R (R Z6518 u52 52) u116 116),Z1533,Z1533⟩,⟨(R u110 Z2477 110),(R Z7541 u104 104),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3339⟩,⟨⟨Z930,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),Z930,Z930⟩,⟨Z1657,(R (R Z6760 u52 52) u116 116),Z1657,Z1657⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7775 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z4839 u8 8) u72 72),Z995,Z995⟩,⟨Z1765,(R (R Z6835 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2805,(R Z7817 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z5477 u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2080 57),Z7144,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z595 108),(R Z4368 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1395 27),Z6185,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2368 110),Z7431,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3251⟩,⟨⟨Z789,Z4668,Z789,Z789⟩,⟨(R u27 Z1565 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u52 52),(R (R Z7656 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u116 116),(R (R Z4867 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1831,(R Z6860 u104 104),Z1831,Z1831⟩,Z2853⟩,⟨⟨(R u65 Z441 65),(R (R Z4048 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1253 u72 72),(R Z5639 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7200,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u77 Z647 77),Z4448,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1427 91),Z6314,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z7460,Z2398,Z2398⟩,Z3280⟩,⟨⟨(R Z827 u72 72),Z4732,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1609,(R Z6628 u104 104),Z1609,Z1609⟩,⟨Z2613,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2613,Z2613⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5043 u56 56),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z7049 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,⟨Z1344,(R Z5870 u56 56),Z1344,Z1344⟩,⟨Z2207,Z7245,Z2207,Z2207⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z703 77),Z4532,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1512,Z6390,Z1512,Z1512⟩,⟨Z2445,(R (R Z7518 u52 52) u116 116),Z2445,Z2445⟩,Z3310⟩,⟨⟨(R Z908 u22 22),(R (R Z4788 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1645,Z6738,Z1645,Z1645⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7759 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1181,(R Z5430 u22 22),Z1181,Z1181⟩,⟨(R u101 Z1995 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2946⟩,⟨⟨(R u91 Z555 91),Z4292,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6018,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),(R Z7270 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u110 Z3196 110)⟩,⟨⟨Z755,Z4596,Z755,Z755⟩,⟨Z1540,(R Z6540 u104 104),Z1540,Z1540⟩,⟨(R u57 Z2497 57),(R Z7545 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3351⟩,⟨⟨Z934,(R (R Z4813 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6784,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2781,Z7790,Z2781,Z2781⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),(R (R Z4823 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z6792,Z1712,Z1712⟩,⟨Z2793,Z7795,Z2793,Z2793⟩⟩,⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1194,(R Z5442 u22 22),Z1194,Z1194⟩,⟨(R u101 Z2000 101),Z7128,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z566,Z4312,Z566,Z566⟩,⟨(R u91 Z1383 91),Z6110,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u77 Z761 77),Z4616,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1545,(R (R Z6556 u52 52) u116 116),Z1545,Z1545⟩,⟨(R u121 Z2529 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1013 u52 52),(R (R Z4851 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1789,(R (R Z6844 u52 52) u116 116),Z1789,Z1789⟩,⟨(R Z2830 u56 56),(R (R Z7849 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4008 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1234,(R (R Z5504 u22 22) u56 56),Z1234,Z1234⟩,⟨Z2137,(R Z7151 u104 104),Z2137,Z2137⟩,Z2998⟩,⟨⟨Z603,Z4400,Z603,Z603⟩,⟨(R u27 Z1400 27),(R Z6204 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R Z2376 u109 109) 110),Z7442,(R u110 (R Z2376 u109 109) 110),(R u110 (R Z2376 u109 109) 110)⟩,Z3262⟩,⟨⟨(R Z799 u8 8),Z4688,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6612 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R Z7665 u104 104),Z2585,Z2585⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1859 108),Z6876,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2858⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5747 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2162 110),(R (R Z7211 u52 52) u116 116),(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z4472,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u21 Z1449 21),(R (R Z6334 u52 52) u116 116),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2414,(R Z7467 u104 104),Z2414,Z2414⟩,Z3294⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4755 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1623,(R (R Z6690 u52 52) u116 116),Z1623,Z1623⟩,⟨(R Z2641 u116 116),(R Z7733 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),Z5126,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,(R Z7074 u104 104),Z1958,Z1958⟩,(R u121 Z2932 121)⟩,⟨⟨Z510,Z4232,Z510,Z510⟩,⟨Z1355,Z5969,Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z7254,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3160⟩,⟨⟨(R u110 Z716 110),Z4552,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1522 u22 22),(R Z6464 u104 104),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 Z2464 110),Z7528,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3315⟩,⟨⟨Z920,(R (R (R Z4799 u8 8) u22 22) u72 72),Z920,Z920⟩,⟨Z1650,Z6746,Z1650,Z1650⟩,⟨(R u101 Z2738 101),(R (R Z7764 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R (R Z4827 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),(R (R Z6802 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2797,(R Z7810 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z5460 u22 22) u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7134,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨Z579,(R Z4332 u22 22),Z579,Z579⟩,⟨(R u91 Z1388 91),(R Z6138 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2273 108),(R Z7403 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3219⟩,⟨⟨Z770,(R Z4636 u56 56),Z770,Z770⟩,⟨Z1551,(R Z6569 u104 104),Z1551,Z1551⟩,⟨Z2551,Z7643,Z2551,Z2551⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,(R (R Z4856 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1814,Z6851,Z1814,Z1814⟩,Z2836⟩,⟨⟨(R Z352 u69 69),(R (R Z4024 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1242,(R Z5508 u22 22),Z1242,Z1242⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z7168 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z607 108),Z4416,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1404 27),Z6224,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 (R Z2380 u109 109) 110),(R (R Z7449 u52 52) u116 116),(R u110 (R Z2380 u109 109) 110),(R u110 (R Z2380 u109 109) 110)⟩,Z3267⟩,⟨⟨Z806,Z4704,Z806,Z806⟩,⟨(R u91 Z1590 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z6881,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2900⟩,⟨⟨Z478,(R Z4108 u56 56),Z478,Z478⟩,⟨Z1307,(R Z5839 u56 56),Z1307,Z1307⟩,⟨(R Z2194 u44 44),(R Z7230 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z683,Z4492,Z683,Z683⟩,⟨(R Z1495 u85 85),Z6362,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2430 u109 109),(R (R Z7484 u52 52) u116 116),(R Z2430 u109 109),(R Z2430 u109 109)⟩,Z3299⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,(R (R Z6695 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2646,Z7739,Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1161 21),(R Z5179 u56 56),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1962 37),Z7090,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),Z4260,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1362 27),Z5994,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2257 108),Z7260,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3180⟩,⟨⟨Z733,Z4568,Z733,Z733⟩,⟨Z1528,Z6488,Z1528,Z1528⟩,⟨Z2471,Z7536,Z2471,Z2471⟩,Z3322⟩,⟨⟨Z926,(R (R (R Z4805 u8 8) u22 22) u72 72),Z926,Z926⟩,⟨Z1654,Z6754,Z1654,Z1654⟩,⟨Z2758,(R (R (R Z7772 u52 52) u104 104) u116 116),Z2758,Z2758⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1761,(R Z6821 u104 104),Z1761,Z1761⟩,⟨Z2802,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R Z3980 u8 8) u72 72),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5467 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u57 Z2067 57),Z7140,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z590 u44 44),(R Z4352 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2290 37),(R Z7426 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3245⟩,⟨⟨Z781,Z4656,Z781,Z781⟩,⟨(R u27 Z1559 27),Z6584,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,Z7650,Z2561,Z2561⟩,Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1032,Z1032⟩,⟨Z1819,Z6855,Z1819,Z1819⟩,Z2841⟩,⟨⟨(R Z429 u13 13),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1250 u72 72),(R Z5583 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 Z2150 110),(R Z7194 u104 104),(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z611 108),Z4432,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),Z6303,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R (R Z7457 u52 52) u116 116),Z2388,Z2388⟩,Z3274⟩,⟨⟨(R Z824 u72 72),(R Z4720 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R Z6622 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u116 116),Z7695,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4917 u56 56),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1892 101),Z7043,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z484,(R Z4132 u22 22),Z484,Z484⟩,⟨Z1329,(R Z5858 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2201 108),Z7238,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u77 Z698 77),Z4516,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1504,(R (R Z6386 u52 52) u116 116),Z1504,Z1504⟩,⟨Z2435,(R Z7504 u104 104),Z2435,Z2435⟩,Z3305⟩,⟨⟨(R Z904 u22 22),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1641,Z6733,Z1641,Z1641⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7745 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1167,(R (R Z5323 u22 22) u56 56),Z1167,Z1167⟩,⟨(R u37 Z1972 37),Z7109,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z548 91),Z4280,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1369 27),Z6010,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2261 108),(R Z7267 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u77 Z752 77),Z4584,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1535,Z6534,Z1535,Z1535⟩,⟨(R u108 Z2480 108),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3341⟩,⟨⟨Z931,(R (R (R Z4810 u8 8) u22 22) u72 72),Z931,Z931⟩,⟨Z1658,Z6761,Z1658,Z1658⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7787 u52 52) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1001,Z1001⟩,⟨Z1773,Z6837,Z1773,Z1773⟩,⟨Z2806,(R (R Z7843 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3995 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1228,(R Z5488 u22 22),Z1228,Z1228⟩,⟨(R u121 Z2093 121),(R Z7147 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z596,Z4372,Z596,Z596⟩,⟨(R u27 Z1396 27),Z6194,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2371 110),Z7432,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3257⟩,⟨⟨Z790,Z4672,Z790,Z790⟩,⟨(R u27 Z1566 27),Z6590,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z7658,Z2573,Z2573⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u116 116),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6861 u104 104),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2854⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4052,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5659 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z7201,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u77 Z656 77),(R Z4456 u56 56),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1428 91),Z6316,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R Z7463 u104 104),Z2401,Z2401⟩,Z3283⟩,⟨⟨(R Z828 u72 72),(R (R Z4735 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1618,(R (R Z6674 u52 52) u116 116),Z1618,Z1618⟩,⟨(R Z2616 u52 52),(R (R Z7723 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩⟩,⟨⟨⟨Z113,Z3824,Z113,Z113⟩,⟨(R Z1147 u70 70),(R Z5092 u22 22),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),Z7070,(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,(R u57 Z2927 57)⟩,⟨⟨Z506,Z4160,Z506,Z506⟩,⟨Z1347,(R Z5871 u56 56),Z1347,Z1347⟩,⟨Z2209,Z7248,Z2209,Z2209⟩,(R u121 Z3144 121)⟩,⟨⟨(R u110 (R u77 Z704 77) 110),Z4536,(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨Z1513,Z6394,Z1513,Z1513⟩,⟨Z2455,Z7522,Z2455,Z2455⟩,Z3311⟩,⟨⟨(R Z909 u22 22),(R (R Z4789 u8 8) u72 72),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1646,Z6739,Z1646,Z1646⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7760,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3570⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1182,(R Z5431 u22 22),Z1182,Z1182⟩,⟨(R u101 Z1996 101),Z7116,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z557 91),Z4296,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R Z7271 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u110 Z3198 110)⟩,⟨⟨Z757,Z4600,Z757,Z757⟩,⟨Z1541,Z6550,Z1541,Z1541⟩,⟨Z2511,(R (R Z7557 u52 52) u116 116),Z2511,Z2511⟩,Z3352⟩,⟨⟨Z935,(R (R Z4814 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6785 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2783,(R (R Z7791 u52 52) u116 116),Z2783,Z2783⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30993 ok30993)
