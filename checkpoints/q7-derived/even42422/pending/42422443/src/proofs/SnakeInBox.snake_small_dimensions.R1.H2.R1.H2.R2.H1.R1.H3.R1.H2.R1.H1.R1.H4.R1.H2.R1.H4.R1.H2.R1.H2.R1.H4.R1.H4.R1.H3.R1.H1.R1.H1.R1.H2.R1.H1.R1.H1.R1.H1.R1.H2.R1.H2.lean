import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 117658348077086) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 7231817306008113594376) (lf 12953575611) (lf 12953575611)) (node (lf 13134568224772871192612) (lf 8781442902787499622436) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 9740205152083657170950) (lf 3391829) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716705222793) (lf 131955623329876) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035937878814244998) (lf 8117206980551277395980) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929895) (lf 8781587024572645507120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893319) (lf 3473791) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446957) (lf 8412670146501176623132) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 8117261024846317568014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533)) (node (node (lf 121508719763613) (lf 878300894926897196) (lf 121508719763613) (lf 121508719763613)) (node (lf 1531963) (lf 9298113870836938735660) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 8781442897289941483546) (lf 53332555767837) (lf 53332555767837)) (lf 2089087))) (node (node (node (lf 1138823) (lf 3440943) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 131952670539816) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806208975238779502624) (lf 7674584199774221926408) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 7895918118056491204636) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 87970325725196) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 8781541999571487998020) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780617) (lf 13087703092) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607913) (lf 9298239962830412316700) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206597) (lf 114358739402766) (lf 134705007206597) (lf 134705007206597)) (lf 25233924152)) (node (node (lf 88521357615255) (lf 1116999922052169780) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 8855446060660679245876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 130852219371546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17114603713))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 105564793733166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 96766150443016) (lf 12953526449) (lf 12953526449)) (node (lf 7449960547) (lf 108864805060676) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593097067773902854) (lf 3244397) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062952877965025420) (lf 9371702679952213475356) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 128657491771530) (lf 130851279847436) (lf 128657491771530) (lf 128657491771530)) (node (lf 16175194349) (lf 120960238452816) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618172539944263818) (lf 16107724912) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134153036538020) (lf 9372080983420424912926) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711868569) (lf 8117459183229922230286) (lf 16711868569) (lf 16711868569)) (lf 16846250171)) (node (node (lf 53328528793629) (lf 1144037463741677664) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570745373) (lf 9150621005030519259220) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 7674638256163890004000) (lf 6510321745) (lf 6510321745)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 8707800026287440527368) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429734148749317144620) (lf 130856648556636) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1946361875) (lf 3449251) (lf 1946361875) (lf 1946361875)) (node (lf 131404458745999) (lf 9150368772665060474908) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 8707745985290935238668) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056437)) (node (node (lf 6241394717) (lf 878297595318222876) (lf 6241394717) (lf 6241394717)) (node (lf 4362543129) (lf 9371900844932887904296) (lf 4362543129) (lf 4362543129)) (node (lf 761947) (lf 8707601877799440515098) (lf 761947) (lf 761947)) (lf 16980599005)) (node (node (lf 123705863954585) (lf 105563585773596) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 7305541231908302716936) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181475939) (lf 120957017227296) (lf 7181475939) (lf 7181475939)) (lf 3162383)))) (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 136350046027806) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 6051252706886319079432) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 8707709969688055742500) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110511187370117) (lf 3490135) (lf 110511187370117) (lf 110511187370117)) (node (lf 828755251310133384) (lf 139652339056726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 6936669403027247153164) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897071) (lf 129754184122416) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 10201686040) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 8265105201110486532124) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5704933445) (lf 6936696425724523053070) (lf 5704933445) (lf 5704933445)) (lf 16712114357)) (node (node (lf 8117414157133615939724) (lf 1026927928967725100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001528627387) (lf 9298167914032467279916) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839366271999406669852) (lf 7674728324857902694426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114718399))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 102266124582956) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 96766150443016) (lf 106115691421857) (lf 106115691421857)) (node (lf 1612349146650951718) (lf 108863462883376) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1206980094170578948) (lf 3375461) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 6936714439023520940044) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788374758) (lf 8707854102468317904964) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880044) (lf 9372080982320913285148) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1540278906820018198) (lf 7231916388498450808846) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8523849851)) (node (node (lf 105014166282383) (lf 1008913531397734458) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 9298113878533520130106) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305311) (lf 90170691190816) (lf 6510305311) (lf 6510305311)) (lf 16980517089))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 6912548903) (lf 123156980039726) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 8117414143935113560072) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 129755526299716) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994319) (lf 7084324429206577840156) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 8117360102938608271372) (lf 5436465167) (lf 5436465167)) (node (lf 16175194289) (lf 129757136912476) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214830107) (lf 16913031292) (lf 2214830107) (lf 2214830107)) (node (lf 1564857) (lf 7822203205952626606120) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 120955809267726) (lf 14295834777) (lf 14295834777)) (lf 68727732019293)) (node (node (lf 35736342732825) (lf 1135039060579942512) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187757) (lf 9298276022413756923988) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401323032608) (lf 8117414157129253093408) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 136351925076026) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404162) (lf 8781641045777941495816) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132507057873125) (lf 8707709976285125509168) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5704687641) (lf 3187075) (lf 5704687641) (lf 5704687641)) (node (lf 1071961176731410574) (lf 7822230220953321111580) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15034097864) (lf 8117504218126684389388) (lf 15034097864) (lf 15034097864)) (lf 2056403)) (node (node (lf 4093878285) (lf 1008913529384468508) (lf 4093878285) (lf 4093878285)) (node (lf 8120639513) (lf 9298275998224501112872) (lf 8120639513) (lf 8120639513)) (node (lf 745499) (lf 107762474844186) (lf 745499) (lf 745499)) (lf 139105067049149)) (node (node (lf 123708011454617) (lf 123155772080156) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 8781280757807751200776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 103365099356196) (lf 15504023779) (lf 15504023779)) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 95668786282536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 7305631303900850290696) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 8117459195324550135844) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900803497552822404) (lf 3244381) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538393350181) (lf 139653010145376) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101424440460528091144) (lf 8117261023746805940236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438324271) (lf 107764756545596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 9371954881531346681884) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852433477) (lf 6493992582353198022670) (lf 7852433477) (lf 7852433477)) (lf 16443547861)) (node (node (lf 18144022454287) (lf 954870335063883822) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451705696443) (lf 9297996778346138517550) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890977949) (lf 7674737332057157451802) (lf 123709890977949) (lf 123709890977949)) (lf 17114833137))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575585) (lf 114358336749576) (lf 12953575585) (lf 12953575585)) (node (lf 130857387704486) (lf 129754184122416) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 95118293049477) (lf 3539301) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 6862945485923151052828) (lf 130304007577741) (lf 130304007577741)) (node (lf 647179) (lf 96766418878476) (lf 647179) (lf 647179)) (node (lf 1144045712696983726) (lf 114362497499206) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85232590957988797898440714) (lf 15033524320) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074917) (lf 8855211861385427648542) (lf 4094074917) (lf 4094074917)) (node (lf 15101255893) (lf 8781442890692871716878) (lf 15101255893) (lf 15101255893)) (lf 8255266875)) (node (node (lf 720663361889681550) (lf 1008913531800387648) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738221977629) (lf 9150666026733141884986) (lf 35738221977629) (lf 35738221977629)) (node (lf 8523571287) (lf 108862389141536) (lf 8523571287) (lf 8523571287)) (lf 16711950529))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 107761266884616) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 129755660517446) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988618) (lf 3482023) (lf 95668115988618) (lf 95668115988618)) (node (lf 11142112670088899641358) (lf 8486276978811053899804) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 909391) (lf 7305757406889440149516) (lf 909391) (lf 909391)) (lf 132507057660081)) (node (node (lf 1946378253) (lf 878307490654584856) (lf 1946378253) (lf 1946378253)) (node (lf 1564823) (lf 8855274917277769089064) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 8117288053041151606810) (lf 16711753881) (lf 16711753881)) (lf 68727329235005)) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 9372081023002843512934) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305041) (lf 7674728328156437577760) (lf 15101305041) (lf 15101305041)) (lf 3260681))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 10920724715757726105608) (lf 123158187999296) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276495052932) (lf 5682236762817187397644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057823917) (lf 107763951239216) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645553180690) (lf 3416479) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 26941189365801) (lf 8264979100320919928860) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 8707854071681992327180) (lf 5839167571) (lf 5839167571)) (lf 8389599349)) (node (node (lf 88521223397517) (lf 878297595452440606) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1261594) (lf 14698569883) (lf 14698569883)) (lf 16980484317)) (node (node (lf 1008911880453079196) (lf 136349911810076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 78074452492296) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 120957285662756) (lf 15504007331) (lf 15504007331)) (lf 3227925)))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222010401) (lf 8781370829800298774536) (lf 35738222010401) (lf 35738222010401)) (node (lf 1062975421309026468) (lf 114360215797796) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 900812294652502148) (lf 3162463) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477755949) (lf 138553901154406) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512069) (lf 87970325725196) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567638062) (lf 120958896275516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849705) (lf 9371972895929856196636) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 96766553096206) (lf 121510330785989) (lf 121510330785989)) (lf 2039929)) (node (node (lf 2080595991) (lf 963877534721294388) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 114359544709146) (lf 139103053717661) (lf 139103053717661)) (lf 17114800353))) (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 8412526040113757855906) (lf 136350985551916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 130851011411976) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 120958896275516) (lf 1925227) (lf 1925227))) (node (node (lf 94568470126730) (lf 3457383) (lf 94568470126730) (lf 94568470126730)) (node (lf 130304812884109) (lf 8486258964412544385052) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315)) (node (lf 62129856716849) (lf 8707854103567829532742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407060603027) (lf 15436636262) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524836) (lf 9298113863140357341214) (lf 103366442524836) (lf 103366442524836)) (node (lf 15101255881) (lf 8781496933888400261134) (lf 15101255881) (lf 15101255881)) (lf 16980598971)) (node (node (lf 855771350710796430) (lf 1117010368419266646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311901) (lf 9372062984415078187066) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913153246644708950046) (lf 129753110380576) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 1144052860462039232))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 131953475846196) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 108860778528776) (lf 1859779) (lf 1859779)) (node (lf 68727060930661) (lf 129756331606096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 105015240155279) (lf 9371720694350722990108) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 8781496932788888633356) (lf 62128917192777) (lf 62128917192777)) (lf 958563)) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 8486457129393218813992) (lf 3825639465) (lf 3825639465)) (node (lf 1117010369560772760) (lf 6936714446720102334490) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 14020088513050675216444)) (node (node (lf 88521357631641) (lf 94568469331996) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9372081032898448162936) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101206689) (lf 8781532972581023940640) (lf 15101206689) (lf 15101206689)) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 138551887888456) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 6936615359831718608908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399415980) (lf 108863462883376) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 9297996768450533867548) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 6051225688587089690638) (lf 14295916691) (lf 14295916691)) (lf 8389566565)) (node (node (lf 121506572230797) (lf 963877533244899358) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 9297996777246626889772) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 7674638252865355120666) (lf 68725987057755) (lf 68725987057755)) (lf 139104664527037)) (node (node (lf 2617548835) (lf 94568603549726) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 8707502788712033533960) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 6936768495413189017636) (lf 59930162520133) (lf 59930162520133)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 124255955353763) (lf 123155906297886) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575599) (lf 7674539163777948139528) (lf 12953575599) (lf 12953575599)) (node (lf 13134604253569890156580) (lf 7231970443788607258660) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 9740205152083657170948) (lf 3359063) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466154191170060422) (lf 78074720927756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574827) (lf 120958090969136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 8855392004271011168284) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 84671925010446) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 121508719730829) (lf 878304193461829676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1414164371881811994) (lf 9371900847131911159852) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 68725987057693) (lf 8117414153830718210074) (lf 68725987057693) (lf 68725987057693)) (lf 1720444884832075838))) (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 8117306057544056471560) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 61029808136231) (lf 130852890460196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1171595) (lf 3440993) (lf 1171595) (lf 1171595)) (node (lf 59927477723149) (lf 8264852999531353325596) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399365) (lf 8707583855704349605900) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 114362363281476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416458905) (lf 12483387450) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544936) (lf 9372026939125384740892) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364932) (lf 1163278) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2040053)) (node (node (lf 88521357615247) (lf 1144021519816441908) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 9298059835337991585850) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 8781713113267584204826) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980582641))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 109962840309806) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 8707655911099364409352) (lf 12953526433) (lf 12953526433)) (node (lf 8255299691) (lf 114362363281476) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105863866925062) (lf 3309933) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 6420241642551826022428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 7231916387398939181068) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107217) (lf 8781641085360360095824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043618171440365453450) (lf 16644137080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516153) (lf 7822194198753371848744) (lf 516153) (lf 516153)) (node (lf 15101239497) (lf 108861181181966) (lf 15101239497) (lf 15101239497)) (lf 16846119099)) (node (node (lf 35736342749209) (lf 1080989267981631588) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 9150666041026793046100) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321697) (lf 8117360113933724549152) (lf 6510321697) (lf 6510321697)) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3375433) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 125356808634426) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 8781587002582412951560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 1933420) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5704458259) (lf 3473785) (lf 5704458259) (lf 5704458259)) (node (lf 855780697969049742) (lf 9297942725255005323292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756680) (lf 8117459182130410602508) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2007267)) (node (node (lf 33537319477261) (lf 878300893853155356) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 8412724196293774934056) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 8781388854094412939290) (lf 6241869851) (lf 6241869851)) (lf 16980598973)) (node (node (lf 106113677893785) (lf 109961632350236) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 7674476113383164837896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6778806307) (lf 129753110380576) (lf 6778806307) (lf 6778806307)) (lf 3211535)))) (node (node (node (node (lf 286727) (lf 3457315) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 138549069316126) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 6493974564656153624584) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 8781496945983028166692) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110512261111941) (lf 3539287) (lf 110512261111941) (lf 110512261111941)) (node (lf 828759099802173576) (lf 125359358771296) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 40136939708425) (lf 7231817308207136849932) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 130853695766576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 13087473688) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 9371909845535072895004) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 64327672045637) (lf 8117288046444081840142) (lf 64327672045637) (lf 64327672045637)) (lf 16980549861)) (node (node (lf 990895282651873420) (lf 1080971124496269356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 138001394393243) (lf 9372026947921477763116) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 107762474844186) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204578824383))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 105564659515436) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575613) (lf 103363220307976) (lf 12953575613) (lf 12953575613)) (node (lf 131407143526599) (lf 114361021104176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890263601156) (lf 3391845) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 6346436651858344083484) (lf 130304007577765) (lf 130304007577765)) (node (lf 936859236700815496) (lf 8117306059743079727116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317913796782) (lf 129755526299716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564880040) (lf 7822176178857304195102) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134471) (lf 8117360104038119899150) (lf 14430134471) (lf 14430134471)) (lf 8389615675)) (node (node (lf 87421577519247) (lf 1144021520219095098) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 9371900854828492554298) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620439) (lf 96767761055776) (lf 8523620439) (lf 8523620439)) (lf 16980385985))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 6912532515) (lf 125356003328046) (lf 6912532515) (lf 6912532515)) (node (lf 565315) (lf 103363220307976) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 130855037943876) (lf 16040943843) (lf 16040943843))) (node (node (lf 783713206178758790) (lf 3309935) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 647239) (lf 96766418878476) (lf 647239) (lf 647239)) (node (lf 132507191877809) (lf 130856648556636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236557) (lf 17047249022) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 9297942731852075089960) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 129751902421006) (lf 16711852185) (lf 16711852185)) (lf 68727732019261)) (node (node (lf 53328528777241) (lf 1144050657881211000) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187741) (lf 9372062998708729348180) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 103364830920736) (lf 15101305041) (lf 15101305041)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 138550948364346) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 129751499767816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104396091627) (lf 7305793455477668479024) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687645) (lf 3219847) (lf 5704687645) (lf 5704687645)) (node (lf 8781505959783715618958) (lf 9297969746852769595420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107839688) (lf 114358605185036) (lf 16107839688) (lf 16107839688)) (lf 1859795)) (node (node (lf 6241361933) (lf 1026927927893983260) (lf 6241361933) (lf 6241361933)) (node (lf 12953526453) (lf 9372062974519473537064) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 108861986488346) (lf 14832853203) (lf 14832853203)) (lf 16980549869)) (node (node (lf 864779649745649816) (lf 125354795368476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 5682236760618164142088) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 107763145932836) (lf 15772459235) (lf 15772459235)) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 7674566185375712411656) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 108862657576996) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900812293645844612) (lf 3277149) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477220814650114056) (lf 84671790792716) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438291503) (lf 108864268189756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214797321) (lf 10604339230) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783085) (lf 8855464061865049227292) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 6936714440123032567822) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443547829)) (node (node (lf 2214846491) (lf 1008913530592428078) (lf 2214846491) (lf 2214846491)) (node (lf 1126004373065261210) (lf 8265042160611307880494) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733455517) (lf 8117459189826991996954) (lf 121510733455517) (lf 121510733455517)) (lf 17114833121))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 123156845821996) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 120955406614536) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008761233574) (lf 130853695766576) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 774704907278172292) (lf 3359079) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 7822176177757792567324) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 103363488743436) (lf 876635) (lf 876635)) (node (lf 1974385) (lf 8707800060372300988486) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363716799950966136868) (lf 9297942726354516951070) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14430150857) (lf 7231970431693979353102) (lf 14430150857) (lf 14430150857)) (lf 17114833147)) (node (node (lf 855771900802187414) (lf 1026927930309902400) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311925) (lf 9298239979323086733370) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523571231) (lf 114359947362336) (lf 8523571231) (lf 8523571231)) (lf 16175079617))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 109963242962996) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 8707745983091911983112) (lf 1614019) (lf 1614019)) (node (lf 62129722712165) (lf 130855172161606) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 783713206178758790) (lf 3359091) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567662002214) (lf 8855211860285916020764) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647183) (lf 8117414146134136815628) (lf 647183) (lf 647183)) (lf 16174948529)) (node (node (lf 4093878299) (lf 1008913529116033048) (lf 4093878299) (lf 4093878299)) (node (lf 1368215) (lf 9150422822457658785832) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 87971265249306) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 68726792364093)) (node (node (lf 10625756950164884652056) (lf 131951596797976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 9298276037806919712880) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890896033) (lf 8117450185926272122912) (lf 123709890896033) (lf 123709890896033)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145800) (lf 131954281152576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 5903597691702104670220) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 8707746005082144538672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645284696068) (lf 3441021) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 35737416622125) (lf 8412553052910864777244) (lf 35737416622125) (lf 35737416622125)) (node (lf 102157552558725185994768402) (lf 8781641047976964751372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121131109)) (node (node (lf 103914654638235) (lf 878300893987373086) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526441) (lf 9297969755648862617644) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 129752707727386) (lf 16846119067) (lf 16846119067)) (lf 16980484285)) (node (node (lf 1008911880453079192) (lf 138548935098396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 7231763262812585050120) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 1343524) (lf 15772442787) (lf 15772442787)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 90169080578056) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099004218327990436) (lf 8781587017975575740452) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 138554572243056) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 6936696424625011425292) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332299202606) (lf 129754989428796) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805780631) (lf 13087637548) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 9150620974244193681436) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 103363622961166) (lf 14832804037) (lf 14832804037)) (lf 25233924212)) (node (node (lf 2080595983) (lf 1008913530995081268) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026805) (lf 9372080992216517935150) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520916) (lf 8781587012478017601562) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114800321))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 7231916385199915925512) (lf 12953559217) (lf 12953559217)) (node (lf 7449976939) (lf 1540156) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3539303) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 8855193845887406506012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 120955675049996) (lf 1925339) (lf 1925339)) (node (lf 62129722499121) (lf 8781641079862801956934) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102815008776339) (lf 16107044875) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675520925860) (lf 9298194927933650157598) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 15101255833) (lf 107761669537806) (lf 15101255833) (lf 15101255833)) (lf 17114816747)) (node (node (lf 1318945) (lf 1144031966183538774) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 9372080998813587701818) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913288357932333383710) (lf 130852622024736) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 1144052859925168320))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8707754990291166740488) (lf 1613893) (lf 1613893)) (node (lf 62129722662957) (lf 130855843250256) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 6862972507520915324956) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078771784) (lf 7674728317161321299980) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1007715)) (node (node (lf 51131384569883) (lf 878294296783290396) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 8855392010868080934952) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 7231862351899992031258) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 14020088513050138345532)) (node (node (lf 106113677910173) (lf 95667980976156) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 5239505895649074839560) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843361) (lf 108862389141536) (lf 1843361) (lf 1843361)) (lf 3260685))) (node (node (node (lf 9740061028098481635332) (lf 3293521) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 139651399532616) (lf 101716705222821) (lf 101716705222821)) (node (lf 127007083520135) (lf 7231763265011608305676) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135037413930598572) (lf 8707755012281399296048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446959) (lf 9371783744745506291740) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 84671925010446) (lf 14698602707) (lf 14698602707)) (lf 8389566549)) (node (node (lf 121508719730843) (lf 1008913529518686238) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 8117360110635189665818) (lf 51133398294557) (lf 51133398294557)) (lf 139104664395965)) (node (node (lf 1306097770557636643) (lf 95668115193886) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 4228243487) (lf 6051225685288554807304) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 7231916400593078714404) (lf 64328745918533) (lf 64328745918533)) (lf 3162395))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 125354929586206) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 84671522357256) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382180388) (lf 7305757420083579682852) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 92919001325703) (lf 3408215) (lf 92919001325703) (lf 92919001325703)) (node (lf 828759099802173604) (lf 123159664394326) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575395639430) (lf 8781289767206029213708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929839) (lf 8707854091473201627184) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 9150539909450900865052) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995625029) (lf 8707556835206096961550) (lf 51132995625029) (lf 51132995625029)) (lf 16712114405)) (node (node (lf 846764701413228684) (lf 963877534184423468) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414197357364871227) (lf 8412724198492798189612) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 68725718556701) (lf 103364428267546) (lf 68725718556701) (lf 68725718556701)) (lf 17114816751))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208974138999439392) (lf 90169080578056) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1612349146651181094) (lf 103365904662576) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 8855148809891132719132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 8781370831999322030092) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994799) (lf 8707800059272789360708) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416393353) (lf 13087752250) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320616) (lf 9298275991627431346204) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 129751902421006) (lf 1761367) (lf 1761367)) (lf 2039993)) (node (node (lf 105014166282395) (lf 878307492936286266) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 8855392020763685584954) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305367) (lf 90170691190816) (lf 6510305367) (lf 6510305367)) (lf 16980582625))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 116559910174766) (lf 2751782947) (lf 2751782947)) (node (lf 12953460897) (lf 8781442887394336833544) (lf 12953460897) (lf 12953460897)) (node (lf 16040960235) (lf 120959433146436) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598986) (lf 3342701) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 663631) (lf 7305703363693911605260) (lf 663631) (lf 663631)) (node (lf 132507192107185) (lf 129756331606096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043618172539877081226) (lf 16644595832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466983) (lf 8412490009113151242280) (lf 466983) (lf 466983)) (node (lf 15101239449) (lf 8117504219226196017166) (lf 15101239449) (lf 15101239449)) (lf 9372081034554964132026)) (node (node (lf 53328528793625) (lf 1117018065000661092) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899516968988) (lf 9298239993616737894484) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510223393) (lf 96767761055776) (lf 6510223393) (lf 6510223393)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 126456320278586) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 120955406614536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 1949806) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3557007385) (lf 3506553) (lf 3557007385) (lf 3557007385)) (node (lf 1071961176731410598) (lf 6862999529118679597084) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 108861046964236) (lf 132506252353737) (lf 132506252353737)) (lf 2007251)) (node (node (lf 51129505521677) (lf 878307490923020316) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 8855446054063609479208) (lf 3825541145) (lf 3825541145)) (node (lf 745555) (lf 96767358402586) (lf 745555) (lf 745555)) (lf 139105067180253)) (node (node (lf 123705863938201) (lf 116558702215196) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 8117197971152999383048) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 130852622024736) (lf 7181492323) (lf 7181492323)) (lf 3244303)))) (node (node (node (node (lf 548871) (lf 3522851) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 139648580960286) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 6936696422425988169736) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 8117450188125295378468) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 110512261243017) (lf 3178845) (lf 110512261243017) (lf 110512261243017)) (node (lf 828759099802157192) (lf 131956428636256) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120453641) (lf 7305604284502109274124) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 7305793462074738245692) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429642887) (lf 10470121500) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333678120) (lf 9150593952646429409308) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820741) (lf 87970459942926) (lf 6241820741) (lf 6241820741)) (lf 16980549845)) (node (node (lf 990895282853224588) (lf 1116999921515298860) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528610971) (lf 9372080991117006307372) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492372788973043740) (lf 8707745992987516633114) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140204511707326))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 109962706092076) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 107761266884616) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 120958090969136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3424613) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 6420223628153316507676) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 90169349013516) (lf 745551) (lf 745551)) (node (lf 1144046262788374702) (lf 130855037943876) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85232590831888008332066826) (lf 14228676692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1080969475564863656) (lf 9150341752166807830558) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430036119) (lf 96766553096206) (lf 14430036119) (lf 14430036119)) (lf 8523833435)) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 9150620990736868098106) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510272543) (lf 103364830920736) (lf 6510272543) (lf 6510272543)) (lf 16712081633))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 131953073193006) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 7305793433487435923464) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 120959567364166) (lf 16846282987) (lf 16846282987))) (node (node (lf 86871016292486) (lf 3441009) (lf 86871016292486) (lf 86871016292486)) (node (lf 61026049777679) (lf 8264916049926136627228) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 8707655913298387664908) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 130857722298476) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537319477275) (lf 878297595049787416) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 8855247895680004816936) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 130851414065166) (lf 16711950537) (lf 16711950537)) (lf 68727731888189)) (node (node (lf 53330676293661) (lf 85772107743256) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 9372081013107238862932) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843421) (lf 8707709967489032486944) (lf 1843421) (lf 1843421)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3260747) (lf 10134610055) (lf 10134610055)) (node (lf 89462576903014139050622984) (lf 139650460008506) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026930679425286276) (lf 130851011411976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127639781) (lf 7674728336952530599984) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182836931263069306884) (lf 3375485) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1071961176664227982) (lf 7084387479601361141788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107962577) (lf 8781587004781436207116) (lf 16107962577) (lf 16107962577)) (lf 137455329886418)) (node (node (lf 6241624093) (lf 1144021518205829148) (lf 6241624093) (lf 6241624093)) (node (lf 12416622761) (lf 9372080988917983051816) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 114359544709146) (lf 16846135515) (lf 16846135515)) (lf 16980549853)) (node (node (lf 1008894837821505688) (lf 126454307012636) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 5903597689503081414664) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 108862657576996) (lf 15369789603) (lf 15369789603)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 102265856147496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 8117288043145546956808) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 8707755005684329529380) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379454317793297612932) (lf 3293533) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 136354743648356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1477224663142154248) (lf 8707556834106585333772) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 110621361578709332567834702) (lf 8781541995173441486908) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3825410057) (lf 13087522846) (lf 3825410057) (lf 3825410057)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 7231862345302922264590) (lf 14832804051) (lf 14832804051)) (lf 16443416757)) (node (node (lf 18144022421519) (lf 878304193998700596) (lf 18144022421519) (lf 18144022421519)) (node (lf 137451571470490) (lf 9150539919346505515054) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053766813) (lf 108861986488346) (lf 139103053766813) (lf 139103053766813)) (lf 17114833089))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 125355869110316) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 1114120) (lf 106115557171361) (lf 106115557171361)) (node (lf 130857387475110) (lf 107764756545596) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 85771370446980) (lf 3408231) (lf 85771370446980) (lf 85771370446980)) (node (lf 130304812884133) (lf 8264898035527627112476) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063621130) (lf 107761535320076) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129856946257) (lf 8781587036667273412678) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 8855392005370522796062) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 8117414147233648443406) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 855771900802187406) (lf 1116999922857476160) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221912093) (lf 9372026955618059157562) (lf 35738221912093) (lf 35738221912093)) (node (lf 8523538463) (lf 120957017227296) (lf 8523538463) (lf 8523538463)) (lf 1144052860462170336))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 123157382692916) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 7674737322161552801800) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 120960238452816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 221203) (lf 3391859) (lf 221203) (lf 221203)) (node (lf 97318524477583) (lf 9150359765465805717532) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 103363488743436) (lf 7449731087) (lf 7449731087)) (lf 1085498367919390896)) (node (node (lf 6241361947) (lf 1116999920173121560) (lf 6241361947) (lf 6241361947)) (node (lf 104465954029718) (lf 9297996775047603634216) (lf 104465954029718) (lf 104465954029718)) (node (lf 1008923978503880856) (lf 90170288537626) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 14020088513050675347548)) (node (node (lf 10625756967207516225564) (lf 86871887822876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 9372063014101892137072) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 107762877497376) (lf 15101304993) (lf 15101304993)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 6051171644292049518604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399416036) (lf 7674737344151785357360) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182981059645553131524) (lf 3473789) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62125695688749) (lf 8855274910680699322396) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 129751768203276) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 121506840682651) (lf 878304192522305566) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 7084387488397454164012) (lf 12953526425) (lf 12953526425)) (node (lf 1126020867820241050) (lf 130852219371546) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16980353213)) (node (node (lf 1008911880453062808) (lf 139648446742556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 8117206978352254140424) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 129753378816036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326229)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 123156577386536) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806208975238779568176) (lf 6936714436824497684488) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074083391570215076) (lf 120957285662756) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 122891) (lf 3277151) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 138555109113976) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 7231844329804901122060) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090799) (lf 130854501072956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893321) (lf 13087653934) (lf 10268893321) (lf 10268893321)) (node (lf 132503030833321) (lf 9298194926834138529820) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443482325) (lf 107761669537806) (lf 16443482325) (lf 16443482325)) (lf 206716307144760)) (node (node (lf 2080563215) (lf 1026927929504596020) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026797) (lf 7084387492795500675124) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008927827197329564) (lf 120956614574106) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17114734817))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 139649520484396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559201) (lf 7674638242969750470664) (lf 12953559201) (lf 12953559201)) (node (lf 7315742819) (lf 129754989428796) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025444) (lf 9150341751067296202780) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 1146892) (lf 1794187) (lf 1794187)) (node (lf 1657386792662171696) (lf 129755660517446) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 6862900449933387776138) (lf 16107266160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134153036562613) (lf 9150666011339979096094) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711868617) (lf 8707745986390446866446) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 18144022470681) (lf 1035951072684589152) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 8855446067257749012544) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913288357932064948254) (lf 7231916398394055458848) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 1144050660901912768))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 105565599039546) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 8117504215927661133832) (lf 55531042054213) (lf 55531042054213)) (node (lf 68727060930605) (lf 1802332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 8264925057125391384604) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791076936) (lf 8117450174931155845132) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 811091)) (node (node (lf 2214830093) (lf 774704907143184412) (lf 2214830093) (lf 2214830093)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 7674584209669826576410) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 14020088509751603462204)) (node (node (lf 123705863954589) (lf 98966515908636) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 5903588682303826657288) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101206689) (lf 114359947362336) (lf 15101206689) (lf 15101206689)) (lf 3293453))) (node (node (node (lf 9740205143286557491204) (lf 3342673) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318121808009) (lf 123159530176596) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575462789314) (lf 7305550241306580729868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135039063399366828) (lf 114361021104176) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5838725143) (lf 3408255) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 9298023790048298139676) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 6493947546356924235790) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 103914654638221) (lf 1116999920575774750) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 8265096202707324796972) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 96767358402586) (lf 68725718605853) (lf 68725718605853)) (lf 139104127525053)) (node (node (lf 11208532131) (lf 98966650126366) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 84671522357256) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 8117360116132747804708) (lf 59930162274341) (lf 59930162274341)) (lf 3195163))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 90119) (lf 90119)) (node (lf 55528088969251) (lf 131951999451166) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114341567) (lf 8781343808202534502408) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 103365099356196) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 792726454291169416) (lf 131955757547606) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 5903651734897633214476) (lf 1646665) (lf 1646665)) (node (lf 69826572574823) (lf 8781641067768174051376) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 1597451) (lf 14429642899) (lf 14429642899)) (node (lf 91882494649641645491191848) (lf 9298113862040845713436) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6241820755) (lf 6051252710184853962766) (lf 6241820755) (lf 6241820755)) (lf 16712114389)) (node (node (lf 990895282853224602) (lf 1008913530458210348) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11585104751533025091610) (lf 8855446056262632734764) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441861204) (lf 8781496940485470027802) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816703))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 98967589650476) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 8781388844198808289288) (lf 106115691421873) (lf 106115691421873)) (node (lf 1612345298024710182) (lf 107763951239216) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 9297870667660967264284) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 90169349013516) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 120959433146436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828750302635278472) (lf 12886040640) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080961229026328744) (lf 9372062967922403770396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839151175) (lf 130851414065166) (lf 5839151175) (lf 5839151175)) (lf 2056315)) (node (node (lf 88521357582479) (lf 963877535123947578) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 9150539925943575281722) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620443) (lf 7231862355198526914592) (lf 8523620443) (lf 8523620443)) (lf 16980582593))) (node (node (node (lf 565253) (lf 3375425) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 117659421818926) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 7231970428395444469768) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726115) (lf 1605700) (lf 15906726115) (lf 15906726115))) (node (node (lf 81605370723245044522893318) (lf 3162479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 6862963500321660567580) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 7674638245168773726220) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 130855843250256) (lf 16175194321) (lf 16175194321))) (node (node (lf 1286173) (lf 16912572540) (lf 1286173) (lf 1286173)) (node (lf 1396149973103722518) (lf 8855211866882985787432) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711852233) (lf 114358739402766) (lf 16711852233) (lf 16711852233)) (lf 2072701)) (node (node (lf 53330676293663) (lf 1135032463510175844) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187765) (lf 9372026969911710318676) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332555735073) (lf 8707655924293503942688) (lf 53332555735073) (lf 53332555735073)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3539273) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 131953878499386) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 8707854069482969071624) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314358828) (lf 103365904662576) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5704491033) (lf 3539321) (lf 5704491033) (lf 5704491033)) (node (lf 1071953480082833550) (lf 7084360458003596869660) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131956429430984) (lf 8781541968785162420236) (lf 131956429430984) (lf 131956429430984)) (lf 2056419)) (node (node (lf 51131384602653) (lf 963877533110681628) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639529) (lf 9298167911833444024360) (lf 8120639529) (lf 8120639529)) (node (lf 1007707) (lf 103364428267546) (lf 1007707) (lf 1007707)) (lf 139105067180221)) (node (node (lf 123708011454621) (lf 117658213859356) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 76974940848136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913024035) (lf 96768029491236) (lf 6913024035) (lf 6913024035)) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 94569274638376) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 7231844327605877866504) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 107763145932836) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 756688309476966532) (lf 3195229) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 7674539165976971395084) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 8117450201319434911804) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7895918115861830975622) (lf 10469531676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333661736) (lf 9298167905236374257692) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7852499029) (lf 90169483231246) (lf 7852499029) (lf 7852499029)) (lf 16980549813)) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 104466222637210) (lf 8855274920576303972398) (lf 104466222637210) (lf 104466222637210)) (node (lf 12839492374438441811996) (lf 8781532969282489057306) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114833145))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 116559775957036) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575601) (lf 108860778528776) (lf 12953575601) (lf 12953575601)) (node (lf 130857387704518) (lf 1441840) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 9887652997285959254020) (lf 3457381) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 6641584557038233780252) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 8707601870102859120652) (lf 876623) (lf 876623)) (node (lf 1144046262788341934) (lf 8781713136357328388164) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 85232590957989897477251082) (lf 14362894422) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 9297915704756752678942) (lf 1482805) (lf 1482805)) (node (lf 118211594469526) (lf 8707655914397899292686) (lf 118211594469526) (lf 118211594469526)) (lf 8523833403)) (node (node (lf 7010483411371519295630) (lf 963877535526600768) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 9298194943326812946490) (lf 35738221977645) (lf 35738221977645)) (node (lf 8523620383) (lf 107762877497376) (lf 8523620383) (lf 8523620383)) (lf 16712081601))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 11342766243) (lf 102266661453876) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 8117450172732132589576) (lf 680003) (lf 680003)) (node (lf 1126030764565946594) (lf 1622086) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95667109314694) (lf 3457393) (lf 95667109314694) (lf 95667109314694)) (node (lf 61027123585039) (lf 8412490002516081475612) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 7231970430594467725324) (lf 5302181903) (lf 5302181903)) (lf 16175177905)) (node (node (lf 51129505521691) (lf 878304192119652376) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564839) (lf 7822257249148155150376) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 6936696432321592819738) (lf 15101141145) (lf 15101141145)) (lf 68727329366109)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 9298276032309361573990) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 7305793446681575456800) (lf 15101304993) (lf 15101304993)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145828) (lf 109964048269376) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670170696942895236) (lf 8781713103371979554824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091621) (lf 8117450194722365145136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981046451145162756) (lf 3391869) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 120955675049996) (lf 131956429430984) (lf 131956429430984)) (lf 2007157)) (node (node (lf 51131384569869) (lf 878296495940796446) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 120956614574106) (lf 14832853147) (lf 14832853147)) (lf 16980549821)) (node (node (lf 8265006124671624773784) (lf 131951865233436) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 6051171642093026263048) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 114360215797796) (lf 15772475619) (lf 15772475619)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 105564391079976) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260897) (lf 87970057289736) (lf 35738356260897) (lf 35738356260897)) (node (lf 1099008066820260004) (lf 8781541981979301953572) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538393350157) (lf 138553766936676) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614661) (lf 8781343810401557757964) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 114361826410556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428900450345598984) (lf 11275427880) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 9298185919634883772444) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 8781388847497343172622) (lf 14295916741) (lf 14295916741)) (lf 9298276040562678857908)) (node (node (lf 2214846479) (lf 878307492533633076) (lf 2214846479) (lf 2214846479)) (node (lf 137451705688218) (lf 8855446057362144362542) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890928797) (lf 8781541976481743814682) (lf 123709890928797) (lf 123709890928797)) (lf 17114800369))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 131952938975276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 129751499767816) (lf 12953559225) (lf 12953559225)) (node (lf 1071983720075411622) (lf 108864268189756) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 94567463469188) (lf 3424615) (lf 94567463469188) (lf 94567463469188)) (node (lf 130303739076749) (lf 8412471988117571960860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 108861046964236) (lf 1794243) (lf 1794243)) (node (lf 62129856946225) (lf 120959567364166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702859460773) (lf 9150539910550412492830) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150809) (lf 103363622961166) (lf 14430150809) (lf 14430150809)) (lf 16980599003)) (node (node (lf 855771900802154638) (lf 1008923977362178134) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913288357932333449294) (lf 1310752) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 1144052860462170304))) (node (node (node (lf 882795696314450053) (lf 3293509) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11745419427) (lf 125356405981236) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 8117459179931387346952) (lf 1728707) (lf 1728707)) (node (lf 59930565189677) (lf 1704016) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 9297933718055750565916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 8707709956493916209164) (lf 1712209) (lf 1712209)) (lf 1007733)) (node (node (lf 33537051025421) (lf 1144021517937393688) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 6493992588950267789338) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 14020088513050675347516)) (node (node (lf 10625756967207516209176) (lf 92369446043676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9372081028500401651824) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 8707745996286051516448) (lf 1843409) (lf 1843409)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 125357748158536) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 78074720927756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 8117459201921619902512) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10182981059645553180676) (lf 3539325) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416622121) (lf 9150422815860589019164) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 130851279847436) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 103914386186381) (lf 878307491057238046) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 7822257251347178405932) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 7231916395095520575514) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 1335331) (lf 92369580261406) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 78074452492296) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 130852890460196) (lf 1876069) (lf 1876069)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779568160) (lf 7231862342004387381256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099008066820014244) (lf 8707854084876131860516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 59927477723173) (lf 8855446045267516456984) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 8117288045344570212364) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735783) (lf 108864805060676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349897) (lf 12080734260) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607917) (lf 9150666010240467468316) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443416773) (lf 108861181181966) (lf 16443416773) (lf 16443416773)) (lf 206716307144760)) (node (node (lf 4228112399) (lf 1080971125033140276) (lf 4228112399) (lf 4228112399)) (node (lf 35738222026781) (lf 9298023803242437673012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 129752707727386) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114734785))) (node (node (node (lf 106501) (lf 3440955) (lf 106501) (lf 106501)) (node (lf 8412526040113556504708) (lf 102266258800686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 8117360100739585015816) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255283307) (lf 130854501072956) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961448981879698046982) (lf 3195245) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1062946280693858444) (lf 9297915703657241051164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 129751768203276) (lf 1925259) (lf 1925259)) (node (lf 1657386792661942320) (lf 130855172161606) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 8043492070650799079562) (lf 16107044931) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134152768102564) (lf 9298239963929923944478) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430052505) (lf 7674737325460087685134) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 35736342749213) (lf 1117015865977405536) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 8855464092651374805076) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 7305703374689027883040) (lf 1843297) (lf 1843297)) (lf 1135043461647171776))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 116560715481146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910847266882) (lf 114358336749576) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68726792429613) (lf 129757136912476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 115459056910483) (lf 3424633) (lf 115459056910483) (lf 115459056910483)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099144) (lf 107761535320076) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1666398940121808978)) (node (node (lf 4093911069) (lf 878296495806578716) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 9298113868637915480104) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139)) (lf 16980599021)) (node (node (lf 106113677910169) (lf 102265050841116) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 76974940848136) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 8781587015776552484896) (lf 6913040483) (lf 6913040483)) (lf 3326221))) (node (node (node (lf 9740205152082650513412) (lf 3162451) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 125358553464916) (lf 101716168319113) (lf 101716168319113)) (node (lf 963880284776317062) (lf 7674485122781442850828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 8707800048277673082928) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 8265096193911231774748) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 6936669404126758780942) (lf 14698569875) (lf 14698569875)) (lf 7852564565)) (node (node (lf 121506840682637) (lf 1144021518340046878) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 9150539918246993887276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 8707655920994969059354) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 15235063971) (lf 102265185058846) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 6936669400828223897608) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382426148) (lf 8707655926492527198244) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p33008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32266c18c9b1912053c6694d83a0c6052c0b28d82a0c737240ac8d4e99670a6c65950618f9a1f5e47587d6a0bf08a4143505d88ae1302804c29b2011416e229805508d94166089807c9127224c4648854a0af0dcc0fa50558996393a829c7530cc5414625184e8a03b14347554d518f120b8435640d181460342648c3752086049a643cc8702c605340b38c90990f35440b7815b190d354664f81571aa1034606680d1004e4072827c4a909cd413620d830a916f238445b504b89ea1bb246ac8d50dbd4126012823aa08f162445fd00110e91fbe45f88eb10e9020e47587ee8103020c0008080a08b04440f9504386a2111a81fc453207e166a820c7db100e075a81fc5210a3240c23f8c8d90fe1228e46f88a28ff71fec474884e910f2384443503d84a20b9281dc1130962074481cc7fb11d2200a81bc37d06a940d6032804b012540ce2e6859e901321144045031898240be326864b0dd940b605180d0a057106c0ea50298a6a1ee2813c453009e129c2364eb5898a134475a502581aa03b2811c5d309d1408662c82671c25407e37186e70efd407634e84c0a0371c0c3bf50198816405e39c8390a02b11643765013809602d2808c11100f5210e4758842a01f0dd4223500d9fc207ca7d2c5dd1f8912c625884ad1f49402e2ee84eca0130b0451b500780ca3c92802c74107211f7e42287dea007146c2ce48079192201a7ffcfff10654006475888e906720cc1a34fff91c223fa7fec0a31fee005c0664ff981423fe27fdc0a31ff301940664ff781463fd60bf80b49fe700dc0554ff1905221ea7f7c18103e93fb601b807e8fff23243ff4feb8ec61dbc3764fe980d6126c2404fe79fbe02aa7f2c2a706453f8e46188949fc310c422183549fbf3b8c3314fdd8e8e198a7edc7230dd93f663df86a30f7120a644f88289faf21f444b84dd095a16227cdc0431f3502ee014801b01753f5604d803f02ba02a27e9c1a703520d527e8c2491d9d230e44f88c29f9f01542374fcd809e129c2374fcb86f60a2a7e4c7290d161e0a7e3c36f06793f1636384ec9f8701f43f0c7e111d21f2a7e0c34d069206e2438c87109693efe42888749f7b010c7ddc0ab1f7313747dbc7df108a21f27dac5cf0b3d3ece205838e9edf02ac3ec807f0f9f23643e748f99ede23e27d8c7e31f5f23ac45f4fad82560e1a7d5c34d069206ba7d4c8fb11f13e9e2b4819b02593e9606a812c9f473e640554fa18fc6214647588509f3f04b47cecee70fa93e6e05484611f331f7c42288589f2f217c46c87e49f2b22644748872907723ec41d4f93881e0b8a7c8cea71b16056466f4f8f9cfa39e42448e709f1b09543194f599eb224327c5c0fd09e214a27c4c02100323e1e0908090836b1bdc0da4f85895213a27c1c12103dd3e06254828a9eff145437641b586ba06d27bec4110d4609441764f7b88221aaa7bcc34f06920a2a7bbc26f1def0d1c77b88149eeb054c0b4816d192120be01580190a6e14fc23547c78f8e20ba440c8f111013d6605280a11eb20294050815d029205846484f7387ae0dac7b8c70f06793dbe47d88da9ed30d9c7b44f6d9eca09ca40dc8d110353dae42488df91c2237a64cc15919313da61398f678e3e3d9640d88d111c53d8e1b5833c9ec336946dc82a1193106d638f8333105623720d8c1b106a206d27accf5902d605546434f5f83a63d763eb8f5b91d62012425c7c710953d6605280a1193e05446a84f579b3a33bc0a58de091a7172c2ce47f78fee045a45cc8d111711f263e488d30dbd3d562f48632905723c441548318f9220c41a348199092238440c48b391f622ca3fbc7f711c22122467c8d1119d3d4e39986ec9ea31c4c19f4f4f85ae0d527a6c1210129307e6108489183d3d2e39f86ec921301e44844f499bce38c41508cb09e8f0a8c7124f4587ea3d0e39583849e83082c1374883916623ec40a42e991f6220a173c2e7069e0ba23f9c8c90fe53cfe2b7813e9e7b06940d083549e771ce41ca4f398e161dfc79bc6e70c2d3cd6386877e8c3f09642f886308c331864371861e9e6705fc02980b49e631c4430a4f2f86f20a2a796c0511e2d10be220842f06a902de05082b700a202da795c8c110a723644294f2980a611b2240c45509013c9e0508053016d0a3615480b6850f0a1c1a5828c9e4b028c0674f2384b63c862f486309e3f010414980ab1e3b0c243eb88eb10493c6e05180cd019e024c048810b081e0de41174f1981421154038803309d202d406780cd020a04cc20781dd03653c5e05080b69e2b051c2d047c581561f643e2885308c53c4e2c58f118fb63c3e46488929e1b112c2fe84629e17112c2fe804908c53c2632284c09e0f1b442764f0590ae204e44f88129e070b2c77e4ee180823b84055c09b01553c06024826709163bfe02e807e9dfb02740614efb86f20a12442c6df110a23c446a485b91d2216a77cc6b70cc13bde47d88309deb0b1435983269de709f40494ef180c6030a777c6c309d53bb63ea8eeb91d21f82774c11906a93b9e47487fa9dcb1ff447587e29dc7230c44f87dc9dc3084c3ec881191b22042452c8a7114908be12a8354843b087411780329dbf0fc40e384229dbb1a9c76dc25b0c6d3b6612a86309daf14bc081855c9dab177c2ff4ed380e61212768c35707361072767c5df0c49089e10c82270065) (ReplayFast.packedGroup 6 0x45ae090909ea2d302ac8b3cf9908c545963f187d70155458e32491618c8e1bb28afc0d502a2229a8aec477058a1884355515ba0d61bb432484c0a2b3114c26051578ee219ea8aacf550d55454e2958500a2a3098403f514f8fc201ea8a6c54b03e944b6269912ca29700b411d51498c22416a899c29304ce44cc1204f9788ee3e5c77851478526099c8a2cff320c23fb28a1c00b1dc1450603888e91e4a0b547e9843f227f048c0fa513d8ae21bb289dc5df0492189437f88b510da17fa82ec6750eef1ddc3b2906b20ba1bb289cc409202d43960a890e4a26f4184054510f8c8a0aac887513585263c04899d0611fe544c60b5850d11a944be42887cf21fb43f47f9512d83360302847c0550c22423a877c04f21dd44ae2538090a2531dac37651278ee219d2892c49b0c22425a891c04f024243ba890c50d08c140ee155903aa23f0ac4793511d86ca445a88dc0550c2211c288cc7bf0f7a1ccc3c6440d881a1cfc3c646df8bfe226436f51179172202a88ac1a30315444e066806d06a94446322910f8d8a19da860c4d5218112d63ff84b4a21b17dc33b510b809a019413e91098242023a883c56910e2200409651058c92191c881c5170a3e1bb281dc04d0d8a09f41939081065a0b5c774903aa20315842c44ee9823e3ba287fc7df0151043e296810ea1fb010c245824121f7082c23150f98942024a87bc85d0fae02a287ac1110a0603ba879c051055202ca878c4f901bd43be24d806b012143b624c8f28a1d703540aa812c821304140848032a1d33bac06050e78ffe1f9c06050e581aa04b2871c6b304c20caa870c053211d437e2fc81faa1bb008c04850db9b0643663888616a1af129c6c150d5808a085c07a85f721a7140c23850d18a6e11fa822c4152089433e2fb8212a19b424c23150cb89161182864c121012d431e4468588a18b41fc04750c380a602d2860c05b1e0542fe0ac80aca17b11140f550bb888a07ca43fc87f116942e62b08870a16f01c416280d2a16b07f401950b3888a1b24195490590822412858c16b015942be33184b30b1542b630586130dd942ae0ce8838a153143423250a78e0a17a430b50a5823223aa851c04f00d6126c04950a18ac6035409848618d2e227c430509f809a09f40475089885a422284ec0370151426e16e8f24a10f15a4463507980b6030281dd089011d3e9e14d8ff29f3f0b748164f9b80b63bf27bbc07101a507ee0fd880a9e371cfc20683909da30b2c77848fb8336229c478c009018123be31d82cb0d3123ae13c828106a923a603880cc91c3016c3ea8eeb1df9236601b8f7691af019478d48d581363e6a468c14920751f1602187c4918f00fc7cf48af898641e204cc4c3013122b614c8cb29157112c84348a7813e3e9a146c0a105191186225846088cb112c232445f8896117a231c44b08c504c604f8130825f027c0974477889a11da096c09f0259031604e80c4817f027405f40c7813a031a060c09d018111d62268474909b0fb476840a9813602a2056c09b015902be04d80ae8f8721343e14841909a21023fcc84d0ff120ce4708832908b23844564801908a20023fac8450fe91fae42287ea906f23ac41b401591d60052407c8eb101d2226453888890cb229c43241fb91a207ea44cc8d1115d2076468881c90ff23c446a486f91e223ba436c8f1115520f6478883c903f23ec40f485f91b2217a279c8e909e52036474880c8f8323a43e0486b91d2231a434c8e911311b7e46b86de89e721fc27944b590da12d241bc86b096920d643784b4901b21a425a4347906e0d1a405c835068d07ee40581fa8f8720340fd40158f8600523e0c7c1002942660b880b49de3133c04e8ef0a12f013c2364fcd88a63f327c2c5d91f093f261fe8fc89f9f114c7e74f3f814a3cfa0a0c0a5028104f6052813c828702940a14145814a0512242c455090911f622a847c81a7028c0694ed388aa3b4a09fc0a5027d140622b85008173028405c40b3814202ca241c455090511fe22a847e8beb11642fa446988a611a2238c45308e111be229846e88db114c23640cd8146033205ac0a10169424622990909e53114c79448c98a06167244ec8c911393e7e04d815101aa3e7c057509589420242849c8510f99424602a85210c2611c2801c5cf200541ae2b6906a9e7b0a0413c8f3c8197028c0d18f3f03e2008c06d842d087e032c465c2d506a9227e44f88caa11f114c28d8470a11b0b74355508b824207d2235c04f08a6146c253846aa11310fc83f40c380c6027422687cd0fc6217403e807f0182030c23a80fb07f6091c7bb508780860a842fe87c4a10b02743e687e300fa03040889083831e07b283fc06720fd420621682db065541e604d9078a0ff01a41aa4ff581423fd283ec63b0d313dde7f6807d06ca3dda441c88304dd41ee7958660a02702840bf9012a0ef1224021907709bd41e601b90788fa721143e95079a0ee0262799c0a11e6541de43a87d70151026624684de812f025c00b8098a0eb114c28d805508d541ce2e884eca0e31d4c2c5424180ba3fb211cc241003a08e2067c0a300de0b7c067506f8e161dfa836c1ab06a941ae2b586ec9d6b132c75a506983122762833c8db0e3520e61a3884d1071406e3dd901b0f791ff647587fca0cb23fc831c8df0e353d6e0eb888f9eb6223a6c1c45308d5)) (q (ReplayFast.packedGroup 6 0x4c8665685fd19e94c7e02d80bea63b0ff4418531b8e5249e43ac886f11f9119e11984670c314c6626480c4818f018c26780c6a62f132426f53159f7e137a989c04708c14c4626f8047253132a614d8295053232a2987c4bb0d8219d2986c6f723d94c2e3e388f6a61320ec47653079b1634ec8ba8cdea60b010c7d18460a607130c26f530180b601fa97fc15701591f1622587c4a5fb3bac77852fba2e24be677288a6a5ef41fc04a44798a5e11e42ae52f58d8e139a979c63b098e2032978c6bb09c14bbe32a880ca1d3016c87487d4a5db138c33084870bee11ba975c29b0d6e198a974c04b01214b9e0b5929d25cb3c442c452e3a5421224970c87510a244828eec5c50ad2064c8ee87d4a5bf01ac23f52dd8ac2131441b508b888a422a29ac53508fd4b6e3ec87d710a621d423084dd0a0616fc2d152d9899241e296bc2d3103e205296ac06308ed4b4e94889f0a5a34a8c7f952cf881e0b928e5c14923954a7e3eb8eeb253e02a2966c04324954b2e048809304a23bea964c091012609448e052c78096476a962c18325870ab405c52c1803602d295fc37905113f7e7ef80aea57b10e419452bb80c611d295cc04f093647ca95bd0a101ea0e9c2c652b58ea61632875c56321d54ace2479120a563224c2c652af8bb610f40fa52ad9002225a955c4612553224c2c452a783460332952cfb709c14a8e01b805b1f3603047f6807d07f603e4178824711b14a862449230a53f0004060529d807e05ac054529b80ba11d294ccfbf08c1464602180a88fdb044c0a480d501de1fb47758ee723214a5e00b80230ade05e40a18f3f0166167c20583cf202d4a5625080950a8211fa949c24904e14a46379871aa51f1a84946c25b0c614a2e1288284a51300cc12b83549033206421152878e6a1cdc260528587fa1e0a170c2e1035240b2941c48909b94a062e984eca4ff1cbc1c3527d8df616143ac527b80e23c9293cc7290f0549de035847f0a76024220fc3f3083d49d61f8841ea4e70f7c7e3527187e249be1b1871d1ed6107a936c4af10ee137a935c6bb013149a626484df246a3bf2908c6450cf13c3604e819b0ad24844060485d8fb21f5c4298f0d10ba118a933d06b0eca166a932c041054202aa931c0010151498636286aaa4bf170426d5227a44e0262912c165244a48c292ec4130f1948ae2e6922a910716742d1855f0e8e203445e8662851b0144146485d80ba1f3442e807d00fe11dc1b28882a4b721fc7e8482d903620b240bc26f102e17fa065c1750195496625d8676a4af05d492ac56f0b39205e4368816a4a71c747b5841ca0b300e482c52518a2a14748b1524fa49a3edc918524d806e492e0b280a8a49348bc26e524782fe45ea922c56f0285490e091811b06a9490687487caa2c319f433b873522c148fe375864ea47b19243238521247714643765239888a0cb291bd0e910e548d63f5887ca467203443952318b8e1372917c7d310f948b602e9137806e44da915c7710b3548a630882ab08e2441433b522790be21da8aac6450d8a0b7406791550ced48967db80a8a44722fc2c75221806e198490fcee3015548767db80aaa437158c41b510781aa441a90cc03f0155485e18480c510473bac411521589a6065c062503188aa40c2909c6450d5948463f588709f433e8423151ff8e2647fa109c46310ae216440987d30426483e005807e9e03122c01e8f0087271ce41c9520d852a18ec41a91c2a4173c14109520984c20c9a780cf010bfa4332903c00900f520d64618834a40b01242fe8464a407018c26780c0a4030d4c0db51ff84620cea8fecff9081e401a8fdc5b923f3149423f51f78596031280cc143203204fa8fac4a123e701ac24088d708fd3c0e26a8f02a3e305e405a51ef8a1a44844499100a3db0d7438e51eb86a60b920d6c1ad1e7d47a642a88590fe61f4c8f2d1e501dd477e023805d0916477a8f3c59f0b3a1c3439a86eca3cb002403e51e381aa46a28f0c05b008e477e82c90932243011c89051dd90d216e28edc2b11e2d47660cb85c32331475e2b9857123ab181c30686eca3a71f8c7d78ef8a3a344048c791cf8fd6225a8e6c697113e1fa28c8c05b2321472e01c805b20b21f343e587fd1dd646428e4c19120f1471e28d84991b05471612c85f10405470e2fe8ef98c763be28d8c04f08a6425c6c18607220a46c488151c1824a04741aa51bf8fae3f528dec70b0c2d46ee268880c919703344658f24a373459c05751b785be0b841aa51b580ca427a465c40f119546ce02680651de544062e19100a36315cc26041ad835a40162609005028546be3e687d7213946b60c780d28447088c01951ab869206ca8d4c193234f15a409651a58b9a166a89bc15d226e41628d1c52d06a94686036806f06a9467e02a85730ae242b4238506d835a41b2441c24911063f4281cd03903a5439e2b1819121ce04b28cec0250479466e22a8f08a333463c0e99197900e1f9a8cac04d0121464e03a8354a31f134c8c75191832212c625880c0a31f065c060518d88160e428c5c063099e06440a5918981823bb405451878c22443a8c2c05b00f9460e8b380a8a303012c05a517f856e45f602880b2a2f70ac405c51799f3242a28bbc293015545d60cd88c6a2cb4594778517386e60a128b8c4d3033603128b7c21b006545b60678fd31ff5) (ReplayFast.packedGroup 6 0x4cae99591e2a90f0b2c97d548589123c2a842c05b2109520e03e83fb048e03e446c5481898a170426e547f898a51b2a3ec05b231d51ee2b0858aa8f31f244768758a02b115c80a4f199e2e1274038927b1e3223a4275848104ae103c18a86a105c947960c780cc835b05e42b780a1016a006c00f81aca3c705248f142b7856e19ea7ebc4ad09b91fd62e3848f007a143408981611fae1f4c3fa91e4a8ef131c35a84dea4130b149045475889a1584265880ca00715bc0ba9002a6e316242628f0f26e151ce26991faa8e3013c24d8d82a8df213c42c88531dd61f4c43b8efd00fe0be426f520ba416118aa36c5c509b94aee24592baa8d7014c28d8d82a7d3065c26985c30ac24fa2a34c4c92461519e26980c0a8cb140c9d454638bb213ba8ddc56123755186032909aa333065c8cc513981aa031a1e7c3cf2271517e1fc872f070a24143c150b588aa01d485a4d4f8336353aa29c72b0eb1322637c9452990f321c644545d8e2a3f1aa2dc24d0d123b3aa2cc3b70cbe1d5aa2bc6f328ab0d9c38e54538cbe1cac1d58756a8a30da49a4544f86ce1c82831d06311e547b646f871c8fef03e41b087f724e93d0e41d8f428def107437b91ec88131024171544d8de21c72a25c6f706655126387833aa88f09f411d54458e560e1aa21c4090d5947b67b591eca8831324874d0e9213950fe7d48782a87b1d64a1dc86f11b949be378926ea8731dd42cf51af806e016c8d7807ea6871b149a1543786da1c4c116833ea86b17dc8c1481986be2064137543386e20cf28aec3710e120cea419c4cf22b92086419882105a550c6162832aa85f1c547b1542d8d9e50ae3b98678a8530abc33c54278efa19e2498c935126200caa12c49d09dd4fa69f485b8914f1fac45040c78336229c77280c6a8470de41aa4823818a208c185542189c23fc4185541f83463fe2a0ec1650159506e026833504fe08daa0cc30906be0c2aa0bc291209950560c19400a82705e40595177808245da9fec76d27f950463bd86eca81f099c149830ea81b14b43168354a8170a449d95409a1820b2ca0348d182a6064420d811311a14d4e2699352a80f208c184540180a25002468c8d103a2465c83c54058b8e1382a01c05105663c5aa00c2b301654ffe91784e2a7fb1d8437653e580ba12349f253fb80e223a423f818f0a4a16e29fcc5d909d14f969f28098a7ef3aa48758d8ca7eb0dbc19c53f38a4a121245fc8bf0b154fc616e927aa46748cc26d419580be06540605241a48201f29f7c18f082a0752824c017209121862668861273d4fb624f93eb80d612029f4c8a10fd603029f3c4c900b6137c9f2d22f00fd4f8e2468099245e09029f0c04b1e2d3fbe21c8feea7bf05f415680b2a7bb05e48c053db81b6068409f53d986da0ce29ebc17d01654f5613b81fd046d4f4e78880aca7a309f419653cf8c1e182437653cda54a4a729e5c1dd11d14f262e093c7898a1382237c04f08dd3f7e3a9863b1fbd4f161fb8838a78709249e0c5df0c4d4efe038862b09014ef626386b509c14eee26384dea77318ec32186dea2bb018c775885b22ba3bf29dbc23b047207fc19b86eca76b0ae405c53b388360c3a9c8c4a9009649dc9c853b18ac6053c09650d78096435a9d7c1670b86158483853ad8fde19829d5c03d091e1182964d00723fa4b229d4c04308c14e9e24b846890ff177c31f887f1d9d47ee2b088691dd6170c8c7819700b247ea9d2c05b2546082c7f644e78b96139a335c4bb0cd616829d1c5cb27431274274539f80ba11da9cec29b015523260a388c8a7371f4c04053999126161a9cbc0cd03e601b40378fe0a72b175c27753938dc6148a9c8c49f09d143fe2c590ff112d4e3e06e8500a71b3e74054538b8ee619f2219c43304f60cb2972d2e50159464e0399192a71300fc0548fb7260549560bc9254a70f0d4c145538586f2049a9c1c8fb0fa94ca63599328a7033b142448ebca6ff075c7ae8fd49b9b05a40ae8dcca6fb055c47d537b80a611c29bcc05b09924926924807ca6ef3b5c2a9537580ba122c03e53739ece09ba9b8c87909b93ee67dc80a8a6df1154260536d829646429b5c07108fd4da62478c6aa6cf21b446e5365893211a29b1c48f09b9467600b919ca6c3131c35c84dea35b46b40e8518d8286463409f535f805a08f29aec39d14a14d6e26792baa6b327344ee80e913c94d5e26484dca6ab03544535353833641e29a8c16901514d3e14e80aea69b278c4f2845d13d54d2e0bf80b8a6931bd438e5347830602ca5ceca3309b228b25b7d0ad00aa11c2564c3b507760ea45ce4ac596de4d14562839b15914d165b7839f074a2dc29a1c2ab24214d0602d924100fd39a67318b75854638ea098c0d5007e39a40984b6f958e2dbc1d88b74a65b0a5c7a38e30996332c466bd32d19ad32c699f8f4719614cfe6ff8ccc9bd30a6414a8de8a67b03fc0dc533b807a433499b53399f7e137299bc48f007a01f299ac04301554cce2648efc9f87016c7e18efca6630604997c7750b454cb614d8dfe91f73b9c77584d311f54cae3ff8878a6531f5c43a84de9e0b1b04908421788c63c1410b51838086460a993c10700654c9631584849cd31ffc3ed80ae9c131c5419f4df985460a846fc4dff9c1239a414e8dfe9c130a5c1498e0899af32a466b8caf852232ba991c1050065))) (q (q (ReplayFast.packedGroup 6 0x4ece35d82992765563e0ff85f4a35b398c61a91ad0fea3972ac6c5252a8146b6a3f941510fa202443b87cf10f620a435d811320b2016471d841b209a057c16291ac861b0c347bb558b8eda166aaafc09f2abd562631d8662ab0f448463250af85321d4c0b390ae81c7038c3e0526d8d7649b2ac2c09f29fd560e43b947eab031bfc454ced51d9e22cc4545055a0aa395aabfc1fd0479557e2b192f2a0ab235caaf8cbd20aa398a8f5c35123d5441e04f9106aafb10141ec8446aaf71bac30a4da98bfa36a282ad0551b6d55e6a7e8d64aaef0ecc0da55618bfa5582abac54f0a92166a82ad0551c5d38ce31d8e32aadf1fec74150558d7655bc1309054aae708941b683db0671415682a82c5200d55c62e68a8caadf131481a80650096023c2a4854f023a55bc92a91fd03663fe282ac04b1e2e0a3c82a8ff0aadf528472e4da3a912368aab6c6b9128155ae0c182bc9fe3137c7f88308aad309fc13b8354aacf18eca7e556581fe0d52826c2992099558e0c99554a4db3c2c02485fd052a214c936907aaac318ec83d555f997a55762508cacaab71ad474555598d723b3285bc30b031e42daaabc02d046d55560a6902aaaa7104420187b8a0a70a64829554f8ac6553aaa8c48919c9223e0eb888f0b1d553e0a78588aa9b0374817520d88964832997c17b0b9a4cba863c5610b86058428690c6aa974bcc439554981b60512aa3c1792a8b15bc2d0554391861992aa0c1930ad216e225ac09f0ad212d48f1553f82c21434880553d8ade0502a9dc5cd2a5d53f604f94fcaa73173492a52cf8bfa0a5433052c991d24b3c93d48d791ae4b22a9ac405088d4b2624392c919d632b4a10ceb10916317a964c487091e122462c8ce5195b019402592c891af121c038847f090232b4a108ceb11ae0814143845b0c323b1473e8c5f0bfa099c50f5421890e123c61a8071090211fc46b8cbc995b5084656848700e2120493d88e9081e096c17286a508fe042c6758e1900a202cca9a8177036532b6243953300e2120423f91f311ae01346565533891e30d29d6d3ad278d5086147848700e2120423f88e924f6042c162825b081e0b9435295392a6654d42478c6b182e312c62084c50b8a106c35d9420aa6b063c0518e970366532c6ee8ec51cfa3b040b385c3275e223c8155533aa66123ca9a8be6aa6754cc675553980e2120423f91f311ae013415f5537aa5e16743bd906aaa6b0acc612553385663862a98d52f0eda41aaa97c59f0b461474835552d82c60752111c235044554ae11c8f730659452e00d914aaa5336cc8f78e54a2a301648a89048aa4f0a746f7552588aa12ac4955523897619e2465c07111d2069c465552183460502335c67d0cd619eaa8fc16b02d23722954c50d25524482a8dc4a12a3554760578f9908c1546e0909516aa27544c6fb551985b206a406955178116025a3fdd1210ff643aaa8ac4891d6d544e14e8e3eaa23143470e550f855e1df433e548fa91e4482a86c04329db487426f53238efa53b4a85461f82d63782045d27b05b223a403282810c3e022c240847f021608ba30fc28124f60b6416a88e908aa518403291f329c2121430f9322aa170abca13550982ca4402a83c6750976166aa82c4cd2535540ea63947eaa03478c60154ff898a53f62b4880c81db044c82c800901d9539613d94e4825f15a40c9812ea9f7122426f54f9a02e050aa7bc489260553d60c0856f1f6953ce0ba81a31e7e008c06654f184fe023aa77c48727f10c36162830ca27b15cc89e54ed8976167a9e3c5c5278d3efe3eb94e889c711847df84e2a9d712ec33d54e990ea4f22a73d2a50151539619a823886771c4c19d54e38dc21b9c30d51139fa6444aa70c10b06a9537e1f1813507d153764358872a647019405188eb01164c8aa6dc43f06595366a639302a9af118ca6acfbf290152de2549492a8b317dc3a3867ca89712bca5b520b8092482a7efc2a31fbd3c362698f0ca1cf053c87348d78096235a9a2c6f928b11fde0e187f695932b249a252a189864a8299dc48f26754a560359294a2eb15a48ba413182a204c2938c6f124e149de250927691df1adc47752bb899e4aea9a8c04726a11fb601c87eca5ff0a8c97f532d87324cb26fcc29b1bf13d1e14d8f46a2630dec94544f3889644c2227c44f09e542a602390a886bb0d74a2553d5809a4f5296ac4cf25a94cc62ea9330a4ff0fe493f50a182aa428283dd07b08c550be1ea942ea9a7014c6c14e0986de3822939c70f24e553462df859ea99f531c26f54cd88720cb2a65c56f26dd5326035849f1de5531e7df8462a98b15bc0ba859ea987100c17554c18efa526aa5fc6b70d2d52f62b085b8a9771a442dd54b98d1616eaa5bc5610b821a1434893c91f2a16ea7bdcf7b0d51511e0269446a96b069421681f0a96717a476c54b182423fba8bcc04322f24a72464d3a911924642a57c44b11a952b62869204a957171c2c454a980a602caa53c49b212d52962529096a94715b48ea533780ba4cdaa50d2e12461527e261848d273d52762e584e8a3870a548e1549b8ade05ec2d051ef82c247ba852d49b01224294049549b80d2019c77488eb012d526615c8f16a92f170ca4ac56125cd524e36884ea9de70134779549185963c7aa47cf99216152368e08094a91750147db941c9f0f01947c35489a8fe) (ReplayFast.packedGroup 6 0x57146125483808622aca415431aa661b2402180ab0fae132422288ab28623092ae4cd23040a5724ae695330546010c26484450136112c8668c6d189618ec35a931710ea1f5c4288837015211842bd850326623192866c4c9219a1acc98b92a390e621dc77587cf2545573669195c9040a010c17795332905572e1d98a26a90702ac3ec87cf0faa3bac26495b718da016c7cd80c1290601faae4c4450d92572461a848f21995726a99804301561f5c36484c9088a50c461a55c78c761ad433155c58bfa198631d86b50cc1570e1508c1aab83140c94cd29909bd56fe153832c9fbf05bc7ef531fa4ba07ba866c05b051e010c7d082c5064a09849f3807f0cb643327d0c05b008613249348f9b0cb63e8283ed477098e1ad483e46af85b61e2435748d983e60cac0c782c5263d0b3607c83fb059a236242ec04310b9567e3eb8851119150c602d87cd0fc63fb47cd8261286102fe0c780be8afb010c42c87df015e213c04d844b0c76482c2be959e9eff14747bf55bd8086166c2cf8503028e5472addc56f02f6167aadcc15101514c5635a84c7262956de35a84c729d951ee2e1947aab6b09841978238aa7b05d4a9e52b58a1a158495a55b389160902071c0e300f9568e8438d98ab2f132ca7e538d9d6237749168c5ea353052c9c691a8ab2728d4321c5fd1c310c361868e568acf190c2b3880caadf14bc2a955678ade05128d4c14b2351556634185b6861b38bc18693698d76398a6a8c8f90f051a9e27a852e861b0c34aac8489091e121c021809b0896559cac9959700e212043109369273a1f743ea87d7113e21d43538c6d098e18ec979956f27791a9e243807108fe14b4240862d098a13842df8fe124f61a9c3508d510f794da624384892b264da2acbc30d2ab2123c24384892ace3164ac9c0431fc6048404b82612b2649ec1628f1f1c420a6c78ecf1d2739564e130806500863af414d939d0fba20a418482c51e4938062638e00aaf312242478c58aacf559c6db556f8b4e1a52ab3c30d0086398c9ce93038fae21d49e3521d8912393a89dc4c72a1940be90e93029aa314ac29680710a7a1c943918481205e18b46a88354a25f21d443b912f22755566aac8e2eaac3039c99b485d89862172aacc30d1cc61aec021939d0fae21d426284dea83f06042d14e15852638529f9c36b06a94f5e3eb88510152039c9d4516d80ca568c8b651f3894201348f953b9852637d2970c05127ad4ab6038848124f6096c9644fe3809a3e1a6abd3f32131136e26894fc861b395c1868cbd1aae136a719d5b3255a43aa700c63b0d2d355e24784871aae36060258c349aaf3e1c61a48839fc6199a26dc30d197a136ca0f47fb8d6a55822f0cfe103e1136e3fd85e12ab2559c02893f3098a220c2e08d570d6a4b8426d4d579b0238049dc8f0a910738cc262844b2af21ad444195972ade37f2441c4c5007a112c9a585cf02fe0a3c83d85fd1aae027ca7e8883109e140c9d555798896360470094fd2adf213c7855567aab217843fd84c52132112c71995b52ab655e2aacc5e124da1aec3fd844b098a137c439955900a24fccab355598d76131426f887510a221cc22590991fee4484730863b29fa35ba2f0c5e11d1153762e091212773224cad94d65857a4d2a2f0c7fb2ab235949f987fb277217829f9c017254d4ee66b28051098a137c43a88512756140c9a59331057935963fd90991fee55642f0c4c509be21cc4348e5f0b8217840388d648bc315846b98e51013e17826b2c8e924f64b240c7825b27e652f23fdd5930ff6005c066818f034635949dc956e8ff7564c3fd806d2132033c17095b724863594a6e95b0ab6f564cada47fba13203340c795b50ff63592adacff71d05564eada95b700a2564aadbd5b52b6e1aecad555b79fee3972adac45b2b6a520443a8851203a4eaaadad3b91d9156ce2b1850d02aa1622ad8c5db201956be9709480a9bb063c3fd541f861a32f4a6e8c29061a32f4a6e8e89283e012c80990992b5d2a4e30c8a92ab5f1314aad844b1c663a0cabcd25f2af221caa0fd41f1882033c17080650242012c8098ff9011e063c0d384c51d0617042b095af10ea226c26d85bb0d661e042ed8fe10f7a0dec8b655af90a23c2cab48de6a83f310c8098ff9283e3a140c787fb1afd4f5e15993d6a9bb398ca6e8c34a773033c170911324864ee2ad6c2990ea6199aa6ec04b2132404c35d94dd1b3a56ae970925ea9bb3fe40c790130ff639729dccff72696173c0bf805103ea10d415e507da9ba41f22f0c4c5007a112c26f93e510ea21cc1338851106e216c89d93ab08c6178494d86ff0a4e4ee2ad4c6412771497e262925eab4f517419e870f0b4556963ba87beab47013408f94f0ab43100c172430d861a395a812c14d02260cc4812559f88c656767958664ab3718ec8dd55998e8e168a7adc5c3275e059c7ad520f88961584406520b8c76133440651e98c76133441b5055807a3c2c2fe829504ce216490587d3241d235e01e8113224214340b091e8861b415446b830d1979565ea7e8d7a9fbb05e42b780b31fba1682186c30d1c5d56563a08394a35b18b4242513b80ba130c01e887510e621dc428885b0f9e4eac231939f227601fa186cdb7235a564c73141c3831e070c18655679bee355426295669fbb0a3c7ee5593a4da37caac8d20f0421)) (q (ReplayFast.packedGroup 6 0x101c356513b85aa3f9616c91c09f430b5c7d048d391a603b49e8827d054e1f142fb904922763f9472b518b808602ac8a0c7d710ea51fa89dc8d3008602ac3eb887528fe238283ec43b0659234e07688d3290646cc254948301da234ca3080bf1b6e41f472b8e651c9e1ad4885c15d271141f625091b29fcb12a47794f6f8da64e52469c0ed017e010c2258f6f290653246db8d231c9e05748c588d509e635c42818e5d0ade05ec4694f6f91c2348c7b78e569f430b6c1aa4f6f82ba010c05491830fae196c43a93169c473edc96646cb8d9641ca70cc6d320e5384e778868925a903b60768c348353050c06e86ec81db06a40768e191c2644dc4704e19a91e4e8c72e4e1380ba393a42ec49d09cd0c8e2eb84ec8353395c61a82ef008603b419180ab10ba06a4709927b1c9d384e076804311c2348c0e2c0ab0fae21d43ea8eeb09923f7c83c81c526ad03b69e8828f11c2010c0ae81131faa460c3ec85f70f9e1fc404095b501d9238605f8db6835302fc16281a91b6e348c16e88e11cc9309642d87d491d7153c2d148e1a8ee10ce8df8874837b132443a887310ee1f5c77587cf213a41e40de9184862b10ec19441a9808613247d088e1015502fe05f81a9090e0c54219857d80ca546406981a711d510ce05f831524f606a424395792862508218ac0bf0352121c18a83df85b20b54864828122250c5605f82d905ba0b540d48487062a50c424386512a665084474807126d612040d3852b0c620d5492186e30dce10fc13d878d0bb61c948a084790f720dfc1ef85990efd0c560d48487286202fc16c82dd05aa06a422295332842176c47481a706aa1c9488c81a90866194422d8619062a54ccac94433ab8606a605f81a9221602fc0d480652a325184a41857d1c2610ca2bec57d184910cea4180bf035251842198e5a9c2702fca4181a928c2135c2198e64835302fc0d4909b00b20b7436490b32bbe09840218f6f186930960218e2308c621643ef80af028e11142ee94310da607d42a8911890c3216c94d41a983523992321c27b1fa506a60d486d3201515f605f863b08961b4c9408df32b7e3c2c4278e5d0c8615f4727464391d2068c26d8d70835306a41918e568c4715d426044338f8a010cadb864286471ad489d41a99cca0a8c14780bf0c460c8c792806f10c240b40d48f2500de10ca430c6d32bc10c8e05f862324f60c8c1518e3b186a393c72b8fe50d6a5762191c0bf0c4649ec14782a10546010c7038e19184a384c21e86b506464f92311c2a3054202fc17782c505aa0b643118df308670a3c71d91130da610ca311c45b2a9612ac31d82a3054206ec71d8c351cae393c21e86b520fa4f8c4308a6f0c4620661f98818aa97112c47481a31cae552c6b848eb91d64322af3d5bf1469579661a848b1c9d578e25491b2abc30ca4193843f0511577e17080cf05ba0a3c194843f2225577624e84808647098419154e5854e53929b9c36726e5576e44f887b28ed576613093e29fcb10e47f2554b8ad2552a7ccd0b11f3242a27a7cf4f0ccd388e2fe8e22abaf134c40655d5804a007404855d38e263f1a8b5c06b22d5574603584828ef71da43bd906b0dda14542958501004611faae1d5c30542123c6f755cf84c2357aae6c1691d3157260b48e96a483016c92055bf8bfa37ca689c2a10546344aaa5c09b29f3552ca3b541b8b9e507aa06c5bf26ad487e2598586a2d3006ca7c509f82d202ba7efcff320c246126afc4392b7d195e2fb9168817f02fc32b8fdf05420a8c24384450086176c090809703ea42ec13e8147031e381c0548fef02e61f5470e8d5f1dce43aa7efc657017e348c0908445090e50c47ef8043012e176c0fa90bb028e02bc3ea8eeb031e098484f85fd1cae13248a180c0a13f45d479e8d5e9fbf121c13e90c88caf195c05f84a92861195e9e8921f0d921acc05f8d231fbe0a3c15186571d2e048413e84450646427c012941b0bb642ec207907e8caf09f4222828f06460b14021809b0896132498b887510e61f5c4288eeb0152118c23080c5028e195c0c7883703e215ec2ea8e5c9fbf010cabf8ec71fbe3a5ca58948f1d813f7e021863b20f617dcabf844507323f7c76085d5281a57168ba8d98aaff1324a7654b18baa52c290fd21f27a1520e1508df2a7a322ac6f9521f817e111413e93d106560a3c691921f1cad503613e804d02ea07d4a5a811f1dd2569cabf521f858a09f402180ab09921f54adb8eeb1cca3bf484082d700b23ba484f50cda91e352205fd0cd017e1b4c72b42cd89aa016c3ea87d91dd61f3c0608efd059a01f205fcd23219a02fa7a7c043243d23663df87bb0e4a1e24258d19308fe5034240411ba90607d205fc4b102360a3c2228e570bba0cb41948261058a30d402d91af1fda051c3e581f11dd602fa08dc11b0963121ca188e568237523c222804311b2121ca188c5f1d823fcc2ed87d50fb23bac77387cf00b612c4088811b024601ec130832b058a3d3c7cd84d51d8d3d3e8408f4e896307d40f9814702ea063c2588d9891b31114ae285dd11b241cc63248d980863fcc02d88d8ab8b11140218c5f1d823fcc02d85d511b31f543ec8eeb0f9e01f403f811104c22362a41c0ff03e150c63699462a19b111469195c928620a84612848f219950c6ae480431a460bbc05587dd118650c4a41848f18da) (q (ReplayFast.packedGroup 6 0x545e16c8c50aa270d9c13755118ea6163aa7fc70f06813ffe20c8ffea9eb013c2538f86a96f121c9fd5493a926478a9a7c157269d52b62b481930296026c26891a9015200443ea87d710d253fc43a85bb0d064f1a9a7c041269d429602784a72149524eaa094839002228216cd483200e019416a82d928c3013c2539460a907022c7235461a38202428daccdf0542383a83ec981041a26227f2c33104291fbe3f786608117022c7f28df3236a401c8fe907ca09f122475f4fe59fca51847324fe58116012c032904f090e024c13c80911fca401a827c08b209e4f848038311095240d2827d04f262a395a827d04f1cc54c5698a8f0a8ff701243fd53598ffa226c2dd520989a212d28f2c4b30b7545064298464a2775544675408b811632f2827c08b118f4b1c65e4635a7ea025a2beccd5029a3282045d04f11a6398ca5b863528c2116c045857d00ca546409091b52276231c2be8121236a139e2738df2a27710e43679482918f15f403292a700ca35c42b491e5118d3c5609085db217527b62ca867a91ab17540fa457d8afa18d682792088afb44ec827857d2a5236dc82791408afb15f40459493051e401c82786350632388a335c0430fae2144054846308c2051c33546358efa543ca91912f0bee150c78a91828afb401c16a94610116128431a94931b6e413c053844b00ee0bbca56818d0afa057446a89ed0a060a04046833926b152b6a899527276305742638fd523061f5c2fb8875276257c24f6c6ff13ae27b41248f692a2227c4106915d13b9524e6db808b209e51842508eb51cae17147de48c980862322a41c7732716538c3c687bb0a9a1eda89dd1b52276401a83ec2d52381388e157907c94df17343b887ba939f388c950457d82ba460a18ac2af0d9e0c521efc0ff0365022e04583df0afa022a18bc145027e05cc1c8408ba09e401ca41808b1b6e0c5c16c82d50086395c8e08e4f0986273c53781c9039e3ee2a41d00705b20b54af9507d8d9e41f29d8c6b309bd45068a08fd4a3671df4add504f890e413c9d89493236652746db94ad2906398aa56c15d008602bc3ec88531be63974a568e62a763121c80382d505b24ec48d75411801e08529d8d1c12a2d4e963ba95ba8ed31da4a084b9d973a28da991ce51054237b290ed2a50155413e827951b235f487472b50cd8a1a3972827c487017e524c7314d9980b64162280c5150a0123c613d827506a9138e0c888f12761072e0e584e289cf0a7471d44e389e63972122c4f31d81072e1228d232412072c27184e71cad138e9048d23048a072c02184c909c6232605593051f7a1f6428185bf10a6118c2fb8d9889c7482469182450396138c46495f10bee460c0ae81691b95072e46486b30da2395c021957f262e0a3c43a87d701523f549a881470396372a464c6cf1192413c72b48c98d9e010c46480ab0fb2214c23185f7260a140c2648fbd0b7e36663b8950691930a3c36785cf2bd9091669188d305de57e49048d231b3209144648c3511a60bbc02d91af226e051c0b48ddd2646372a464c28f2412348c6cc82450086132427188c90b7e4d5c43a887310ee1f5c77587cf01524334af0424591a60bbc35986d1274a317c6ee824502ba46ba9d2c043099255fc98b887510e621dc3eb88511dd61f3c7ea8463274a305a6ccc8d305de57ec6cc86d12501366662f8245235e57240a8877d29ea3662afdc8d305de173c46495f9848a30d2464c8c90d660a3caf644e3855e138a464c0432afe4c5c14788750fae214405493511192051c0a8856f03963612afbc06b093e11faafac46308c219ae2fb85030cd553360c08439055e1df41f4950f286e5332af9d1c1012d549ea938e96abe30a3caf7c7710cf957b63b8912eabd70834513528389864a0aaf4c5d91e0d4c8e2e59322848b010c05587d910a6118c982844b0dfe02ac3ec87cf0faa026c1224c4998920a7461155e398560a7460d55e182ba05a460651af8086112c8d754d182ba05a4684520f86965342271d50f09c6072a897c67d2a46138c2cf50fd89864d8c2618043013621d443988770fae21443e790fd225e118c230920f2bbf1bfc28295a8a6ff05749bf42459fbe016c980836501c6081c12251afa306235405487d90f9e1f5437f809b00b646bc8c280e30416045412255c390a2039c23044e78952139a827c5d9209d53461a482eca2c30abc33e877922c14e2e157938aa993010c05587d710ea1f5442d8eeb27a24d5a2f1ceeb10b64f42122c2450bc6205aa1ac4d32481138e0a394348397010c27185f708c6214c43b9357262e16fc3599322838307040e59240a91f4c5c35990cc89c71df4a87918b11c21acc25d850329a2138a904c8d31cc5462e3be867aa19b4c049048f9a9deb016c98084c9262e3bf41308ef49c0f0b14130832496eb3bac7cd48e18efa19aa469c8e111a603b48c58b750086523c0b180af0fb2214c2308f0b2bc63864a8848d396ea03b48c588d30086238470394c92b86058c05787d5219a577c727474b8e96198aaefceeb2a9543365ba80ed23164334aecc4a92939570e0218d371d2656d60319593815654ce3ea8eeb231d381e47088d31c0e058ca99554b832e480aa99c04316ea02bc3ec88532b7e118a703c8ab1c0d462e72b88e116ea462aa47c8d31c752dd64698b74a7a34d6c2d69202a37f) (ReplayFast.packedGroup 6 0x47dab30c4a328d5597e3508f22acbb01cc06d847f02163cfa895c04f2255385614d8e14a1bb006c86e53b985364ee2858c45d145d3c4e0b58f132161596e14d91749bff006c01180929bf337e46ff56598c763c32b2bc025003a024ab2ac50d13c9387e149829b1c3d594eb0e82e4aca3100c20781f2ac9f103ca704c178086305c0575407a80e3bf2945c319251547660b091d8ac9b018c8e8529788aa02840bc856f0b961404260929723ce17bc240564b89464fe2b24c19b21d63b9490156478bee462ab22c43503e91a96352825b2a09590ea84816523a2225c00090e58fbe492a7cec03f21ca3e74adc564182ba3d7c7ea563f82f2430a7dac7711f6940ce3b89032ac7b065c2e085610b12223444b8f0f1dd6202443c80c503aa0bec9e4563b8a6e43bab1cc503292958de2fb937aa56b05b495a40e38072038ab1ad1d51e5158ce28d8c490c1a181c835922aa1670b7485956318bd21202b17c5f70cf958b615c9346ac571ae4775887328092016aaa88051006138e3fe8eeb09c546c605291b0838b010c225809b0ac620343ea81c4ac53005c03a8f2108d90b363ea8eeb21820b32b13c8f9261942be2e386bb280a21d48008faf215d589615c8f058ee63c12b11d4a721b251c2b10c6c309d9500635c84c709c1496e01b80ae8be305dca00425984b217c43194aed8322480a416c333105a09c2564c5df24b52b165628ac915da2b941ce8ae695db0ebc1d18aec9c4b0a74712410181fe0404066561f8c8e17d229ac5470a6943c6082813321e15876792840f0199187eb0e861f194158760b0815d19dd586e3978384a96b1dc478241c582b202a2097c037091a04bc14781c489fb1234261924e820f13f408380dea2d305e42b785cf1fea167ca5a9168ac331734a1c546780b6519a50bca21142e0bec5085617808255fa913d227293d58560388480825b1ff4096561389923e6a045c08b039557ae50795eb1469507e3be941eac2305f49da560f891e4d8491a90c0ac1b0a14047560b85b20c32b04c171230152562e09494ac0f12248c152db8086460c055814725b54aae2e380472942143425692aaa4db122493652e389864b8ab02c04b2931580e35d93e494eb123482c4a5194a229741d38a74a91f3bb48c8529f90ea4a7c43941bd8912072a097c4c9006e12340de812f09ba070484e4fe5808a3f92443d001099202742e3814f0ac6501441b86550b151cc602991c6825f00dc26487d50fb21f5c77587cf10ea523a06cc48f0395035e2b481930b8a131401b94ad2352052c00880d901ae42743ea87db0fae3b9c43494fd100e21d409795410b761cc40ea947f07da1e0c24688ff110e14a2930c2dd0c8a49827dcc03f1f712bf657e83a715d9580637e9452abff298452a839b14e157f615c80b2abf70a8493295ef9dc61982adbc48f11a554460b39510ab4f0374856555f8b9a1572a8dc055238d48662e184d1243154162f78630a7631c4c376521983a652f443488029c434c0c7ea45018a56140270ec42f2231383e0c7839b03a129eeaaf8872899b0a84adb40ed9b6e486472b80ed05b2569ca8d8e0f099a00ec246805d20b24ec43e692c50106391c8618f2702f20ac46cf90251d351336239845b0956123402e84cd0226416499d87cd0f961f3c2fb885110b621dc9d5949f2a0a53ec9b185030d0e149435985bf0aa629ec731878f056219f2707ce1d1c42447c7074e1d891a0174710811311ae4cec70e85f72ac157b61568f26ab4f0b6472b95f918694e36246938ca763123402e84cd20b21f3c43b92311cbe447c722538d80ba57cc04c5219851a03b2885c48728d5232628194d281db03b44648cea8a0303742804ddd86de569a464c0ed05b2317c076847305b22324a10938c919303b4464910b1bba01747519137090e41d2885c09b01da1134885863b1bba3f547609141a3761f52885c0ed119211cc16c8ea31d8a4524243938c982f45043ec49cf806e01f4830921881db0b649d880ed17ce1224266805d1942044ca509059267633bc3e785f710ee53eca3b86b3189233d2076d3b10912232416c80ed182e442c4e7809b091213340ae907723061acc2fb8c48939f273c6324c1781da305aac1c6cf2bdd55863678c4881db122416c80ed2a4e12242668de30556528c27984df26c6378435985bf2bd9528e43a88770fae21443e7909d2ac24eaa9d8c8c905b24ec4a518be719be123402e84cd20b21f3c43b923128ee33bc67a877105561844367867ca94732849d8c8c9099a0b646db955118a24ec4a51910b090e541c83a8c64aa0f171c9e6510ba216528e35a8c6aa7634524243815d2712015435992289193395ca5188c927620b642448be700ba41643e79582a76323246504c498b9a1dc4a8392510ce92326a518db72bf6273c24482d901da026c2668c6b18ca057483b86b31192273c244815d230617dc9d8938b1891569621d95a4abf7122491655178bee541aa51d5172a36395c6db848d00ba1334aa895f919ea41643e78877246233bc28d85cd0d9e1dc491595070ad6528aafcc48d277701749dd55f390ee1f3c82c55f191be4a429acc19323c615a49ac55e186f60a22ae4c5c5295956ee0c99086aa2f545c72b8cdf1baa5546246922ca7771ad482c922f277554a62468ea2aa4f122c916551b85b230d260bc2d9182d))))) (q (q (q (ReplayFast.packedGroup 6 0x6cab61c36f2d8546b6372833c95e7077c5794acd87562b32542c075235923ae47596cf28ba0dbc9fa833d0dca1b845b78a85088a049a542ca8505b2121c72396d1839632f2475c8eb03c65b440c248eb91d65b4614693f4ad930dbcb6448eb950a51747b984450a9e23ac0c696b18ade166a7b3c2d91906022c69d48eb86de11145428127011a517419e87130e124fd447596bf1ece5ac4b684f67840a0bbc1898f66ada7051c6ee8f74ada304f48a593f4aa8b07f411d48eb888a051c7b995452d9e23ac64356cfa1e64fd2475cf73028e2a14a2e88eaaa8b051ca2e9545028e4fd4879861ea6e7091c9b94f6793ae27944ed89f1048e544c1b386f51ecd439e7488c4b091e439a7bacf752acf33540b58e98950b2a149fa552995962bbc1d58b069de73bcc53583a914753bce1e083ad14512a469908cde950b3f1c389836f2d7e2a44a2e8445150a43cc7e7861f2a512a46a2e8fcf2d7e0dbc5428ddd21e607a409382d904fa37fc5798f3f02ae54a2542c1e3024e09f40268b7b1bfe3bcc20290490552559a2beca91150a16d4501415782ae15f4649415782ae36140b18d5282af055c0a58dca82b7056c6e58d85029e3a620add6cf1aa6056c6f05529a69a391a7b2d4211eca54a474f56cf82ce05346ce4af3880a2bcab66c40727e55ac60ef842f03fa5ac2136c3671ece09b2b65c40304b64fca579caf3035d5b260f18126ad8f0dbc09356c59f9a049aab3c18d2ace0612b61c33d0dca037a579c1b702792b3e58b8af307562b3a7efc1cb1a753d96a108c50962300dc7ef4b0b8b0a160c53e4aa9aa261bc45544b099d8233bc75b81bd1d4d2aa67b2871a954719e430a4aa195422a8c58485b516212a8e2d785ad16152a865518aa10b562aa2b60c06f01995afe1b78401067a1b841c856bdad7627a42bf89e4ad7727cc5418581151d5ae603780d2ad6f1d4c0b6850d160d59566788ce102da5952b5acacd15ae15fc56556b38a7e120429756b186de0cf40938713288d093e129824e9193121c46456af80a202d2b56c121094e025a84ac06b02424252b55c5612d531704973525f8ac217042869121109e215442994751e1e21dc2c3865524bd4ba6090806b09424ba2351c6a305c943968728896ad4f15849fd54b9832e158426485c70fc621d444d80c529725012b52c7ef28ed097623e847f0bd209743768f210ae619349b74fb9891a3ee2a1ac19728695a8e0219592a2cf1b3474d46818d024e7a873c1cb19a9410601e91671fe53e5e03184cf1f2d221e926816520810046264819121ce030400887e31dd621cc44356a1832e47daa11c065019e0244049961d0202508ab4fc4c9109e214c775885b10ee480c9ad85ad09b91d6e112875aad3b02341bc83190515093e1278032ad371bcc38e56998d9a5092973c50d25cd5046a0880f4ad2f094417556958912234a784c0a31e115a4e2ea96918ee2168a911c5c7244648c2ac8d5ef0159209e01d8825104e203c3e79590ad1f37cc741826718c95a362fe8ea6ad17175c9d04f3789524e526d4c6d3064517b63708f36840717b410146e78dd61b9c2ba4b339b52378a311cb3f16661a2c5a045f38062080c37586e70be6188a6a7c72f0f0534266a78d089203233c4805689869e0d24141534183364d02271c4c909c651a28e0c7d7238221d494150f7806e43dc96a56878c8a4562b27c52523f7134c0b291faa95b171402194ac9dcb457c7729352abf705ac7dc5483a1d6520ca5e524980ba4922a4bc5fd2bf547062f187d4a23b1434a4b488b907220342de888b173f15942944b7b812e024c03491c096e744743124b7196e62dc41e083bb173d2dc65b98b7b077e2dc25b9c3b507720ec45b94f318e22148c3758f30a2630c4489854498e561d5c984d309070d3d0610695768ebb091c1788f408eb70db4a2446d784a2593a212c75b0dae1d72210c42506861082b42c34b2d070d4c093568180d6126c02790ef012614dca5995d0acff51fc91a918eacfb463c91a93c69dff00ec1338efeacf7013c24d806b012959e6625932d84ce37ca81cc193207144fe2ed913e9c7b4cb471e5601874e5802712c2931c4945a69629168ab2f06ec0765579889a565aaadc6bb2ab55086abc9420aafb076cabe54cb814a532a477c4d511dd587e304961eac370fe4b0d45018ae214029c5c6cf271551361b3944c8187133c061487f8bf621fa802c0a52009479e25d91e6acef175c97a53e982264762931c0d502aa4bea8fdd1fb27d21f549315441832e5102b15c1a311d156e6261962b1da14a9e03292a6a46f132402d923726c53e5e35686a9058a18847cb4861891a132c2b495b91f3a1f542d68860aceb134c04e8eeb101a00348c754bf819e0b848895039a3c617140a48113207144fe221913e9c031ad470052ed8c761344a5f520b889a482a7a3d2e50fba1f5c28188c310ea4bb271ecf471c79532624494c8a05f010c244902ea1a343442375673816e582a271c87509c621cab38c03b04ce01fab0fc1ff0c56587a8c2c4df245e46122bcc8750af24ef2b37c4992291455684d807122a943ee01e87cf10a643ec980566d891e1feab01c2672c054926261848d249120d631d88351df1185e3758616acd713bc3388f28acd33dec17152eb8c764baab33c6cd272959962818468acc7121c27951f789aa) (ReplayFast.packedGroup 6 0xf5c1e9867d06de0d3c1ea819d0f661e7c83f83c72a8a024c19f84a10a7e1b8c31788eb005a0b9c12f48eb95e615f21f5c34f07d5154e0b08c9c897f12e433d43eb81464a24792419d810e0dbc0ce8e0904ee094e21e8126833b021c1e983d511c2067472e422b891e54320cec08707a60f541eb867d0f665af404383d707a619f43d98b0a810f0dbca2e96bf11d6021c1a7844703d2077c0f1819d1ee64fd4a1b8225045602cc1f596bd2d7e23ac1b78087069e111c0f481df03c606747b9943727ea089411580b307d651742d182532d86240425f84710cf6154a25fc4bf0972093a480c95d12be093a2a9ce3d15b6332414c965484a75afc475836f010e0d3c22381e903be078c0ce8f73286e4fd413b8225045602cc1f5833d0e121b94a2e825504a605048cf96b30aa61214255900b0f3e292a1f5d45d0b465b4c585814129d63bca0cecf7303390e1e4a0891d05f224620cec36f07d60dbc4758087069e111c0f181e928ba168cb5f8a43033a29acb5f8a6912025afc50a836f11d6021c1a7844703d25afc53096bf11d60dbc043834f088e06ec0ef858513fe1bec0f18b0f11b6237447288b310de22942e485af070e28340948b56870f021c12196bf14da1e7c53386bb05f21ae43aa8a3f0db65b2c3128a64833b290c1b788eb010e0d3c223890103be06742c286fb075a1cac55088f311da237c41d8a0b070e23ac1b78087069e111c0ef8a0894170fdc7d64387961e4d241a18387025627da0cec36f11d6021c1a7844703d22a3c1b788eb010e0d3c22381df1416240452183f70256288cb5f88eb06de021c1a7844703be078c0f4945d0b461604121833d0e2635bc2c0813d0036008c06680b5152e2a74a2b836711b620c40ce8a89190128366bd813d25822832521d45d15060dbc4758087069e111c0f4945d14fa24041b788eb010e0d3c22381df2d7e51742c18a43166e2e9c1fb812b075a1cac1c3884111ee0cf43778aa0948724042c1836f11d6021c1a7844703be5afca2e86f114be290a553d1ed11e5297e2c186f128aa23744378a5f15430eb4a294a4396562d3c1fb812b075a1cac984945292030dbc4758087069e111c0f1945d13ca0dbc4758087069e111c0f181e914861d1c48081df0376087c762879f13d227c42bf871b11ca22942e489ef13aa13642d689e30a7e279a525caa106de46b42974a4391d6021c1b7834f088e077c0f181e913e61e54762490186de0fae384833c830b2bfc37a8b0c810f3dcc043415b93ca1bd44f84087ad9a4fcc202815b1486021c0c283eb1d891ec6112828487d724045218087030a056c9f996db2d9a5afc3d987b113b60dbca2e83eb23fe292c5538b1916022c4c58a8fc9043e4192553c9ef06de0fac8ff8a4b13ea3f2447f88df25a5292e57c8b2915c62c5c5908b250e5e1a2c65987829203290c043818502b64fcc20296db2d9a23acb5f8acf0bee38ec5258dff154e1ecc33e890115ae2c8432d8e309203240432f8e3d1999240656c8ad30d163f2432c89010d792a9ea2e95290b462b34553857f1c5937feb5f96db02b6290c04381851c76292ca2e95291bfe0a5c17a8ed70f66168c5668cbb0afe27ca76bcb2107562bd26ffc15b1486021c0c289d8996757c447f4adb9cce32cc74d4acf9c76290c043818502b65afc1b78acf0e260cf2525cadb15c60eac561421f8dea1bec592418583c60612043ca432d8651740508dff1496078c9398fc72d921b9438493f5009a17348d284b7010e5b5c10f8f169d1b197c755408780d6021cab74b0f86ce4d22578ce97188e12347464aa7961e2a9c2d78b28959b2bc45668b0e9bff290c7f0818714975abc9fa4a43a7e61014b6696bf28ba290c25d8141028a078c93996c900364fd48d2818d149637fc2a7853f0af92dbe7348cf519960a6466a4a43adb65b34475945d16de078c9398fc72d921b94371870927ea013452187b52d6206345258ed70952128405b86330d621b5276bc04d1dad37762e185c11b81290e47596db16de5b240f193f51f8e1c4ca2e8fcd009a49cc20a81110f66153c2e68675031a290c5258ddd143e286c22e8a189497089478b4a43822237745218e671b8a3a247ad8e829487290c17c90cd150129162868d489487292c521845d14893b5e2a9809300d63b5a5b7cb6f0f664fcc202815b2d9a3b164f489d50b5e27d25b7d6db2d7e4fcc2028141027a008c069836f067a1c4c384945d01ba15cc9fa8b6f0ade3dccb6688eb0d5a19d4218841502221ed42a7853b0bae11fc6ee94a11d8a399cb6e8e96a9433b2475b8ec11a923784031955b2cf93b1675a96b71bc63b149c094a09bbb3a446ea8ea71eb63aaa0add3f3080a5b6cb6688eb2d7e051c6ee81e90f66056c09e81410a76008c25d856f0a9e175c06986ad08fe5aec7338e971c725b767498dcb1d3a56e469b56bb82da057c6f0415b9bba17346ee81e902b5377647596bb27e61014b6696bf1ee64fd41b78127009a051c05a945d16160dbc19e87090f6a1b8c37281471bba5b4c09e80231de61b0431896b30af95aee21893f29de70b047798e389617051c58596ba96af399c0a98d7a951305a469a4a0d9cce05a46644a0196ae16145b3457d8afa2a2450685ab14012a262d685af15115b6e20193f2adb3033417156d786de00cc9fa804d024d5b560ef96cf880a)) (q (ReplayFast.packedGroup 6 0x5b2c3438b3a91d7220421380b30f66021c04483d711b62c3c5e982ff010e10ec2e68e2c9103109c3d080870a8a02241e383d7073222045d48bcd179211bc46d944e88df1cbc41d8a0b24fe11bc59c4881884e1e842a28089010e0f1c1cc8881174e2eac378944d0e5250f2440c42701661e843d985450112021c1cc872b0e3e2f0c5e5865d084a23b441d8a0b24fe11bc59b471f810e0e641b386f1154e514a213c5530f421ecc2a28089010e0f1c1eb8399084e2d745b08b5b169e2d7c1fc86f126361a1c3458b592d962d222a9d4370109109e059808701120f1c1eb8399084d144e93f846f82525b52213c7a10f66144c213812902565b545968b2f0dea11ba289cb5516a62d4432e86fb0e3613e6a1d8424884f109c5b58b6d0dea1cac831927c884f49fc397883f1082237c47b927d16d21bd438d40b3810e07a42a28089010a0f4c1ea83c707ae0e64a1b85cd0166187c56a8acb15ae2b1c55583438dea0d0ca2a425f9992094e9bf8dc281670dbc04383d3010a3d4411a83d5016506766c1861a811302142a8808706de3d44044819d024d086e17f8e82833b08d4a1b842b16f5022621e8086810b02242a580891c12021c1e9836f010a10e421381270a264fca042c08706de094c0ce808707aa0f4c0448e090e2a24041eb81210a8a15244758f59010a13e484b8522810b021410d804d04be24c448885831291144e026895e833b24040ce85130aa629e47164513810e0f541e980891c1245f42894553810e0f4c51c8a3507ae0f1c1cc8a3e8a27240465d43219d525a3470640898642240404383d307aa0dbc38f8127085233bc04383d507a60f5c289808906de1c7c093808707aa0f4c21496c511020c841eb8a5f145a28542a989f2945b197c32e87b3177e1614589471f810e0f541eb81e9097e1c7a511cf49052a329a38fc087087222041908901144632ec970871e9447021c190808912020f4c1ea80b9144611a466e4a23945a42c451a488192020674043888103d20f541eb84bf1cbd220619080891202067404383d307aa0f1c1eb836f024e5b145328429194633c467088810a1a058453f8b009103328c6788ce10a1a0584565471f9c5a0a546f8446f8e360d0ea1d945286430dbc1a181e9024e021c1eb83d507a60c842898089033a11bc0b589f313d64d347464513947627642c28a2e86430d0c0f48901010e0f5419089eb02ba36d2190c08707320f5c1e383d314fa2a24480819d06422b3454e43218de6021c1cc83d7078e0f4c0448a7d1512029c480819d159e0a6c150865f0cb628545418a9b1102144c190871f06ce288a440c8811f9e39ba1a1ca7d010e0f4c1ea83c707ae0e641a18a43151128fe5318a3e91474a4445185c88687021c1ea83d7097e0d0a53fcb0715de2c146448a63a8764a42440ca4b1bf91b7613e88ea8687021c0ce890101120d0c72f82a105360dbc36e843b152d1b767e796c5087237f2289c8e311ba226444086030dba144a1a1ca7d0112021c1ea83c707ae0e649a68a15159e197c54a8a7f14c61bc43958aa111e623b446f883b26920d0c1c24acf9202067472f4acd8cbe397a53ec08706de29f41294a979d520a6c7374a7d811229961b78709067e021c1e988eb085655a2044c551011127e61fc86872635022604383d507ae153c25f808713f210e404483d307aa02cc4808a651f9a12a425082d91611299604384392d8d27e604389f908564fca4fcc08707ae0f542a784bf14ca24040ce83d3078e0e644fc8089016629f45258a89946a28ec51c8a3f0df2418a53ec089010e0f4c1b79545011a049a4fcc08707ae0f542a784bf14ca14fc480819d07a6077c05c89f91d920a6c6774a798536397a4fcca31146616b44fc408986de02240934a658a9e240404383d507ae2992536c4c9230929a61868e7294cb12fc7414a5f87aa0f5c25f4a43ad6a297c5218b8894bf16142c18b7c9403297c50085830afe2aca52fcb5f16ce160455f4a4b9c3e33c414a8caa9403280455a4a438b022e0251fca3b145228e43789452942b2a0c54b845d14f128362b7856b01bd24062e6890094134ee47a449f583d25b1a480c08706de2404129495f84ee5512480c08707aa0f5c2d18e09009a0f4c28a8901097a12dc2b7856d01be097c9db4901810e0f541eb859e84bf0134042916e833b021c1e983d507ae53ac0ce88e10a8a167a0cec08707aa0f4c12f8429033a2402214c04b0165067604383d7078e0f541e9819d04be10a4a75867d028605040118405036e0b6479286c105c924064af808707aa0674b66825f08525b3c7628087033a097c2148f571202324c0b28d5292bf021c1eb83d30f6619f24aec19b1c6524064808f5691d701348248092885310a4774425f833a021cb63842927e5067604383d306de097c21c819d03fa511c093419d810e0f4c12f83d5276a10e40ce8e0911c223aa480c14f193112fe58596bc84bf097c1f5c08706de094a12fc19d010e0f4c12f8e0903fa013411d425f810e0f5c1e9867d0d82021c1e983d511c20d3c1b7907f07ae19f49da819d097e19441e3839902421e7c12f89012a8a0fac19f86e50dde037c094861f13e6277c4fa83f92891240602688eb9be6187c4eb89eb0416276212fc08707ae0f4c33e83d50f6604843cf88e1276a0f1c12f801b15e6187c762425f810e) (q (ReplayFast.packedGroup 6 0x4ed235fc01b027d18a6245939e8c4751cc3ea46038c76135443845538c423802289c5610b8243fa27cceed28cd12fe2a385430f7d11be2ec84a309dd11968e588c90fd909b602d826c85cb0b9481644278b8652f21fcc49d2c290f5e01b83d701550fd67f98ee31df10fae16584d5280d0f5e83095b2870b123c9f343838bbe22d443686028687148c23c42d384fa5ab2168c17d218509b6775933284a7296c1cd8a6a84371f7410f88c30a06566433340b3891e00f402d84c90cb6137c9348a6d27ce21cc12383651dd61d74060881507f603e44184089891e29b2043c05b267502161f58121010e0f541eb80b3043602141368399078e0224129822d0a92168c25f861f13ca275c4f9815b13e2277ca29943b161d09b6042821b04da08d41168092854b37746e1426d86de021c215907e84bf114c22c861a84a7021c1e983d50851087e0218fa308c9086e042836f1ea107a63a290148333114c33c861c82570a8473140b38aa602cc09581e90b0a06643d080870856151404483d3078e0e649f9824313ea01dc10f865d04a6055410d8b4f174e51341b38f6c8437097c3788bcb043649fc5e0883d2d9623f47e48b9484bf1cac3ab944911e60fe446f8bcb289a2d82129c2ff05ea2d845a78b492d96517c3438b58843f2d0c5c18b7f16ee51341b387290de20fe446d88e311ba3ea440d886f0f0609cc35b875684370fe4343927f120a49e20f4c0870a8a02141eb81e9043650dc5af421b810e0e641eb8545025607a41e38ba90f422f3423788db0112513c5e441e983321e84043808907a60f1c1eb81e916f22edc5dd855305a22d520f4c1990f42021c21581e901120f5c10d8bd90dea4fcc044808707ae2f641e98b8d010a0dbc1219437024e2db403b82ff1ed1086e0cc812b0f421ecc043842b0732086c46d945f0112021c1eb868b0d0e087c5878b992d962f3a10fc08707ae0dbc54c96cb045e2d2a10dc83b1f52188a0ccc12b01661e843d985450112021c1e383d70732086c0cc88db10763ea410f858517ae188c5d9421f978e2e94397927f141604a4b6a8b3484372f4c2c28bc28333021c2a283d70f661c6c37a86f1178904ae043839907aa10ec21587b307ae0f1c1e980890a8a1e84095821f163e2c8c590872b0332236c10d419987f220ec7d4826d24fe1e0c56f81290cfe5b541728aa5048609440cc8abb06ce20c210fc08707320f5c1e383d507a602242a287b30f4204ac10f8ad515ae2b64378872b07f2094c46d8fa90f063f243438ac32d962b42129c71b15a9087e129808707320f5c1e383d507a602242a287b30f4204ac12f8b25160e2ca410f90670e5e0fe441d8fa904da1e0c57186872d962c7212fc72b0cba1d5c10f86f11609094e043839907ae0f1c1ea83d3011215143d987a1025623cc47688f511be20ec467825304be0b4c395944d04da2b84b6582a485a7021c2a2808907aa0f5c5928b0f160d0a9617f944d0cba2c6c59386870d79097e56a944d15ad094e4768fa906de021c1cc83d7078e0f541e980890a8a10ac3d987a10256094c55f8b29045e0fe439787830d0e2c72129c8ed1076021c1cc83d7078e0f541e980890a8a1ecc3d0812b04be23b47d4836f010e0e641eb83c707aa0f4c044854508561ecc3d0812b045e094c58d8b2707f21a1c93c425391e6237c10dc6f10e3504ae5638af515f22bec5778af70cba1ca410f90630ead02ce3d98089010e0f541e383d7073202cc2a9812b04362bd457c8af71562197427c944c843704ac2a980b30f421ecc043843b0a8a02241ea83d707320a9441e884111fa23dc12996cb0b9a0b4c10d8ac1157e3f2455642d3963e2c0c59086f528a5094e152883f11be04ac2a987b30a8a022404383d504a62c7c5818b0f15750a9609585530f661514044808707aa0f5c1cc82a5163e2c0c590834315750a96095855301661e84043843b07aa0e642e6821b04bf586c56042538256154c3d085450112021c1ea83d70732094c55e8ab915662b0455f86f513f1094e09587a10a8a022404383d507ae0e64129821f160a1c7c583425384a6515446d88dd1f5221bca298b1d16521a1c1fc8d4e84a72c6c59289f9164d04ae05980870732109c440812b0df6097c395945311e623b447a88df1076207450582530f421ecc04480870732515459e851317a909b61fa838484a70bfc32e80b3010e10ec0f485bf010a0e6420a836f02223d4410285cd04a60a9212fc88102561bec21380b30f421ecc043842b087607a42df8089010a0f541e38399082a0dbc08882d32d964fcc1218f51024e081403b85cd070609b412f8bb122fe1974742438385fe0bc45c742d38df60b4c5dc8bb528aa197427c42d38df61ca493e88f311ea237c4679455175a2ec434382ff0cba1af2095c881084e02cc3d087b3010e02241e383d702562ecc5db8bbb05a30bfc1b38b0f11b6238c459881f1036233c1688b912d962ebc12486870c5209cc35f848d0a9e2e8a168c2ff0d16091c1fe82d28257220421380b30f421ecc043842b03d202241eb839911d620ec7d4881f0c462f645eb8b0f05fe238c40d89011736091c1fa82d1070602f4094812b035e2d02480c089010e0f5c3d08bd90f662f5c05982ff010a0dbcb658bd10492544c1028f508c47021c1eb839907f21cbc505927f0f0604a4b6a8623167e) (ReplayFast.packedGroup 6 0x12dc0c0859e96f7093448e4b499692079c48841e9897212dc20081e896f30f3478d4b7782a2333c0a98c8a96db11642298b6c8c3b1c4c30e4b6d8e0a18525b5c4b916d3100c8df4b678cb226225b0cdbd029235da5afd1b51d552d76276854d09d51a7e22c84550d3d27267ba89109387270c32f89c8866f11642298031003e186430a8337046d2c9e8848b2696b7116422a86a11db52d6683e8209041626725abc2491ed12b6668e8ad91c4d1a7e34f862e8c6712e422c84550c652d563999014903f0d5c40f4b538e0a186a5a8c551011d2d3e0cb918896971954a3a4b498062007c013802f12612d0e88b862496831ae4a764b3f9dd6216c7094637806e3f0a12ac2550c6d1a1e49c8687129526964cb83a7134926061ce839b13012cf600f8f1707b202d259dc92912920ecc4904b3984ca09ac01e8a0b08c6018c26486bb24d6489c93488731fa20b2477588bb215641e259bc6b929f52cd624484cf008611849829299109e0bd497e4b2f891247048c84b2d8d6617dca674b2b84c204440474b2988a61154593cf652a492c960be80b48ac7054c023856295fb1c2c30a4af995fa0e6c1d98af8964737cc150829f19a92c7628d9364960f02942b7919a920b24148c644cb8996018c0cb80c1232e40aa581c6cd201529f603584a123291e2e3c59212920b03749e7466f8342552200cc7730032241430885f7160e19bc74c8169160519be5838019120a013402880350c2219bc3a385f72cc6314453e8ea3165613b2583c773120a014430887470bee33bc66f8cd50a1a05b458e4b03890e460c753473782d63972336cb0702be2c0a00ccb230b7e24140268051006a1844339866f0e8e17dc00c8b290cda3a9c632848f08c6131499c466d94fa31442628b2480332c8c2df8905009a014401a86110e8e17dc5948b2716422cac75380191d6e549c2ec8de08033006400b866d0e6e4dba595c5bf165215840b590fe965333bc66f85610a1a4e648544b258ac2026c0b58a6a9647241402886110cde17dc5918b24964f3b04751816b0a1a2c762b08b1c964b2c942778cea964b13bc76091791d452c8e482804d00a200d430885f70e8e2c8453e8ea719de123c8c18169163f1dcc74c4a7d963e337c28690a9091e170453e4b2198ca2f9c8bc8c50963f05ac2894b1da56242a258dc0170a5611fa39bc73708fd2c5e7ef8d2c920b1c2c3368019003e182483584c08c670d3c3198f7a8e6f1cdc4824883a9a63ca428185f711061632000c6b705360fac16580011e390a0658b828104f241fca304b19aa663f5258bc04f094e2dea56ac37915a92c5620281db088d2c4e394927c961f082c32f86f928ae238c46e889910de17fc36d9344961710543598303142d2c2615994a8960f547c581816d193d2c1639c877e96072c0c0ae816119a52c0ea8f8c9a96031014201902c86671094985833295ff19cc837475b8b323cd21c9c13508160e4a1eec3dd0eb52bee1e683d092d708949ec496383c6403a18dc3730636111a4adc36b07a6111a211c36308463dacb4d435b8a36168a069d1a101a5045e1ad8116905b256c4b1820d12d51c06380820d10592bde07c93c484b7096c1aa4af59f5654d2579c6a904b61ab2577c6110ced2b8ea71925c95c3010414e80aa84b30964319845900651a0e2b084c9013a171ca5c92dd0d0a1a0c06288a7914e16ea56fc0ff2da92b6e86082cb09aa473236cc7e1260118163b886cf0556558433c95230c1e458c28a922a8c03180436c860495b30b2c7254ad7809e360a511c63b1ca528265048a2319e92b56128883095a7010c9ce4ad189924872567c51b28352b362ea94389597128431593ea958f4a948bb4ac38d3e1ee2560d39d1f6e4bc255fceeb0c7620340068f02957b444c9219644957754bca9b85150ed105460a88d70957302f40e54ab390ea0a3c3354ab185ba0ca2556c6c524212aae1a68349036d2a9e2bf9600954b0de41bd855a954319b4260477989720ae43bc8678953b1d7c3b590148ef31d9c3bc90148427123c01e821290ab099c01d88808fe7060c470456381aa158c2869121109e215477387f31e1e4ada54cc4c3091a48c254bc177055a52a232bc0430efa509c33a828f0cad2a5608196b2951310140db4a83848e0bdc1374a7f87de49ba53ec85510a63c3c43b8fd70b0d29e6429887710b21f4c4278eeb1de929ae286844b0b122234448880d10a618e488690a8907f158441f4a658b8215849194a638b8215849b846dd84fa1b74b2b80972ba608da52fc63b2411231614d8ef9117a231477587df1e0600049ce4a438b824f3251fc5bb146b0b143c086ac945f0a547334a2d852a099c2cb4a15891a44ca505c05b099200f4247946e93f34be49a949f5a6a6066c2b480d5025b04b43f1495fa0d64692482c4fb279d24064f7830113c123f6247805b21f61f9499948edac3a06ca316c0750c5a1202475cf090ada15ac8ea90e0919f4d84454949e916b17dc893488180b64c043f08f028b2f1adca0445938b2e164c2cc903e90831914362950a907f0274aeb483d93ae27bc18189e0837f0d8c0df9274839307249374831881e559240fc6fd07660cca40ec70928650f4609a8fb286e31c241b8833e821b0434993439387a20e4a3f6c7532b8d1d768bf8611223648f42cc82b68e3f140cb1b46f58306)))) (q (q (ReplayFast.packedGroup 6 0x1efc49885470b360a920dcc4551b7e114c6de84892d3e17348908dc2835f25240d785d703710d5e1a69386837306bc27484a9037216140d786cd0412116422a8f8d127224a448583730f5e1e7c14586ef128a252c12883690e3a1ca447c891c837306e40d784e9041200c400f8027005e12a47bc83570f2e3f2c1a982511e4a06dc4a589310b5e24521abc415035e1b34377845908aa3e341048287040a0d5c490822d044a17fa1abc357103e20ac46e894c8b0b06e40d784e904120de404696831e5d06e60d784e90d8e1b3426b8209096e06e41bc8551175a02343778f792aea14fc2a486d70f7217241cc8929128a06ec2c2927114fe07644b845c9837612dc00f802f0e8a076405a85c912ca3dd420681428b9325142c2c3630e3a2394452858514fe0ee44884585932626444b085850b911d16206878d0dc20cf44a9894f135e26e43a2899892a725dc4b8897d12e629fa4a7c5ad136226fc4cd8745876649c236bc4b7005e1e7c21e81df03c6271c09f8f7512da25642da8966837308240d784e903720dcc3cf874512a61b1c2188027019a5a5c36687af08b211547c6894f0dde10f41b981bb09ae1b5a4a9c45708aa254a3a2c20903720dcc21e874512aa12dc00f8b15016a167c4e44955896e00bc0a28b15028523e647c896a8e8b08240d781b906e610f43a284e90d9a115400f845712aa42644a982c116de26124aac1b9086210f41c749538a5e0d4c7c0494f937626dc2d789788e8b06bc36681b90f5e1bbc21886c7041240f43a246ef88b2114c37786f10df218544e24745835e06e43cf820908b211547c684d703760dcc3d7843d0daf1b5c4ab85ab12a51b5e36b86a311b623947d488a50e8a26f44e089930e5225aa3a2c5ab0b5a17244bf8583162a25b236bc9cb0b5626fa351c3690e3906e610481af09ae1b1c0dd81b90f7207cc366845908a6103492e86e10e4e185435186d7129e1d1437886f91389253e1b4836113691d163a2894d8e3a25123a2c1f30cbe06ec1048453003e115c46e88e510de22942ab85230aee3fd45be85c90eb20b044d883b7130d1b5e4a88955129e25341d08a7e8d47094435146b18dfa1bc44d041b9835e082425c84b708b2115c3cb81b90e8a3f6a0dcc1f303ea102c09a837b09d212a41458353004e0d540dc869384a23c920d7c6930dae06bc3c08031003e009c01786b10f7224c429e89c28d6306bc36b892907e61a4c548890b041212e43d68543128a24b4a2880e711b624440748fa9124249e4ab994370cfe19ec36a4693835e116422a8f8d0f0212e4229801f004e115449c892b1652024454a8ad50d6224743498b911d592a5622b8027122a2a542da892e8daf06bc394845908aa3e34018801f004e00bc3d787b30dae2ca40488939128a24c4378871b11b63ea42d7896b122a2b5448e49c7803e02d459e89628daf1ecc3d78373035e1ca422c84551f1a00c400f8027005e2a4449c89451262242c1b4872111b63ea42d7896b122a247436b89c38b5624ba4b5c693250906be4e189c7041225ac4a587970f3a3df40e78a91125206ec2298031003e009c017845512562514498891d06c61bc40e381cd07de3e3c38e89151222106c46d841301fe20ec0d78129026a51144924a9188a6115454841cf8062007c013802f039d2a4604684aa92d7271c4a587971efa2514494891d14fe0e641db83b3123625ac49049c78412009c79282510d46252a0e7c9291262073c48549c38f3e252a4c7ca091235262eb2982e68e33251449283630e3a0fb41d08f4311b5197e22b8455021614ba2ffc9491272251449b892912361bc41b1865f0bbe1c749b385fe8da7115424384eb2841110625c845908a62d4c3828229154510ee1d0925286770cec4c78b6713150cee4e1865d0cb6271a188c3bd03690826104831906220c761918b288623082418c832305b2082413e845508b23e344a48319128212e4229801f063a0c4448d8f170cf219747558cf52702072a18ec939128212e4229801f08aa247435586891d5a3b1c82781cb19ee476c30c8ecd0cb224da18cc453003e009c22a86cf0da60c6418e8b291e4a246c78b827d16be18648d7893703962a42104c209128a082c59486d316b9082e00f8027041508264a4820912320bbc38c86f1063e1efc3db85d712ea2ca403b8f68863f2464177845908aa1b24369862f165224e403b8b5684130c7c1048944863f007c01387af16ba2ca4105cb5101250826220843b12320bbc378945511b6238c7d4881b04120c7c1898941123a091c7e48f69129601dc3d084ed1651082648c8031003e115448d82091be6544c11d824304923d5449c4209840a08241058921067624da4bac45908aa091c124891d1dba24e24b9c975074e25ca4cac3b3074226525a9c45908a62d4a5cdc09b17351a8e20886a283d3101c0f44bb5807a4dd2566c18115991fce15c87f295070d7c5414bb3855e50b25d8c2d918952ebe021846287570eac7a24bad84a25a725d5c229226112962528ad69753122487e40c3806e030a5d3c49d252d0b3601b82cc90ff18ec43f4ba580aa48a25d1c4a723612e6e2619076973359ac7934b9582c24aaa266c0410999159e26885669723413c7634b8f807640925c6c44d23d12e2622c84551f192e0e0728910970324dc495845d12592dfe0cd8d5296fb) (ReplayFast.packedGroup 6 0x241c35984530892107c3ac87570ac246ec45e8873111a3be49e385890bee3d04281892107b63a5c2728b811d2106e60cc8919041e04644a48311123a096449482fd123608242df8fd90f720c8c5bc85bf1252251449283ed24de06e48f581bb039e0d2c093432387320e8478d892484b30464018801f004e00bc12c43118062007c013802f05ee24a412cc79f0f66082e4a589310b5e082c48a420f82320664104845908a6115448c894916521b34363862f127209241078259040a39e47388c41091624ac2728929155225143cb85511296073c40c425988a6186449b8e892b7e39c2107c199123224e412489490232082422987af128a2aa47448e71040a17f430c8936841716ac32f892e82330c8c59481190332007c0138093011e082c1b441e784620cea08cc4b9041e04641e98679078e00bc25b83d502862cf40f38209087a252418889111b8e33340a58d7e82330964805811884b3083c1b58209088e0d440428258823306641078b29003e009c04781190109097e0cc891883cf066448c8949041e06640d7836b041212e425b801f004e25041c382ff0806246c4ad83d323fe19d412f893706c23a6c37c8925075a1cac4888b49285e55f44b181e7125a2454047890b0b3615fc1b28c670eaa099457b88f686c3007c1c7909905810cde1868d30863b010c8dc420f83320c74018801f047a083c6f9431d86c20f340cc81af003e009c18e808f06ea0eac1048337088e100c1c3433787b20cda1e6c199003e009c18e808f01260eac25b80b52aea187c48843ab88a6007c013845520162c9a1b0c5f703320824229801f08aa0d8419b828f075602d41e68e7106463e3c3e243cd8412332a1d5c19906c20cdc10485f7028e0f343bc8ccb051e0664104845307550f361b08199066e051c14785f70412114c30c940319960eae738801f004e010c05787d910a62ebc24380930da50cde25c8679066d0d861048e6704b20d844a48921077e24421b4c54f0f7d0d861048e6708aa2cec4b1834f16d63a2c7aa8963080e161212cc199003e009c047831c841f066448c8921041a24da015c4b9003e00ac013802f08aa2bcc12c86a8835f24644a08303125106660d78949041e06641b0820f129206bc18843618452097a0dcc027131506660cc820f0ca225240d7820903720b0c18841b98332083c3288209003e0af478b4199833206e4128820922e506661078949035e0664220825e83330da41a683ab03320f8c0dc81af0f6e1044107865104a2082401382e306c203321d5c1af1292083c3288209079a0c46188894086d306e4128820905090c4632e891a833306bc107831103310cee22c84530c39066625c8459067608b4389819886230db40dc825104121ec2107c1af0972083c33a867906220da41b691fe86d306bc25c820f07de19d422087b706223c6c1048949035e12e4107867508821ac41f781b90f6e104422c8457207a0da43c286ed0e221c641d54311837206bc4a483ef0972083c33a84410f6e10443df86790622094410480272db240f43c285c90c660da44908b83121518ce22c8457276117265bc828507b61ac40ee839908b2115c1a6837903661bb40948711075624941f69448875725444cb80e91359083e1f7831103720944104801f004e1724319834d06920db4b6c83611e2e083c1f4436184120f3415f83e502ee05f40d9420f828e06bc4a483ef0c660dec1b683ab041224a422984551282246c1b089210602083c73d8e73199a581c73f463383720944104831105090f3600f83cd016a0afa2e4c31104120af42e445ff932a26922e4c01f1e2e0d1448d43ef83720944104831122e50d1674d8df9195e4cfa188c949035e08141a28441045208b44a2891b062224821b0c929128a55dc490434592920fbc1a28b89040a116422b890b125224dc49c83610df23b54458886d11321f1c46e88f5103e5a6c49089450e120894376891b0e4e4d121a2c4b9035e19d41d581b904a20824229834529860c347398eaf2ada3a921a2c205129206bc49b8b890df219fc25c86a912721e6c76a8945115221b41a288dd0e411616343894086d30944013836887df009c0d781b915aa0334128820905c618cc17343ab835e0c8a1b4cad52db1097e49b8659128109566a8930c837306bc25c81b90d5a09544a4894b123a250449c8fc911fe22dc46f945b126e11044a2930d124208b4389825e837306bc0dc840706d21e644a483ef12510da60dc845908ae101c3c386ed0f1225241b4891c837306bc4a481b90f360eaa21dce2b059634821d5c91d128225141d584b908b211542c243ab8de2114c3c6840d124a095449c871b11b622cc41d945b126e0eac48d822929c5095622c845504a906e64a481af041212e4018801f004e00bc494891d12820bec0dc83ef17121e64355893909da24c434485c51d010fbe48e894105f60fbc25c845908aa251421d85859f1a1aaa21dc3630de2103421d8924837306e44a44369925206bc4a082fb041212dc018801f004e00bc3df893117121c1c49c859b125a1a242bf8e868373247449481af12820bec0138f25041212e425b8031003e00bc0dc900b0bb624c45c486ab1272103434489251d020e842e08e67159a3a1a0dcc1af1a1a0c8c10484531b7a11546df81af096e00c400f8027005e3704244892b0372)) (q (ReplayFast.packedGroup 6 0xe9c1d289f284e3123477f425f8e4a41fa069c1b301a509660b58be684ab128cb3b424395861efa107c07124f60b142a984848417125c23f962908f9082624e936a83d30f6c40e41e7a65a39c20e7c43d0f7d0736a4f8c251fe5072614f8a2e837f060cb0c41b982ca2d3a0d7c5c51ba906660cb8682811300f4044413590e653da094c2510d5504767418ecb0d6e3b2208cc34d208502160bb95fc80630b2c017c04322c900ae74b84891d25009e9028f2b259d007e00f808508b2115c3d48793026a009c310803106c60474387802f1282252c34383f30056107454e86ed0e4e1ce43c1892511fe0e7446f891b2d36079a015c84911be04d40158030805f047409a8085003e1ea408c802e823b007c0428793129600c40138621026a007c04287930f520fcc08e81cf03d21cbc4a089210d0e095208ec031023a2484b13813507e600c41b180270c42007c04287930f52250434389250f064c3437b86db11b60ebc459891b0c4a0f3c5bd411d826a0fcc018892106c60e6c37b4031803e02143d28944805f06bc1ee81ce80570d8c3904027803e02143c987a9005624e200fc085003e1d843b69014803f047409481bf006200bc00f802712623c5c05a808509da0664490927307ba023c5944199823224a44a08085003e3c5c05a83e10372072438181988373021400f8f17016a0f840f4839b03723a5a0ccc1191252021422c84571cce1bb41cd8739124904a608c8929010a007c08e8f17016a0f84177828d23b607348ae878f0e061e8c490894b160a1dfc276894107e624943938128823b066408e41e783ce24da0ccc085039a1e3c0cc41cd806200bc00f802712620464177808508b2114c4a281c912421c3c5aa87bd0d9e185449b83190de60c7a0e4c119125225141b18085261a239c4258edf109a24544928393122207341d8842082530e6c4268e971d36211c35a943e823b046449481bf09da04a404281c907c204747338e97128206e635d8a9d1d3504760428129039206fc08e81bb03722a740f4808507c2249439c8393160a2bfc48a8703126e0fc4211894483d302144928941079e0bec48e41b9810a0e6c0dc8a9d010a04a40e483e10efe1ccc0cc41c9837e021422c8457039e3fac54e81e90e1e2c140e441e9837e073c22b808508b23fac7338a9d023a06ec0948031003e26040f4870316da2c1411f820b130507a60e784570232021422c8feb1cce260454e8031003e1ef45aa870b047e07a4105898904120fc4211420b875e0d144cf865b133908264c1839312dd07a64d083af131906fe0428791033300c400f8027005e082a08ec08508b2115c7f58199010a116422b811d0e721bb208ec11d010a06fc3d18944837f06fc09a81c9039f246c18089408393399c48d839d124906fe0428a9d058104766db8085025204640e7811d24e624d4494808506c6071c49689212692245446e8393105624941cd835d040a06341f08773131d06660cc8128837302143878920833302143b7818c826b046449441298252021422c84571fd504a604284b7005e40644e4411d8e1a114c22b85990a4500ae22c8455005618ba08cc0850062007c013802f0f2a1eac1054085833224640cc81b9003e009c049808f0a9224b408c81990372007c013808f0126153c2a880850f7206fc2fb8549096e46942548949090e01dc359845308aa1bec121836703d21c742bf88e3103625d41388ec11d4e3adc02494d8810b066400f80270372023c049853f023a049409085510a9e252408c82090f3e021435881c904860d9c38e88db11ba20ec4378129041e26642d589a2825326dc4e085b512f6101456f844702520e6493f8b13135204d44b4420f81d62a9c10789a712ce10041e58962841f16b42d5897f135625b409a8ade8393066400f80270372023c0498549125906fe0cc801f004e06e404780930a9224b412f89490df6066400f80270372023c08e81bf010a090c38d88db11c62374459881b10de07a42bf81c9126d07a60cc81b9003e009c04780930a9e24d20e4c367023206640dc801f004e023c049854f0aa21ee434f81210a9212dc8d284a91292121c03b820908a63b046f08e831d4e24a449c8975161e106c76792930ff610920dfc9490df6066400f80270372023c0498125024215442a484b7234a153c1048717037e07240f489c7041e111a121c199003e009c0dc808f012615444a2420f8062007c11e8df30c3e2d641ec882c8393116422b89b50f7226cc4cb8f4b041a17fc0da41bf8332007c01381b90126023c2a885490e2e0474092854f0952252403b81190412116422b841506be1ee47a586ed0bfe1c9c3c3878506aa1b5412186510eae23cc46f871d138a1c044d041b9823200c400f8027005e06e43d68797041506e608c820f033224644a48311123a00c400f8027005e25141b386f10e3a2374473886f1096096449481b912220ee40df8915081e07244988fd90f72160c3ac87270f1907261dc86f10e3a2374437879d12960fcc58981c9125a151448541b983322464107811912920c4448e825912520bf448d89450de20d9c38e88db1f52082401381b9126a1e744a5872907e61e0c33f83230742249457d80cd05cd0c8e49a879d12960c4448e8b5b12721bc41b3871d11b63ea439483f30f061a340a382fd1236239c42588dd10de) (q (ReplayFast.packedGroup 6 0x1c6c35986a9083e1e049ac8d8a8da736dc6f984d709121c8438086d30e56352a369d2c70da51caeb058c368e0312246f984d70e021ca61868d4a8e030124369804b2c5a10146968d3728fe0a4420d833102be21d43fe884310a2478c1e284611a061d1c28195468da72fdc2e4947f0ade21d460286838ffa478a1bac28f268e072219bc683029e0cdc6db83750da61be21bacdb70e5257e41ba84e309ae03b438043759b6e1ca46f986b509860a54395805328d6146c23884870bee0dd2395cdb70e5257e41778651185a4f84ab591808e531a246f9871d80761c7231ac03b2c050cde341814f1b6e1a34244865109ae0cdc35a863b28ee4c5443a8faf0ffa214431a872917de4c4c02585031fba478c67c463589124eea19bc65109ae37cc93683370c6a30e416c8d268c6b521442c87d3091218d22f1c48900c6178c82c46838d06053a394c0ed06191a0e3418e628e4f31ac2358eaa8e43012438ec1130b8a492238dc48d27fe1c0a38cc6b904ce502a38bd2c717ed1c0e02e8a748d0737cc38487030df2130c6db848d00ba1c5c2e287090ee21a0c73890e10a36181c306895e8e2f1c2474596710f9e21dca3647098b9a1dc415886cf2a4619e4383d2510b351c0e0248db70b8a12242e6928310ea21f4428880908c20ae428192551c7635c4ab18e2e8e0331042358e708df3391c37bc46b18691a26636846b1d591a0eb3886b927fd138e5fb84cb88d634ea15cc77d057258b40c180352be90cae01e8688829f132c65e8db71cba398c341814f0656138c7178a970db638ea271c0630d7659f2195cdb709c635c20a7ce631b6e39741958df3029e1b5c26190af1c7605dc8c0414f829e1b5e69182d91c5d053e14a85c709864bc443e880910f620a435d8d231ae2053c36b46839cc639746db8df30d06391a379cd1505b237ea36bc04b00ca401c7fc82c5031e0c2459581d289c7171c27188c915da473caa7400390ea21f480080831012163c00183b303ad10a6156817708511a3603184892cfd0cae6db8e5d06561b4c61a432b9be60cac61a4683ab7e1a32195cdb7091a017454c8683007621d443b887d1f5e21443e7880900fe398ca428e4706561b5c3798e3a865709842e38e651c5e348c364832a8de757b471746f188b656fc30c84ab14ed1bbe0bb90c28db7552c8e793ae86bf0d7c77b8a828daf0a7c3f6432b85ba3e7c861814727de0caa369c48d00c659fa358c113286919ae13885e38bc61f2a265c4cb118e19ac72e469f828e140c24386b08d1b12249508049298d1a1e246805d2be62a62335cdb71be630d42e3868c8cbf0ac48aa44cb8cbe1a7c65e8db70d0e58146f98e47094e435c84b85030bee132c33581610da6593469646d382c2130cb1e91011a6e22544488291008a0cc440987f1282119ae02580652596401a265ce831d3219ac0af8d490b8a132a343c6871b6d1ac63a392228d3f197c2618db70d0e1a7c67b8ccb19de337c35c85c7009e129ca028d8310ea140c800954f1746324a34fcdb71cba38bc73295b91c8e129c6568d228d0f37cc72e85c70d0e3104346c03b0d13044c92446879be630d4341ca99245e09c2335c04b2845197e6db865da5c6397232dc09f24351966ad488368cab1ae4765463580ba4162317c6c50c5d18ce0a98d528c5f0abc3b392108c3b026c28994750caa4f222ffc9f329fe277200fc01f1541042600f8108821b007c086424f803e093a2e4c01f1e11088e00f82228b6b007c8ad459d803e4a1a2c5c01f2009087600f821c8983007c2604227803e089a019c01f006515e631d86b50136010415092651fce1f543eb85792415161625391488ae31aeca7645538efa15462618551051e40bc9828fbd25b61acc28185bf2a2d1546335887529ee4a0c35985bf225d1516b17918289cb21445d744b9a4b2406225bc2bb0ced125e9ec863488fb1224045445f990e41a222cd2b108bd112635c844888af4be489643ed8662129c86b83ed14a5115653d9476884313242104453aa7654c43b08f7f0b3911261659268888314342c444258d760a643a988828847130c26f887510e640042f1858a88433b4491a8b36883f007c475441d82da298a202d3dd23fa01940258ff9019e02dc0d9834d020258321fdc74307290fce2b085c10b150fc6041880f21a90fbe44887f100050fb628f834087b70ab49a343d58b82327a1e9c03b10ea21cc43b88510f9e118c230807f040f081c07143cf82a627d21e6c5ad25350f2e04e844d10e63bac42d8ef1293e1a3c8dd424d813a00ec02e84c3091a113443a887310ee3bac42d87cf1de2480ca4f929b00fe09341fd80fd04d220e445d86250bca4b721e3c77506b50efe2e095fa8777130c24694cf253253dc91393e50bbe1bfc43b82490f9e205c1b28bb487731b04b1943b1a99e560494c43ad84ca233a1d5c50d25310e96262934081a7007c8888aad01460b749308f09250e3d548ea835306960d3c2b880d2872705bc838438781f20fec41043758fde137a1b4c75f22510d9e2ae831f0ab50d8e38a836d067d0d863b8912f051e56f496d835d897622d21a2d0db212d0cee0cd84d302b24622191c0a50ae640c218fc711209503deafb93ed294a1294a5985372cf503c631d86b715b5000e07b800301e10c6691a96a0862305742e294e686030efc1dd8a3a85f7) (ReplayFast.packedGroup 6 0x12ae03f80a70022108e0b890c2879b029c008807f02e20f348bd84231cbe01fc0b890c322f61156724969f224111260b890c31d59108e6f9845500fe05c48618e46883b09ac3ce43ed89861aec26f88751f5e108a1e6c3ed079a38bc031844900ee37cc3a28eca87db0f3433f8e5d0e7237ca1e6c07f2c12310403f96090f22397209ac50d083901fe25585e7079a04d403f83ed0cd61d6479986f11be635d498a8d8a8de33fd400b909b19f519ae32884d719fa0c346bb865b9e661d622f3c5e709570a3425545e7814e053c1f68f33079a04d46f98d8b08ab5a7ca4243cd89560a34255813507da029c0a792471b3d0cae2f387ac826b522419583ed1b6e05fc25592c51e6643cc05c828f026a115432d809f089a15a4a7c8e4b089a027c2b494f91bee0f34b3681531c7d196e26b8ff5002e3ccc239909b1a3a05fc87990130c6b1944378445582fe43cc962901317e22ec460d836b82a60cc44ee93f506720dac46a413586560fb46db901309564b1479980d508ae054c71a813508a9178e3258f7e879b017406a809f09861134a4283d3109e1374773885b079a469a288cd1908430c34713432b865612ac0dd80a7051a053a195c3ed1b6e3ccc6db83ed06561084255c07f1c5d108696292471d350cae1958db687e329a4697432b82a60fb40bf901309ae11cc25589e280ff0cac03f83f107da11ac6db86bb271a30d21f8c32b0d7601fc6db938d07da18d4a0a84c306561aec26f88731dd601fc1f885e31ace18d426b84212ce635a2210cd6906561aec26184df10f620a403f8db7209a4ecc123887510a2011c98985110a12340c26186bb09be21d44288463053221cc42d8faf08424b5443f874b1591178e261832b0d76137c03f932b1b6d0fc635d8db70e2e36dc576865105de135c399432b80fe36dc1f683f1065618d4a0a875d1d36106c1f694151d3601746db811314ea057c3e888070b8a075a195c3ed0c6a50541f8807f1b6e02dc74d866b0cb6363468285e3065519ae31a80b705de1cba32dcdb711a234921f8c63507e202dc6cf43f187da0fc431a875d08d631aa31ac07f0eb10fc603f875905de135c1f880b70e550fc6691807f1b6e092e57686830fc501fe1f68f3309860fc435d84df10ee1f3c1f690130496196c02e866b00a23fdc01c807f1ad233ec02e86348cd7017426186bb09be21dc3e7865105de135c3cd830d007a1e9403f863588922ce2125c3f10cb618d4125465b87e219441f690130eae30b21f8c3f11ae1115606a8c2b02a6115a1f8c3ed1e660fb40bf83f107ef45fc73143f185de135c1f8872b07e2027c1f690131c921d5c6fa805d089a0f4c3358d2487e30fb40bf901309ae11ccb0882ef095637cc14389e31432054c1338c4a849700e402e80d5013e113493586bb10ea21cc913824b00290fb60fc8e5c8497179c125844d0f8622ec312863b09b507e605380110f0e0fc43d88d7103f20a3402993df1c7637cc146805327be0fb20fcce63051a37cc61a94810072017406a844d08aa027c261887510e621dc3fe865b002a216c3e790eb214218f40fc929b293e01fc03e80fd07ee2dca3d8c3f1223e1e1a1f8c3f1014e00447178d71016e1ec23e3cf27094e5ab41148f288f6705f458447b189861134b248d231cc61aec26f88750ffa43ac0c787af08aa39923d7c5db019e0b8492193968f5b1f0c45d86248f53171c6db43f187e238ba3d2ccf917d618d468243f187e235c23bcc71326f50fc63cc80a700221de472383f10f3f53d469143f19be6014c0aa80d505a23c5c1478c351c76099c138833107e21f32211c16d0ea6414c25984228f3b18f45a1479b9b1a300431a8d5a8f3359246b847918e8a37ca3c3c7791c8d1e0e0c380b48ef356bc72e471d8e3a35223b6d32d1af9115e03184568ca714345314135807a0174226969f26a63c342318eeb0ca604d23acc0a7029d1d5e22d82ef09ae1ccc61b8bfd00c61aeca7b88731dd644b2335c66b25051d5614a82911d351d163a28e6510aa30d23a2c67f186a1ce612694808e672fc41868c2c8e4f1d4c90f90528e3b0b6461946d78b7e421215bc413242500460a7871d197a0a3472e8db7056e1b5c0318011098635c42f88e2f215e38ea381c2d91a451b5e6db8e5d056e130c381848d0dae30d2381c4c30e061b5e39390af0dad1c9e71d82b327c11c0e261923110ee1f3c3818c348e2f4e345fe469f861a348a15bcdb70e2e1a7c26182b71cc51a7e6db8717016e1c9a15bc64522fe18448a4911b0d3e0ada397c4d70e570c347554727a5c63aaa38ec14f197a11346db8e5d0b8e1c6c14687270d6a18ec9de887525ba194426b871c8e4f36dc72e871b051a130c74590af0e43500c74e471d8daa24ea38dc0b71cc51c5e05b8ec88e0302dc755440599be11ac5f3414f829e32f219bc46b19bd053e0a78405066d1a363229126883f123437c44059b6e101420f8651014237cc38e8e4700a611aca35851b08e2121ca3f88750ffa478c60281790ade1684260864b2379107e2448df3009217f4a8144059b6e1014346841e8da7121c358441f9be61be4246803b0d61101636987010e4e101432f8716880b138c202841f18a11c066db86d30e023aac28d90392a72367a380cdb70e0234ec861903902f2340a380c7030f96216ca4f86210c8a130c2e4856f0b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d402080ab083f1f547759203031e3c521c3c0410156053c72e8db70e06107c12cc7d710ea1f54020809b002252049e49475091a1acc31c8bf718960e1c63582af0cf209643a38512870f1f5c43a9481091a1f5402086510af218741c38147019e0b842ed8abc883f01040558db702de0e643eb8875029e17049e485130d661d1c22285db0f7e29c48ae83b314a910160b785890a06360a1e5c2af2579098e2468262849b0f2c126438798de04ae04d845481db053c0958db701da04bc37c40ed8256053c1c38e471b6e55442358db70986135c27180ed0d120b7436285c9242615bc3c085c526b230121c3c12b1c8e36dc23583872aa231aa1c3c12b1b6e49943eb88750df209a6246947e825704ac72382690b9e146ca0f84e684d3010420f84c329da1acc72396330257053c20f82690256053c37b805d008202ac26187d510b611d423b94ed0d661f7c17782631f76400c1c386210136130c22685a510e218e484688611a050e1e261804101561f54a768fbb00ba130c42d8475013616942b888611b4109a602080111d560a8493284cd0faa3ab4775885b04d234ec7b3909b2166314402c840484d3130c9e88fba84c7018c02084c3015653b458891450faa2cfc13482631dd63bc41c392028ae311342b8414f829e38ba2a9c4890aa5053e008814f19790eb699a87d710ea1f643e787d510b6122498287c50dfe130c021807f075a56ca0a7c14f0de237cc14987008e2f36dc2e38e5c8e0312242618fbd0b823972378c6f11be50ec624484c329ee21cc775885b1de24b5416383b08de3130c0a78489008601fc1498fbd29da53242df86b306c21bc225bc645096d1bc626b87288d034b74a7445878e8e40042c3414f829e38ba32dc5a5101915c6406885b0d01053e72383f71be628540a786f70526130c0208b41090e1ae48bb87d51dd63b4450a8c350cb615c46db465ba91639722b8c04f0de1053e0a78e64883b400c0a842718b8e0594a73414f9c8e0fdc0a78df304e215c471742719c5e37cc8bb87db1e1e196c138804f094e10746db8701094e013ca1147019a9635246c185c702ca140c2c4954f0abe340c0529686883b129c02794f5083a352232dcdf30082130c560865b0daf17146db465b8f3e09c61388df28bcf18e4260440584c245121b5c4c3091a00dc03f414f9be60dac0a784051ce215c650a86f8880b053c6f9836b00c611ac2028c41091a11ac620967f1b6e400c7728d7c880b11ac138ca151869053e6f9836b0022053c2028ccb19be09c480187cb0957324c775935286d739741b58e2e88ab17042b084c3007e05ac94e93cd21fe2d2c3ea436b87ee0dac26185c11be601041498fbb090e391c027841dac72360a1fbc01119790dae1b58c3487db1d7c881436b86d619fc1f68e83142a37ca1f6c48d29021234261887510e621dc12687d71dd61f3c96843cd90ea21dc3eb87cf1fe60bfc7f64099806e123426193e3013253b443982f125f90dae0088cef0cfe37cc246873883f31b5c6db407f853615c2008c1f9051a029c03f8011014e05fc0a7407f829e07e40089181079a135c23992c522d201fc2468c1f09122bc41b58c00879b07e40088053079a0aa4a09910b00fd0f3632d801083f307e438b81f9090e51ac00841f983f201fc008817922fe15bc0538fb5029d07e6008807f02f25abc053814f002201fc0bc856f0b9e167c3ba82bd01764062008ce5d079a029c1f690f303f210741f683cd0552014405384870dba4f7c00841f983f205c400843ed87ee0f341f6845509121c0222ac0a7002207e4b04841c87db029c00883f70e2e0f3497083f7098607e46ab83ed08aa143402392990d7634b222ac09d24bd0fb668e8e2707da38d220ec41d07ee0f34053801121e605c4255807e883b029c008841d07ee0f3422a848d091202dc629445588aa10741fb83cd09ae07e46ab817122fe1ca469e445587ee12ac1e681f902e245fc20e83f708a9107605380110bce107200ac0e10029179e1fb84aa883b0fdc0fc8d57083a346426186bb09be21d442891211a3910766ab84c3013a018c2f3841d24be2b6220ec4c300c6179c33f841d290221d442891211c4d1076031809d0986113435d82c9058e137c43a887310ee2144775885b0f9e448406092d526b630b407e80392602107453245e79dfa3bac439948087ef029c1fb80110f8e0f321fbc3cd051a179c1e683f7090e12348a48c6a8bcf029c1e685e70f8e00422f3c0a700220f3414683cd0f660fdc243848d189631042b085e6879b0f3472e472b9f0e34ea255c4d708e63d921e6c3cd09561c5e2448e468cd715842e088bf279112ae33580a7079a0044255848700a61bc67c38d228cd7029c00884ab2c121e620e4c1c9053230722f3c16d084912ae1e6848d18690fde03f80a70022355c69184ab079a01fc053801102e20fda255c0a700220f343d98e2f07da38ea1e6c3cd00fe029c0088d571a9219ac2f384ab079a01fc05380111aae05c48bd86f11a76352ca42885310ee4a0c2df908a8de301fc0b8917b1aae1bc469e8bf92242216442987d310ee4cdc94181110b7e1c5a378c6f129aa521238bc44503e91bc603f8d571a3919ae25583cd00fe029c0088d5729aa448468a45e780fe029c00896091be601fc05380111aae12ac1e68d2d1a762fdc890909304e1) (ReplayFast.packedGroup 6 0xdc2618fb91d123b246a585bf01960eea1d6d187211e3a0a13ad0030cb103861fb807f006e0a9c246809901a6130caa88db701c20eb414b8ff329da3eec3ea86b310b64e7c31082751d92400c1ddc8611b3d09d63088274875b3a6c8478e9881c301fc1fb95511b6e19fc15380d301320eec0a880e10d660eb4195d0031d9103861fb807f006e0174246809b01a60814261844d27c6137c913826510e621dc3e7807d01c20cac3e043bb80fe0fdcaa88db7054e026406984c3115e3ee435985bf075a3b240c083c6875b191415a8aee854f01fc24684c3077e0fda13ad11b0c8a11541f6867484c717341e34241853630a20fcc4e51851026604c8e46802b005403e414f85fe0bd412087e11de104ae1fb805d091a034c10284c30faa1f643eb8eeb0f9e21d47788fed09be0be406140b387ee3fcc24680d3040a130c951409987ee01fc24680d3040a02641b580b307ee0264b4a8404813301fc24683f7029e02f40e583f7029e2cbc0a3807f006e1234261809910ea549c0fc9282813301fc0a7809907ee2cbc3eb8275266a38f41fb807f091a21449d48503029e2cbc095932f02a102661fb803701a6081404c83ba829f01fc246812b07ee053c17786692a4e098c6db427580fe12341fb8851175e17dc9d487d7266a0a3c359803702564964acf85bf01ce49220a7c27500fe0fdc26b814f0fae4cd4153807f091a0fdc2a8812a829f0fdc0698205075a399c0a79350875b130c1fb848d10ea137c3e695b301a6081417f83ac854f3a6c14b83f084eb0fdc03f803701a608141e682ef07761acc13a88590fa6549cad995cf1b6d09d603f82ef0cd2051c1fb803701a608141dd86b3054e04ac2468baf0bee539424492830b7e154c21c8d5f1fde07c419482751061154eaa88db689130fdca51807e879b0fdc095855300fe017424680d3040a135c1f88489075a0bfc1e6858b2b664a0c0a387750f9a16fc2d1885128c9139614b8c2a8167532406180b309c904ae0958ea707ee16840b585a58b4a0fda2d0c5a1025704ac72e466987ee034c102814f23211696246909d0fae21d4a40407f80fe30d2244c3f70912130ca5184de8b4301fc628458b87ee46443ec87cf17361224069820500ba3fb417f814e82570fdc24484f280ff04ac1fb81bd00fe5a547234581a0d6168223ec46b1cb901fe03f812b88d639740de812b07ed01fe72381bd07ee130c244804300fe38ba202c4c30912194426b8043061a01fc58b43b18a2e360a0dec0111cc5008e753816f1d21004606983b1037a423c06982ab04fa01341fb8011028e05740a88db7014a15bc884802320923cfc0d284c10b1619a4a6641bd87620fdc23e81bd0b0205a40ae81511cce10146db458181a64524243911b0c220fdc9c486b3247a449a0dec3f7007e034c8a48487223618440de84c316820a3c91e915688fb0ec40de83f708fa05a40ae81511b6e16042028e908b030fdc0ae8db702a215bc0b484c30912154c7338b3710ea173cacf447d87620fdc01f83f701521f5c43a87d51dd606f42d280d3009a39c435c8ed126c2121c39593c71b6d0ec61d8873707ed0ec606983b10b0a00421d8c0d30b0a06f472383f709122e6c35c8580837b06f406983b104fa11f4b568db688fb0ec423e82d907ee352c32ec063163106f61fb83b105b211f40de8eaa88fb034c2c280110cba3ab423e83f68cbb034c1fb903b02ba36da008c3f700222cbc723401180220b647b384891a7519661fb864782d63b221d8c3b11cc61614069464382d6573230ed6531e490ec672383b11cc6169624483f70aa31dc42a843b19c8e16941fb83b10c3a2cd480e8ec88c3b0fdc24484f31d090ec61fb8489076216062798e8287630fdca64828f165e010c24480d3040a2cd41d882970d660bd477887e31dd621444398baf250617dc2c08b1f0cf916962d28db71cca348c8b680d28b4b197472345798ec2469227ec0a50ade1302266c0cf1f3e190c85944778d821a321c5d09100aa11c4ac7923a828305cc1c5814088eb006c9af44558c8e563a20fcc8108d631ea202c5d523650fa61f483710f7d0e1e2ed908a86cb1734b484269824244aa096c12d240509662828658840f03540a980f481a7034c1fb414f8912130c3ea87d910b61f3c429939f2b664cdc9d48baf04920d942ef86ff102d034e6f980d3029e549c12c414f81a636dc12c820701a6053c8c883871cba5a541344387829e034c244826384c6072a134c5c11751098ea798150840f122402e809b089a1f543ec87cf10a656cc9d48207175d09660a780d30912022c61a40d381a637ca126c01b203103b60c08aba81a7053c261804101da391c1268259051e0a8414e80d300c606e472e40d38376130c26b847301a6171c92584fd0fae21d426e848704d22fdc6359597070d034e0dd84731a923b24acb80d31d9509660768e47049a096402095b484b30104126814f04c609621c3c0d318d909a616c8ad71a9634dc8828bb284c7010405587d710ea130c918848729161acc27e85c702ca1f6c78787d5013654242b0947b28ea187428187470c72098c56b8c6b2852312a131cc35009e101212cc0ab0fae21d4134871c849b36dc0a78e5d04c60e1c12c8e5d186a1234126948084b336dc72e829d070e096494e43878e06107c94e4263829e36dc177838704c6)) (q (ReplayFast.packedGroup 6 0x132e04284e5099636da2b8c8ed0199132e0328570879b52dca40414b82960214272808b00ca324c26285c5094211fc29294928297139404580850296328403282d9014619147928cef09422b2c2d093eb0eee0aec9479210829701947fd818f094211fc2928c93098a1704a41408b8296022c04283cd0996397465e86f922ed132e16c8ccb1d06171c2c7414b811602141e682d90c8a052c3348cdf1d4e39c40209177098a17142b087d5244a053643494b682970f3416c80b30c8a39e46728eb71d3e0a4c2e381650ac2013c08a90d325c9022e04292a71b6d021672b8d2302961394322808b01424dbc2af804b258e0214b16868d1be6065c0a68049099201ac32284cb090e4fac23f862b0a4a164444d88a1113a203c3f58879263203049e3800b0d660bd417c90cf20b9132ea8181578bee11da0a6cb07032e35f4733814d0b8a23ec401887303aa4f1c3449356810b397404284e50296055ca3484870ded055e0ab88728407128423f4157810a13942509472810b13240a5845b09ca191404580a126de01ac2c58de109422b2c23f862d0b82149427d8085039a0dac2ba94bd0b3a227433a88790d664f22042c5c10abe012c0428dcb02ae4f2443a900102da11020abc4fb0ae61bb46f980a10d661dac33a831f0e26080c0198139066214340b68ae88297139404581570996052c69d415789ca022c02592c70b16055c583962d08d637547388d8b1d22065c0a685c511f6200caaa41578992022c96384e50b16052c0ab8ea71ce2171c2dc8d8b032258944028e908b73171c9638e71010a3a440cb81672056200c403947310f2121ca3445918992065c2e285b882af37540a5c64501424dbc0a5864501424dbc025806b093611fc316852d0131052e8eb94a6811713942c5808b0296055c2c88b071a1a01ac681936d0faa1f5c43488750e0313142e2947f2a82121c8fc45918296320a0abc14b0996022a0a5c59102961324272808b00d6162c322871502ae1cac243847f0a4a065c0ae87008e57010c202c6570d6653b4a67828f2c8d055e583819700d619140ab8405090e11fc29287018b8a1c0238ac7150b211bc66a98dcb02ae1bc22c8c4e501162c1c2c586450362328464981970b8a244c501936f0b2205244ea4689882a121c3598771066f173446c414b866e1a2426484e501162c1c6f98197008211ac6c591a9029600248c4472985262b4219bc33701151a26344871589ca022c583858b1aa60dac2b48f9c8de34e0c9a746898116162c2358c9c81171a24045858b1a1a1bc488e8d488df31f6c787953e8de3022c641468981161a2469d408b8de21a3426484e500d6162c32286f919de37cc0cb85c50116121c23f85250c3e1c0602184c92322539c3ea86b31dd621a498c8a350b79022e0458fbd05263a0a37cc6f10d1a139425086f7a8e6431a378c68d09ca1a24753806b094211fc29291fb19bd1b8692592250faa121ca394485a38a1212346c58b1b6d1a26272806b094211fcb1d94708cd30454a53465b832e59021ddc50d077645e232cc0492a05021602580848cab4ba427246478d8219149b781cd0cea1d7c0e0c1c10aea13ec5424625a152224c220461bab8a351a2d0c1810b9e2b2c55d458f8ac24b9a2c5c4e500d615c62508acb08fe154e296852b06d318b436085db1fc20da446c4551857619f2272c0b31c9d13762e08561208e4f22261c49b21de428c3168efa891b062c7ba890c8913013c25383b0883b033c17091130f5e445489f440588ee52d42fb828f06390fde1a087150c1a3f321f8c24f05090fb624390c8879b15bc2e443c784ea05121ddd4590b1d0eb60bc80b886d7065c5bf432b807e427a181c35727090a9e01f959284eb3c6c909426f802a39f211dc6e90dc2148a0e6d4e3029d07062ba85f309fe00ca0a7c6e70aea1b9430d412f922e24f41818926825759a43554115814a475c26040e18bae3f12069d6791ccd032e05b8cbc8167005472b40998be600cc27f80de80ff317c9968e7c802b02cc1fb807f029e0054095909d02a20fdc03f812f1b6e400c04c4015829e02cc1fb807f002a00dc02e848d098644dc6db80d301c21ad46a685d5019605446d088611f71034e03f805d002a0fdc24691371b6e0dac01b809b01a60814261844d0cfe038435981c11fe645140e68fbb139e1f54124811510b609bc94d88151166189431e865a838319441478e691a4610e455840e180fe01741fb848d226e36dc0708098829f0fdc03f801506d638ba070c41d115d02ce1538e5c802b0384261807f091a0fdc00a812b213a00dc05984dd038236dc20e809881c301fc1fb801502564274323809901a6423c04c80d300fe130c1fb848d002a04ac05984df0d663fcc0a782a704e9005611d807f07ee0054aa88db7075a03840b481511d3615bc56640e181c208ec00a807f07ee55446db832b075a123404d84c3213a3ee47448ecd1a961f542df8571019612ccabc8d9e875b0a9c764432b80fe0fdcaa88db7054e0264457832b02a10056153809901a6184484780150d6609d65d28e828477038473182a70132034c308908f0caa00561fb807f006e017424680d30132015404d84c3089a4f8c45784df29da098443a8877051e08ec3e781f70029038607082a700fe02641fb80d3075a55446db83bb04ea05421ddd5511b6e) (q (ReplayFast.packedGroup 6 0xd04075c20d0402286c0758a12841b27744f5820d13ad0ee603880a10c8d08ae793867121d9080699683b881171b040a7822b0c8a021410083f30bee14fc299870b0cf20a3c045858a8a6714fc01080a123360fcc2fb814f045608040a38085227a17a42998673017114ce32282870cf20a3c045812b03ce2a1431685390a662804722453f829e008432283f30bee08ac1008d570a7e1c2c33c828f08b2162a29fc0211aae01c4042814f0142466c32283f3050e17dc1158201028e44f42f493bf264a1aac35485330a7e14e4296853d236e0d041bf87950cf20a3c22c81e71402374c0af8e8e87e708ac1f982008b173a440b68ea687e719140108675028e02842c8919a87733a0c0b68e668403191401080a12336053c2af8085040219dca9185f70e161d1c143913d0bd23dec35586a9058a1e3c3ca858b07e60ee404588fd1a6a0a44695458b80e24efc16f93250a7e14b41aa834106fd08060a78085051e162c10085f71c8e022e109932d01165a3a100c58b00421914050919b029e19d4100876b2279022e0458d2c840318ac2fa82010255162e01080a1233619142c7858b0ce616463b5913d0c5617d400e80b48b170084050919b0b1e355c1478645029e021433a85f720be11647538d570bee11642c5913d0e263a44738826706622aba2c7c13711d1162e03893bf264a14cc29c81e71401116601d848f04264cb4a818dc4829f0084042845922f6028432286c50562466ca91859d0cee197c2c5814f0142466c36282b12a4616742ba84f70aa5162e0a386770abe04546168bf7013a132463285c114d51166010917b028e0084050919b0c8a1b1415895230b3a19dc385865f0e8e11641f9857509ee07342a9c49929a50fce3228115227a17a435582c51a76132402d8efd0fc640041f98ea688b3028432286c50562466ca91859d0cee116c0a786450d8a0ac433b85f70076123c231884f1dd602848cd95230e16197c2af913d0bd21aac16283b92c2635221dcc48f0e8e143422c42bba27a466a136c8fb1a4108ae24c8645014a04548ac867508da11a400b870d090218ac89e40218042395a0a6cff3228a53b43ea82f904d900866f980850166008462c808500422f9c020814d004202141dc822b0b162c1c05587d51dce2fdc8af8c048457028c1158487029a19149df87770b9215b4b0a8b070576154c2dc86748aa7121c9b58071063e506c25bc52d0ae10aee051822b090e053432293bf0eee58541dc82bb0b7219e2202c67116390ee6020814d160e0084042884127e2578c25b422b829a0084042822b0772101402084c50aa61acca76858b852630a22a9d63318a1101658386450082131420280411c4a12de05585530fa90ee61158041029a008404288410396578c4208b0701561f541dc84b68aa72fdc602937d189512de5f98c0126fa311a115c14d004202142e4856d0ad608ac62891d508ed08ae0a6808527e200842628c410082191414994ed0f8a1acc2fb8657096d008665e84e5029a02142c585a1160e0a1c1158487091e154c8cd8021122e11fc1338909105e39c22a9c5531dca15ac2b6858f1b15154e2b5856d0b1e34ea115c22b0aa6188c8cd45538ad615b432285910ad615b42a984768c47245c1338e2e8b43028c0a686450b16168424393bf2c2a123c2e4856b0ada16e482e91d51c8d16e6350927a8b43131411585c90ad615b432285a10b230a3c1498e250b2239c22d0c5c90ad615b401d864529da1acc2a986750efa12da2a9c5f723aa154c1338e708457131401d864504560a3c7129427165a462a115c4c504563ef435985bf06c116468ea918a8b1f475458e421181d208422c5d3f1160e21042738ff30faa3bac69193531ae1154e8a19144829b37cc72e814d010a30d21dfc4c90dc10676311924a829b17042628cbd029a010427280850c8a163c0ce8287077e168402d833b0b72121c2c5859104ce45dc1498a1d0faa2b4477586b32c260b142a992128b2316446be458b8b1639c22dcd1471c5d1686696858b84ce162a1dfc041091e4d8c7dd8877052643ec696419d81b20104691805b06760efc2438e470c8a1b14020819d0c86144c3a38675022a35c21dfc4c5077d163e2e084c5197a053402084e50c8a16842dc8db7091e170426281650b1e1acca7345b980823eec92782931b89168602086450d8a03642c78d0d1baa191424c819d0de21646a4a81152cc9163e262924b02ca035c91287d50a26121ca3987471a76340c08a86748b17176c50e45538f42285a28bc48f09e5053665e84e50a2e021402093f10ac217042628c4122ee0a4c3ea814d1f75145e2728cbd27e217042628517090e4efc9b585530ac2170426293fb11361f5c92691771b89145e0208fbb052638ba265c6a11e490f4e2648eeb10d228fc98c419d855e18bc88891d50c0e183428b8b1b0339052e0cd85c1246d022e247844b00b602741e99480810b395c6f980850166022c02591f51c9d022e042806505b2022c272814b0996162c250847f0a4a163c8bb87d50fae21a443a87011ae1163e6be936d098a47722c5c14b09960214272808b00ca128423f862d0a4a14b42c591770faa21a403280a30c8a13142e295411b16013c8ac846b0131162e272808500ca022c0a584cb094211fc292804105b213142e2815101521f5443495411af9) (ReplayFast.packedGroup 6 0x2442a092de821f043c74b41a99456572c51d413d93c227cc1db89d8811b0294246408b81161cfc1c68af306a901d603a827b0d820084892804d027a0234035847f024219b40c6853713c649dc4f589ef13d2279426c8212827b01d40358021009a43e208dc83d064a399a03ac27b0d8202cc322807506f23de409440758cfe1944010820501661b0413d82e30c8a01d40ef843111d20da43ca826c80eb19fc3288021040a02cc360827b05c61914b0f8075031607940ec80a502361dac13a411b8d824c3c3df87bb103a1e243c28475062d01d633f86510042081405986c104f60b8cb0f864502361dac3af8fc708ea022c03a81f1032604f40d4933c827b1b04010827b0cfe194410280b3083a0b8a03ac1e10f2623a409e86ad1eea0b1441e8074823719fc3288021040a02cc360827b05c6176c3df811b06ae150454242e38cda06344f58c91060627bc41e8c411b8a3a0c73e86bd0fea2334422860084f7008453e83690c8a1b0405982e304f60dbc194818b014a0db47bc86450d821e4c9e5826c86df1e542218af305150ca617185db03e909ee17183690d8202cc01086450652176c1b781db1ee61e54218919d04f50dbe0c580a50c8a0db60f9813726dd0ca617183690d8202cc322836d03ea07b43d3879515e61ab41948f9286db176c171c3690ebe1b040598021040a1914336818d139a0b8c7bc812906f60db41b989f113ba27840da839b0116277a171c6c113de587c32289d706de20f417c8f730f2a04644ed919d15e6100c17181a90ae10dbe62081131b890da636086450ce90d5e3dd87bf0f1240da196d5670c8605b46774085810a3a5a0d4c6450ed61d7c89e808b03510ca6051859d0c8a4dbc010961f0ed61bb42ed84fb09ee155a13ad13d26dd050e09f8143216a3e4c13a43279e36510c1c7432595f22b9457583a115cd0b5e021951c856f0adc1d1935c856f293c1d78a5c84f72bccb6c86ac84db2bcc129c2e30d5908fe5288253045f0e841d98a4e82530d5c094828a8427117475141938826103c3564129845e04a20c4c70d1ea502ce0598e56821f05a40b68ce881b744f409f40d994fa0082059c021230e02cc2fb80db20764fc465e8b2101b2391a07dd1a308fd03762ed88d8816702cc01086c5055619f479d80db20764fc48c3818b01f603742168ac521cd03ee0c5870f1f8e3dc47e090bc810b021462540dd8166062c01082ab01b608e447884450bb6046a06dc0db01664fc40d885f70312321c01091870d8a0adc4ea82131a12065c19240dba7e202cc3628021055619f40c48c87036254ac13d8f7113aa084c684836b032633fa059c0210166036c06e82ab0d8a0d2407d8f71045a19f206ec6c5056e0aac33e92591ee6037419640db81661b14010961f01b60ca4307913d047e0084059832901b60294087827b23260872087c0210d8a02cc06d826d05560cb4193843f03b6078c16b9193021e0d52194c0db0d8a0aac33e92590472037411fc2db034a0f1a06ec8f1202e19ba06dc6c50556006c01680db01ba08dc11f93cf04f623c47d0878a84db02cc01086450d8a0aacb0f826d0c1e44f448293db02863c6c1c68af306aa23c4a6d43259a6a34cc8bc8c7881671b14010818d01660adc155867d04da3dc413d914a856f0aac307822d1ec60cb2136c4b90cf902ce0c6866d0166084e01082ab13b20adc4ee83bd074627cc80b89de81f71b1416d80fa82b7171460a415794aa28cc1de83a3151e405c53040b3814a4fc401082ab0d8a02cc625806b04fa06340ad8a7d2ba60dbc8a5815682b70084026827d0556587c9ea8239046e183c016913d027e2aac250821281f7484c2038324816709b4010918701660214336818d13c627a429c85430a9a153c4f389e513e2056c4e684f10d4603ec46d82e90a510ade36282db2426101c194426d8b8a17046e442138d8a084c16d82b6842753848c9847e82af088c7b8867c810b123c748407384da35b2010ce570166393c6f98085186a008403986f502ad079e6c590391ba9055e01080730142466c2b5856d02ae121c24796351c8d055e01080730076079c0ab82670c8a532c69183a51ae1055e1b48645299634b46be93530fc621440ab87311ce1055e0ab846283cf0084050919b00e602141b482870ad615b41098487091e58d40f383b8842700840398731004201cc0428e47296a0a3c23b85f700760da432294cb08b2084c2318ffd01a61db4427818f01aa054c77391a686d30ac4a5a422b82c21892100c743072107369a98d548383140c2a9407380e637ca0a7c1130297016c8ec40eb82263782039c0212c4a01ca04cc05b2cfd01ce03984e481173c6ca21839080e7021461a802101d608ac03940759a5a35f49318e8280e700840a7808b040203ac02987830c8a02848cd86e7013201cc03a812b08f6534c27b83688133070439e84990d522bcc23f91c5021a0262075c6c10c8a0804045814f004202848cd8085039a19d492c859d0aea1dac27b834102960a1c05880ea829702848cd8645050e073433a859d038201d4095847b07724cb4b47876d03ce052c69643b99432123c72342018042080411580210142466c045807100a6070439e864515e617cc04c810d09324daa100c6c1010a053c010808b050e02848cd8645039a0ee433a9259016216742ba86e509ee)))) (q (q (ReplayFast.packedGroup 6 0x56c58e85cd04c61dd42fb8a8d028e0f6446c85c52b2230620adc4c502b62b1c604948b18450c0e35d8499053628dc2628fa7006e1f7456088c30b7e17042e28de10a362c741318775265e17dc1ec88d90cc20c0a1d1c499098a41d41d1815b075f00fc560415b8b82056a1d1c49920ea131401b8717158103a672b83af01d20a1c35d80150746146c99882c3195240845a343af9cae03a424c85db075e146c99882c319522e721d7c6bb0bb60ebc14383b316ca0ed62e08cee87674cb45f343af850e1aec1d4968f14410ea62628a4281d303a411643a582da13721d1c0151d6e005435d84c50b824f2443a87d707464f345f043a39f4e3392116c0151c9d03a61d18055238e176c35d8a8d0b82352402a91c709321aec2ed8a8d0b820e941d4893b127e13146328cef1d320cb402d829b1fe600fc4f791890fba1f540c785a90b5a230c9798a8701d23b2c29685370c5a4032074ca371f9e2a042fb82310cce296411680e903c6274a1d4c4990bb610f40b992af03e244fc0d284b11b06152c88c43a599de596c6ce43a38146126402a846d1b06184c01443a189ea4b7a1cfc5d5030210f40e7914d26610e761438a0e873749dc54643939fd623621c6c16f27a60e4a0e7c5d50eea073a1c4c6e50c2d00a6038936b2c2a14d429885370bd200a41b34373a8e2529c79390a306e65a021bfc4a71e52435c79390c300a602840329035225608a477d92cb049e43c4b5c43738452130a1b7c63b22810db635b863b127e46ea1b1ce0906c602521b4c50f0f910cf635d833c86af126479494d32c2a17a486c435580d614dc083821d2cf50d462508775003e10dc21584b0867b56fc5494249893249ec58e8f232c2900a62ce85310f6a1cec01484c080030a6c35b863b0596135446280011e0623bc76891f728321a5c12493c300be0ffc88b433785ce2e5a19ac7eb02790cce2bf821e8653385c1988e94864f529cb409470862f12248ea90268607379463690391b410c0601e848f299d0bee3be82af2a16548c38342f982ca4b3478883ba85ef1494310848285c7221429442bb80323302152c43326c50a266a688fb1b4109fe0a894e684f70054720427589424ab2137c0191cc909b62478fbc84bb0104394425184a2483c144425389f23fca11bc50d1d8508d61378e78823f285c11a8b0b023d08d653982f7149908ce5338a9b074e2962100c201071e0294260422d94e60ecc52c4217a65a31b2109c4c7168107ae2b6857883cb1b2435741e18bae5a620efc60908a906d6052825c8353027455f40498092085a0aac04d0db9050e0518592827b0274301413b96663752097c4c509a634fa094cd9311f6350208fc2f9148104360a88ce302aa323206cce75198a525473b40298e7a1bb427d84f70ab1006600c84e480430434297401f89420cda00cc0210032047c0148129160e587c10286450d8211dca5a877116d20364307823120d60e3c223919b06ee250c00f81b5123d04a615594b4805300a400c8b070042587c32286c108ee52d43b8860f056a08a41188128805300640108029221d047e00c847700322c1c2bb80212c3e081432286510c1e047c0978229046219cc338832720d6466c00f8917123e251c1ac86fd066504bea5a801882530c9c835919b003e04bc73340298042183cb0f864526861d943bb906b279e3dfc0149152823f008400c860f2c3e173c0c0877d20d6167a08dc06b09423d3208cc06b094218b4a4640fb8ece0e241f1402d894200b206cc2b50c8a50aa059c27f066a10d408f837e8033008400c82b51e09023603884cb2c29022e6478ce924c631fa03ac5c5054900b68c980fa8033008405b86c1003202cc322807516d200840358085005901d60108019009a077c03a8021010b013484a40758042006403a866d031a0364ae9806b009a08142508093045227844ec89dd13e20ebc0da402d809a111c80794f080331b0400c802100ea183cb0f81e10315007e491891f074e251a00cc645004201d430780b32c3e0214046802d1ec604645b4811b011600643d3801f03c2167411b90b50f2a1eac9e780250d5a13dc27d96d915be155a045c021010a01d4307802d1ec619140598119011604a41808a5b0782289a094c9dd13b20ef44f9408b9cce0cb4045411b8036555a045c9d913de0bfc4eb402d8166008404280750c1e587c045833d045a0d2401681e1202e44fc0d4402d80ea022cae98021046a08b440e80b3011a0214a918129023604f433681eb1eea00b409d8142825301d40458021045a207405980850252046ea91802102361edc3c28904811702cc0468021010a01d4307961f0426022c00f81e107f5022e0458e67065a0792109c0210166021403a860f2c3e2b1473381e11eea079648089d8825304a40f283b5075229720f2ca29073e28aa094c9df025227620d4cc8708be046c4ef8129873a278208dce671eea20f208ccf7906e604a2045cb71035227841d789dc805b028c322860f2c3e44f40d19521003e4f6c09f8f1b0116006c0168119103a3d8c3db4119846e0dec1b987b6810b191401080750c1e1844059961f0452088411882330ce607841938f75011a466c08d8119216a00cc038812b13ba277c23d82fb010a278a08cc64509fe041c06f93cf150a0d341a881190e7a52fc12941e1814a0aea0efc06b0942) (ReplayFast.packedGroup 6 0xd842438b9100561ae46ca82970ad2087c09885030702157440e8232826b04d40d38e78826b04d40decce5034f19440de413580323ad432881bd1d6e04d435c8a42826b2e4409a8e9481d300b4090801901d2069c11bc5db159a10f40c0856d263e29ba0d3c0e91d4638ac74b8ceb0bb61dc4a62812102a20a5c0d384871892186c2fb8065182e0fb4281859b0aba548c5d58f24834f1dc4ade835d063903a62ed812101d20e6c21e87730f7e1eec39187251c8633ac73e812107360064206839f028e08dc090801903e6069c92e86e90a5e148c2aa8487048908de00c823706a634fa11bd1910faa3bac11b8385051e15121cdce9703160e6c7368cdb1b120a5c84190868737062c74b81ed031e0e8c1cd8e7c874744ec6748563191d0e6e74b82972b4503a62ed812100320e6c21e81730ee603a43dd87230e4a10341cfc3e507ce0ad419f439b9c860064953810f1d2e33ac73e82971d6208de8c887d51dd60e1416b839b1da208da1cdc50d1a890e165c88ed11a8d0d4e8c887d51dd623ec6bc8d911da2366a101c06b0405059e26985c30ac24ebc0b3888d0c7659d20b3c1970ac24ebc0b3888d112e3bac43496751012463c0ca80c50b7618fc0ea8061250a0ff47ff433d8dce40c2127c7c7049d00b60168e2e81e723a489f8fd2801f003c0794319a14e12020e7d3310a6a073a181d6ab1d050a0e00a8e788437123c84240e584364cd2016c0e5005a391a000c829113e3bac0004277a6fa1f5497f4227807a0e12016c02d1cc504ae088811f8b8a196a073c5c5063100b634f839b1cae1aec01680e7023e0cf4186822d025630d4b078e64825717540bf80510142114c37586e30c9618ac818812b06a6283485a411f861a047c18140e781ce395c016839b061a089c2e285cd0d762a32113d0131a19039e1cd830d1cae1aec073802c81830dac06040e7a0264f74181402d9cae0c3401686bb0736039c1138c730b8a55c2113c4c500862b042e28d0c81cf395c016839b01ce1aec1d140e78d760a6c02186d715a100b634f839b073e00b472b86bb098a0e6c11380e717ce123c26f84ab10e5039e35d817513de011c5f3848f14da039c98842278d764022016c33d1cae0e6c113843d0eea17543dd9331039e06040268121097e3e0c392841325ee09dc1d78283005a056a141c29b0505089e11388ad050632f21dac15311f50a0e8ba8d70844f0cf472b839b009a0054113829b053233441d7811a844f05d4052804d0d76089c51b411f861a47c402891f102f2006c05c92451e7e2aac1da835305060af41e48409023d0ed60db8a892d120ed2013c63b004d0ed6207811e876717345658452875f09dc2ea81750ade4f6cab48fe1034a3e0a19bc2cb066d0c6618c940087370e6c73142278242176c89f81ed03ea10c483f90c5044e0414ab4439b87360394723439b9cba395c1cd86bb279221d442892b318690e6e72b830d073608b435d93c910e612846db94731a450e6e35d85c10bb62a3219ece5701ca0cf2187c55d061e156a1c9d2b51126448219ac44b066a43021b9c14925f50db680f8afc861f13d40104193898a010c00a819315810bce19a8ed083530bcc0d44309ab7e287a112c0151d7903a63de9119082607ba072ce63044a11ac184822501ca395c18786bb21ae140c12780e91b6d093e02984a706fe0284b0481212d5a44ac86e824f00ce0a147e095b0861f1aec3e390d71b6e140c074c01501d23932184c22506e60392112ce57045a039402991c704490c0e1b581b1140d0bce47785b323ed089611280e51cae1aec18182f32186051c24c8f2929a61c4428184dd061e0d04184430f8dde06c4503836b1a162fd481c8d0086130a1cb478b4d1be60cc474c42f3844a395c14386bb1cba0bcc2e085db16c90c0e072822506ad0bce9968c34844b03940298e572806471c86181470932397471d856108490626ad6871f0e4d039672b818901ca056a074c16109b90396074804f238e03940c48cee81cb062407280e91cae1aec2bb804f04c60e6a0c4ce5701ca13146db85c5075d039672b80e901ca08940adc015196d039607292b9044a01dc35d84c50242056c97888731dd6062414a829919520bcc63a41898d760afc2ed8b8682b7013c08d812108d6039424d82250d7613142df85c11496056c1a48443154a1c94295855d0f7e1ef488c8acb0311039611292b900ee1314090830325e221cc77580e505321aec4568c7705e710f42ed8bbd153e0bcc3fb931881cb11ac65d804f098a4bc443d88290236098435d8309061e048495c849b082a31dc2ed82cb01ca3304335874711b10c0e23583b482b74ae422d841f013a11ac027811b04c2056c679863b07d60b2c0068309242e20942d48836844b13141d7912308d600540c9c5c11c9903965c38a9f044a03945d0415b894e16fc035846b159611fc258852b08621e241c988d920360b0439a8b8b032616bc59840e99cae03a40ad8015196e1aec49d893f098a12641818bdd0b8a4f1c546887510e617344348be50ac20db496e93fb17d218e45ed819707a50c0e35d83030747173454685c519410c0e24c84c504c64bc44398eeb10d23284a3e8cef2d4e320a131c5c507a9056e72b80e90536005435d84c502b636dc2e2948b15822a3401b85cd18ad056e35d829b146e12641d182c30606)) (q (ReplayFast.packedGroup 6 0x132402d9379090e534c2819511111e06844468891112e105c1988eeb0f9e20240ca933300f6091c09a41a59a1e0cc40e081a182c20fbca88414b82262a5c0a58d1a8007044c0b085c700722a5c15481a10ea6348c264805b26f2121ca6985032a22000c447888d1122501420a8eeb0f9e1acc9998e0700f5068624c94d30ac2140ca55888d1dd651f469b419f80e212da09ac05b0072044c03d835f03ad04a62b0967482374fc474f40d98b8e044c4438415253a1f5c43a87d90f9e1f54775803f00b61324b09807b280a0b1487140b38e861302042d1c31f6247da034d5bf0c322812033c7530bfa481403388570966550a033d2b12409004603480e5093601ac0338011087a013c2ed811b010a00643b9912528e2409c1b18671296606841f140858022019c0de86d480d303940348e5700ce0b440ad406981ca11ac0348011010a1b5472b80e500ce0b4406c91250166446a06cc01100ce021436a877301ca10f402780d900d6126c0d240d980d2395c072806705a2013c2538d830167140c00a80d880d30394235801100ce021436a877301ca10f4027806900d6126c89281a480d3395c00880850daa03943598eb50b0a53d40278121148601a2042c129010a03940338129026a02cc11a4135887a1dd49988acd097615b428c85d5026902ce09480851cae04a400c801101ca019c00a86b30bb602cc2628d6b033e290c75c419f802a0a6c7268fbf217d04a6033819f00221acc0728e57098a290c09441bd810a067a0d2d47106c6529c33886070bb6046c1f18ed90343103481495d0826b42b482d838b0a8e090a059c173087a013c09084a71f0606840d2956925ee1c940594095a1e200ca033c0e5009e425404a806701ca093c0ad409580ce03940088095204e19c47938cea812b039404a8f270f8e0af204accb900cf0394053806680d3005404a4067894e04842ed846b009e09a47c495d500d2019c7f095b103ea062c0d2825f061d039671780e51cae021411640e59c8e139409a9013037a32f4072813500221b542ea8771298a37cc8bb87d51dd6348c7328d71059645c2072c1352026004435980190baa039473141bd861a006413a41a780323afa0c9d15f1b410396adf829b037a060407241358caa04d40d38e5704f604d40d38e57026204d40d381932276004472b86b32b55064eb558e56826b04d47228135196a395c00886b3075104d672e8135197902ae14d8001015504d600886b31cae04d400c82330992290a09ac1351cae013484a8193044904d672b81350032004435981cf0467353410fc4c71485073e6f984c90b822b1a09ac61900221b5435980150bb6073c0cf8134839f335c7df9334812b02546a04135844a385409a4095802a3aec04a8e10837b0b0c30c95e6809317f402441a78242004425091f324f64dacb0a809725164a3c295852d0e4a1b8c2ed8342833f01ac250847f0a5a18b47f085db0a56120456581211fd6090c3928285012d04d6adf8a8b2b7e0ccc7a740958526585c2438094826300547264129802a043e2358e4c821b005475f409585961ae48bb8f1f0faa0984775809500b23c0a074c6b91d7d022e264918880e705cc0f840018fba00043ea402b889a0bca008c655005a004402784a71b06140ca7a846b003201cc015808b002a2e8c67180d918fa339c64682cb24c5022e235801918fe331c67682cb1746022a015c04f094e360c28190270c1a181c244846b005600545d186ed22c604343af8679051e02b43ea9495025101ce2538121204e59eca5993ea8057409c306860709122e8c37691630ebe19e4147861a80230044016810f199604842ed801900561dc411b94c501d2006467b8c83192601cc66a402b8056176c00c827519ee1ae46778c830b820cda087c02d002204842ed8019021e04c43b882371892531407485f7026a140c28a851d22c619e4147821f1a5245d46bb41319ce20c0c015410f805a004401585db094201ac00c810f087a1dcc0e787bf0f761c8c392840d073e4ab4173814702e604c47568ad90d722932098d1910faa0a2435c81311cb9043e01680110242176c00c8077021e1dc462494c501d217dc09a85030a2a14748b18679051e087c5bb80ad0faa3b9c271915f1b1504d63b884a10b36157425e856b0e464fac2f485b4821f00b4008802b0bb6006413a8011005a00640878ead0d723a9c098c5c11519043e00c810f008611cc35c84c7065a02a4a7387dd0faa1704414889f1dd63a646a48f0323ee0a5c165806100be067c2d794190d361a6440585e51172189a087d6ab1d9500ae715802b19d501ce06a8153290d00ae75185db024200640398771046e531474b802b01d3128493d8fe32c2a3c8c2a8402b82a2010c14b802b015d01ce2ed84a1003201cc21e87730f7e1eec3918725081a0e7c0a38173255a010c01580a880e7006474b810f04ea00647638ec108e601dc14b8043015e1f6c78787d51dd6112c04d8d470ace15848dd84f30882143478191f70c8212542c680090b5a218c3a8844f0f9100ae03987d4802303a413d802d01d200443b985db087a1efc392872300321eec2068121046e0e7c0b9802b2276005467194dd191900ae00a8d951d6e15a4b54401184f6006475a813500223e3c66585db06c100460de8651189217dc2ed8771298a006475a81210022) (q (ReplayFast.packedGroup 6 0xc01a8e5d0026146c8e38499163a41d400d8017163605040c98d4d0bee00dc0ee82a11a26341c0bd95c919f10776af78ff283272c742fb91c7002e126483a9003048e054468995911a9905060a0819300b612648e380170a362c6c00d9075163a00dc26281dd02f60dac0a8918883bb07747f987d51dd651f46dd4193828212648e38017163a41d4801824703ba3fcc3ea8ee70325077615082a31c15050658e85f7093241d4328863b0d6a488415082a30282016cb3e8f608283471c00b849920ea2c7480182471dca3562009ce5d098a146c8e38499163a41d400d8017163617dc0a08c8518ea18ec35a801318e640e49d68c71053e05ec63c40138c76126483a8c75163a17dc8e380172006091c6388c79053e198445e88c129fa20440098fe48283126428d91c71636005c00d8b1d040205040bd821e8283080402d814119b232942e281dc8283016c35a81408403471c00b8b1d0932400c123820119b20f3c64b4201963a471c00b8499048e400c2fb90751646324c3308fb126a5073e8e38499163a173c58d8244806b00d435981cf040208d48e38499163a41d400b8236848f06042e7824e846f173418c95a4846b542ca87860d238e126458d916284033b2424c938b1766181c324910323aa2c6c6c141cf9cba471c24c8b1d00aa2c6c1238e9b19ea352c6f9805b053a3b941538d9f2006378a01ac4c5039e00d476482350a36471c24c8b1d0036005c58d8cf502f608dc2df824f028e0802127d631157505ee2b7817b293604fc922840b036e042c3b485e9090508d601a8ec9238e126458e8235159d00d62628e5d0efa146c8e38499163a2b3ca6080351636183430382450b0216fc0a394e7043f328481c8c92839f073c72f8cbf043e400c6e68200839f131412780371cba146c8e38499163a446c58d82450b7e173ca7381cf29a1093e65d91c709322c7458d82478b9a0916303860d0a36499c8ea4237806e09fa11ac0172c621dea119c36b28cd087e6cf8ee51a9508066f194411a950776089815f2331073e01b84e715a1070685693b6837b126495641a58daa00b2001c0031c5d05be26b86b30059009677580248007000c61a410da15a184c19140d988463c9c1548134804b065c094944b2631000e7238003045a0364012809589320252012ce4700060364116810d004a12649b5852511d2063c2e093bd01173e540454025834a00942bb867f02dd02ce3a080b282df12649b5852d2c2a028c0e088e8804b170426380a309324dac2958e63055e00940b784690d66140c88284e122b219ec43a855f0b0d069624c96150cfe15dc93d962b01464a3435281bc82df00948b0410d821a23a40c786b5279221ec439889f10d2083c292808a821b19fc2bb810d0cda0634474818f034a33d40b78de2834b12649b5852d2c2a028c2bb81a5038306cc1a786312a0a06f63739158834b12649b5852b004a11a429885c113d10096306802482df171c089964082970e443a08200821b15dc465962b031644fa06cc22d01b2043435a8053016a051c24c94d30a0613720a0d67d1941036606c8cbc822b12641d840d981b2348c116847300b600dc263816b253a46243ea87db0fae3bac78788751f3638ec9e4868b0d0a21a40b7809b098e17042b085130b6e46ec2c486fb0e9a13c47c584511109036608a80d9197a131c35a803704e236da06cc11501b2320c02d93e91941036608a822d0932036433f8d4b062a388c8a48250822b045465e86b5043d04561168cbd043e12643598e6322920454691803700b60cea08ac2af087235c42ed877302e60fa2086d11f1cc5036e2328d94804b458c08a40039c8e000c0a0810d029600946f2924d0fae21d43ea886901b5052e24c8cf7012b585403880a300a60a34a6980b5238a0254474410d821a050600193f10459037600c8224804b009473240db898a17042b083cc811713142e094bc804b0094045828d1979022e26b80251f3e00640518577197a0b4486181dd03b6022c06786c9216657843df408b8b3a1d6c79c937a804b426c0368025002e0b849f8808b11e242ca045c01509ae00649918ff30fae21d417080cf014652fc92194810bb61c94243830e8007391c0d28e650006135c00c8e628007022c001814b045a37cc15084990d9211142ed88d90e8e17042b08f128117000c0a5803709ae006400a805b02823af426b8019093217040458e9b1cd205bc06e8ad08117135c00c833b1b3e036c0c7816b0115050601b805b045a126436484450bb623642e08561067606f46b881411c75000e0018cbc828307043b1876f0c1642b489e91030a564e3a06dc1730382182c309913d01b60504ad341c18932416a0d2ce470296000c0d28d4c837b0a8c1c641a5802a320c6a1803709321704262816b279a037628986b30e8e111406e41a1803233d20a5c0031a46052c06cc0d91b6d052e0a58ca08007000c86181471e4e0aa4211911f1cca16947278577026b028424c8f2929a60e24388833d21b1000e00190391b6d000e00181350296379426b80191bc5052e02d85c702c2044c8cc413589ae353400c8d4a800735c46db8039152e171c0b086870226000c71b87531a3e016c9bc848729a6140ca88888f03422234448841706623bac3e7933300f6091c96b8a828007044c0b085c70072000c0a58753034a) (ReplayFast.packedGroup 6 0x135c00c80eb2c2208ba075c4d70032001c0438cc0800f052c0ab8035007a123c32884c70d724d84180929910ea21ec43b889f0f9e07741009611000e37c413380eb0101052e0f38157006a00f424784d70032194426386b926c20c0494c887510f621dc44f87cf03ba08040ed820f000f081437f844b1b6a41640898509000e0204178814a841f00d40ab81dd1c720a446f841db851e0bbc05b8d5711d202e49648fb303b60d2c19c82b71c7108060ee8087197507760ee803482af079c01a960f1a46055c0f3c4d704dd027e26b809e83c7135c15d41dd807a131c24786b9075505ee0438cbc82af123c01a8087197a04fe35c84c7016e49ec99682c51fe1021e09f84c5010e36dc2e282a4828700f424784c902864c5c113887305e22dd20a1c2f505fe1b647cd413f827e194426b8517028504fe72e848f006a4d8443a87d7213a1ae42638301007a4a6410982930136131c09f414bab5220dc34c86970e5a177c36f413f8dfe112c2bd825881b321a406c40bb82f215bc15880bb027e4914205814a81b31584aac91ba810f03640a3808681b300f424785d50ee203642d186b32b81035e8f58570810f123c06c9329232100d6717803501ae1c2404340f38ade05e48f8824d0b3d021e0018035010e03cc06b4101ab7e199a079c0f3051a005424781e71ca103ce96280a327e201c493d88e92c3a06b416a80f30562491c05c81b302163b4c79086a513da1302079c0f3037649ec16a92c5035a01c4b0e88e927e20a3424781b30202042c7698f2102ae368cadf811313a1055e962828d00e2587447481ad01e606ec0d9834d0672042c1c7927b02f63a6c2e6815706261714aff41579d3617140ab40f3a4f60b5496281ad27e20a3401e848f08b603cc09d819f1b72077423140f382fe03ca0eec857113e083c6dd40d7806a000c06b8cbd0d9e131406cc771091e0d842df9363156609b206bc00301ae398a043cd2301b200d400181dd03c60ac408980870bee560a0f1d2471b6d077602d8003091e59fc06c8035000607746db82a9055a00f4247817f040245a42e784610a06168c3a381e31d3608941e78d60844b3a6c19885ff02a635ca0f1c2a91e1637ca0eec03501b24d2c6db41439cbe027e00c8e60806b077426b8015013e00d400c93f11ca100d6001848f1cba078c0018143013e397401a8561044a45ec0a3848f0b824aa201ac1dd119601c4a8c80351cc6027e00a81dd013e4fc472741e789ae18d204fc003013e079c72e422f8fea36ea10fc07111d215c408584850211027e001814303ba027c247821f21e6051c329421f8006050c0ee809f043e000a04fc48f1aae112c6ce809f0ad253e473041dd83ba348a10fc03d091e56fca6b421bab7e3b22100c4c9007a123c429885110ee503410d41e7891e078e5ca8db683bb000c0a18e5d03ba123c8f08db683bb077401e848f1cc60ac40f141dd807a123c0ee8df30552078e53c912083bb132424785fd1e16021c427885302223bac43b907926c6063c2df90ba8287000c65e85171cb900d61a5834d0bb61c9401a40dbaca20bb206cc003091e5b4206bd5b71979025632883568007000c717401385460caa001cc350006004c04a80d904f6135c00c822501b604c414690e10bee3ccc6db801500a60f6c05080d71a86426c7cf8f2700b2430c0c783d1051e051c0a194d3090e38ec08990590f9a1f447d7880703a21054117823f0cca16542f340db81b604c206cc0030026025406c8e468237135c00c8ec881b3014c9f891c701b237cc879814702363674086c053093204540868f28823727d46a440d981b2135c00c82051a92378409a8a970235036626b801901b102560098003012a09ec88f82251e4e0a3c098801528d6121c8708ebf0bee5a9206bc3410a421de204ac01301ae000c04a8ea7258a06b40f380d70026000c04a8ea7258a06b40ee819f02f6392a0eed27b05aa01c4b0e88cb02fe10fc92188d481af004c00180d704f604c400a8d4301b758fc7998db7002a036a06bc0130006035c0ee81e3040234ec6ea811328fa1f9c40381970b8a074c0af8eab03263a420f3c1e70403491c72441e381ae3a9a0eec0d71d4e34ec72581dd00b61ad4b3e8dae83bb4b148b48d69079e38d208dc11300b617148cc815f1d31035e02991c71cb9004e009801501ae046c0f140d78006004c0ee81e3045a080406b84d7003212649df821f0a362c7483a856f237a469210fc2011bc217146f082dd1eee063c075964081af0b747bb849926d614b40d9834900e2120426b801901ae146c58e9075024e429caaf40d79bc2035c6ce4201802a135c00c93f104023ada0f1ce4703ba004c00181e31a46050602d814083c7397411685cf09ae006424c8b1d238e41d42f68017090218ac85391bd06ce0d6c0f1824283bb000c00981dd19bd080684d8017019e146c2e784711eaa080425d864b0b3613348de42018d9242320eec15b09ae33bc00c81dd238e126458e851b002e0154240862b237a087c2b791a48133320c04c8ca083bb135c6778019238e126458e85cf002e015431684810bda18ac853836724864afc364908083271b3c2e682fa8027391c11680130006092472e417ba6d6121caed820e806b1b3c70e40138006004c00a8d4302b604c402d803502832c646db4035a00600547728d948027))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac087806b093611fc02791952146040cab4852b24ee15047f5842b04850536043822d00063fa4315810f00d6126c23f814d02af028479494d30c260e8418f832306a9053611684d70006037c008804f08d649dc131818d0cda27a20a5c01501be39e20a1c4d70232000a09ac4d70006037c08cc0111b6d043e04380030986037e06f87030005037e08680df000608b424d806b08fe448c29291fb1b6d043623e800281f70054087800281bf037caf68cbc81bf000c086828d04fa021c10280fb01be0bbc0278cef02b6080cb3d9295023214dc29d85c10cda063458682db15ba06149b98ab4821b000c26b80870032013c08684a71e520d142f481e50501043626b8087003233d400180fb01be0b6466a8cef1942059c64140fb8006013c84a822c81bf11ac00140578d760a6c02b4095855e10e42539027062e4324852943701f502367148e370596505a043c22d064e000a040c06b0936434202bd41d0fae21d42e384e1095a12bc001804f283a05947a340079dd606a2001cc35000e00540408e9f000e000c0468087012a3e9c3ea8eeb006e0a6c04086bb1a76016cabf8ad12c260b2c96c84870b7e3ab40c7862d035e015c8968ea71b1605d4b2e85e0811b053404380070006025401b829b0d760bbc32884d7098a53b40168487011902061168081000e000c04386510286037a083d0a708f1037e04a8e5d010e001c0018fa70fae21d435d93c8812b32f4040c22d0102014c8e3809501be38ec72e8d23099217040a540df829a021c32886ef280604d204ac0071c8e014c8e3809500e2014c0a680a1020e355ca5f8f27069a126408a8f2901be05ea083c09500e2014c0a680a102ae12640868f2926d6061c08394a902f708840194157812a01c40a680a10be212640ab8f2926d6041c10e41578be20acc03880530142021c003800305de194426b8499022a3ca49df936b2c2a0704309852d020e167481882230e860f8cb678f77251e00b204ac095010d053626b80870ca2001c00182ef0349052e043800700061aec978887520023ebc0c440f987064f02043c22d037a03e40bd80870e62052a043c17b01f2052ca8d80f902f6052c003800309ae00640438be9184e45dc3eb8875029a135c00c93c7039e3062043c0f9010e05ec0a584d7000e000c17780190d72073416582e702ae29342028a24839b052c262800700062fbc5ed8ac70b8a073c5f6417b839a03e40bd8c6509ae00640a6805329321264a698503074a30aa0e6c0f9039a59bc0a541cd81f2021c26b8019000e000c177814d03b6170426b8019029a07320edcbf517ca308cb47949118d10736003800317e22f7c12e8c1a837b03e4635417b81f2052a0abcbdf0526306a0a6c00700061ae4636414b800e30b20a1d51b011103e6731800700060bbc04384d700320b9c040849922924cb41438a1101d7348c074c2cb1cc9021e0438e62813f33d476484c5279902261778a09057e4cb41ce4087800e000c177808109ae00640de4081800e391a02bcfbf1fe5001e0038c34806b010c04d844b02ca492c2b0851325de1f52003c007091e00d402b84c90112021c040936909be21cc7759079031e08cc04cc1790ade1afc8f840818102135c177830d091e0262044c03500ae001c043809f02fe1324247936909be21cc7759079031e016c43b87cf01120444113826704c200f450584630bee4eac281809d0896173c0f792550b4607340288f73047a07dc071409f806a015c00393690112132424784df10e63bac83c80f9044e016c99982c910ee1f3c135826504ce282c9d5803d08c60274225809f0bf207ec071409f810233d2043c03500ae397424781da8103016c264803d091e050c0a64057800e135c01a82ef0d3d001e61a84d70032123c01a8015010e001c02b809f1b6e05ec04080e9282a0ae470b88590226099c9cd40e9810205ec0038035010e015c04f8db7002a123c26b80191d2a02dc70b832904ce0a44413940b09ae006400a80e8810305ec0038035010e015c04f8db7007a123c26386b925320c0428185f70fe602dc040409f82b6135c00c80151d7e05fc01e848f098e1ae494c85032d25015e00380571b6e00542478b951c990206247936110f620a400a8e370e3237b202bc057000e005426b81a680af00d4003817b00ae0054b078d1e80af005424784d7003258446ab80571d763a542b18d9680af005401e848f098e1ae494c850d1c99001e0f38007006a583c6914007891e00d435c803d098e4a6428183010bee001c0758057056a027a02bc0350d72131c18085f7000e123c01e92990a0603ac3f994c10146021c22d8081051e23840c08057043d0206247936110ee1f3c43a880f0d7200f42639299194e099cb38808100160842075c035000e05ec05b80ea827f42dc0e840eb891e4d84075828f26960eb443b87cf10ea1ff4247813f1b4a478c6aa413f84ce0a4404081131b5903ae247813e813f1dc4a75922a800f021c01a8157000e052c07581e32932014404f84d7003207741338201044e349a100c4d700320bd447e8d2681d7001c075414b800e055c075809f09ae006401a814b010e078c05b81dc8297099c148814b1a720bd411341dd891e345c0edca0b2241052e47e82911a7103ae01a803d091e131c35c960f148a4a62003c4d70032001c76580070296) (ReplayFast.packedGroup 6 0x20492580250fa9020602b80611c89001603480610096007c02b8e0d0332009400287d5249501a6001800b258e01a422580610096007c0cc8cee80c3012c35c8e2f003e012c03a80df099237cc05e81cb09b2010c005844b002a064c71d8197013a058c57091890faa1f6c02f80611dd621a440380c52a5a0b3c342868b0832222a03ac04b0d7203ec717404b8242007c073801f0096036c0dd84c909ae01d427080dd10e5012e02580810086040c00f40818096036c00f8057026a046c713404b803e039c0a5844b0016036c00f84c9000604ac665804b00d612842e28197278e02044398eeb26321dc42e68691011656146b8404b8016000c025962d002a02349e3414b81b6007c07380571986015c00580151cd6065c2e28003094201ac26493c72cfa21cc040800d1dd64c6434887710b9a136c0458d76826b007c02b80e71bf5046e12e917705261f743ea88291dd6046a046c87b10520232095c0db1bcd048626b826f0015043e1388e5c81b7036c00f80fb0086040e264831081f7000c463800a81b7007c03480db0992010418840db80d2007c264800b00ae065c9e3929f02ca058c70681931c05020643d8873113e21a48f2808080d3000c07d800a803f36dc00f805709ae000c072806901be02f40e58487219202f4001805709ae039413c812100164b1c00c86cf0bb63c541c380db1e7a0f2c0c5406980ae135c00180e50016006403440fba58e03ea034c6cf1892111478a8ae314dd007e00f8db6806b0cc4103401f8016000c02b84d7118e0392005ce6300161aec0958069021e4c0c569400b80d204ac087800309ae582c005805700ee052c0358035094246540888fd502ba1f6c3eb88071e1e21d428885c52a7e4f1c9de81d70e3a1acc6a68415003d00d6001814b00d204ac08784d72c16002c02b80770206121c2888df3292e49946a687d7098a080c31688750a5a4f1c3598035026a1c72081c069021e002c46988ab0205052e00a810f0006135cb05800b1a8504ae0018069021e04ac26b960b00163432095c0570006135c05f80e4821f01a4095810f0d763882087c10f0255050e02b8d3a8257015c00184d702560b64210412b80ae34ec005c0690992002c06f80431582171400182ef09ae046208dc2cb23ee071c185400b80d2000c26b822d00d6002c08d80111b8a1284098411b801608b4034811b000601ac4698487017e46540958db6826b10bc00f411b801608b4034811b000601ac2509195022206ec02b81af0cb504c609591948237002c11680571baa45ac001400b8016135c001801100d237cc6e292650fae21d40b793c6821b015c738400b80d2043426480bf0086000c00a80772b7e37cc15092650fba1f544098eeb10d236dc0ca96a3032e1714005806126323b8410a835904e62054174931d0b7a2e7c2dd401f840614ac56593fd003d0436116800300d2015c08681bb023637cc02092650fae21d40d793c7277a1acc7568351077e3a9a08dc1bb002a132402b800300ee37cc93287d50fb61f5c775880710ea065474881af032e463ca3f816303aa01842498417083221941a3410d80ae0434034811b1baa02f40538057000652c47538561260e05cc1c3411b80d2000c1168057094237548648e9104ee3c5479e8d8a821b01a4053805716bd040e02b800309ae1bccb058d1081bb0094716408b8ade022a040c69505ee16f2034c00309ae037cb058d230206037c65e80dd02de000c00a819700d2393c72e80810a4a080a034c0dd02de4f1c43e880910ea1ff42e28069282a043471d819702be40aa086c28309ae000c8f18d7d005a05e4086410381be32f400184d701ba0462034c4d70006582c6918df301ba05bc0a193c710ea2144902887310d23bac2e284c5002a112c04e8197032a4c640348561004a1a0404085050b7618fc294888912064a12034ce5d1be6135c00180dd0022582c0b78143278e21d442892050a0621cc4348faf0b8a005426295bf00960dd433387472a8e06c40348d431a06563410140dd851a037400184d72c16015c30c95bf023604c409a85c5020615841154103800601dc38e8e99032e040a09ac0031bc2372c68685c112ba10a46a9413181ba015c30c811b026101a602b819700d104c61cc8df32b7e000c03383310262295c25084968237000c02583db1c7637ccadf8003066236dc32c8487092e295a06ec0030096404c9ef811b21e603740a38487026a194c74c41358726397208dc00300964f7c71d8df300ce000c8098e5c80cf0a7c286816d00cd043e001805709ae0bbc0088dd4821b0ecc36a4103940a10a40d840fb80ae337a06fc0571c8d03761548154813f0a5414c8e0a811705e42cf40878a3a562a02bc10d026a171c043857709ae00640a693690206029c02b809e8103022c9e440578006015c035849b021e11fc8ca853728e1015e001808109ae037c0088db70296015c07d40818006037c0ad837f002a350c26b8087003205349b4800301ba043c043815702ce11ac09a80810992541c08d41579fd218ac035849b02ae11fa0b3c08709ae02040d0414d81be38ba06ec08109ae037404340818006013c09a8103045a043c85190ef029a0a6c93b80810b8a08a4519414d8006021c26b80df020611ac09a84c9003205340b79506829b037c7414103829a021c11680031fd2)) (q (ReplayFast.packedGroup 6 0x18f4171402d803a11ac0624003800600b403a814f018900b6001801d005a1264030812b0096015c02994d31e5205842698197022a140c28f9101111a3b9c4348143084e14940da406180320074565800b02ae588a016c00300320074016812b0096048402b80690db604d4377964901b900b6001800b003a435c6db8503018a05848e8806300c1000e00e8003093251ac0054003803a146c2358019017a048c005805321c251acb1f85f7090e06c41b581410312000c83c8f17282a08c40f587e3051e04d44fe8395005a3ebc4ff86b302360e9c3334189803a050402983db026a0dac09190790fca1f3c1e78d991aa50506034804b04960372097d2cd1b6d048e05e84cf025d03f66d58db11e023692001c287000627da07dc44b2171007600e8019034e402c07e8dd501f6007400c80390d62121cb3340fb803a00640d3900b01fa007400c80fb024612a424e8c4c81f703ec07e801d0032069c32284cf00c6048c24384a91f2e303c6278781231e065c2b085c3114d048e0d4801c81fb007400c81a7201636dc00e80fd035200f436940fb81f6007207ec0fd003a00640d3900a81fb007400c80fd01f606a424384a9093a30448f78c5681fb007407d8019034e19140d48487095220cc427958681f700642e581ae81c706240f8401d803a391a060d169258a03ec1e78134803b007473140a589163af200ec081003a081472e8fa5029e36da00ec0c1040a00740a08ee5014a35c2060c01d014e081401e805b01824e7414d87d7005e01840ed807509a63b9412985cf01ce063c0ba953d037a07b40f88401090e048c258402f807a4e743ec87cf0faa216c775829b00b60274017920325760b2416380fd08960a6c245913507ae410498280e304d6437a060c0a100ea02fc06540a180b62c6200ec081040a0074050820f0182408c109848720aa37ca060c05b0b96081c06087e30ffa0844363885c842336548f18dda841f4e8c67240a18102081400e820f1e02122c01e80a10d6237cc10985cb0421084e0bf96ae8423081c6a9420f891600f405086b11942029464940a18916133c01e80d526a6066c22b87e32b864902012c48b099e00f402d92550116140c3a3846110ae213c42c88c31dd6216c3e98efd0c524aec98082c705e2149c331887f0ccd0076102801d01021b2c665802503ea39e2012c05b1cf22e9c06087e30ffa37148f18d7c803b081401286cb0916133c01e8ccb0142083c2e9817f20463fd4940934b2d5e007423386b3051e56fc83d84630c72215c42784c11186216c2b681010c521d1c31085a30bea3dfa107c03d09161ac46e240a58b960294a62925709fa16742f14025840a002c065848b007a1ac403a9169258a0a3409a80251e16039c1da884e840f13f492a864d0bc508161028c3483235abc6f9412d81aa05240c8812c840b0204254967684033e146db41fb8e4a15720fbc15f0c6507d62ec93a083df1274b3b41e7ab2a0fec26041e5879e036a0f1d5bf0119077680980d8831306240fa41d782ca075a0edc00b05360a9a0ebcf5f01590756707814482df106c0b741cf8d6e0b2c26a841b0532065c411400790d6001a0e6c6b31105071e14b925a838305f49614193807e064a0dec037210906e62fe9205053e5672002c5c30009030626980c0810f173404341afac4200620d4ceef0031069e361801883430b9c5244199987e02ac6334195a1ee1f54775880d0d1e3e6a018c031185d064e61d80ab18a50626088818f006e4902003c4d5000d0616996888082f702ac755416f873206ec0c889fb15ea29020b3c6cd20e5058e2e893a482b7099c8a74155981e375c5168da6804f1adc013400f853e0cc4007821480ff43043f4889f066a16c44774003800601fa0a6c0030875052e00188a28287000ca80413580063a5a098c0031bbd04ae0018be28243000c630411f80063aca08dc0031cb104660018490821f000c740410d80063742081c00318c503ee0018d8881cf000c6b640e58006366a06fc0031ab903760018c0281b7000c6bc40d9800630c2065c0031c5503160018e54811b000c72140818006395a03ac0031b6501ae0018e5a80d3000c62a406180063ac202bc00318b9012e0018c128083000c61e402980063082012c0031bdd007e0018e1a8017000c67540058896026c96680d90fa9000e09084c7004a001435c80df0086002c087800309ae001417781188017009406f8043000a135c00182ef00221ae4263800b1b6e1714a5694e71ae2051c00ac56f2065001601284c70016135c001801f0086001405182d90022371400a8e7909421714a568d7d02ba0c0ca73856f0b9a1acc915808700523122012c003000a32f4aae822c800b0014691401f8006007c16c810c803f050c002c00500060104035802509424654088811f003d0106005801509ae069c00f80e71c5e012c05e80fb0396121c020800b000a0aac001801f00ae01ac09840578376002ca8a87a90d9e0be2025c0fb003e005402b80411d3e3a9c01f83be8083002c3028004803f36dc005805709ae000c0728005055609f400f4025800a032c005401f8d9e48e2002c4d700160064732804b003e0094002844b033100160128075000a012c35c801f0992015c6fd8041033200340dc400580960014225801f033200960308e5c800b01a400f80050082) (q (ReplayFast.packedGroup 6 0x12d201fc0d506e500ee0df813480270144a094011802600442e580111cc600d636684ec8027398c00886cd002600ac6328f370021004e009806700761b4c00896671cc5004e0158013005600d46f08e63007e004201ac02b00ee398c000801100ce21546da85d903ea017caf28ea6802b337c2458ce480230154033802b0236031400a80112c2204d2008c00300d602b40658015017602b42e7877106ca531428180350fc6004201ac08301ce011401a401580ea02ec00a80ad0dea02fc09a40bb8176060c09a8179015a02fe05e800305ce01ac0a680cb02de039a05dc17f1b6d02b69238075000601ac26a92c7015a45ec0bc80d92392039a056c7e301061bd496380bb026a03645c780e6815700ac06240679be61c6c0004031808e122c358402b8056053c04080670062128c7b740318056170c2b0808100ce05847b78031090e4aa462840a1822603ba04fc40f24020baa033c02b0b8600bc0018081017a38bc16585d70341017e2518b988057028461a8db70056017c7318e2f000202041468df3000607d404f829f0ea61584033816d1c9e02ac75684a3039a11ba055c63b0002020404f828d1be6019c14f87530ac2027490588bd0cc61acc2378e46813f00040e08e3a80bf020401fd5e91c5d00ae00080a105de00ac73180b71be6099c00180bd050e0b9c01f8a10805700040408db703ea000c015805f1e5a02e40be8171013e02b43a98a3b29fe289c1988df280bf000404081f50006017c05580bf1d2a02b47808448817f0b447298f011c9502b674a96491b0d02ae02f8001015a000c05540ad8ea6099c0b8816d066227cc4eb83dd13b9017e000800300be37cc028909901570f3c6ba405f80021c846fb402b8002027426a80f1218218ec35b8a2d0fc61fac7d780ab051e165c02f866304ca1d3c2b080fb005603e2055cf2d1be502a626a809d02aa483419a8c088143080404040958006379202fd1d32181004616590c123ee45c406e801106d500060008cbc80ab0004005404f815a3b8c975403f817a03ac7174009830a121c27440018102002404a93a300be000c0008081012a002424e93a300aa013c01f819d189d025600480812746397402780090102127cb2795f680c707ac04386ec80bf01540408009093a013c37b8c6480ab028402740018102002424e820b000214c427440018012020410580f7093a00046c193a7002e0154aee8f212d0a14b429581e10bae041a00ec01d1bb10026004804f800236da018c4a91edd0026050805f1632018c004846b185d0026017803f0012492c3ea88691dd6135401840098cba065c040805f094600bc26a815d007e3f5458c90e90fb201640048c570fe2129402790f50121017e723805f1c5e020405e81cb090e3dba02fc05f08b60074074405f80be3f543ea8eeb1de2116c00e8ebe80bf3f543ea8eeb2d4100c62e18561032e04a4a5d921480030004040402f8006399200cc44b0279004e0018eca8003176400084e8801b000c75f4001894600740068487000212747568031001a00040098ee51b15004e0068019007e0074756817b1ce2127474f84cf0bb23aac243800102ea00bc8428e910fae004a017c43902e6134c071400d8032000402f85d3001a121c05e81cb08b600747668e8b005e127475f400d80be121c05e81cb013a135400682cb1d1212744558e7901862e342af959e80bf121c05e81cb09e6116c00e8ecb09aa00341658e8280330064000848709aa017c00682cb017a072c717405f8032127425185d9090e017c7838001007e3a7c73890c1030a21543f282cd10be4b5431081df01da3a440b481c680bf006424e84a3090e0004018c4d5013a3a7c753844d02d64a742b081948033128c001848700322ae47564019893a128c0018ead0006121c0008e8b017a3afc26780eb001b00fc7cd863727ae1f8a000c0011f0a30d2000c0d900220004053800d026a05a4018801908d6129c13483f71f120c5c8448ba30b3a062c0f38324806300c4046400d800200c4046809500210006040800300023e1461c4001800213540068031007e3e142ec8c530946408ca1880ab188605ac165929d0fba1f543ed889f1dd63c3c7688f0323ee316c02c94252bba1acc31085610d3616bc5c985892cbe5992000c031007e3e1402f81930946408c00080aa80bf3e14018943109463142006cf85090e408c2438031037600fc04e9431015605ac0308001188602a43ea87d91dd61fc47688f030232003443188670ff220fc2b3805f0c8202fa000c24102d600fc0578001188102fe2838368815706640018c6880c3000c6364031817a01a401880bf00c2072ca77812080c302f401881cb0062121c03086d128c5018603480d8806301a46208061007e02ac03481150062078406c403180c201a4018811500c201a406c8c2f03f2176407a816b02a246cc619411580d230da07ad48f1da101a67c2808080c3018422d801d1f0a01aa030c45b003a31b202fc00900be03bc08b80f480af459c09a402d84ce0a4ca0786850609000e00e80032c96020200cc2d30021000e00e825500ea000c00c819709a6057487480d8803336dc001815d005a006403080570cba047a02bc65d00ad018600e84a72c9e080a02bd6430b8615840cb84d3007e4a7458c850f0a0e43fc3ea800d00be1d24434883f084e) (ReplayFast.packedGroup 6 0x201fc03f0001009e03680268213014c0f3410780da5682081c05300da0fc207ec06d19210086029802081f715c400040f98412000207bc06d023903d60368b1481e701b481e40f180da3de2077c06d12b503b6580800081d7014c08440e98b920002073d6c100010396a79800081c7587400040dfa6d6000206ec00100da0c3206dcf77000103660d6800081af3c6400040d59aae0002069d27b00010346029859c819f014c81840cd819e0002065c0d1000103260368fca818f01b4797406f80de0002062c06d1c61030e02984c0818301b422340bf80da39c205ec06d1d0502ee03682c0816701b415e40ad80da38ba055c06d019502a6036828a80cb019400040a380da0a1a050d02d0001027e0668000813b3c94000409983460002038c0710001025614794df00da32c2045c0011602554c3dc841320590226000806d047a46740fe861c810b00040378692810701b415f402f80020a6c843818f1ff603348168c3500b20b14017400380020a6c8c887db100e1f7441488c30faa112c04d84d11df21adc0018567101a17e42fd813f0aca106ca3c407f8b863b2203dc001033e0822019c00100a600cc2cd85570b3a48fc2974075869a46aa039c8e90001003601b800c80db36a4040406b86f20dec2ab40678002006c206873d02890186000806d0356033202fd06d0001016e10d832080ab576461a405381460002027c29b07e9012e05380770111011e05180cd1e4a41b416f801e808b068c0394041869a1a9c552403f8d8e033c9ca82e1090e444c16b8147227d00ee05983968067028c26040318bae4142017c0371fe61f743ec88290f9e0c2c822807c80570a6c04d85c3283a24cc1b74029891613ca013c2131ac900960c08052803f47ac06485710c3a04cc12b8032803b035c792401ba4ba1e34208902c8027004c04040198c3a01b40d982e48027175c01a400782c21434a9f88910f9e1fc402282670226481c00340118dd64e4a007c6e52af50036872950880130e040ea40018002348a003c0390141000e14d804e80030004007801b00124f74001966118a20004007801b2cc2000c00480411ce200bc00d8009000205e40088a2d0321000e007801b001200040208003000e3a2c00880010036002400785d10082058c0038e670c76007c0bc8190800f006c007800100122e9c2e8808b0e8e058c02093dd0022003435b8019004a001c147801303910066007801b0ba2000400492550a06004401386b701161d1c0b18007051e0a64a0980511c09003600d800f000200245d38001003600249ee80110006003463680311e0237cc1098de48013003c00084d30022000c05e804700123e148c0939103620dac0a380290ad24d54400801d089600648838a23000604b46f2401d8002003c0049181028e011c00d96611f0a02f40d8836b005203549c88003003a39ac56c80c6803b4d543ff87e70ad2000c015801d025a3a82015d6a1059600aa014c0031b42000c05e82e71afa0b2c4fd40098002003c00d9661008e0024014934b04260a3c1438c051afa0044328861900064cb42cb8a1f1b1e17f46b1402980120004007801b2cc20044001836b1aa600a401f8c01180e021401d8bfb282a2ffa01fc03900b6044ca3e87e50f9e01ec133801b000200440018da11be6073ca0a8d84805300240238d7c80130004007801b2cc2011c2698011000615a4004804b0052311461d8c0b0c760152014c4d30002003c00d80470ad20024025819b2cc20044328805f0c760b2c01f8c0f0152112ca0a80291819017e004806080975984001934b04260a3c6208c5118da004404e844b2b7e20d2004c03901aa066c000800f0036011ca3389f9079e1f940a381490f9e0024025401980320042004c1472cc2174400893a301725abc147805f0012014c07e8b6080bf004473380d30b2d014e2e892af26621524274404b800602541098e8b00b6000c74e821720224aba023c00f1c32006a020c5cb258a03ca015cd532272373a00dc02b1cb9003e01580c500be01d4001806b0002003c00880530896134c31d84b5003500ee0e7801080374f74073400f80360364001806b001e017c03a40299aa607dc883401fa4aa022c28187470371003e008863b00a6112c00084d3013a044ca3e84b50fc61f9c041880f106e201c2af803b032e014c023845b000200440af81d30b7e039c0bc925521e6140c0f1800f1be5006e000805f0022000c00d91f1016a060c09a801f03ca0f3c07281cf1aa5007e00880030206012c0e780408037017c02980010022000c028801b0206012c0208029032e021200dc00100a2017c02980470006016c00d810f0262007c089815b28f9006e02d800100a20044029844b0c763c3400d80db145a037a00dc0010036017c05e8053000605e404c9245013e102c0db810b0196004403f82cb148d014e033805f000202ac046805308d6471cb1f8140815700e4000805f01561ac4243946b011902ae086805307b604d4b1f83cf1aa5017e00080ad0156077402f80cb1e66030202fc001015a02ac0ee805b00be0044001844b0176043cb2c80da81770004055805f258a04d407380110896134c001819b02a6441c31d806a815b0bbc033c0110ca2000c0d2405f80020044001865100be0692003c0112b12001c45e405f805645a406240558896)))) (q (q (ReplayFast.packedGroup 6 0x4a2c01886191be6187c20a823b1c124974106800f031a0f8400395ea8013000402f84ef00d600c4004928b06f600442ae810b0081006e6db8053000236dc04085dd0042005c01884150036026402281f30046009200dc0011b6e02042ee8b030042029c00b8031082a3e4484e87d51dce00940f9818f27ee00046db8081002e008420a85dd0062029c7c8802503e6063c00d829b210e362a012c001010200c46db801700422c0c84e87d90f9e1f5401b809b022200940ec8073013e016403e848728c63aac7538e9f0d8e15849058eac804b02046db85dd00aa00944eb4055800200846db8081002e006c48780371606026c018841504c20bf441e80af0d8e3aac3ea8ead2b363a9a010cdb7010200845818026804302046db8001002e0082024c6cd009101360008eca809700046f040438026009a01ec0011cb900be0008e448013017c03240018002000e01880808003000c0008043009a36da001c003000203946ea40038002023402a85cd015a010c839949d0d663aac2438dd5005e337a000c0810062012c000949d090e4e8c001922d1d3d000e018800100aa337a000c1bb015a000c05380010079000e02180dd000606ec004804301ba02b4001805d02c60574033405d800605740af8cd4801300240b18dcd007900260ae81491929000e02180dd2746000c01e804b2a4e002201ec043003b009c67a400980863af2001c0ad008603742e580030ade13f40b180870012393c038810b0a02033c2f786a52a0a00740318f7f01b60d2c2cc85350e7603d43dc40098376012c02180dd0002000c2b7808702c613f431c85cb007a0174245806919aa044c82c841b05321f343e88faf1086214440390cb0a06166c3a38663078a0f0c35b80092a9a33da034d5270095000e00180678096044c02180dd0b96112c0dd80011926019c6728bb50d061f32033c49d25ea297c67b40018086037422d804b00024cb430c80670611000e02581132a4e01a46ca804301ba12742e5857725ea368431d800280d30a6cadd40558086009a026c01901b9012e02a80808093017c2754047810200c4723404382ce020201fc3df00ea011c032804d2515002e00580218062337a00fc09d013e360405a8f17003e0084074813701f500660298b031cc6005c01880270032012c65e4025804a0de482b40179cba07d400b4011a51e00440fd4017802e17640d7803f1cc5005e00b80d5197a2c0c029803f014a13ca00bc03f002e2c0c766401780a602b401f8b031b3e3af405284d1002e32f40ac9135038a460caef94ae807f194400b8cbd1cba010c73280ad0536143401f404380a602b47d387d50136112cacd4039a5da3b2a012c08500d1006600c8025009200ec01c8019004e02ec0219023090e174c2bb81bb000e014c7f990410fb228cc0a585f70f9e28e48a8881d013a038c079823880933e9400c403b804e32f201cc019004e32d4072801b2046121c94086b30ba600be0178d68804f020400bc017004e01bc0008032804f500c73180310c32175c03680ad265a019c1848e46802f4fe42438e630062005ca0182131c8e39741c98e3a802f005c0128026802f035403b801701c600ec04e82c500a6019c056932d0062186401c93f9090e402c35985d91cc6001c72395bf08c62d145b18857016602c44618829156e040418387470b0610541f28df1065e012203bcf17164a02ca037c00701663c5c6c080ad265a019c5074007810201bc14780311e2e3cb405c8d81015a001c14a8de902fa060c0bb8deb1b4a37c403d91df1bd9001e037828f1e2e360405680b91e5a00c46fa8e490eaa05f40c18de3000e397a037ccbd1cc60a6c056403380a201ac02f804d0066027a036c05f09d100861a6810501fe03ac0108219020501ae028809c806700cc56a804680d301dc054406780ee028a023c047186900ce0198c348043008461a4065812e30d202fc4a91869015e0928c3480a701a461a404d809a30d2028c0651869001626880048097012c056404780ca0242019c06501250086032808e803b17bc8f3401b817e00c4055401981ba0232007c5d70f71000603b800100360384000940301b2172c00c8031000241cc6db940301b2042479696af03d2003c11f80571d223a746c2844b14bd006600e808b00de006200dc0d12d5e02dca01875b0b2a172c06c805101ae41cc796801b03d249cc7b8834d00ea032c019401b806202dcb5785950186006c06894030eb6172c06c90730042193c06680cb0d3a01d404e80a92339008602880d70dd607fc010823d010a01ac054401b8bd62bf2007c0ed06ee0302000cf2d2d5e500c0c3806100ee0004007804703d2006c07680ee808f01dc030800f1e5a500c02380f106360214064801a808f01440708088801f014406b9403016e034479a877f0bae038439186e50e1e14bc0448557010a031a000cf2d2d5e500c0c3806100a2035c05b807700620884798800f0042000409380fd06fa0db400dc5d701c2006c3dc40018062000430a87050bae155a000c5eb203e030c09b81390bae038407380a100ce13a408380008037006c39d8573018500062eb87b90e4a14f4000857d00de017a000c00100da011a022c0450001006603680190001007e036800100a6007a00ec06d003a000200dc01b000100ee029803a821b070c000410b87f2) (ReplayFast.packedGroup 4 0xc09d4023ad160202007c00f2a5900860018618803f00040018ea6803b003c0e8401b800202f200cc0011d6d00560008cee80231274040400d8bae0202002c081003a001400880192a4e378a002cebd010207bc0408001001e007400880190896026c766800509a203147648de3025e15840b2800d0fba1f5440691830a161414414802d2b5100160408001001e03e4292801d0022006426880c51d92378c03f812f110e00143ee87d500f220a4434810d084d00460018eaa801f02042eb80010036003c02180ad002206ec01a80150c3e3b2467791912a4e1f7475b889f0216127406986212cee0b1401c40158002006c0078043002200c40dd861f003e044c46b8487002a59dc06f807319ee14940c79218803f010c00d800f223a004605680310bae00d40178cdf1d56044c14d80111d3e01cc0c785c303ad0046056803119be175c01a8eab005e48b4243967700563ab2007c01b03760144007801f004d003e024803300a2027c071806b003606ec20a85d700be13bc01f8009001e15041b887a30f2e02540418a33146216ac51e400f80d6017c00d81bb00a2038c04f85d709de00fc03080330012015c12d810b251600c430c8df3001e4ddc372800701060cfcaf5400f800200cc035805f003606ec028809f0bae13bcb3b800900ae)) (q (ReplayFast.packedGroup 3 0x1401880130106001c0008015001a00849908ca10b862e1200bc005006100460028052801f063c04f8051000b011c01180051c9e00a40074005800a194401d400f800a009c00f801b002e3e9c14d80190fba1f543ed87df002200bc461889f100e188401985fb0bf200b4000804b0136112c328802b009a562431d84d10ace21c434a85650b66169c00794788067006c0028017004e0064008804f005a013200bc0170029009e0028651004e007c000804b2a4e005200bc0050ca2009a002c0130009002600480808003000400b8080806300cc040402f82160202016d677010100ae00080f68007000c000805a804b) (q (ReplayFast.packedGroup 1 0xe0098017000500360088013002e0092000cf990001002e9668000801305940004005801e00740888017000a003400440078026001a000c0430016) (ReplayFast.packedGroup 0 0x8e0004001800d001600247ae80048003011c00380010079)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33008 : (runProg 6 (evenMask 217) (s33008,get4 s33008 0) p33008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have good : Claims4 f s33008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),(R (R Z4776 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z6769,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2564 u52 52),Z7510,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3708,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1032,(R (R Z4872 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1814 u103 103),Z6895,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2807,Z7665,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z546 91),Z3884,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1216,Z5159,Z1216,Z1216⟩,⟨Z2112,Z7062,Z2112,Z2112⟩,(R u57 Z2955 57)⟩,⟨⟨Z713,Z4320,Z713,Z713⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨Z2342,Z7341,Z2342,Z2342⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3539,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z916,(R (R Z4795 u8 8) u72 72),Z916,Z916⟩,⟨(R Z1630 u64 64),Z6798,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2594,(R (R Z7561 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3757,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,Z5065,Z1114,Z1114⟩,⟨(R u108 Z1853 108),(R (R Z6942 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2839,Z7739,Z2839,Z2839⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4000 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1245,Z5188,Z1245,Z1245⟩,⟨Z2160,(R (R Z7099 u21 21) u85 85),Z2160,Z2160⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z751,Z4460,Z751,Z751⟩,⟨Z1504,Z5634,Z1504,Z1504⟩,⟨(R Z2380 u102 102),(R (R Z7393 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z4815 u8 8) u72 72),Z935,Z935⟩,⟨(R u128 Z1650 128),(R (R Z6825 u52 52) u116 116),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 Z2712 37),(R (R Z7588 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3813,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1145 u85 85),Z5087,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6969 u21 21) u85 85),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u128 Z2887 128),(R (R Z7804 u52 52) u116 116),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z668,(R (R Z4036 u8 8) u72 72),Z668,Z668⟩,⟨(R (R Z1358 u74 74) u89 89),Z5312,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u108 Z2259 108),Z7139,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z781,Z4672,Z781,Z781⟩,⟨Z1520,Z5808,Z1520,Z1520⟩,⟨(R u47 Z2437 47),Z7426,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R (R Z4842 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1734 u38 38),Z6860,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7621 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z460 10),Z3861,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1194,Z5112,Z1194,Z1194⟩,⟨(R (R Z2035 u8 8) u38 38),Z6998,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z684 10),Z4136,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1400 27),Z5389,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7317,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R u128 Z3187 128)⟩,⟨⟨Z810,(R (R Z4757 u8 8) u72 72),Z810,Z810⟩,⟨Z1546,Z6722,Z1546,Z1546⟩,⟨(R u57 Z2493 57),(R (R Z7475 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,(R (R Z4781 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1590 91),Z6779,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z7519,Z2574,Z2574⟩⟩,⟨⟨Z182,Z3722,Z182,Z182⟩,⟨(R Z1039 u116 116),(R (R Z4882 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1819,Z6921,Z1819,Z1819⟩,⟨Z2813,(R (R Z7682 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3974 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z5165,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u10 Z2126 10),Z7071,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2976 121)⟩,⟨⟨Z721,Z4348,Z721,Z721⟩,⟨Z1477,Z5492,Z1477,Z1477⟩,⟨(R Z2351 u38 38),Z7354,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z4801 u8 8) u72 72),Z922,Z922⟩,⟨Z1635,(R (R Z6806 u21 21) u85 85),Z1635,Z1635⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7569 u21 21) u85 85),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3775,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨(R u108 Z1862 108),Z6948,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2853 u103 103),Z7756,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z618,(R (R Z4008 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1251 u72 72),Z5192,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7108,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z3106 57)⟩,⟨⟨Z758,Z4488,Z758,Z758⟩,⟨Z1508,Z5678,Z1508,Z1508⟩,⟨(R u47 Z2386 47),(R (R Z7407 u52 52) u116 116),(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),(R (R Z4819 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z6833,Z1659,Z1659⟩,⟨(R u101 Z2734 101),(R (R Z7594 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨Z1156,Z5091,Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z6976,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u128 Z2894 128),(R (R Z7837 u52 52) u116 116),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4044 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1379 91),Z5331,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),(R (R Z7159 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3166⟩,⟨⟨Z789,Z4716,Z789,Z789⟩,⟨Z1528,Z5814,Z1528,Z1528⟩,⟨(R (R Z2461 u44 44) u64 64),Z7438,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R (R Z4846 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1759 u102 102),Z6872,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2780,Z7640,Z2780,Z2780⟩⟩,⟨⟨(R u10 Z475 10),Z3866,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1198 u85 85),Z5118,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7010,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z688 10),Z4164,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1404 27),Z5415,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7322 u21 21) u85 85),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3194⟩,⟨⟨Z822,(R (R Z4761 u8 8) u72 72),Z822,Z822⟩,⟨Z1552,Z6729,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z904,(R (R Z4785 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1597 91),Z6784,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,Z7533,Z2586,Z2586⟩⟩,⟨⟨(R Z189 u72 72),Z3745,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1106,(R (R Z4888 u8 8) u72 72),Z1106,Z1106⟩,⟨(R Z1840 u44 44),Z6926,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2821,(R (R Z7693 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z565,(R (R Z3980 u8 8) u72 72),Z565,Z565⟩,⟨Z1228,Z5177,Z1228,Z1228⟩,⟨(R u10 Z2137 10),Z7083,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2980 121)⟩,⟨⟨Z726,Z4388,Z726,Z726⟩,⟨(R (R Z1495 u85 85) u89 89),Z5530,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2359,Z7362,Z2359,Z2359⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z927,(R (R Z4805 u8 8) u72 72),Z927,Z927⟩,⟨(R u128 Z1642 128),(R (R Z6810 u21 21) u85 85),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7575 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z290,Z3783,Z290,Z290⟩,⟨Z1137,Z5076,Z1137,Z1137⟩,⟨(R u37 Z1881 37),(R (R Z6959 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2858 u103 103),(R (R Z7772 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z643,(R (R Z4022 u8 8) u72 72),Z643,Z643⟩,⟨(R u10 Z1324 10),Z5218,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2250 108),Z7116,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z772 u111 111),Z4528,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1512,Z5702,Z1512,Z1512⟩,⟨(R u47 Z2394 47),(R (R Z7414 u21 21) u85 85),(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R Z4827 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6844 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,(R (R Z7602 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3830,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1169 u21 21),Z5097,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6983,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z2901⟩,⟨⟨(R u10 Z676 10),Z4080,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1388 91),Z5359,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z7301,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3177⟩,⟨⟨(R Z798 u8 8),(R (R Z4745 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,Z5868,Z1536,Z1536⟩,⟨(R u128 Z2475 128),Z7445,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1013 u52 52),(R (R Z4852 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1763 u102 102),Z6885,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2792,(R (R Z7648 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z482 10),Z3875,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1202,Z5131,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z7024,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z699,Z4200,Z699,Z699⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z827 u72 72),(R (R Z4765 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),(R (R Z6735 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R (R Z4789 u8 8) u72 72),Z910,Z910⟩,⟨Z1618,Z6791,Z1618,Z1618⟩,⟨(R Z2590 u116 116),(R (R Z7542 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1110,(R (R Z4896 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u108 Z1846 108),(R (R Z6933 u21 21) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2830,(R (R Z7719 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z596,(R (R Z3988 u8 8) u72 72),Z596,Z596⟩,⟨Z1234,Z5182,Z1234,Z1234⟩,⟨Z2148,(R (R Z7095 u21 21) u85 85),Z2148,Z2148⟩,Z3052⟩,⟨⟨(R u47 Z737 47),Z4440,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1500,Z5584,Z1500,Z1500⟩,⟨Z2374,(R (R Z7373 u52 52) u116 116),Z2374,Z2374⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3579,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z931,(R (R Z4810 u8 8) u72 72),Z931,Z931⟩,⟨Z1646,(R (R Z6816 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2700,(R (R Z7582 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3789,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1141,Z5083,Z1141,Z1141⟩,⟨(R u101 Z1899 101),(R (R Z6963 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2869,Z7784,Z2869,Z2869⟩⟩,⟨⟨Z651,(R (R Z4032 u8 8) u72 72),Z651,Z651⟩,⟨(R (R Z1354 u74 74) u89 89),Z5283,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2254 108),Z7126,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z776 u111 111),Z4640,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1516,Z5706,Z1516,Z1516⟩,⟨(R u47 Z2404 47),(R (R Z7420 u21 21) u85 85),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R u128 Z3313 128)⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u91 Z977 91),(R (R Z4834 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6852 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2764,(R (R Z7609 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1182,Z5101,Z1182,Z1182⟩,⟨Z2028,Z6990,Z2028,Z2028⟩,(R u57 Z2916 57)⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,⟨(R u27 Z1396 27),Z5385,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2273 108),Z7309,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z804,(R (R Z4753 u8 8) u72 72),Z804,Z804⟩,⟨Z1540,Z5872,Z1540,Z1540⟩,⟨(R u108 Z2479 108),Z7451,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3375⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,⟨Z1021,(R (R Z4866 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1799,Z6890,Z1799,Z1799⟩,⟨(R Z2803 u102 102),(R (R Z7656 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1208,Z5136,Z1208,Z1208⟩,⟨(R u121 Z2100 121),Z7054,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z706,Z4224,Z706,Z706⟩,⟨(R u91 Z1428 91),Z5452,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z7335,Z2332,Z2332⟩,Z3202⟩,⟨⟨(R u1 Z833 1),(R (R Z4769 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1566 27),Z6745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,Z7501,Z2547,Z2547⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4777 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1584 91),Z6771,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u52 52),Z7512,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3716,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1036,(R (R Z4874 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1815,(R (R Z6897 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2808,(R (R Z7674 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z548 91),Z3885,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z5161,Z1219,Z1219⟩,⟨Z2117,(R (R Z7064 u52 52) u116 116),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨Z717,Z4324,Z717,Z717⟩,⟨(R (R Z1468 u21 21) u25 25),Z5480,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨Z2345,Z7347,Z2345,Z2345⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z918,(R (R Z4797 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1631 u64 64),Z6800,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2613,(R (R Z7562 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3760,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,Z5066,Z1115,Z1115⟩,⟨(R u108 Z1855 108),Z6943,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2841,(R (R Z7744 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4002 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1248 u72 72),Z5189,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u74 74),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u128 (R u108 Z3090 108) 128)⟩,⟨⟨Z752,Z4468,Z752,Z752⟩,⟨Z1505,Z5670,Z1505,Z1505⟩,⟨(R Z2381 u102 102),Z7395,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4816 u8 8) u72 72),Z936,Z936⟩,⟨(R u128 Z1651 128),Z6826,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 Z2714 37),(R (R Z7589 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3816,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1147,Z5088,Z1147,Z1147⟩,⟨(R u37 Z1959 37),Z6972,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2888,Z7806,Z2888,Z2888⟩⟩,⟨⟨Z669,(R (R Z4038 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1363 27),Z5318,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2260 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z783,Z4680,Z783,Z783⟩,⟨Z1524,Z5811,Z1524,Z1524⟩,⟨(R u47 Z2439 47),Z7428,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z4843 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1735 u38 38),Z6861,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z463 10),Z3862,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1195 u85 85),Z5113,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7003,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨Z685,Z4140,Z685,Z685⟩,⟨(R u27 Z1401 27),Z5397,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),Z7318,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3188 128)⟩,⟨⟨Z815,(R (R Z4758 u8 8) u72 72),Z815,Z815⟩,⟨Z1548,Z6723,Z1548,Z1548⟩,⟨(R u57 Z2497 57),(R (R Z7483 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3483,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,(R (R Z4782 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1591 91),Z6781,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z7520,Z2577,Z2577⟩⟩,⟨⟨Z183,Z3724,Z183,Z183⟩,⟨(R Z1040 u116 116),(R (R Z4883 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1822,Z6922,Z1822,Z1822⟩,⟨Z2815,(R (R Z7683 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3976 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z5171,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2134,Z7076,Z2134,Z2134⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z722 u74 74),Z4356,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1483,Z5505,Z1483,Z1483⟩,⟨(R Z2353 u38 38),(R (R Z7358 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,(R (R Z4802 u8 8) u72 72),Z923,Z923⟩,⟨(R u128 Z1636 128),(R (R Z6807 u21 21) u85 85),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2632,(R (R Z7570 u21 21) u85 85),Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3776,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1134,Z5073,Z1134,Z1134⟩,⟨(R Z1867 u116 116),Z6953,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2855 u103 103),(R (R Z7763 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z621,(R (R Z4012 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1252 u72 72),Z5199,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2198 108),Z7112,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z761,Z4512,Z761,Z761⟩,⟨Z1509,Z5679,Z1509,Z1509⟩,⟨(R u47 Z2388 47),(R (R Z7411 u21 21) u85 85),(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z951 27),(R (R Z4820 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6835 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7595 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3824,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6978 u52 52) u116 116),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z2895,(R (R Z7838 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨Z673,(R (R Z4048 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1380 91),Z5338,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3167⟩,⟨⟨Z790,Z4728,Z790,Z790⟩,⟨Z1529,Z5815,Z1529,Z1529⟩,⟨(R u108 Z2472 108),(R (R Z7440 u52 52) u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,(R (R Z4847 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1760 u102 102),(R (R Z6878 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2781,Z7643,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z478 10),Z3868,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1199,Z5125,Z1199,Z1199⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7012 u52 52) u116 116),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z689 10),Z4168,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1421 91),Z5416,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z824 u72 72),(R (R Z4762 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1553,Z6732,Z1553,Z1553⟩,⟨(R u121 Z2519 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,(R (R Z4786 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1598 91),Z6785,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,(R (R Z7535 u52 52) u116 116),Z2587,Z2587⟩⟩,⟨⟨(R Z190 u72 72),Z3746,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1107,(R (R Z4890 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6928 u52 52) u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2824,(R (R Z7701 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z3982 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1229,Z5179,Z1229,Z1229⟩,⟨(R Z2138 u44 44),Z7084,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u47 Z728 47),Z4396,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1496 u89 89),Z5544,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2362,Z7364,Z2362,Z2362⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4806 u8 8) u72 72),Z928,Z928⟩,⟨Z1643,(R (R Z6812 u21 21) u85 85),Z1643,Z1643⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7576 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u72 72),Z3784,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1138,Z5079,Z1138,Z1138⟩,⟨(R u37 Z1885 37),(R (R Z6960 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2859,Z7773,Z2859,Z2859⟩⟩,⟨⟨Z645,(R (R Z4023 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1329 u25 25),Z5233,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2251 108),Z7118,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z773 u111 111),Z4532,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1513,Z5703,Z1513,Z1513⟩,⟨(R u47 Z2398 47),(R (R Z7415 u21 21) u85 85),(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),(R (R Z4828 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6845,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2754,(R (R Z7603 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z3833,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1170 u21 21),Z5098,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6986,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u10 Z677 10),Z4096,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1390 91),Z5360,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),(R (R Z7303 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3178⟩,⟨⟨(R Z799 u8 8),(R (R Z4747 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,Z5869,Z1537,Z1537⟩,⟨Z2476,Z7447,Z2476,Z2476⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u52 52),(R (R Z4855 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6886,Z1765,Z1765⟩,⟨Z2797,Z7649,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z483 10),Z3876,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1203,Z5132,Z1203,Z1203⟩,⟨Z2086,Z7025,Z2086,Z2086⟩,(R u57 Z2948 57)⟩,⟨⟨Z700,Z4204,Z700,Z700⟩,⟨(R u91 Z1425 91),Z5441,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z828 u72 72),(R (R Z4766 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z6738,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R (R Z4790 u8 8) u72 72),Z911,Z911⟩,⟨Z1620,(R (R Z6793 u21 21) u85 85),Z1620,Z1620⟩,⟨(R Z2591 u116 116),Z7544,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3752,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,(R (R Z4899 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1848,Z6935,Z1848,Z1848⟩,⟨Z2831,(R (R Z7727 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3992 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1238,Z5184,Z1238,Z1238⟩,⟨(R u108 Z2154 108),(R (R Z7096 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u47 Z739 47),Z4444,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1501,Z5586,Z1501,Z1501⟩,⟨(R Z2376 u102 102),Z7375,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z4811 u8 8) u72 72),Z932,Z932⟩,⟨(R u128 Z1647 128),Z6819,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z298 u102 102),Z3792,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1142 u85 85),Z5084,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6965 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2875,Z7785,Z2875,Z2875⟩⟩,⟨⟨Z656,(R (R Z4033 u8 8) u72 72),Z656,Z656⟩,⟨(R Z1355 u89 89),Z5305,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2256 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z777,Z4648,Z777,Z777⟩,⟨Z1517,Z5707,Z1517,Z1517⟩,⟨(R u47 Z2406 47),(R (R Z7421 u21 21) u85 85),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R (R Z4836 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z6853,Z1712,Z1712⟩,⟨Z2766,(R (R Z7610 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5103,Z1183,Z1183⟩,⟨(R Z2032 u38 38),Z6993,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2923 57)⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,⟨(R u27 Z1397 27),Z5386,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),Z7310,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3182 u64 64)⟩,⟨⟨Z806,(R (R Z4754 u8 8) u72 72),Z806,Z806⟩,⟨Z1543,Z6713,Z1543,Z1543⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7457 u52 52) u116 116),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3376⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3694,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1026,(R (R Z4867 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1801,Z6891,Z1801,Z1801⟩,⟨(R Z2804 u102 102),Z7657,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1210,Z5137,Z1210,Z1210⟩,⟨(R u121 Z2102 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z707,Z4228,Z707,Z707⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,Z7337,Z2336,Z2336⟩,Z3203⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z4770 u8 8) u72 72),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1570 27),Z6765,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,Z7502,Z2558,Z2558⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R (R Z4778 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1585 91),(R (R Z6775 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2567 u52 52),Z7513,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z175,Z3718,Z175,Z175⟩,⟨(R Z1037 u116 116),(R (R Z4876 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1817 u103 103),Z6899,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2810,Z7675,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),Z5162,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2122,Z7065,Z2122,Z2122⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z718 u74 74),Z4340,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5488,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2348,(R (R Z7349 u52 52) u116 116),Z2348,Z2348⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,(R (R Z4799 u8 8) u72 72),Z920,Z920⟩,⟨(R Z1632 u64 64),(R (R Z6802 u52 52) u116 116),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7567 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3762,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨Z1857,Z6944,Z1857,Z1857⟩,⟨Z2845,Z7745,Z2845,Z2845⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4004 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1249,Z5190,Z1249,Z1249⟩,⟨Z2170,(R (R Z7104 u21 21) u85 85),Z2170,Z2170⟩,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨Z753,Z4472,Z753,Z753⟩,⟨Z1506,Z5676,Z1506,Z1506⟩,⟨(R u47 Z2383 47),(R (R Z7398 u21 21) u85 85),(R u47 Z2383 47),(R u47 Z2383 47)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3613,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z938 27),(R (R Z4817 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u128 Z1652 128),Z6827,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2729 101),(R (R Z7591 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3817,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,Z5089,Z1148,Z1148⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6973,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2889,(R (R Z7812 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z670,(R (R Z4040 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1364 27),Z5321,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2262 108),Z7146,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3155⟩,⟨⟨Z784,Z4684,Z784,Z784⟩,⟨Z1526,Z5812,Z1526,Z1526⟩,⟨(R u47 Z2444 47),(R (R Z7430 u52 52) u116 116),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R (R Z4844 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1737 u38 38),(R (R Z6870 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z471 10),Z3863,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1196 u85 85),Z5115,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2054,(R (R Z7005 u52 52) u116 116),Z2054,Z2054⟩,(R u121 Z2933 121)⟩,⟨⟨Z686,Z4148,Z686,Z686⟩,⟨(R u27 Z1402 27),Z5399,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z7320 u21 21) u85 85),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3192⟩,⟨⟨Z816,(R (R Z4759 u8 8) u72 72),Z816,Z816⟩,⟨Z1549,Z6725,Z1549,Z1549⟩,⟨(R u57 Z2499 57),(R (R Z7484 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3486,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,(R (R Z4783 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1592 91),Z6782,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,Z7525,Z2584,Z2584⟩⟩,⟨⟨Z187,Z3742,Z187,Z187⟩,⟨(R Z1041 u116 116),(R (R Z4885 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1825,Z6923,Z1825,Z1825⟩,⟨Z2817,Z7688,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3978 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1226 u8 8),Z5175,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u10 Z2135 10),(R (R Z7078 u52 52) u116 116),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z723 u74 74),Z4360,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1489,Z5508,Z1489,Z1489⟩,⟨(R Z2354 u38 38),Z7359,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R Z4803 u8 8) u72 72),Z924,Z924⟩,⟨Z1640,(R (R Z6808 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2639,(R (R Z7572 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3778,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,Z5074,Z1135,Z1135⟩,⟨(R u37 Z1879 37),(R (R Z6955 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2856 u103 103),(R (R Z7764 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z640,(R (R Z4016 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1253 u72 72),Z5205,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2205 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨Z1510,Z5699,Z1510,Z1510⟩,⟨(R u47 Z2389 47),(R (R Z7412 u21 21) u85 85),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R (R Z4822 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6839,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R (R Z7599 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3828,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1167,Z5095,Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z6979,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u128 Z2899 128),(R (R Z7849 u52 52) u116 116),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z674,Z4068,Z674,Z674⟩,⟨(R u91 Z1381 91),Z5348,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3168⟩,⟨⟨Z793,(R (R Z4733 u8 8) u72 72),Z793,Z793⟩,⟨Z1534,Z5816,Z1534,Z1534⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7441,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1010,(R (R Z4848 u8 8) u72 72),Z1010,Z1010⟩,⟨(R Z1761 u102 102),(R (R Z6879 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2784,Z7644,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z480 10),Z3873,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1200 u85 85),Z5127,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7014,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u10 Z690 10),Z4188,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1422 91),Z5417,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z825 u72 72),(R (R Z4763 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z6733,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R Z4787 u8 8) u72 72),Z908,Z908⟩,⟨Z1606,Z6787,Z1606,Z1606⟩,⟨(R Z2588 u116 116),Z7536,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z191,Z3747,Z191,Z191⟩,⟨Z1108,(R (R Z4891 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z1843 u44 44) u52 52),Z6929,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2827,Z7703,Z2827,Z2827⟩⟩,⟨⟨(R u10 Z579 10),(R (R Z3984 u8 8) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1231,Z5180,Z1231,Z1231⟩,⟨(R u108 Z2144 108),Z7085,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z729,Z4424,Z729,Z729⟩,⟨(R (R Z1498 u85 85) u89 89),Z5556,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2365,(R (R Z7366 u52 52) u116 116),Z2365,Z2365⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z929,(R (R Z4807 u8 8) u72 72),Z929,Z929⟩,⟨Z1644,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),Z1644,Z1644⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7578 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3786,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1139,Z5081,Z1139,Z1139⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6961 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2862,Z7774,Z2862,Z2862⟩⟩,⟨⟨Z647,(R (R Z4024 u8 8) u72 72),Z647,Z647⟩,⟨Z1344,Z5281,Z1344,Z1344⟩,⟨(R u108 Z2252 108),Z7122,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z774 u111 111),Z4544,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1514,Z5704,Z1514,Z1514⟩,⟨(R u47 Z2401 47),(R (R Z7417 u21 21) u85 85),(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),(R (R Z4831 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6848,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2755,(R (R Z7606 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3835,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1180,Z5099,Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R (R Z6988 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u10 Z678 10),Z4112,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5361,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2271 108),(R (R Z7307 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z801 u8 8),(R (R Z4751 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,Z5870,Z1538,Z1538⟩,⟨(R u128 Z2477 128),(R (R Z7449 u52 52) u116 116),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R (R Z4857 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1787,Z6887,Z1787,Z1787⟩,⟨(R Z2800 u102 102),Z7652,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u10 Z484 10),Z3877,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1205,Z5134,Z1205,Z1205⟩,⟨(R u121 Z2093 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z701,Z4208,Z701,Z701⟩,⟨(R u91 Z1426 91),Z5443,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2325 u111 111),(R (R Z7330 u21 21) u85 85),(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z829 u72 72),(R (R Z4767 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z6742,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R (R Z7498 u21 21) u85 85),Z2537,Z2537⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,(R (R Z4792 u8 8) u72 72),Z913,Z913⟩,⟨(R Z1628 u64 64),Z6795,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2592,(R (R Z7553 u52 52) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,(R (R Z4901 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u108 Z1849 108),Z6936,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2836,(R (R Z7728 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3996 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1240,Z5185,Z1240,Z1240⟩,⟨(R u108 Z2155 108),(R (R Z7097 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R (R Z3074 u52 52) u59 59) u64 64)⟩,⟨⟨(R u47 Z742 47),Z4448,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1502,Z5587,Z1502,Z1502⟩,⟨(R Z2377 u102 102),(R (R Z7384 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R (R Z4812 u8 8) u72 72),Z933,Z933⟩,⟨(R u128 Z1648 128),Z6821,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 Z2706 37),(R (R Z7585 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R Z1143 u85 85),Z5085,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7791 u52 52) u116 116),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z665,(R (R Z4034 u8 8) u72 72),Z665,Z665⟩,⟨(R (R Z1356 u74 74) u89 89),Z5307,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2257 108),Z7134,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z778,Z4656,Z778,Z778⟩,⟨Z1518,Z5734,Z1518,Z1518⟩,⟨(R u47 Z2407 47),Z7424,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),(R (R Z4838 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z6857,Z1726,Z1726⟩,⟨Z2768,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1184,Z5108,Z1184,Z1184⟩,⟨(R (R Z2033 u8 8) u38 38),Z6995,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u10 Z682 10),Z4130,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),Z7312,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3184 u64 64)⟩,⟨⟨Z807,(R (R Z4755 u8 8) u72 72),Z807,Z807⟩,⟨Z1544,Z6716,Z1544,Z1544⟩,⟨(R u128 Z2481 128),(R (R Z7464 u52 52) u116 116),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3378⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3696,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1027,(R (R Z4869 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1812 u103 103),Z6892,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2805 u102 102),(R (R Z7663 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u27 Z531 27),Z3882,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,Z5146,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z7056,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z711,Z4244,Z711,Z711⟩,⟨(R u91 Z1430 91),Z5474,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,(R (R Z7339 u52 52) u116 116),Z2339,Z2339⟩,Z3204⟩,⟨⟨(R u65 Z859 65),(R (R Z4771 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R (R Z6766 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z7506,Z2560,Z2560⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,(R (R Z4780 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1586 91),Z6777,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,(R (R Z7518 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,⟨(R Z1038 u116 116),(R (R Z4879 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1818,Z6917,Z1818,Z1818⟩,⟨Z2811,Z7676,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3894 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1223,Z5163,Z1223,Z1223⟩,⟨(R u10 Z2124 10),Z7068,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z720 u74 74),Z4344,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1470 u25 25),Z5490,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2350 u38 38),Z7351,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R (R Z4800 u8 8) u72 72),Z921,Z921⟩,⟨Z1634,Z6804,Z1634,Z1634⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7568 u21 21) u85 85),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨(R u108 Z1859 108),(R (R Z6946 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R (R Z7755 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4006 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1250 u72 72),Z5191,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u47 Z2181 47),(R (R Z7105 u21 21) u85 85),(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3105⟩,⟨⟨Z755,Z4484,Z755,Z755⟩,⟨Z1507,Z5677,Z1507,Z1507⟩,⟨(R u47 Z2385 47),Z7401,(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3614,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z941 27),(R (R Z4818 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6829,Z1653,Z1653⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z326,Z3818,Z326,Z326⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨(R u37 Z1961 37),Z6974,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u128 Z2893 128),(R (R Z7813 u52 52) u116 116),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z671,(R (R Z4042 u8 8) u72 72),Z671,Z671⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5323,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2263 108),(R (R Z7148 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3158⟩,⟨⟨Z787,Z4688,Z787,Z787⟩,⟨Z1527,Z5813,Z1527,Z1527⟩,⟨Z2450,Z7431,Z2450,Z2450⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R (R Z4845 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1754,Z6871,Z1754,Z1754⟩,⟨(R Z2779 u38 38),(R (R Z7639 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u10 Z472 10),Z3864,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1197 u85 85),Z5116,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2058 u102 102) u103 103),Z7007,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,⟨(R u27 Z1403 27),Z5401,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7321 u21 21) u85 85),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3193⟩,⟨⟨Z819,(R (R Z4760 u8 8) u72 72),Z819,Z819⟩,⟨Z1550,(R (R Z6727 u52 52) u116 116),Z1550,Z1550⟩,⟨(R u57 Z2503 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,(R (R Z4784 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1596 91),Z6783,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R (R Z7527 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R Z188 u72 72),Z3743,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1095,(R (R Z4887 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1831,Z6924,Z1831,Z1831⟩,⟨Z2819,Z7691,Z2819,Z2819⟩⟩,⟨⟨Z560,(R (R Z3979 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1227 u8 8),Z5176,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u10 Z2136 10),(R (R Z7082 u21 21) u85 85),(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2979 121)⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R (R Z1494 u85 85) u89 89),Z5528,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2355 u38 38),Z7360,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R (R Z4804 u8 8) u72 72),Z925,Z925⟩,⟨(R u128 Z1641 128),(R (R Z6809 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R Z272 u38 38),Z3780,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1136,Z5075,Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z6956,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2857 u103 103),Z7766,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z642,(R (R Z4020 u8 8) u72 72),Z642,Z642⟩,⟨Z1307,Z5206,Z1307,Z1307⟩,⟨(R (R Z2222 u111 111) u123 123),Z7115,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,(R u57 Z3118 57)⟩,⟨⟨Z771,Z4524,Z771,Z771⟩,⟨Z1511,Z5700,Z1511,Z1511⟩,⟨(R u47 Z2392 47),(R (R Z7413 u21 21) u85 85),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z964 91),(R (R Z4826 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6842,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2748 u85 85),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3829,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1168,Z5096,Z1168,Z1168⟩,⟨(R u37 Z1971 37),Z6982,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z2900 128)⟩,⟨⟨Z675,Z4076,Z675,Z675⟩,⟨(R u91 Z1387 91),Z5354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z7296,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3175⟩,⟨⟨Z796,(R (R Z4741 u8 8) u72 72),Z796,Z796⟩,⟨Z1535,Z5866,Z1535,Z1535⟩,⟨(R u108 Z2474 108),Z7444,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u52 52),(R (R Z4849 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1762,Z6881,Z1762,Z1762⟩,⟨Z2790,Z7646,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z481 10),Z3874,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1201,Z5129,Z1201,Z1201⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7023 u52 52) u116 116),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,Z2946⟩,⟨⟨Z691,Z4196,Z691,Z691⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R (R Z7326 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z826,(R (R Z4764 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1558 27),Z6734,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z4788 u8 8) u72 72),Z909,Z909⟩,⟨Z1609,(R (R Z6789 u52 52) u116 116),Z1609,Z1609⟩,⟨(R Z2589 u116 116),Z7537,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3749,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1109,(R (R Z4892 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1845,Z6930,Z1845,Z1845⟩,⟨Z2829,(R (R Z7708 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3986 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1232,Z5181,Z1232,Z1232⟩,⟨(R u108 Z2145 108),Z7093,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2998⟩,⟨⟨(R u47 Z733 47),Z4428,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5568,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2368,Z7368,Z2368,Z2368⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R (R Z4809 u8 8) u72 72),Z930,Z930⟩,⟨(R u128 Z1645 128),(R (R Z6815 u21 21) u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2646 u123 123),(R (R Z7579 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3787,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1140,Z5082,Z1140,Z1140⟩,⟨(R u101 Z1898 101),(R (R Z6962 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2863,(R (R Z7783 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z648,(R (R Z4028 u8 8) u72 72),Z648,Z648⟩,⟨Z1351,Z5282,Z1351,Z1351⟩,⟨(R u108 Z2253 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z775 u111 111),Z4624,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1515,Z5705,Z1515,Z1515⟩,⟨(R u47 Z2403 47),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3639,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z973 91),(R (R Z4832 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6850,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2760,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z417 1),Z3839,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,Z5100,Z1181,Z1181⟩,⟨Z2011,Z6989,Z2011,Z2011⟩,(R u57 Z2915 57)⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),Z7308,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z803 u8 8),(R (R Z4752 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5871,Z1539,Z1539⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7450,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1018,(R (R Z4862 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1788,(R (R Z6888 u21 21) u85 85),Z1788,Z1788⟩,⟨(R Z2802 u102 102),Z7654,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u10 Z485 10),Z3879,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1206,Z5135,Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨(R u91 Z1427 91),Z5445,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z7333,Z2329,Z2329⟩,Z3201⟩,⟨⟨Z830,(R (R Z4768 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1565 27),(R (R Z6744 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R (R Z7499 u21 21) u85 85),Z2541,Z2541⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,(R (R Z4793 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1629 u64 64),Z6796,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2593 u116 116),Z7554,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1113,Z5038,Z1113,Z1113⟩,⟨Z1851,Z6940,Z1851,Z1851⟩,⟨Z2837,(R (R Z7737 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z608,(R (R Z3998 u8 8) u72 72),Z608,Z608⟩,⟨Z1242,Z5187,Z1242,Z1242⟩,⟨(R u108 Z2157 108),(R (R Z7098 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u47 Z744 47),Z4456,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1503,Z5606,Z1503,Z1503⟩,⟨(R Z2379 u102 102),(R (R Z7392 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3593,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z934,(R (R Z4814 u8 8) u72 72),Z934,Z934⟩,⟨Z1649,Z6823,Z1649,Z1649⟩,⟨(R u37 Z2708 37),(R (R Z7586 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3811,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1144 u85 85),Z5086,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6968 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7792 u52 52) u116 116),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4035 u8 8) u72 72),Z666,Z666⟩,⟨(R (R Z1357 u74 74) u89 89),Z5308,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2258 108),Z7137,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z780,Z4664,Z780,Z780⟩,⟨Z1519,Z5803,Z1519,Z1519⟩,⟨Z2435,Z7425,Z2435,Z2435⟩,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,(R (R Z4840 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1733 u38 38),(R (R Z6859 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2771,(R (R Z7620 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3860,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1193,Z5111,Z1193,Z1193⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6997 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u10 Z683 10),Z4132,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1399 27),Z5388,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R (R Z7316 u52 52) u116 116),Z2276,Z2276⟩,(R u128 Z3186 128)⟩,⟨⟨Z809,(R (R Z4756 u8 8) u72 72),Z809,Z809⟩,⟨Z1545,(R (R Z6718 u21 21) u85 85),Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z7466,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3380⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3697,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1029,(R (R Z4870 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1813 u103 103),Z6893,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2806,Z7664,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1214,Z5158,Z1214,Z1214⟩,⟨(R u121 Z2109 121),Z7057,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z712,Z4252,Z712,Z712⟩,⟨Z1446,Z5478,Z1446,Z1446⟩,⟨Z2341,Z7340,Z2341,Z2341⟩,Z3209⟩,⟨⟨(R u65 Z866 65),(R (R Z4772 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z6768,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2563 u52 52),Z7509,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33008 ok33008)
